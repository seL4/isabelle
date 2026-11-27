(*  Title:      Pure/pure_kernel.ML
    Author:     Makarius

The pure logic behind Isabelle/Pure: LCF-style kernel with
theory declarations and inference rules.
*)

signature PURE_KERNEL =
sig
  val get_type_arity: theory -> string -> int option
  val get_class_const: theory -> Pure_Term.class -> string option
  val get_const_class: theory -> string -> Pure_Term.class option
  type cT
  type ct
  exception FAILURE of string * Context.theory_id list * cT list * ct list
  val type_of: cT -> Pure_Term.T
  val term_of: ct -> Pure_Term.t
  val term_type_of: ct -> Pure_Term.T
  val term_ctype_of: ct -> cT
  val term_bounds_of: ct -> Pure_Term.T list
  val term_cbounds_of: ct -> cT list
  val certify_type: theory -> Pure_Term.T -> cT  (*exception Pure_Logic.FAILURE*)
  val certify_term': theory -> Pure_Term.T list -> Pure_Term.t -> ct  (*exception Pure_Logic.FAILURE*)
  val certify_term: theory -> Pure_Term.t -> ct  (*exception Pure_Logic.FAILURE*)
  val transfer_type: Context.theory_id -> cT -> cT  (*exception FAILURE*)
  val transfer_term: Context.theory_id -> ct -> ct  (*exception FAILURE*)
  val class_suffix: string
  val add_class: string -> theory -> theory  (*exception Pure_Logic.FAILURE*)
  val add_type: string * int -> theory -> theory  (*exception Pure_Logic.FAILURE*)
  val add_const: string * cT -> theory -> theory  (*exception Pure_Logic.FAILURE | FAILURE*)
  val add_const_certify: string * Pure_Term.T -> theory -> theory
    (*exception Pure_Logic.FAILURE | FAILURE*)
end;

structure Pure_Kernel: PURE_KERNEL =
struct

open Basic_Pure_Term Basic_Pure_Logic;


(** theory data **)

type type_decl = {arity: int, serial: serial};
type class_decl = {const: string, serial: serial};
type const_decl = {typ: T, typargs: TV list, class: string option, serial: serial};

local

datatype thy = Thy of
 {types: type_decl Symtab.table,
  classes: class_decl Symtab.table,
  consts: const_decl Symtab.table};

fun make_thy (types, classes, consts) =
  Thy {types = types, classes = classes, consts = consts};

fun merge_data which eq_by data =
  Symtab.build (data |> fold (fn (_, Thy args) => fn tab =>
    Symtab.merge (op = o apply2 eq_by) (tab, which args)));

structure Data = Theory_Data'
(
  type T = thy;
  val empty = make_thy (Symtab.empty, Symtab.empty, Symtab.empty);
  fun merge data =
    let
      val types' = merge_data #types #serial data;
      val classes' = merge_data #classes #serial data;
      val consts' = merge_data #consts #serial data;
    in make_thy (types', classes', consts') end;
);

in

fun map_thy f =
  Data.map (fn Thy {types, classes, consts} =>
    make_thy (f (types, classes, consts)));

val get_thy = Data.get #> (fn Thy args => args);

fun defined_thy g thy = Symtab.defined (g (get_thy thy));
fun lookup_thy g thy = Symtab.lookup (g (get_thy thy));
fun lookup_thy' f g thy = Option.map f o lookup_thy g thy;
fun lookup_thy'' f g thy = Option.mapPartial f o lookup_thy g thy;

end;

val get_type_arity = lookup_thy' #arity #types;

val defined_class = defined_thy #classes;
val get_class_const = lookup_thy' #const #classes;

val get_const = lookup_thy #consts;
val get_const_class = lookup_thy'' #class #consts;



(** check entities **)

fun check_class thy =
  let val def = defined_class thy
  in fn c => if def c then () else raise Pure_Logic.FAILURE ("Bad class", [[c]], [], [], []) end;

fun check_sort thy = List.app (check_class thy);

fun check_type_arity thy =
  let val get_arity = get_type_arity thy in
    fn c => fn m =>
      (case get_arity c of
        SOME n =>
          if m = n then ()
          else Pure_Logic.failure_tycon "Bad type arity" c m
      | NONE => Pure_Logic.failure_tycon "Bad type constructor" c m)
  end;

fun check_type thy =
  let
    val check_sort = check_sort thy;
    val check_arity = check_type_arity thy;

    fun check_tycon c m =
      (check_arity c m;
        if c = "fun" then Pure_Logic.failure_tycon "Bad type CONN, instead of FUN" c m
        else if c = "prop" then Pure_Logic.failure_tycon "Bad type CON0, instead of PROP" c m
        else ());

    fun check (TV (_, S)) = check_sort S
      | check (FUN (T, U)) = (check T; check U)
      | check PROP = ()
      | check (CON0 c) = check_tycon c 0
      | check (CON1 (c, T)) = (check_tycon c 1; check T)
      | check (CONN (c, Ts)) =
          (case Ts of
            [] => Pure_Logic.failure_tycon "Bad type CONN, instead of CON0" c 0
          | [_] => Pure_Logic.failure_tycon "Bad type CONN, instead of CON1" c 1
          | _ => (check_tycon c (length Ts); List.app check Ts));
  in check end;

local
  fun err_const (SOME _) t = Pure_Logic.failure_term "Bad type arguments for constant" t
    | err_const NONE t = Pure_Logic.failure_term "Bad constant" t;

  fun err_appl msg T U tm = raise Pure_Logic.FAILURE (msg, [], [T, U], [tm], []);
in

fun check_term thy =
  let
    val get_const = get_const thy;
    val check_class = check_class thy;
    val check_type = check_type thy;

    fun check_types t = Pure_Term.fold_types (fn T => fn () => check_type T) t ();

    fun type_check _ (FV (_, T)) = T
      | type_check bs (t as BV i) =
          (nth bs i handle General.Subscript =>
            Pure_Logic.failure_term "Loose bound variable" t)
      | type_check _ (t as CONST0 c) =
          (case get_const c of
            SOME {typ, typargs = [], ...} => typ
          | const => err_const const t)
      | type_check _ (t as CONST1 (c, T)) =
          (case get_const c of
            SOME {typ, typargs = [v], ...} =>
              Pure_Logic.instantiate_type (Pure_TVars.make1 (v, T)) typ
          | const => err_const const t)
      | type_check _ (t as CONSTN (c, Ts)) =
          (case Ts of
            [] => Pure_Logic.failure_term "Bad CONSTN, instead of CONST0" t
          | [_] => Pure_Logic.failure_term "Bad CONSTN, instead of CONST1" t
          | _ =>
            (case get_const c of
              const as SOME {typ, typargs = vs, ...} =>
                if length vs = length Ts then
                  Pure_Logic.instantiate_type (Pure_TVars.make (vs ~~ Ts)) typ
                else err_const const t
            | const => err_const const t))
      | type_check bs (ABS (_, A, b)) = FUN (A, type_check (A :: bs) b)
      | type_check bs (tm as APP (t, u)) =
          let val T = type_check bs t and U = type_check bs u in
            (case T of
              FUN (T1, T2) =>
                if T1 = U then T2
                else err_appl "Type mismatch in application" T1 U tm
            | _ => err_appl "Function type is expected in application" T U tm)
          end
      | type_check _ (OFCLASS (_, c)) = (check_class c; PROP);

  in fn bs => fn t => (List.app check_type bs; check_types t; type_check bs t) end;

end;



(** certified entities **)

datatype cT = Ctyp of {cert: Context.theory_id, T: T};
datatype ct = Cterm of {cert: Context.theory_id, bounds: T list, t: t, T: T};

exception FAILURE of string * Context.theory_id list * cT list * ct list;

fun type_of (Ctyp {T, ...}) = T;
fun term_of (Cterm {t, ...}) = t;
fun term_type_of (Cterm {T, ...}) = T;
fun term_ctype_of (Cterm {cert, T, ...}) = Ctyp {cert = cert, T = T};
fun term_bounds_of (Cterm {bounds, ...}) = bounds;
fun term_cbounds_of (Cterm {cert, bounds, ...}) = map (fn T => Ctyp {cert = cert, T = T}) bounds;

fun certify_type thy T =
  (check_type thy T; Ctyp {cert = Context.theory_id thy, T = T});

fun certify_term' thy bs t =
  Cterm {cert = Context.theory_id thy, bounds = bs, t = t, T = check_term thy bs t};

fun certify_term thy t = certify_term' thy [] t;

fun transfer_type cert' (cT as Ctyp {cert, T}) =
  if Context.eq_thy_id (cert, cert') then cT
  else if Context.proper_subthy_id (cert, cert') then Ctyp {cert = cert', T = T}
  else raise FAILURE ("Cannot transfer", [cert'], [cT], []);

fun transfer_term cert' (ct as Cterm {cert, bounds, t, T}) =
  if Context.eq_thy_id (cert, cert') then ct
  else if Context.proper_subthy_id (cert, cert')
  then Cterm {cert = cert', bounds = bounds, t = t, T = T}
  else raise FAILURE ("Cannot transfer", [cert'], [], [ct]);



(** add declarations **)

fun add_decl kind (name, decl) tab =
  if name = "" then Pure_Logic.failure "Attempt to declare empty name"
  else Symtab.update_new (name, decl) tab handle Symtab.DUP _ =>
    Pure_Logic.failure ("Attempt to declare duplicate " ^ kind ^ " " ^ quote name);

val typeK = "type";
val classK = "class";
val constK = "const";


(* classes *)

fun make_typargs T = Pure_TVars.list_set (Pure_TVars.build (Pure_TVars.add_tvarsT T));
val class_typargs = make_typargs Pure_Term.classT;

val class_suffix = "_class";

fun add_class name = map_thy (fn (types, classes, consts) =>
  let
    val const = name ^ class_suffix;
    val i = serial ();
    val class_decl = {const = const, serial = i};
    val const_decl = {typ = Pure_Term.classT, typargs = class_typargs, class = SOME name, serial = i};
    val classes' = classes |> add_decl classK (name, class_decl);
    val consts' = consts |> add_decl constK (const, const_decl);
  in (types, classes', consts') end);


(* types *)

fun add_type (name, arity) =
  map_thy (fn (types, classes, consts) =>
    let
      val _ = arity >= 0 orelse
        Pure_Logic.failure ("Bad arity " ^ signed_string_of_int arity ^ " for type " ^ quote name);
      val type_decl = {arity = arity, serial = serial ()};
      val types' = types |> add_decl typeK (name, type_decl);
    in (types', classes, consts) end);


(* consts *)

fun add_const (name, cT) thy = thy |> map_thy (fn (types, classes, consts) =>
  let
    val T = type_of (transfer_type (Context.theory_id thy) cT);
    val const_decl = {typ = T, typargs = make_typargs T, class = NONE, serial = serial ()};
    val consts' = consts |> add_decl constK (name, const_decl);
  in (types, classes, consts') end);

fun add_const_certify (name, T) thy = thy |> add_const (name, certify_type thy T);

end;
