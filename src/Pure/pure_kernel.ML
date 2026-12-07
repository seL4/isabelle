(*  Title:      Pure/pure_kernel.ML
    Author:     Makarius

The pure logic behind Isabelle/Pure: LCF-style kernel with theory declarations
and certified entities.
*)

signature PURE_KERNEL =
sig
  val get_type_arity: theory -> string -> int option
  val get_class_const: theory -> Pure_Term.class -> string option
  val get_const_class: theory -> string -> Pure_Term.class option
  type cT
  type ct
  exception FAILURE of string * theory list * cT list * ct list
  val failure: string -> 'a
  val failure_type: string -> cT -> 'a
  val failure_term: string -> ct -> 'a
  val type_of: cT -> Pure_Term.T
  val term_of: ct -> Pure_Term.t
  val term_type_of: ct -> Pure_Term.T
  val term_ctype_of: ct -> cT
  val term_bounds_of: ct -> Pure_Term.T list
  val term_cbounds_of: ct -> cT list
  val certify_type: theory -> Pure_Term.T -> cT  (*exception Pure_Logic.FAILURE*)
  val certify_term': theory -> Pure_Term.T list -> Pure_Term.t -> ct  (*exception Pure_Logic.FAILURE*)
  val certify_term: theory -> Pure_Term.t -> ct  (*exception Pure_Logic.FAILURE*)
  val check_type_context: theory -> cT -> unit  (*exception FAILURE*)
  val check_term_context: theory -> ct -> unit  (*exception FAILURE*)
  val add_type: string * int -> theory -> theory  (*exception Pure_Logic.FAILURE*)
  val add_const: string * cT -> theory -> theory  (*exception Pure_Logic.FAILURE | FAILURE*)
  val add_const_certify: string * Pure_Term.T -> theory -> theory
    (*exception Pure_Logic.FAILURE | FAILURE*)
  val add_class: string -> theory -> theory  (*exception Pure_Logic.FAILURE*)
  val get_axiom: theory -> string -> ct option
  val add_axiom: string * ct -> theory -> theory  (*exception Pure_Logic.FAILURE | FAILURE*)
  val add_axiom_certify: string * Basic_Pure_Term.t -> theory -> theory
    (*exception Pure_Logic.FAILURE | FAILURE*)
end;

structure Pure_Kernel: PURE_KERNEL =
struct

open Basic_Pure_Term Basic_Pure_Logic;


(** theory data **)

type type_decl = {arity: int, serial: serial};
type class_decl = {const: string, serial: serial};
type const_decl = {arity: int, typ: T, class: string option, serial: serial};
type axiom_decl = {prop: t, serial: serial};

local

datatype thy = Thy of
 {types: type_decl Symtab.table,
  classes: class_decl Symtab.table,
  consts: const_decl Symtab.table,
  axioms: axiom_decl Symtab.table};

fun make_thy (types, classes, consts, axioms) =
  Thy {types = types, classes = classes, consts = consts, axioms = axioms};

fun merge_data which eq_by data =
  Symtab.build (data |> fold (fn (_, Thy args) => fn tab =>
    Symtab.merge (op = o apply2 eq_by) (tab, which args)));

structure Data = Theory_Data'
(
  type T = thy;
  val empty = make_thy (Symtab.empty, Symtab.empty, Symtab.empty, Symtab.empty);
  fun merge data =
    let
      val types' = merge_data #types #serial data;
      val classes' = merge_data #classes #serial data;
      val consts' = merge_data #consts #serial data;
      val axioms' = merge_data #axioms #serial data;
    in make_thy (types', classes', consts', axioms') end;
);

in

fun map_thy f =
  Data.map (fn Thy {types, classes, consts, axioms} =>
    make_thy (f (types, classes, consts, axioms)));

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
  in fn c => if def c then () else Pure_Logic.failure_sort "Bad class" [c] end;

fun check_sort thy = List.app (check_class thy);

fun check_type thy =
  let
    val check_sort = check_sort thy;
    val get_type_arity = get_type_arity thy;

    fun check_tycon ty c m =
      (case get_type_arity c of
        NONE => Pure_Logic.failure_type "Bad type constructor" ty
      | SOME n =>
          if m <> n then Pure_Logic.failure_type "Bad type arity" ty
          else if c = "fun" then Pure_Logic.failure_type "Bad type CONN, instead of FUN" ty
          else if c = "prop" then Pure_Logic.failure_type "Bad type CON0, instead of PROP" ty
          else ());

    fun check (TV (_, S)) = check_sort S
      | check (FUN (T, U)) = (check T; check U)
      | check PROP = ()
      | check (ty as CON0 c) = check_tycon ty c 0
      | check (ty as CON1 (c, T)) = (check_tycon ty c 1; check T)
      | check (ty as CONN (c, Ts)) =
          (case Ts of
            [] => Pure_Logic.failure_type "Bad type CONN, instead of CON0" ty
          | [_] => Pure_Logic.failure_type "Bad type CONN, instead of CON1" ty
          | _ => (check_tycon ty c (length Ts); List.app check Ts));
  in check end;

local
  fun err_appl msg T U tm = raise Pure_Logic.FAILURE (msg, [], [T, U], [tm], []);

  fun type_inst1 T =
    Pure_Logic.instantiate_type (Pure_TVars.make1 (Pure_Term.unnamed_tvar0, T));

  fun type_inst Ts =
    Pure_Logic.instantiate_type
      (Pure_TVars.build (Ts |> fold_index (fn (i, T) =>
        Pure_TVars.add (Pure_Term.unnamed_tvar i, T))));
in

fun check_term thy =
  let
    val check_class = check_class thy;
    val check_type = check_type thy;
    val get_const = get_const thy;

    fun check_const t c m =
      (case get_const c of
        NONE => Pure_Logic.failure_term "Bad constant" t
      | SOME ({arity, typ, ...}) =>
          if arity <> m then Pure_Logic.failure_term "Bad type arity for constant" t
          else typ);

    fun type_check _ (FV (_, T)) = (check_type T; T)
      | type_check bs (t as BV i) =
          (nth bs i handle General.Subscript =>
            Pure_Logic.failure_term "Loose bound variable" t)
      | type_check _ (t as CONST0 c) = check_const t c 0
      | type_check _ (t as CONST1 (c, T)) = (check_type T; type_inst1 T (check_const t c 1))
      | type_check _ (t as CONSTN (c, Ts)) =
          (List.app check_type Ts;
           case Ts of
            [] => Pure_Logic.failure_term "Bad CONSTN, instead of CONST0" t
          | [_] => Pure_Logic.failure_term "Bad CONSTN, instead of CONST1" t
          | _ => (type_inst Ts (check_const t c (length Ts))))
      | type_check bs (ABS (_, A, b)) = (check_type A; FUN (A, type_check (A :: bs) b))
      | type_check bs (tm as APP (t, u)) =
          let val T = type_check bs t and U = type_check bs u in
            (case T of
              FUN (T1, T2) =>
                if T1 = U then T2
                else err_appl "Type mismatch in application" T1 U tm
            | _ => err_appl "Function type is expected in application" T U tm)
          end
      | type_check _ (OFCLASS (_, c)) = (check_class c; PROP);

  in fn bs => fn t => (List.app check_type bs; type_check bs t) end;

end;



(** certified entities **)

datatype cT = Ctyp of {cert: Context.theory_id, T: T};
datatype ct = Cterm of {cert: Context.theory_id, bounds: T list, t: t, T: T};

exception FAILURE of string * Context.theory list * cT list * ct list;

fun failure msg = raise FAILURE (msg, [], [], []);
fun failure_type msg cT = raise FAILURE (msg, [], [cT], []);
fun failure_term msg ct = raise FAILURE (msg, [], [], [ct]);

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

fun check_type_context thy (cT as Ctyp {cert, ...}) =
  if Context.subthy_id (cert, Context.theory_id thy) then ()
  else raise FAILURE ("Bad theory context for certified type", [thy], [cT], []);

fun check_term_context thy (ct as Cterm {cert, ...}) =
  if Context.subthy_id (cert, Context.theory_id thy) then ()
  else raise FAILURE ("Bad theory context for certified term", [thy], [], [ct]);



(** add declarations **)

fun add_decl kind (name, decl) tab =
  if name = "" then Pure_Logic.failure "Attempt to declare empty name"
  else Symtab.update_new (name, decl) tab handle Symtab.DUP _ =>
    Pure_Logic.failure ("Attempt to declare duplicate " ^ kind ^ " " ^ quote name);

val typeK = "type";
val classK = "class";
val constK = "const";
val axiomK = "axiom";


(* types *)

fun add_type (name, arity) =
  map_thy (fn (types, classes, consts, axioms) =>
    let
      val _ = arity >= 0 orelse
        Pure_Logic.failure ("Bad arity " ^ signed_string_of_int arity ^ " for type " ^ quote name);
      val type_decl = {arity = arity, serial = serial ()};
      val types' = types |> add_decl typeK (name, type_decl);
    in (types', classes, consts, axioms) end);


(* consts *)

fun make_type_scheme T =
  let
    val unnamed_tvars =
      Pure_TVars.build (Pure_TVars.add_tvarsT T)
      |> Pure_TVars.rebuild (fn (v, n) => (v, TV (Pure_Term.unnamed_tvar (n - 1))));
  in
   {arity = Pure_TVars.size unnamed_tvars,
    typ = Pure_Logic.instantiate_type unnamed_tvars T}
  end;

fun add_const (name, cT) thy = thy |> map_thy (fn (types, classes, consts, axioms) =>
  let
    val _ = check_type_context thy cT;
    val {arity, typ} = make_type_scheme (type_of cT);

    fun check_typ T =
      if Pure_Term.is_dummyT T then
        Pure_Logic.failure_type
          ("Bad const " ^ quote name ^ ": illegal occurrence of dummy type") typ
      else List.app check_typ (Pure_Term.get_type_args T);
    val _ = check_typ typ;

    val const_decl = {arity = arity, typ = typ, class = NONE, serial = serial ()};
    val consts' = consts |> add_decl constK (name, const_decl);
  in (types, classes, consts', axioms) end);

fun add_const_certify (name, T) thy = thy |> add_const (name, certify_type thy T);


(* classes *)

val classT = make_type_scheme (FUN (Pure_Term.itselfT Pure_Term.aT, PROP));

fun add_class name = map_thy (fn (types, classes, consts, axioms) =>
  let
    val const = Pure_Term.class_const name;
    val i = serial ();
    val class_decl = {const = const, serial = i};
    val {arity, typ} = classT;
    val const_decl = {arity = arity, typ = typ, class = SOME name, serial = i};
    val classes' = classes |> add_decl classK (name, class_decl);
    val consts' = consts |> add_decl constK (const, const_decl);
  in (types, classes', consts', axioms) end);


(* axioms *)

fun get_axiom thy name =
  lookup_thy' #prop #axioms thy name
  |> Option.map (fn t => Cterm {cert = Context.theory_id thy, bounds = [], t = t, T = PROP});

fun check_axiom thy (name, cprop) =
  let
    val _ = check_term_context thy cprop;
    val Cterm {bounds, t = prop, T = propT, ...} = cprop;

    fun err_args msg Ts ts =
      raise Pure_Logic.FAILURE ("Bad axiom " ^ quote name ^ ": " ^ msg, [], Ts, prop :: ts, []);
    fun err msg = err_args msg [] [];
    fun err_type msg T = err_args msg [T] [];
    fun err_term msg t = err_args msg [] [t];

    val _ = null bounds orelse err "pending bounds for term";
    val _ = propT = PROP orelse err "term not of type prop";
    val () =
      prop |> (Pure_Term.check_types o Pure_Term.check_tvars) (fn v as ((_, i), S) =>
        if i <> 0 then err_type "illegal index in type variable" (TV v)
        else if not (null S) then err_type "illegal sort constraint in type variable" (TV v)
        else ());
    val () =
      prop |> Pure_Term.check_aterms (fn a =>
        if Pure_Term.is_dummy_pattern a then err_term "illegal occurrence of dummy pattern" a
        else
          (case a of
            FV ((_, i), _) => if i <> 0 then err_term "illegal index in variable" a else ()
          | _ => ()));
  in prop end;

fun add_axiom (name, cprop) thy = thy |> map_thy (fn (types, classes, consts, axioms) =>
  let
    val axiom_decl = {prop = check_axiom thy (name, cprop), serial = serial ()};
    val axioms' = axioms |> add_decl axiomK (name, axiom_decl);
  in (types, classes, consts, axioms') end);

fun add_axiom_certify (name, prop) thy = thy |> add_axiom (name, certify_term thy prop);

end;
