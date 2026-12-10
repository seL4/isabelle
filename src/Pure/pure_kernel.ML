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
  type cproof
  exception FAILURE of string * theory list * cT list * ct list * cproof list
  val failure: string -> 'a
  val failure_type: string -> cT -> 'a
  val failure_term: string -> ct -> 'a
  val failure_proof: string -> cproof -> 'a
  val type_of: cT -> Pure_Term.T
  val term_of: ct -> Pure_Term.t
  val term_type_of: ct -> Pure_Term.T
  val term_ctype_of: ct -> cT
  val term_bounds_of: ct -> Pure_Term.T list
  val term_cbounds_of: ct -> cT list
  val proof_of: cproof -> Pure_Logic.proof
  val proof_prop_of: cproof -> Pure_Term.t
  val proof_bounds_of: cproof -> Pure_Term.T list
  val proof_pbounds_of: cproof -> Pure_Term.t list
  val proof_hyps_of: cproof -> Pure_Termset.T
  val proof_axioms_of: cproof -> Symset.T
  val proof_oracles_of: cproof -> Symset.T
  val proof_thms_of: cproof -> Pure_Logic.thm_name Inttab.table
  val certify_type: theory -> Pure_Term.T -> cT  (*exception Pure_Logic.FAILURE*)
  val certify_term': theory -> Pure_Term.T list -> Pure_Term.t -> ct  (*exception Pure_Logic.FAILURE*)
  val certify_term: theory -> Pure_Term.t -> ct  (*exception Pure_Logic.FAILURE*)
  val certify_proof': theory ->
    {check_hyp: Pure_Term.t -> bool,
     check_oracle: string -> bool,
     check_thm: Pure_Logic.thm_proof_name -> bool} ->
    Pure_Term.T list -> Pure_Term.t list -> Pure_Logic.proof -> cproof  (*exception Pure_Logic.FAILURE*)
  val certify_proof: theory ->
    {check_hyp: Pure_Term.t -> bool,
     check_oracle: string -> bool,
     check_thm: Pure_Logic.thm_proof_name -> bool} ->
    Pure_Logic.proof -> cproof  (*exception Pure_Logic.FAILURE*)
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

fun get_axiom_prop thy name = lookup_thy' #prop #axioms thy name;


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
      | type_check _ (OFCLASS (T, c)) = (check_type T; check_class c; PROP);

  in fn bs => fn t => (List.app check_type bs; type_check bs t) end;

end;

fun check_prop thy =
  let val check_term = check_term thy in
    fn bs => fn t =>
      if check_term bs t = PROP then ()
      else Pure_Logic.failure_term "term not of type prop" t
  end;



(** certified entities **)

datatype cT = Ctyp of {cert: Context.theory_id, T: T};
datatype ct = Cterm of {cert: Context.theory_id, bounds: T list, t: t, T: T};
datatype cproof =
  Cproof of {
    cert: Context.theory_id,
    proof: proof,
    prop: Pure_Term.t,
    bounds: T list,
    pbounds: t list,
    hyps: Pure_Termset.T,
    axioms: Symset.T,
    oracles: Symset.T,
    thms: Pure_Logic.thm_name Inttab.table};

exception FAILURE of string * Context.theory list * cT list * ct list * cproof list;

fun failure msg = raise FAILURE (msg, [], [], [], []);
fun failure_type msg cT = raise FAILURE (msg, [], [cT], [], []);
fun failure_term msg ct = raise FAILURE (msg, [], [], [ct], []);
fun failure_proof msg cproof = raise FAILURE (msg, [], [], [], [cproof]);

fun type_of (Ctyp {T, ...}) = T;
fun term_of (Cterm {t, ...}) = t;
fun term_type_of (Cterm {T, ...}) = T;
fun term_ctype_of (Cterm {cert, T, ...}) = Ctyp {cert = cert, T = T};
fun term_bounds_of (Cterm {bounds, ...}) = bounds;
fun term_cbounds_of (Cterm {cert, bounds, ...}) = map (fn T => Ctyp {cert = cert, T = T}) bounds;

fun proof_of (Cproof {proof, ...}) = proof;
fun proof_prop_of (Cproof {prop, ...}) = prop;
fun proof_bounds_of (Cproof {bounds, ...}) = bounds;
fun proof_pbounds_of (Cproof {pbounds, ...}) = pbounds;
fun proof_hyps_of (Cproof {hyps, ...}) = hyps;
fun proof_axioms_of (Cproof {axioms, ...}) = axioms;
fun proof_oracles_of (Cproof {oracles, ...}) = oracles;
fun proof_thms_of (Cproof {thms, ...}) = thms;

fun certify_type thy T =
  (check_type thy T; Ctyp {cert = Context.theory_id thy, T = T});

fun certify_term' thy bs t =
  Cterm {cert = Context.theory_id thy, bounds = bs, t = t, T = check_term thy bs t};

fun certify_term thy t = certify_term' thy [] t;

fun check_type_context thy (cT as Ctyp {cert, ...}) =
  if Context.subthy_id (cert, Context.theory_id thy) then ()
  else raise FAILURE ("Bad theory context for certified type", [thy], [cT], [], []);

fun check_term_context thy (ct as Cterm {cert, ...}) =
  if Context.subthy_id (cert, Context.theory_id thy) then ()
  else raise FAILURE ("Bad theory context for certified term", [thy], [], [ct], []);

fun certify_proof' thy {check_oracle, check_thm, check_hyp} =
  let
    val check_class = check_class thy;
    val check_sort = check_sort thy;
    val check_type = check_type thy;
    val check_term = check_term thy;
    val check_prop = check_prop thy;
    val check_axiom = get_axiom_prop thy;

    val seen_axioms = Unsynchronized.ref Symset.empty;
    val seen_oracles = Unsynchronized.ref Symset.empty;
    val seen_thms = Unsynchronized.ref (Inttab.empty: Pure_Logic.thm_name Inttab.table);
    val seen_hyps = Unsynchronized.ref Pure_Termset.empty;

    fun term_check bs ps prf =
      (case prf of
        Nop => ()
      | Constp ((_, prop), (instT, inst)) =>
         (check_prop bs prop;
          Pure_TVars.fold (fn ((_, S), T) => fn () => (check_sort S; check_type T)) instT ();
          Pure_Vars.fold (fn ((_, T), t) => fn () => (check_type T; ignore (check_term bs t))) inst ())
      | BVp _ => ()
      | Abst (_, T, p) => (check_type T; term_check (T :: bs) ps p)
      | Absp (_, A, p) => (check_prop bs A; term_check bs (A :: ps) p)
      | Appt (p, t) => (check_term bs t; term_check bs ps p)
      | Appp (p, q) => (term_check bs ps p; term_check bs ps q)
      | Hypp t => check_prop bs t
      | OFCLASSp (T, c) => (check_type T; check_class c));

    fun prop_check bs ps prf =
      (case prf of
        Nop => Pure_Logic.failure_proof "No proof" prf
      | Constp ((proof_name, prop), insts) =>
          (case proof_name of
            Axiom name =>
              (case check_axiom name of
                SOME prop' =>
                  if Pure_Term.alpha_eq (prop, prop')
                  then Unsynchronized.change seen_axioms (Symset.insert name)
                  else raise Pure_Logic.FAILURE ("Bad proposition of axiom", [], [], [prop'], [prf])
              | NONE => Pure_Logic.failure_proof "Bad axiom" prf)
          | Oracle name =>
              if check_oracle name
              then Unsynchronized.change seen_oracles (Symset.insert name)
              else Pure_Logic.failure_proof "Bad oracle" prf
          | Thm (thm as {thm_name = (name, _), serial, ...}) =>
              if check_thm thm
              then Unsynchronized.change seen_thms (Inttab.default (serial, name))
              else Pure_Logic.failure_proof "Bad thm" prf;
          Pure_Logic.instantiate_term insts prop)
      | BVp i =>
          (nth ps i handle General.Subscript =>
            Pure_Logic.failure_proof "Loose bound variable" prf)
      | Abst (x, T, p) => Pure_Logic.make_all (x, T) (prop_check (T :: bs) ps p)
      | Absp (_, A, p) => Pure_Logic.make_imp A (prop_check bs (A :: ps) p)
      | Appt (p, t) =>
          let val T = check_term bs t in
            (case prop_check bs ps p of
              APP (CONST1 ("Pure.all", T'), P) =>
                if T = T' then
                  (case P of
                    ABS (_, _, b) => Pure_Logic.subst_term_bound t b
                  | _ => APP (P, t))
                else
                  raise Pure_Logic.FAILURE
                    ("Bad spec rule: ill-typed argument", [], [T, T'], [], [prf])
            | _ => Pure_Logic.failure_proof "Bad spec rule: all quantifier expected" prf)
          end
      | Appp (p, q) =>
          let
            val P = prop_check bs ps p;
            val Q = prop_check bs ps q;
          in
            (case P of
              APP (APP (CONST0 "Pure.imp", A), B) =>
                if Pure_Logic.beta_eq (A, Q) then B
                else
                  raise Pure_Logic.FAILURE ("Bad modus ponens: bad premise", [], [], [A, Q], [prf])
            | _ => Pure_Logic.failure_proof "Bad modus ponens: implication expected" prf)
          end
      | Hypp h =>
          if check_hyp h then (Unsynchronized.change seen_hyps (Pure_Termset.insert h); h)
          else Pure_Logic.failure_proof "Bad hypothesis" prf
      | OFCLASSp _ => Pure_Logic.failure_proof "Pending OFCLASS proof" prf);
  in
    fn bs => fn ps => fn prf =>
      let
        val _ = List.app check_type bs;
        val _ = List.app (ignore o check_term bs) ps;
        val _ = term_check bs ps prf;
        val prop = prop_check bs ps prf;
      in
        Cproof {
          cert = Context.theory_id thy,
          axioms = ! seen_axioms,
          oracles = ! seen_oracles,
          thms = ! seen_thms,
          hyps = ! seen_hyps,
          bounds = bs,
          pbounds = ps,
          proof = prf,
          prop = prop
        }
      end
  end;

fun certify_proof thy ops = certify_proof' thy ops [] [];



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
  get_axiom_prop thy name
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
