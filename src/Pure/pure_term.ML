(*  Title:      Pure/pure_logic.ML
    Author:     Makarius

The pure logic behind Isabelle/Pure: basic datatypes for term language.
*)

signature BASIC_PURE_TERM =
sig
  type class = string
  type sort = string list
  type TV = Pure_Name.var * sort
  datatype T =
      TV of TV
    | FUN of T * T
    | PROP
    | CON0 of string
    | CON1 of string * T
    | CONN of string * T list
  type FV = Pure_Name.var * T
  datatype t =
      FV of FV
    | BV of int
    | CONST0 of string
    | CONST1 of string * T
    | CONSTN of string * T list
    | ABS of Pure_Name.var * T * t
    | APP of t * t
    | OFCLASS of T * class
  val FUNs: T list * T -> T
end

signature PURE_TERM =
sig
  include BASIC_PURE_TERM
  val strip_FUNs: T -> T list * T
  val aT: T
  val itselfT: T -> T
  val dummyT: T
  val is_dummyT: T -> bool
  val class_const: class -> string
  val dummy_pattern: T -> t
  val is_dummy_pattern: t -> bool
  val mk_type: T -> t
  val unnamed_tvar: int -> TV
  val unnamed_tvar0: TV
  val make_type: string * T list -> T
  val get_type_name: T -> string
  val get_type_args: T -> T list
  val make_const: string * T list -> t
  val dest_const_name: t -> string
  val dest_const_typargs: t -> T list
  val check_tvars: (TV -> unit) -> T -> unit
  val check_aterms: (t -> unit) -> t -> unit
  val check_vars: (FV -> unit) -> t -> unit
  val check_types: (T -> unit) -> t -> unit
  val fold_tvars: (TV -> 'a -> 'a) -> T -> 'a -> 'a
  val fold_aterms: (t -> 'a -> 'a) -> t -> 'a -> 'a
  val fold_vars: (FV -> 'a -> 'a) -> t -> 'a -> 'a
  val fold_types: (T -> 'a -> 'a) -> t -> 'a -> 'a
  val map_tvars_same: (TV -> T) -> T Same.operation
  val map_tvars: (TV -> T) -> T -> T
  val map_aterms_same: t Same.operation -> t Same.operation
  val map_aterms: (t -> t) -> t -> t
  val map_vars_same: (FV -> t) -> t Same.operation
  val map_vars: (FV -> t) -> t -> t
  val map_types_same: T Same.operation -> t Same.operation
  val map_types: (T -> T) -> t -> t
  val sort_ord: sort ord
  val type_ord: T ord
  val fast_term_ord: t ord
  val alpha_eq: t * t -> bool
end;

structure Pure_Term: PURE_TERM =
struct

(* datatypes *)

type class = string;
type sort = string list;
type TV = Pure_Name.var * sort;

datatype T =  (* type *)
    TV of TV
  | FUN of T * T
  | PROP
  | CON0 of string             (*type constant*)
  | CON1 of string * T         (*type constructor: 1 type argument*)
  | CONN of string * T list    (*type constructor: >= 2 type arguments*)

type FV = Pure_Name.var * T;

datatype t =  (* term *)
    FV of FV
  | BV of int
  | CONST0 of string           (*monomorphic term constant*)
  | CONST1 of string * T       (*polymorphic term constant: 1 type argument*)
  | CONSTN of string * T list  (*polymorphic term constant: >= 2 type arguments*)
  | ABS of Pure_Name.var * T * t
  | APP of t * t
  | OFCLASS of T * class


(* derived operations *)

val FUNs = Library.foldr FUN;

fun strip_FUNs (FUN (T, U)) = strip_FUNs U |>> cons T
  | strip_FUNs T = ([], T);

val aT = TV (("'a", ~1), []);

fun itselfT T = CON1 ("itself", T);

val dummyT = CON0 "dummy";

fun is_dummyT (CON0 "dummy") = true
  | is_dummyT _ = false;

val class_const = suffix "_class";

fun dummy_pattern T = CONST1 ("Pure.dummy_pattern", T);

fun is_dummy_pattern (CONST1 ("Pure.dummy_pattern", _)) = true
  | is_dummy_pattern _ = false;

fun mk_type T = CONST1 ("Pure.type", T);


(* quasi-abstract views *)

fun unnamed_tvar i : TV = (Pure_Name.unnamed_var i, []);
val unnamed_tvar0 = unnamed_tvar 0;

fun make_type ("fun", [A, B]) = FUN (A, B)
  | make_type ("prop", []) = PROP
  | make_type (c, []) = CON0 c
  | make_type (c, [T]) = CON1 (c, T)
  | make_type (c, Ts) = CONN (c, Ts);

fun make_const (c, []) = CONST0 c
  | make_const (c, [T]) = CONST1 (c, T)
  | make_const const = CONSTN const;

fun get_type_name (TV _) = ""
  | get_type_name (FUN _) = "fun"
  | get_type_name PROP = "prop"
  | get_type_name (CON0 c) = c
  | get_type_name (CON1 (c, _)) = c
  | get_type_name (CONN (c, _)) = c;

fun get_type_args (TV _) = []
  | get_type_args (FUN (A, B)) = [A, B]
  | get_type_args PROP = []
  | get_type_args (CON0 _) = []
  | get_type_args (CON1 (_, T)) = [T]
  | get_type_args (CONN (_, Ts)) = Ts;

fun dest_const_name (CONST0 c) = c
  | dest_const_name (CONST1 (c, _)) = c
  | dest_const_name (CONSTN (c, _)) = c
  | dest_const_name _ = "";

fun dest_const_typargs (CONST1 (_, T)) = [T]
  | dest_const_typargs (CONSTN (_, Ts)) = Ts
  | dest_const_typargs _ = [];


(* check *)

fun check_tvars f (TV v) = f v
  | check_tvars f (FUN (T, U)) = (check_tvars f T; check_tvars f U)
  | check_tvars f (CON1 (_, T)) = check_tvars f T
  | check_tvars f (CONN (_, Ts)) = List.app (check_tvars f) Ts
  | check_tvars _ _ = ();

fun check_aterms f (ABS (_, _, t)) = check_aterms f t
  | check_aterms f (APP (t, u)) = (check_aterms f t; check_aterms f u)
  | check_aterms f a : unit = f a;

fun check_vars f = check_aterms (fn FV v => f v | _ => ());

fun check_types f (FV (_, T)) = f T
  | check_types f (CONST1 (_, T)) = f T
  | check_types f (CONSTN (_, Ts)) = List.app f Ts
  | check_types f (ABS (_, T, t)) = (f T; check_types f t)
  | check_types f (APP (t, u)) = (check_types f t; check_types f u)
  | check_types f (OFCLASS (T, _)) = f T
  | check_types _ _ = ();


(* fold *)

fun fold_tvars f (TV v) acc = acc |> f v
  | fold_tvars f (FUN (T, U)) acc = acc |> fold_tvars f T |> fold_tvars f U
  | fold_tvars f (CON1 (_, T)) acc = acc |> fold_tvars f T
  | fold_tvars f (CONN (_, Ts)) acc = acc |> fold (fold_tvars f) Ts
  | fold_tvars _ _ acc = acc;

fun fold_aterms f (ABS (_, _, t)) acc = acc |> fold_aterms f t
  | fold_aterms f (APP (t, u)) acc = acc |> fold_aterms f t |> fold_aterms f u
  | fold_aterms f a acc = acc |> f a;

fun fold_vars f = fold_aterms (fn FV v => f v | _ => I);

fun fold_types f (FV (_, T)) acc = acc |> f T
  | fold_types f (CONST1 (_, T)) acc = acc |> f T
  | fold_types f (CONSTN (_, Ts)) acc = acc |> fold f Ts
  | fold_types f (ABS (_, T, t)) acc = acc |> f T |> fold_types f t
  | fold_types f (APP (t, u)) acc = acc |> fold_types f t |> fold_types f u
  | fold_types f (OFCLASS (T, _)) acc = acc |> f T
  | fold_types _ _ acc = acc;


(* map *)

fun map_tvars_same f =
  let
    fun typ (TV v) = f v
      | typ (FUN (T, U)) =
          (FUN (typ T, Same.commit typ U)
            handle Same.SAME => FUN (T, typ U))
      | typ PROP = raise Same.SAME
      | typ (CON0 _) = raise Same.SAME
      | typ (CON1 (a, T)) = CON1 (a, typ T)
      | typ (CONN (a, Ts)) = CONN (a, Same.map typ Ts);
  in typ end;

fun map_aterms_same f =
  let
    fun term (ABS (a, T, t)) = ABS (a, T, term t)
      | term (APP (t, u)) =
          (APP (term t, Same.commit term u)
            handle Same.SAME => APP (t, term u))
      | term a = f a;
  in term end;

fun map_vars_same f = map_aterms_same (fn FV v => f v | _ => raise Same.SAME);

fun map_types_same f =
  let
    fun term (FV (a, T)) = FV (a, f T)
      | term (BV _) = raise Same.SAME
      | term (CONST0 _) = raise Same.SAME
      | term (CONST1 (c, T)) = CONST1 (c, f T)
      | term (CONSTN (c, Ts)) = CONSTN (c, Same.map f Ts)
      | term (ABS (a, T, t)) =
          (ABS (a, f T, Same.commit term t)
            handle Same.SAME => ABS (a, T, term t))
      | term (APP (t, u)) =
          (APP (term t, Same.commit term u)
            handle Same.SAME => APP (t, term u))
      | term (OFCLASS (T, c)) = OFCLASS (f T, c);
  in term end;

val map_tvars = Same.commit o map_tvars_same;
val map_aterms = Same.commit o map_aterms_same;
val map_vars = Same.commit o map_vars_same;
val map_types = Same.commit o map_types_same;


(* type ordering *)

val sort_ord = pointer_eq_ord (dict_ord fast_string_ord);

local

fun cons_nr (TV _) = 0
  | cons_nr (FUN _) = 1
  | cons_nr PROP = 2
  | cons_nr (CON0 _) = 3
  | cons_nr (CON1 _) = 4
  | cons_nr (CONN _) = 5;

in

fun type_ord TU =
  if pointer_eq TU then EQUAL
  else
    (case TU of
      (TV (a, A), TV (b, B)) =>
        (case Pure_Name.fast_var_ord (a, b) of EQUAL => sort_ord (A, B) | ord => ord)
    | (FUN (T, T'), FUN (U, U')) =>
        (case type_ord (T, U) of EQUAL => type_ord (T', U') | ord => ord)
    | (PROP, PROP) => EQUAL
    | (CON0 a, CON0 b) => fast_string_ord (a, b)
    | (CON1 (a, T), CON1 (b, U)) =>
        (case fast_string_ord (a, b) of EQUAL => type_ord (T, U) | ord => ord)
    | (CONN (a, Ts), CONN (b, Us)) =>
        (case fast_string_ord (a, b) of EQUAL => dict_ord type_ord (Ts, Us) | ord => ord)
    | (T, U) => int_ord (cons_nr T, cons_nr U));

end;


(* term ordering and alpha-conversion *)

local

fun cons_nr (FV _) = 0
  | cons_nr (BV _) = 1
  | cons_nr (CONST0 _) = 2
  | cons_nr (CONST1 _) = 3
  | cons_nr (CONSTN _) = 4
  | cons_nr (ABS _) = 5
  | cons_nr (APP _) = 6
  | cons_nr (OFCLASS _) = 7;

fun struct_ord tu =
  if pointer_eq tu then EQUAL
  else
    (case tu of
      (ABS (_, _, t), ABS (_, _, u)) => struct_ord (t, u)
    | (APP (t1, t2), APP (u1, u2)) =>
        (case struct_ord (t1, u1) of EQUAL => struct_ord (t2, u2) | ord => ord)
    | (t, u) => int_ord (cons_nr t, cons_nr u));

fun atoms_ord tu =
  if pointer_eq tu then EQUAL
  else
    (case tu of
      (ABS (_, _, t), ABS (_, _, u)) => atoms_ord (t, u)
    | (APP (t1, t2), APP (u1, u2)) =>
        (case atoms_ord (t1, u1) of EQUAL => atoms_ord (t2, u2) | ord => ord)
    | (CONST0 a, CONST0 b) => fast_string_ord (a, b)
    | (CONST1 (a, _), CONST1 (b, _)) => fast_string_ord (a, b)
    | (CONSTN (a, _), CONSTN (b, _)) => fast_string_ord (a, b)
    | (FV (a, _), FV (b, _)) => Pure_Name.fast_var_ord (a, b)
    | (BV i, BV j) => int_ord (i, j)
    | (OFCLASS (_, a), OFCLASS (_, b)) => fast_string_ord (a, b)
    | _ => EQUAL);

fun types_ord tu =
  if pointer_eq tu then EQUAL
  else
    (case tu of
      (ABS (_, T, t), ABS (_, U, u)) =>
        (case type_ord (T, U) of EQUAL => types_ord (t, u) | ord => ord)
    | (APP (t1, t2), APP (u1, u2)) =>
        (case types_ord (t1, u1) of EQUAL => types_ord (t2, u2) | ord => ord)
    | (CONST1 (_, T), CONST1 (_, U)) => type_ord (T, U)
    | (CONSTN (_, Ts), CONSTN (_, Us)) => dict_ord type_ord (Ts, Us)
    | (FV (_, T), FV (_, U)) => type_ord (T, U)
    | (OFCLASS (T, _), OFCLASS (U, _)) => type_ord (T, U)
    | _ => EQUAL);

in

val fast_term_ord = struct_ord ||| atoms_ord ||| types_ord;

end;

fun alpha_eq (tm1, tm2) =
  pointer_eq (tm1, tm2) orelse
    (case (tm1, tm2) of
      (ABS (_, T1, t1), ABS (_, T2, t2)) => alpha_eq (t1, t2) andalso T1 = T2
    | (APP (t1, u1), APP (t2, u2)) => alpha_eq (t1, t2) andalso alpha_eq (u1, u2)
    | (a1, a2) => a1 = a2);

end;

structure Basic_Pure_Term: BASIC_PURE_TERM = Pure_Term;

structure Pure_Types = Table(type key = Pure_Term.T val ord = Pure_Term.type_ord);
structure Pure_Terms = Table(type key = Pure_Term.t val ord = Pure_Term.fast_term_ord);
structure Pure_Termset = Set(type key = Pure_Term.t val ord = Pure_Term.fast_term_ord);


structure Pure_TVars:
sig
  include PURE_ITEMS
  val add_tvarsT: Pure_Term.T -> set -> set
  val add_tvars: Pure_Term.t -> set -> set
end =
struct

structure Pure_Items = Pure_Items
(
  type key = Pure_Term.TV;
  val ord = pointer_eq_ord (prod_ord Pure_Name.fast_var_ord Pure_Term.sort_ord);
);
open Pure_Items;

val add_tvarsT = Pure_Term.fold_tvars add_set;
val add_tvars = Pure_Term.fold_types add_tvarsT;

end;


structure Pure_Vars:
sig
  include PURE_ITEMS
  val add_vars: Pure_Term.t -> set -> set
end =
struct

structure Pure_Items = Pure_Items
(
  type key = Pure_Term.FV;
  val ord = pointer_eq_ord (prod_ord Pure_Name.fast_var_ord Pure_Term.type_ord);
);
open Pure_Items;

val add_vars = Pure_Term.fold_vars add_set;

end;
