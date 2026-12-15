(*  Title:      Pure/var_name.ML
    Author:     Makarius

Names of pure logical entities (variables, facts, theorems etc.).

The (NAME, INDEX) pair is a-priori uninterpreted: all possible values are
allowed here and have no particular meaning.

Typical uses and interpretations in Isabelle are as follows:

  * An unnamed index ("", i) that helps to organize type or term information
    concisely. It roughly corresponds to a loose de-Bruijn index.

  * A variable ("x", 0) with increments ("x", 1), ("x", 2), ("x", 3) for
    renaming-apart names before unification.

  * A variable ("x", ~1) in "fixed" or "free" form, as a hint to disregard
    unification or casual instantiation.

  * A fact ("assms", 0) that refers to a whole thm vector or its single item.

  * Fact projections ("assms", 1), ("assms", 2), ("assms", 3) that refer to
    selected vector items.
*)

signature PURE_NAME =
sig
  type var = string * int
  val eq_var: var * var -> bool
  val fast_var_ord: var ord
  structure Var_Table: TABLE
  structure Var_Set: SET
  val unnamed_var: int -> var
  type thm = string * int
  val thm_ord: thm ord
  structure Thm_Table: TABLE
  structure Thm_Set: SET
  val H: thm
end;

structure Pure_Name: PURE_NAME =
struct

(* var: type or term *)

type var = string * int;  (*base name, incremented index*)

fun eq_var (a: var, b: var) =
  pointer_eq (a, b) orelse #2 a = #2 b andalso #1 a = #1 b;

fun fast_var_ord (a: var, b: var) =
  if pointer_eq (a, b) then EQUAL
  else
    (case int_ord (#2 a, #2 b) of
      EQUAL => fast_string_ord (#1 a, #1 b)
    | ord => ord);

structure Var_Table = Table(type key = var val ord = fast_var_ord);
structure Var_Set = Set(Var_Table.Key);

fun unnamed_var i : var = ("", i);


(* thm: global or local facts *)

type thm = string * int;  (*base name for vector, selected field index*)

val thm_ord = pointer_eq_ord (prod_ord string_ord int_ord);

structure Thm_Table = Table(type key = thm val ord = thm_ord);
structure Thm_Set = Set(Thm_Table.Key);

val H: thm = ("H", 0);

end;

structure Vartab = Pure_Name.Var_Table;
