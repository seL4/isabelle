(*  Title:      Pure/ML/ml_pp.ML
    Author:     Makarius

ML toplevel pretty-printing for logical entities.
*)

signature ML_PP =
sig
  val toplevel_context: unit -> Proof.context
  val pp_context: Proof.context -> Pretty.T
  val pp_typ: Proof.context -> typ -> Pretty.T
  val pp_term: Proof.context -> term -> Pretty.T
  val pp_thm: Proof.context -> thm -> Pretty.T
  val pp_pure_type: Proof.context -> Pure_Term.T -> Pretty.T
  val pp_pure_term: Proof.context -> Pure_Term.t -> Pretty.T
end;

structure ML_PP: ML_PP =
struct

(* logical context *)

(*ML compiler toplevel context: fallback on theory Pure for regular runtime*)
fun toplevel_context () =
  let
    fun global_context () =
      Theory.get_pure_bootstrap ()
      |> Config.put_global Name_Space.names_long true
      |> Syntax.init_pretty_global;
  in
    (case Context.get_generic_context () of
      SOME (Context.Proof ctxt) => ctxt
    | SOME (Context.Theory thy) =>
        (case try Syntax.init_pretty_global thy of
          SOME ctxt => ctxt
        | NONE => global_context ())
    | NONE => global_context ())
  end;

fun pp_context ctxt =
 (if Config.get ctxt Proof_Context.debug then
    Pretty.quote (Pretty.big_list "proof context:" (Proof_Context.pretty_context ctxt))
  else Pretty.str "<context>");


(* logical entities: inner syntax *)

fun pp_typ ctxt T = Pretty.quote (Syntax.pretty_typ ctxt T);
fun pp_term ctxt t = Pretty.quote (Syntax.pretty_term ctxt t);
fun pp_thm ctxt th = Thm.pretty_thm_raw ctxt {quote = true, show_hyps = false} th;
fun pp_pure_type ctxt T = pp_typ ctxt (Sign.typ_of T);
fun pp_pure_term ctxt t = pp_term ctxt (Sign.term_of (Proof_Context.theory_of ctxt) t);

val _ =
  ML_system_pp (fn _ => fn _ => Pretty.to_ML o pp_context);

val _ =
  ML_system_pp (fn depth => fn _ => fn th =>
    ML_Pretty.prune depth (Pretty.to_ML (pp_thm (toplevel_context ()) th)));

val _ =
  ML_system_pp (fn depth => fn _ => fn ct =>
    ML_Pretty.prune depth (Pretty.to_ML (pp_term (toplevel_context ()) (Thm.term_of ct))));

val _ =
  ML_system_pp (fn depth => fn _ => fn cT =>
    ML_Pretty.prune depth (Pretty.to_ML (pp_typ (toplevel_context ()) (Thm.typ_of cT))));

val _ =
  ML_system_pp (fn depth => fn _ => fn T =>
    ML_Pretty.prune depth (Pretty.to_ML (pp_typ (toplevel_context ()) T)));


(* logical entities: fine-tuned ML syntax *)

local

open Basic_Pure_Term Basic_Pure_Logic;

fun prt_vname kind_markup (dp: FixedInt.int) (x, i) =
  if dp <= 0 then Pretty.dots
  else if x = "" then Pretty.str (string_of_int i)
  else
    let
      fun prt_ml () = Pretty.from_ML (ML_system_pretty ((x, i), dp));
      val str = if String.isPrefix "?" x then "" else Term.string_of_vname' (x, i);
      val toks =
        Lexicon.tokenize Scan.empty_lexicon {raw = false} (Symbol_Pos.explode0 str)
          handle ERROR _ => [];
    in
      (case map Lexicon.kind_of_token toks of
        [kind] =>
          (case AList.lookup (op =) kind_markup kind of
            SOME m => Pretty.mark_str (m, str)
          | NONE => prt_ml ())
      | _ => prt_ml ())
    end;

val prt_tvar = prt_vname [(Lexicon.Type_Ident, Markup.tfree), (Lexicon.Type_Var, Markup.tvar)];
val prt_var = prt_vname [(Lexicon.Ident, Markup.free), (Lexicon.Var, Markup.var)];
val prt_bound = prt_vname [(Lexicon.Ident, Markup.bound)];
val prt_class = prt_vname [(Lexicon.Ident, Markup.tclass)];

fun prt_bound_thm dp (name, index) =
  if dp <= 0 then Pretty.dots
  else if name = "" then Pretty.str (if index = 0 then quote "" else string_of_int index)
  else if index = 0 then prt_bound dp (name, ~1)
  else Pretty.block [prt_bound dp (name, ~1), Pretty.str (Thm_Name.print_suffix (name, index))];

fun prt_app name prt = Pretty.block [Pretty.str (name ^ " "), prt];
fun prt_apps name = Pretty.enum "," (name ^ " (") ")";

fun prt_pure_type (dp: FixedInt.int) T =
  if dp <= 0 then Pretty.dots
  else
    (case T of
      FUN (a, b) => prt_app "FUN" (Pretty.from_ML (ML_system_pretty ((a, b), dp - 1)))
    | TV (a, []) => prt_app "TV" (prt_tvar (dp - 1) a)
    | TV (a, b) => prt_apps "TV" [prt_tvar (dp - 1) a, Pretty.from_ML (ML_system_pretty (b, dp - 1))]
    | PROP => Pretty.str "PROP"
    | CON0 a => prt_app "CON0" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | CON1 a => prt_app "CON1" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | CONN a => prt_app "CONN" (Pretty.from_ML (ML_system_pretty (a, dp - 1))));

fun prt_pure_term (dp: FixedInt.int) t =
  if dp <= 0 then Pretty.dots
  else
    (case t of
      FV (a, b) => prt_apps "FV" [prt_var (dp - 1) a, Pretty.from_ML (ML_system_pretty (b, dp - 1))]
    | BV i => prt_app "BV" (Pretty.str (string_of_int i))
    | CONST0 a => prt_app "CONST0" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | CONST1 a => prt_app "CONST1" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | CONSTN a => prt_app "CONSTN" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | ABS (a, b, c) =>
        prt_apps "ABS" [prt_bound (dp - 1) a, prt_pure_type (dp - 1) b, prt_pure_term (dp - 1) c]
    | APP a => prt_app "APP" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | OFCLASS a => prt_app "OFCLASS" (Pretty.from_ML (ML_system_pretty (a, dp - 1))));

fun prt_pure_proof (dp: FixedInt.int) prf =
  if dp <= 0 then Pretty.dots
  else
    (case prf of
      Nop => Pretty.str "Nop"
    | Constp a => prt_app "Constp" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | BVp i => prt_app "BVp" (Pretty.str (string_of_int i))
    | Abst (a, b, c) =>
        prt_apps "Abst" [prt_var (dp - 1) a, prt_pure_type (dp - 1) b, prt_pure_proof (dp - 1) c]
    | Absp (a, b, c) =>
        prt_apps "Absp" [prt_bound_thm (dp - 1) a, prt_pure_term (dp - 1) b, prt_pure_proof (dp - 1) c]
    | Appt (a, b) => prt_apps "Appt" [prt_pure_proof (dp - 1) a, prt_pure_term (dp - 1) b]
    | Appp (a, b) => prt_apps "Appp" [prt_pure_proof (dp - 1) a, prt_pure_proof (dp - 1) b]
    | Hypp a => prt_app "Hypp" (prt_pure_term (dp - 1) a)
    | OFCLASSp (a, b) => prt_apps "OFCLASSp" [prt_pure_type (dp - 1) a, prt_class (dp - 1) (b, ~1)]);

fun prt_term parens (dp: FixedInt.int) t =
  if dp <= 0 then Pretty.dots
  else
    (case t of
      _ $ _ =>
        op :: (strip_comb t)
        |> map_index (fn (i, u) => prt_term true (dp - FixedInt.fromInt i - 1) u)
        |> Pretty.separate " $"
        |> (if parens then Pretty.enclose "(" ")" else Pretty.block)
    | Abs (a, T, b) =>
        prt_apps "Abs"
         [Pretty.from_ML (ML_system_pretty (a, dp - 1)),
          Pretty.from_ML (ML_system_pretty (T, dp - 2)),
          prt_term false (dp - 3) b]
    | Const a => prt_app "Const" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | Free a => prt_app "Free" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | Var a => prt_app "Var" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | Bound a => prt_app "Bound" (Pretty.from_ML (ML_system_pretty (a, dp - 1))));

datatype proof = datatype Proofterm.proof;

fun prt_proof parens dp prf =
  if dp <= 0 then Pretty.dots
  else
    (case prf of
      _ % _ => prt_proofs parens dp prf
    | _ %% _ => prt_proofs parens dp prf
    | Abst (a, T, b) =>
        prt_apps "Abst"
         [Pretty.from_ML (ML_system_pretty (a, dp - 1)),
          Pretty.from_ML (ML_system_pretty (T, dp - 2)),
          prt_proof false (dp - 3) b]
    | AbsP (a, t, b) =>
        prt_apps "AbsP"
         [Pretty.from_ML (ML_system_pretty (a, dp - 1)),
          Pretty.from_ML (ML_system_pretty (t, dp - 2)),
          prt_proof false (dp - 3) b]
    | Hyp t => prt_app "Hyp" (prt_term true (dp - 1) t)
    | MinProof => Pretty.str "MinProof"
    | PBound a => prt_app "PBound" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | PAxm a => prt_app "PAxm" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | PClass a => prt_app "PClass" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | Oracle a => prt_app "Oracle" (Pretty.from_ML (ML_system_pretty (a, dp - 1)))
    | PThm a => prt_app "PThm" (Pretty.from_ML (ML_system_pretty (a, dp - 1))))

and prt_proofs parens dp prf =
  let
    val (head, args) = strip_proof prf [];
    val prts =
      head (dp - 1) :: flat (map_index (fn (i, prt) => prt (dp - FixedInt.fromInt i - 2)) args);
  in if parens then Pretty.enclose "(" ")" prts else Pretty.block prts end

and strip_proof (p % t) res =
      strip_proof p
        ((fn d =>
          [Pretty.str " %", Pretty.brk 1,
            Pretty.from_ML (ML_system_pretty (t, d))]) :: res)
  | strip_proof (p %% q) res =
      strip_proof p ((fn d => [Pretty.str " %%", Pretty.brk 1, prt_proof true d q]) :: res)
  | strip_proof p res = (fn d => prt_proof true d p, res);

in

val _ = ML_system_pp (fn depth => fn _ => Pretty.to_ML o prt_pure_type depth);
val _ = ML_system_pp (fn depth => fn _ => Pretty.to_ML o prt_pure_term depth);
val _ = ML_system_pp (fn depth => fn _ => Pretty.to_ML o prt_pure_proof depth);
val _ = ML_system_pp (fn depth => fn _ => Pretty.to_ML o prt_term false depth);
val _ = ML_system_pp (fn depth => fn _ => fn prf => Pretty.to_ML (prt_proof false depth prf));

end;

end;
