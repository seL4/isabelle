(*  Title:      HOL/Tools/numeral_conv.ML
    Author:     Stefan Berghofer, TU Muenchen
    Author:     Martin Desharnais-Schäfer, LMU München

Proof-producing evaluation of comparisons and successors of numerals in normal form (0, 1,
numeral n, - 1, - numeral n), by direct instantiation of lemmas (without the simplifier).
*)

signature NUMERAL_CONV =
sig
  val le_num_conv: cterm -> cterm -> thm
  val less_num_conv: cterm -> cterm -> thm
  val inc_conv: cterm -> thm

  (* Partially apply the following functions to the ctyp once and reuse the result: They perform
     some precomputation. *)
  val le_conv: ctyp -> cterm -> cterm -> thm
  val less_conv: ctyp -> cterm -> cterm -> thm
  val le_neg_conv: ctyp -> cterm -> cterm -> thm
  val less_neg_conv: ctyp -> cterm -> cterm -> thm
  val plus1_conv: ctyp -> cterm -> thm
end;

structure Numeral_Conv: NUMERAL_CONV =
struct

(* comparison of binary numbers: th proves A == m <= n, resp. A == m < n; time linear in the number
   of bits of the shorter number; tail-recursive *)

fun le_num th m n =
  (case (Thm.term_of m, Thm.term_of n) of
    (\<^Const_>\<open>Num.One\<close>, _) =>
      Thm.transitive th \<^instantiate>\<open>n in lemma \<open>Num.One \<le> n \<equiv> True\<close> by simp\<close>
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.One\<close>) =>
      let val m = Thm.dest_arg m in
        Thm.transitive th \<^instantiate>\<open>m in lemma \<open>Num.Bit0 m \<le> Num.One \<equiv> False\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.One\<close>) =>
      let val m = Thm.dest_arg m in
        Thm.transitive th \<^instantiate>\<open>m in lemma \<open>Num.Bit1 m \<le> Num.One \<equiv> False\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        le_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit0 m \<le> Num.Bit0 n \<equiv> m \<le> n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        le_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit0 m \<le> Num.Bit1 n \<equiv> m \<le> n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        le_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit1 m \<le> Num.Bit1 n \<equiv> m \<le> n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        less_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit1 m \<le> Num.Bit0 n \<equiv> m < n\<close> by simp\<close>) m n
      end
  | _ => raise CTERM ("le_num", [m, n]))

and less_num th m n =
  (case (Thm.term_of m, Thm.term_of n) of
    (_, \<^Const_>\<open>Num.One\<close>) =>
      Thm.transitive th \<^instantiate>\<open>m in lemma \<open>m < Num.One \<equiv> False\<close> by simp\<close>
  | (\<^Const_>\<open>Num.One\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val n = Thm.dest_arg n in
        Thm.transitive th \<^instantiate>\<open>n in lemma \<open>Num.One < Num.Bit0 n \<equiv> True\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.One\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val n = Thm.dest_arg n in
        Thm.transitive th \<^instantiate>\<open>n in lemma \<open>Num.One < Num.Bit1 n \<equiv> True\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        less_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit0 m < Num.Bit0 n \<equiv> m < n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        le_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit0 m < Num.Bit1 n \<equiv> m \<le> n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        less_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit1 m < Num.Bit1 n \<equiv> m < n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        less_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit1 m < Num.Bit0 n \<equiv> m < n\<close> by simp\<close>) m n
      end
  | _ => raise CTERM ("less_num", [m, n]));

fun le_num_conv m n =
  le_num (Thm.reflexive \<^instantiate>\<open>m and n in cterm \<open>m \<le> n\<close> for m n :: num\<close>) m n;

fun less_num_conv m n =
  less_num (Thm.reflexive \<^instantiate>\<open>m and n in cterm \<open>m < n\<close> for m n :: num\<close>) m n;


(* successor of binary numbers: Num.inc n == m; the recursion follows the carry and thus takes
   time linear in the number of bits of n in the worst case (when n + 1 is a power of 2) and
   constant time on average over successive numbers *)

fun inc_conv n =
  (case Thm.term_of n of
    \<^Const_>\<open>Num.One\<close> => @{lemma \<open>Num.inc Num.One \<equiv> Num.Bit0 Num.One\<close> by simp}
  | \<^Const_>\<open>Num.Bit0 for _\<close> =>
      let val n = Thm.dest_arg n in
        \<^instantiate>\<open>n in lemma \<open>Num.inc (Num.Bit0 n) \<equiv> Num.Bit1 n\<close> by simp\<close>
      end
  | \<^Const_>\<open>Num.Bit1 for _\<close> =>
      let
        val n = Thm.dest_arg n;
        val th = inc_conv n;
        val m = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>n and m in lemma \<open>Num.inc n \<equiv> m \<Longrightarrow> Num.inc (Num.Bit1 n) \<equiv> Num.Bit0 m\<close>
            by simp\<close>
          th
      end
  | _ => raise CTERM ("inc_conv", [n]));


(* numerals of a given type: lemmas are instantiated to the type once, then their schematic
   variables ?m and ?n (of type num) at each call *)

val m_var = (("m", 0), \<^typ>\<open>num\<close>);
val n_var = (("n", 0), \<^typ>\<open>num\<close>);
fun inst_m m = Thm.instantiate (TVars.empty, Vars.make1 (m_var, m));
fun inst_n n = Thm.instantiate (TVars.empty, Vars.make1 (n_var, n));
fun inst_mn m n = Thm.instantiate (TVars.empty, Vars.make2 (m_var, m) (n_var, n));

val num_One = \<^cterm>\<open>Num.One\<close>;

(* comparison of 0, 1 and numeral n *)

fun le_conv a =
  let
    val zero_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::linordered_semidom) \<le> 0 \<equiv> True\<close> by simp\<close>;
    val zero_le_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::linordered_semidom) \<le> 1 \<equiv> True\<close> by simp\<close>;
    val zero_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>(0::'a::linordered_semidom) \<le> numeral n \<equiv> True\<close> by simp\<close>;
    val one_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::linordered_semidom) \<le> 0 \<equiv> False\<close> by simp\<close>;
    val one_le_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::linordered_semidom) \<le> 1 \<equiv> True\<close> by simp\<close>;
    val one_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>(1::'a::linordered_semidom) \<le> numeral n \<equiv> True\<close> by simp\<close>;
    val numeral_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (0::'a::linordered_semidom) \<equiv> False\<close> by simp\<close>;
    val numeral_le_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (1::'a::linordered_semidom) \<equiv> m \<le> Num.One\<close> by simp\<close>;
    val numeral_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (numeral n::'a::linordered_semidom) \<equiv> m \<le> n\<close> by simp\<close>;
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) => zero_le_zero
      | (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>one_class.one _\<close>) => zero_le_one
      | (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          inst_n (Thm.dest_arg n) zero_le_numeral
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) => one_le_zero
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>one_class.one _\<close>) => one_le_one
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          inst_n (Thm.dest_arg n) one_le_numeral
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) =>
          inst_m (Thm.dest_arg m) numeral_le_zero
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>one_class.one _\<close>) =>
          let val m = Thm.dest_arg m in
            le_num (inst_m m numeral_le_one) m num_One
          end
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          let val m = Thm.dest_arg m and n = Thm.dest_arg n in
            le_num (inst_mn m n numeral_le_numeral) m n
          end
      | _ => raise CTERM ("le_conv", [m, n]))
  end;

fun less_conv a =
  let
    val zero_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::linordered_semidom) < 0 \<equiv> False\<close> by simp\<close>;
    val zero_less_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::linordered_semidom) < 1 \<equiv> True\<close> by simp\<close>;
    val zero_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>(0::'a::linordered_semidom) < numeral n \<equiv> True\<close> by simp\<close>;
    val one_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::linordered_semidom) < 0 \<equiv> False\<close> by simp\<close>;
    val one_less_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::linordered_semidom) < 1 \<equiv> False\<close> by simp\<close>;
    val one_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>(1::'a::linordered_semidom) < numeral n \<equiv> Num.One < n\<close> by simp\<close>;
    val numeral_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (0::'a::linordered_semidom) \<equiv> False\<close> by simp\<close>;
    val numeral_less_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (1::'a::linordered_semidom) \<equiv> False\<close> by simp\<close>;
    val numeral_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (numeral n::'a::linordered_semidom) \<equiv> m < n\<close> by simp\<close>;
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) => zero_less_zero
      | (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>one_class.one _\<close>) => zero_less_one
      | (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          inst_n (Thm.dest_arg n) zero_less_numeral
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) => one_less_zero
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>one_class.one _\<close>) => one_less_one
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          let val n = Thm.dest_arg n in
            less_num (inst_n n one_less_numeral) num_One n
          end
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) =>
          inst_m (Thm.dest_arg m) numeral_less_zero
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>one_class.one _\<close>) =>
          inst_m (Thm.dest_arg m) numeral_less_one
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          let val m = Thm.dest_arg m and n = Thm.dest_arg n in
            less_num (inst_mn m n numeral_less_numeral) m n
          end
      | _ => raise CTERM ("less_conv", [m, n]))
  end;

(* comparison of 0, 1, numeral n, - 1 and - numeral n *)

fun le_neg_conv a =
  let
    val le = le_conv a;
    val minus_one_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 \<le> (- 1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- 1 \<le> (- numeral n::'a::linordered_idom) \<equiv> n \<le> Num.One\<close> by simp\<close>;
    val minus_one_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 \<le> (0::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_le_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 \<le> (1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- 1 \<le> (numeral n::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (- 1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (- numeral n::'a::linordered_idom) \<equiv> n \<le> m\<close> by simp\<close>;
    val minus_numeral_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (0::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_le_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (numeral n::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val zero_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>0 \<le> (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val one_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>1 \<le> (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val numeral_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val zero_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>0 \<le> (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val one_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>1 \<le> (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val numeral_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;

    fun minus_one_le n =
      (case Thm.term_of n of
        \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> => minus_one_le_minus_one
      | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close> =>
          let val n = Thm.dest_arg (Thm.dest_arg n) in
            le_num (inst_n n minus_one_le_minus_numeral) n num_One
          end
      | \<^Const_>\<open>zero_class.zero _\<close> => minus_one_le_zero
      | \<^Const_>\<open>one_class.one _\<close> => minus_one_le_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_n (Thm.dest_arg n) minus_one_le_numeral
      | _ => raise CTERM ("le_neg_conv", [n]));

    fun minus_numeral_le m n =
      (case Thm.term_of n of
        \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> => inst_m m minus_numeral_le_minus_one
      | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close> =>
          let val n = Thm.dest_arg (Thm.dest_arg n) in
            le_num (inst_mn m n minus_numeral_le_minus_numeral) n m
          end
      | \<^Const_>\<open>zero_class.zero _\<close> => inst_m m minus_numeral_le_zero
      | \<^Const_>\<open>one_class.one _\<close> => inst_m m minus_numeral_le_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_mn m (Thm.dest_arg n) minus_numeral_le_numeral
      | _ => raise CTERM ("le_neg_conv", [n]));

    fun le_minus_one m =
      (case Thm.term_of m of
        \<^Const_>\<open>zero_class.zero _\<close> => zero_le_minus_one
      | \<^Const_>\<open>one_class.one _\<close> => one_le_minus_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_m (Thm.dest_arg m) numeral_le_minus_one
      | _ => raise CTERM ("le_neg_conv", [m]));

    fun le_minus_numeral m n =
      (case Thm.term_of m of
        \<^Const_>\<open>zero_class.zero _\<close> => inst_n n zero_le_minus_numeral
      | \<^Const_>\<open>one_class.one _\<close> => inst_n n one_le_minus_numeral
      | \<^Const_>\<open>numeral _ for _\<close> => inst_mn (Thm.dest_arg m) n numeral_le_minus_numeral
      | _ => raise CTERM ("le_neg_conv", [m]));
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close>, _) => minus_one_le n
      | (\<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close>, _) =>
          minus_numeral_le (Thm.dest_arg (Thm.dest_arg m)) n
      | (_, \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close>) => le_minus_one m
      | (_, \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close>) =>
          le_minus_numeral m (Thm.dest_arg (Thm.dest_arg n))
      | _ => le m n)
  end;

fun less_neg_conv a =
  let
    val less = less_conv a;
    val minus_one_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 < (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val minus_one_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- 1 < (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val minus_one_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 < (0::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_less_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 < (1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- 1 < (numeral n::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (- 1::'a::linordered_idom) \<equiv> Num.One < m\<close> by simp\<close>;
    val minus_numeral_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (- numeral n::'a::linordered_idom) \<equiv> n < m\<close> by simp\<close>;
    val minus_numeral_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (0::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_less_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (numeral n::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val zero_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>0 < (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val one_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>1 < (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val numeral_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val zero_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>0 < (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val one_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>1 < (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val numeral_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;

    fun minus_one_less n =
      (case Thm.term_of n of
        \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> => minus_one_less_minus_one
      | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close> =>
          inst_n (Thm.dest_arg (Thm.dest_arg n)) minus_one_less_minus_numeral
      | \<^Const_>\<open>zero_class.zero _\<close> => minus_one_less_zero
      | \<^Const_>\<open>one_class.one _\<close> => minus_one_less_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_n (Thm.dest_arg n) minus_one_less_numeral
      | _ => raise CTERM ("less_neg_conv", [n]));

    fun minus_numeral_less m n =
      (case Thm.term_of n of
        \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> =>
          less_num (inst_m m minus_numeral_less_minus_one) num_One m
      | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close> =>
          let val n = Thm.dest_arg (Thm.dest_arg n) in
            less_num (inst_mn m n minus_numeral_less_minus_numeral) n m
          end
      | \<^Const_>\<open>zero_class.zero _\<close> => inst_m m minus_numeral_less_zero
      | \<^Const_>\<open>one_class.one _\<close> => inst_m m minus_numeral_less_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_mn m (Thm.dest_arg n) minus_numeral_less_numeral
      | _ => raise CTERM ("less_neg_conv", [n]));

    fun less_minus_one m =
      (case Thm.term_of m of
        \<^Const_>\<open>zero_class.zero _\<close> => zero_less_minus_one
      | \<^Const_>\<open>one_class.one _\<close> => one_less_minus_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_m (Thm.dest_arg m) numeral_less_minus_one
      | _ => raise CTERM ("less_neg_conv", [m]));

    fun less_minus_numeral m n =
      (case Thm.term_of m of
        \<^Const_>\<open>zero_class.zero _\<close> => inst_n n zero_less_minus_numeral
      | \<^Const_>\<open>one_class.one _\<close> => inst_n n one_less_minus_numeral
      | \<^Const_>\<open>numeral _ for _\<close> => inst_mn (Thm.dest_arg m) n numeral_less_minus_numeral
      | _ => raise CTERM ("less_neg_conv", [m]));
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close>, _) => minus_one_less n
      | (\<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close>, _) =>
          minus_numeral_less (Thm.dest_arg (Thm.dest_arg m)) n
      | (_, \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close>) => less_minus_one m
      | (_, \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close>) =>
          less_minus_numeral m (Thm.dest_arg (Thm.dest_arg n))
      | _ => less m n)
  end;

(* successor of 0, 1 and numeral n *)

fun plus1_conv a =
  let
    val zero_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::semiring_1) + 1 \<equiv> 1\<close> by simp\<close>;
    val one_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::semiring_1) + 1 \<equiv> numeral (Num.Bit0 Num.One)\<close> by simp\<close>;
    val bit0_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral (Num.Bit0 n) + 1 \<equiv> (numeral (Num.Bit1 n)::'a::semiring_1)\<close>
          by (simp only: numeral_inc [symmetric] inc.simps)\<close>;
    val bit1_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic)
          \<open>Num.inc n \<equiv> m \<Longrightarrow> numeral (Num.Bit1 n) + 1 \<equiv> (numeral (Num.Bit0 m)::'a::semiring_1)\<close>
          by (simp only: numeral_inc [symmetric] inc.simps)\<close>;
  in
    fn n =>
      (case Thm.term_of n of
        \<^Const_>\<open>zero_class.zero _\<close> => zero_plus_one
      | \<^Const_>\<open>one_class.one _\<close> => one_plus_one
      | \<^Const_>\<open>numeral _ for \<^Const_>\<open>Num.Bit0 for _\<close>\<close> =>
          inst_n (Thm.dest_arg (Thm.dest_arg n)) bit0_plus_one
      | \<^Const_>\<open>numeral _ for \<^Const_>\<open>Num.Bit1 for _\<close>\<close> =>
          let
            val n = Thm.dest_arg (Thm.dest_arg n);
            val th = inc_conv n;
          in Thm.implies_elim (inst_mn (Thm.rhs_of th) n bit1_plus_one) th end
      | _ => raise CTERM ("plus1_conv", [n]))
  end;


(* tests *)

val () =
  let
    val le = le_conv \<^ctyp>\<open>nat\<close>;
    val lt = less_conv \<^ctyp>\<open>nat\<close>;
    val p1 = plus1_conv \<^ctyp>\<open>nat\<close>;
    fun le_proves m n prop = Thm.prop_of (le m n) aconv prop;
    fun lt_proves m n prop = Thm.prop_of (lt m n) aconv prop;
    fun p1_proves n prop = Thm.prop_of (p1 n) aconv prop;
  in
    (* Comparison of numerals that differ only in their lowest bit *)
    (* 6 (110 in binary) and 7 (111 in binary):
       7 <= 6 switches from <= to < and
       6 < 7 from < to <= before comparing 11 with 11 *)
    \<^assert> (le_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(6::nat) \<le> 6 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(6::nat) \<le> 7 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(7::nat) \<le> 6 \<equiv> False\<close>);
    \<^assert> (le_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(7::nat) \<le> 7 \<equiv> True\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(6::nat) < 6 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(6::nat) < 7 \<equiv> True\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(7::nat) < 6 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(7::nat) < 7 \<equiv> False\<close>);

    (* Comparison of 1 with numerals ending in a 0 bit and in a 1 bit *)
    (* 2 (10 in binary) and 3 (11 in binary) *)
    \<^assert> (le_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(1::nat) \<le> 1 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>2::nat\<close> \<^prop>\<open>(1::nat) \<le> 2 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>2::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(2::nat) \<le> 1 \<equiv> False\<close>);
    \<^assert> (le_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>3::nat\<close> \<^prop>\<open>(1::nat) \<le> 3 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>3::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(3::nat) \<le> 1 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(1::nat) < 1 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>2::nat\<close> \<^prop>\<open>(1::nat) < 2 \<equiv> True\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>2::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(2::nat) < 1 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>3::nat\<close> \<^prop>\<open>(1::nat) < 3 \<equiv> True\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>3::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(3::nat) < 1 \<equiv> False\<close>);

    (* Successor of 0, 1, and numerals without and with carry *)
    (* 6 (110 in binary) does not carry and
       7 (111 in binary) carries through all bits, the worst case of inc_conv *)
    \<^assert> (p1_proves \<^cterm>\<open>0::nat\<close> \<^prop>\<open>(0::nat) + 1 \<equiv> 1\<close>);
    \<^assert> (p1_proves \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(1::nat) + 1 \<equiv> 2\<close>);
    \<^assert> (p1_proves \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(6::nat) + 1 \<equiv> 7\<close>);
    \<^assert> (p1_proves \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(7::nat) + 1 \<equiv> 8\<close>)
  end;

end;
