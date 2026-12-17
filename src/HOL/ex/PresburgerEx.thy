(*  Title:      HOL/ex/PresburgerEx.thy
    Author:     Amine Chaieb, TU Muenchen
*)

section \<open>Some examples for Presburger Arithmetic\<close>

theory PresburgerEx
imports Main
begin

lemma "\<And>m n ja ia. \<lbrakk>\<not> m \<le> j; \<not> (n::nat) \<le> i; (e::nat) \<noteq> 0; Suc j \<le> ja\<rbrakk> \<Longrightarrow> \<exists>m. \<forall>ja ia. m \<le> ja \<longrightarrow> (if j = ja \<and> i = ia then e else 0) = 0" by presburger
lemma "(0::nat) < emBits mod 8 \<Longrightarrow> 8 + emBits div 8 * 8 - emBits = 8 - emBits mod 8" 
by presburger
lemma "(0::nat) < emBits mod 8 \<Longrightarrow> 8 + emBits div 8 * 8 - emBits = 8 - emBits mod 8" 
by presburger

theorem "(\<forall>(y::int). 3 dvd y) ==> \<forall>(x::int). b < x --> a \<le> x"
  by presburger

theorem "!! (y::int) (z::int) (n::int). 3 dvd z ==> 2 dvd (y::int) ==>
  (\<exists>(x::int).  2*x =  y) & (\<exists>(k::int). 3*k = z)"
  by presburger

theorem "!! (y::int) (z::int) n. Suc(n::nat) < 6 ==>  3 dvd z ==>
  2 dvd (y::int) ==> (\<exists>(x::int).  2*x =  y) & (\<exists>(k::int). 3*k = z)"
  by presburger

theorem "\<forall>(x::nat). \<exists>(y::nat). (0::nat) \<le> 5 --> y = 5 + x "
  by presburger

text\<open>Slow: about 7 seconds on a 1.6GHz machine.\<close>
theorem "\<forall>(x::nat). \<exists>(y::nat). y = 5 + x | x div 6 + 1= 2"
  by presburger

theorem "\<exists>(x::int). 0 < x"
  by presburger

theorem "\<forall>(x::int) y. x < y --> 2 * x + 1 < 2 * y"
  by presburger
 
theorem "\<forall>(x::int) y. 2 * x + 1 \<noteq> 2 * y"
  by presburger
 
theorem "\<exists>(x::int) y. 0 < x  & 0 \<le> y  & 3 * x - 5 * y = 1"
  by presburger

theorem "~ (\<exists>(x::int) (y::int) (z::int). 4*x + (-6::int)*y = 1)"
  by presburger

theorem "\<forall>(x::int). b < x --> a \<le> x"
  apply (presburger elim)
  oops

theorem "~ (\<exists>(x::int). False)"
  by presburger

theorem "\<forall>(x::int). (a::int) < 3 * x --> b < 3 * x"
  apply (presburger elim)
  oops

theorem "\<forall>(x::int). (2 dvd x) --> (\<exists>(y::int). x = 2*y)"
  by presburger 

theorem "\<forall>(x::int). (2 dvd x) --> (\<exists>(y::int). x = 2*y)"
  by presburger 

theorem "\<forall>(x::int). (2 dvd x) = (\<exists>(y::int). x = 2*y)"
  by presburger 

theorem "\<forall>(x::int). ((2 dvd x) = (\<forall>(y::int). x \<noteq> 2*y + 1))"
  by presburger 

theorem "~ (\<forall>(x::int). 
            ((2 dvd x) = (\<forall>(y::int). x \<noteq> 2*y+1) | 
             (\<exists>(q::int) (u::int) i. 3*i + 2*q - u < 17)
             --> 0 < x | ((~ 3 dvd x) &(x + 8 = 0))))"
  by presburger
 
theorem "~ (\<forall>(i::int). 4 \<le> i --> (\<exists>x y. 0 \<le> x & 0 \<le> y & 3 * x + 5 * y = i))"
  by presburger

theorem "\<forall>(i::int). 8 \<le> i --> (\<exists>x y. 0 \<le> x & 0 \<le> y & 3 * x + 5 * y = i)"
  by presburger

theorem "\<exists>(j::int). \<forall>i. j \<le> i --> (\<exists>x y. 0 \<le> x & 0 \<le> y & 3 * x + 5 * y = i)"
  by presburger

theorem "~ (\<forall>j (i::int). j \<le> i --> (\<exists>x y. 0 \<le> x & 0 \<le> y & 3 * x + 5 * y = i))"
  by presburger

theorem "(\<exists>m::nat. n = 2 * m) --> (n + 1) div 2 = n div 2"
  by presburger

text \<open>Large divisors: Cooper's algorithm eliminates \<open>\<exists>x\<close> by a finite disjunction over
\<open>j \<in> {1..D}\<close> (see theorems @{thm [source] cpmi} and @{thm [source] cppi}), where \<open>D\<close> is
the least common multiple of the divisors of \<^const>\<open>dvd\<close> atoms and of the coefficients of \<open>x\<close>.
Since \<open>D\<close> can be large (500 or 1000 below), the disjunction must be expanded in time linear
in \<open>D\<close>; these examples guard against a quadratic expansion.

The expansion starts at \<open>j = 1\<close> and stops at the first instance that evaluates to
\<^const>\<open>True\<close>. Such a quick exit is only possible if the formula is satisfiable; if it is
unsatisfiable (e.g., the negation of a valid formula), all \<open>D\<close> instances must be evaluated.\<close>

text \<open>Divisors of \<^const>\<open>dvd\<close> atoms:\<close>

lemma "\<exists>x::int. 500 dvd x + 499"
  \<comment> \<open>quick exit: the witness \<open>x = 1\<close> is the first instance\<close>
  by presburger

lemma "\<not> (\<exists>x::int. 1000 dvd 2 * x + 1)"
  \<comment> \<open>no quick exit: unsatisfiable, every instance is \<^const>\<open>False\<close>\<close>
  by presburger

text \<open>Coefficients of \<open>x\<close> (normalizing \<open>500 * x\<close> to \<open>x'\<close> adds the atom \<open>500 dvd x'\<close>):\<close>

lemma "\<exists>x::int. 500 * x = 1000"
  \<comment> \<open>no expansion: simplification removes the bounded quantifier before expanding it\<close>
  by presburger

lemma "\<not> (\<exists>x::int. 1 < 500 * x \<and> 500 * x < 500)"
  \<comment> \<open>no quick exit: unsatisfiable, every instance is \<^const>\<open>False\<close>\<close>
  by presburger

text \<open>Divisors of \<^const>\<open>modulo\<close> (splitting \<open>x mod 500\<close> introduces \<open>x = 500 * q + r\<close>):\<close>

lemma "\<exists>x::nat. x mod 500 = 1"
  \<comment> \<open>quick exit in one of the expansions: its first instance is \<^const>\<open>True\<close>\<close>
  by presburger

lemma "\<not> (\<exists>x::int. 2 * x mod 500 = 1)"
  \<comment> \<open>no quick exit: unsatisfiable, all instances of all expansions are evaluated\<close>
  by presburger

text \<open>Equalities: if \<open>x = t\<close> is a conjunct (after normalizing the coefficient of \<open>x\<close>),
\<open>\<exists>x\<close> is eliminated by substituting \<open>t\<close> for \<open>x\<close>, without expanding the disjunction over \<open>j \<in> {1..D}\<close>.
With the expansion, each of these examples takes about 30 to 60 seconds (in 2026).

Coprime coefficients are the worst case for the expansion: \<open>D\<close> is a multiple of their least common
multiple, which is then their product.\<close>

lemma "(\<exists>x::int. 30 * x = y \<and> x \<noteq> z) \<longleftrightarrow> 30 dvd y \<and> y \<noteq> 30 * z"
  \<comment> \<open>coefficient and disequality\<close>
  by presburger

lemma "(\<exists>x::int. 20 * x = y \<and> z < x \<and> x < u) \<longleftrightarrow> 20 dvd y \<and> 20 * z < y \<and> y < 20 * u"
  \<comment> \<open>coefficient and bounds on both sides\<close>
  by presburger

lemma "(\<exists>x::int. 50 * x = y \<and> 51 * x = z) \<longleftrightarrow> 50 dvd y \<and> 51 * y = 50 * z"
  \<comment> \<open>two equalities with coprime coefficients\<close>
  by presburger

lemma "(\<exists>x::int. x \<noteq> z \<and> 30 dvd x \<and> x + w = y) \<longleftrightarrow> y \<noteq> z + w \<and> 30 dvd y - w"
  \<comment> \<open>divisor of a \<^const>\<open>dvd\<close> atom, no coefficient\<close>
  by presburger

lemma "(\<forall>x::int. 30 * x = y \<longrightarrow> x = z) \<longleftrightarrow> (30 dvd y \<longrightarrow> y = 30 * z)"
  \<comment> \<open>universal quantifier, equality as premise\<close>
  by presburger

lemma "(\<exists>x y::int. 11 * x = y + w \<and> 2 * y = z \<and> x \<noteq> u) \<longleftrightarrow>
    2 dvd z \<and> 22 dvd z + 2 * w \<and> z + 2 * w \<noteq> 22 * u"
  \<comment> \<open>nested quantifiers, one equality for each of them, coprime coefficients\<close>
  by presburger

text \<open>Long disjunctions: eliminating a quantifier can yield a long chain of disjunctions, which is
simplified later on. The simplifier rewrites such a chain to be nested to the right, which takes at
least quadratic time if it is nested to the left. The chain should therefore already be nested to the
right before it reaches the simplifier; otherwise, this example takes over 30 seconds (in 2026).\<close>

lemma "\<exists>y::int. \<forall>x::int. 500 dvd x \<and> z < x \<and> x < w \<longrightarrow> x < y"
  by presburger

text\<open>This following theorem proves that all solutions to the
recurrence relation $x_{i+2} = |x_{i+1}| - x_i$ are periodic with
period 9.  The example was brought to our attention by John
Harrison. It does does not require Presburger arithmetic but merely
quantifier-free linear arithmetic and holds for the rationals as well.

Warning: it takes (in 2006) over 4.2 minutes!\<close>

lemma "\<lbrakk> x3 = \<bar>x2\<bar> - x1; x4 = \<bar>x3\<bar> - x2; x5 = \<bar>x4\<bar> - x3;
         x6 = \<bar>x5\<bar> - x4; x7 = \<bar>x6\<bar> - x5; x8 = \<bar>x7\<bar> - x6;
         x9 = \<bar>x8\<bar> - x7; x10 = \<bar>x9\<bar> - x8; x11 = \<bar>x10\<bar> - x9 \<rbrakk>
 \<Longrightarrow> x1 = x10 & x2 = (x11::int)"
by arith

end
