theory HSV_solutions_2026 imports Main begin

section \<open> Task 1: Some simple arithmetic properties. \<close>

text \<open> (a) Prove that for any integer n \<ge> 2, n*2 lies between n+2 and n^2. \<close>

theorem n2bounds:
  fixes n::nat
  assumes "n \<ge> 2"
  shows "(n+2 \<le> n*2) \<and> (n*2 \<le> n^2)"
  by (simp add: assms power2_eq_square)

text \<open> (b) Prove that for any integer n \<ge> 2, n*3 lies between n+3 and n^3. \<close>

theorem n3bounds:
  fixes n::nat
  assumes "n \<ge> 2"
  shows "(n+3 \<le> n*3) \<and> (n*3 \<le> n^3)"
proof -
  (* split into two separate inequalities *)
  have "n+3 \<le> n*3" using assms by linarith
  moreover
  have "n*3 \<le> n^3" using assms 
    by (metis One_nat_def Suc_1 less_eq_Suc_le linorder_not_less mult.commute mult_less_cancel2 
         numeral_eq_Suc power2_eq_square power3_eq_cube power_gt_expt pred_numeral_simps(3))
  ultimately show ?thesis by satx
qed

section \<open> Task 2: A divisibility theorem. \<close>

theorem task2_divisibility_v1: "(2005::int) dvd (2026^n - 21^n)"
proof (induct n)
  case 0
  then show ?case by simp
next
  case (Suc k)
  (* induction hypothesis gives us "2005 dvd (2026^k - 21^k)" *)
  then obtain m::int where IH: "2005 * m = 2026^k - 21^k" by auto (* obtain the multiplier m *)
  (* strategy: try to get an expression for "2026^(Suc k) - 21^(Suc k)" 
     of the form "2025 * something" *) 
  have "2026^(Suc k) - 21^(Suc k) = 2026 * 2026^k - 21 * 21^k" by simp
  also have "... = 2026 * (2005 * m + 21 ^ k) - 21 * 21^k" using IH by simp
  also have "... = 2026 * 2005 * m + 2026 * 21 ^ k - 21 * 21^k" by algebra
  also have "... = 2005 * (2026 * m + 21^k)" by algebra
  finally show ?case by auto
qed

(* Alternative approach: prove a more general theorem and then prove 
   Task 2 as a special case. *)
theorem task2_divisibility_generalised: 
  fixes a b :: int
  shows "(a - b) dvd (a^n - b^n)"
by (metis dvd_refl mod_eq_dvd_iff power_mod)

corollary task2_divisibility_v2: "(2005::int) dvd (2026^n - 21^n)"
  by (smt (verit) task2_divisibility_generalised)

section \<open> Task 3: Adding "majority" to logic synthesis. \<close>

text \<open> "Majority" is a logic gate that takes a "majority vote" over three inputs. That is, 
  if two or more of its inputs are true, its output is true, and if two or more of its 
  inputs are false, its output is false.

  Below is the familiar datatype representing simple circuits, made up of 1-input NOT 
  gates, 2-input AND and OR gates, constant TRUE and FALSE, and numbered INPUTs. 

  (a) Add a new constructor called "MAJ" to represent 3-input "majority" gates.
\<close>

datatype "circuit" = 
  NOT "circuit"
| AND "circuit" "circuit"
| OR "circuit" "circuit"
| TRUE
| FALSE
| INPUT "int"
| MAJ "circuit" "circuit" "circuit"

text \<open>Here are a few example circuits.

  (b) Write three more circuits, each using at least one of your new MAJ gates.
\<close>

definition "circuit1 == AND (INPUT 1) (INPUT 2)"
definition "circuit2 == OR (NOT circuit1) FALSE"
definition "circuit3 == NOT (NOT circuit2)"
definition "circuit4 == AND circuit3 (INPUT 3)"
definition "circuit5 == MAJ (INPUT 1) (INPUT 2) (INPUT 3)"
definition "circuit6 == MAJ TRUE FALSE (INPUT 1)"
definition "circuit7 == MAJ TRUE FALSE (MAJ TRUE FALSE TRUE)"

text \<open>Here is a function that simulates a circuit, given a valuation for each input wire.

  (c) Add a new clause to the function for simulating your new MAJ gates. [Hint: you
  might find it convenient to first define a helper function called "maj" (of type
  "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool") that captures MAJ's desired truth-table.]
\<close>

fun maj :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool"
where
  "maj a b c = ((a \<and> b) \<or> (b \<and> c) \<or> (c \<and> a))"

(* Aside: here's an equally good alternative definition... *)

fun maj_v2 :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool"
where
  "maj_v2 True True _ = True"
| "maj_v2 True _ True = True"
| "maj_v2 _ True True = True"
| "maj_v2 _ _ _ = False"

(* ... that is equivalent. *)

lemma "maj a b c = maj_v2 a b c" by (cases a; cases b; cases c; simp)

(* End aside. *)

fun simulate where
  "simulate (AND c1 c2) \<rho> = ((simulate c1 \<rho>) \<and> (simulate c2 \<rho>))"
| "simulate (OR c1 c2) \<rho> = ((simulate c1 \<rho>) \<or> (simulate c2 \<rho>))"
| "simulate (NOT c) \<rho> = (\<not> (simulate c \<rho>))"
| "simulate TRUE \<rho> = True"
| "simulate FALSE \<rho> = False"
| "simulate (INPUT i) \<rho> = \<rho> i"
| "simulate (MAJ c1 c2 c3) \<rho> = maj (simulate c1 \<rho>) (simulate c2 \<rho>) (simulate c3 \<rho>)"

text \<open>Here are a few example valuations. The first, \<rho>0, sets all inputs to true, while \<rho>1 
  and \<rho>2 set specific values for inputs 1, 2, and 3. \<close>

definition "\<rho>0 == \<lambda>_. True"
definition "\<rho>1 == \<rho>0(1 := True, 2 := False, 3 := True)"
definition "\<rho>2 == \<rho>0(1 := True, 2 := True, 3 := True)"

text \<open>Here we are trying out the simulator. 

  (d) Write three more tests, so that you can try out your simulator on the circuits 
  you added in part (b).
\<close>

value "simulate circuit1 \<rho>1"
value "simulate circuit2 \<rho>1"
value "simulate circuit3 \<rho>1"
value "simulate circuit4 \<rho>1"
value "simulate circuit1 \<rho>2"
value "simulate circuit2 \<rho>2"
value "simulate circuit3 \<rho>2"
value "simulate circuit4 \<rho>2"

value "simulate circuit5 \<rho>1"
value "simulate circuit6 \<rho>1"
value "simulate circuit7 \<rho>1"

text \<open>(e) Write a function called convert_to_MAJ (of type "circuit \<Rightarrow> circuit") that traverses 
  a given circuit, turning all its AND and OR gates into equivalent MAJ gates.

  AND c1 c2 \<longrightarrow> MAJ c1 c2 FALSE
  OR c1 c2 \<longrightarrow> MAJ c1 c2 TRUE
\<close>

fun convert_to_MAJ where
  "convert_to_MAJ (NOT c) = NOT (convert_to_MAJ c)"
| "convert_to_MAJ (AND c1 c2) = MAJ (convert_to_MAJ c1) (convert_to_MAJ c2) FALSE"
| "convert_to_MAJ (OR c1 c2) = MAJ (convert_to_MAJ c1) (convert_to_MAJ c2) TRUE"
| "convert_to_MAJ TRUE = TRUE"
| "convert_to_MAJ FALSE = FALSE"
| "convert_to_MAJ (INPUT i) = INPUT i"
| "convert_to_MAJ (MAJ c1 c2 c3) = MAJ (convert_to_MAJ c1) (convert_to_MAJ c2) (convert_to_MAJ c3)"

text \<open>(f) Write tests that check that convert_to_MAJ works as intended on the 
  following three circuits:

  AND TRUE (INPUT 1)
  
  OR (INPUT 1) (AND FALSE (INPUT 2))
  
  NOT (AND (INPUT 1) FALSE)
\<close>

value "convert_to_MAJ (AND TRUE (INPUT 1))"
value "convert_to_MAJ (OR (INPUT 1) (AND FALSE (INPUT 2)))"
value "convert_to_MAJ (NOT (AND (INPUT 1) FALSE))"

text \<open>Here is a function that checks whether a given circuit contains any AND or OR gates.

  (g) Extend the function so that it can handle your new MAJ gates.
\<close>

fun no_ANDs_ORs where
  "no_ANDs_ORs (NOT c) = no_ANDs_ORs c"
| "no_ANDs_ORs (AND _ _) = False"
| "no_ANDs_ORs (OR _ _) = False"
| "no_ANDs_ORs TRUE = True"
| "no_ANDs_ORs FALSE = True"
| "no_ANDs_ORs (INPUT _) = True"
| "no_ANDs_ORs (MAJ c1 c2 c3) = (no_ANDs_ORs c1 \<and> no_ANDs_ORs c2 \<and> no_ANDs_ORs c3)"

text \<open>(h) Use the "no_ANDs_ORs" function to state a theorem that convert_to_MAJ really does
  remove _all_ AND and OR gates. Prove the theorem.\<close>

theorem convert_to_MAJ_removes_AND_OR: "no_ANDs_ORs (convert_to_MAJ c)"
  by (induct c, auto)

text \<open>(i) State and prove a theorem that convert_to_MAJ doesn't change the _behaviour_ of a circuit.\<close>

theorem convert_to_MAJ_is_sound: "simulate (convert_to_MAJ c) \<rho> = simulate c \<rho>"
  by (induct c, auto)

text \<open>(j) [Open-ended.] There are several opportunities for optimising MAJ circuits. For instance:

  - "MAJ c1 c2 c3" can be simplified to c1, if c1 and c2 are identical.

  - "MAJ c1 c2 c3" can be simplified to c3, if c1 and c2 are logical inverses of each other.

  - "MAJ (NOT c1) (NOT c2) (NOT c3)" can be simplified to "NOT (MAJ c1 c2 c3)".

  Write an opt_MAJ function that takes a circuit (assumed to contain no AND or OR 
  gates) and optimises it using some of the ideas listed above. Provide test cases 
  that demonstrate what your opt_MAJ does on some specific circuits. Prove that your 
  opt_MAJ doesn't change the behaviour of a circuit.

  [Advice. When you are responsible for both the implementation and the proof, there is
  always some tension: the more ambitious your implementation, the harder your proof!
  So should you write a simple implementation with a complete proof? Or should you write 
  a cleverer implementation with an unfinished proof? I suggest an iterative approach: 
  start with a simple implementation and prove it correct, then make a cleverer implementation 
  and prove that correct, and so on.]
\<close>

fun inverses where
  "inverses TRUE FALSE = True"
| "inverses FALSE TRUE = True"
| "inverses c1 c2 = ((NOT c1 = c2) \<or> (c1 = NOT c2))"

lemma inverses_simulate:
  assumes "inverses c1 c2"
  shows "simulate c1 \<rho> \<noteq> simulate c2 \<rho>"
  using assms by (induct rule: inverses.induct, auto)

text \<open>The following function implements the following optimisations:

  - "MAJ c1 c2 c3" can be simplified to c1, if c1 and c2 are identical.

  - "MAJ c1 c2 c3" can be simplified to c3, if c1 and c2 are logical inverses of each other.

plus all the obvious rotations of c1,c2,c3.
\<close>

definition opt_MAJ_helper where
  "opt_MAJ_helper c1 c2 c3 \<equiv>
   if c1=c2 then c1 else
   if c1=c3 then c1 else
   if c2=c3 then c2 else
   if inverses c1 c2 then c3 else
   if inverses c3 c1 then c2 else
   if inverses c2 c3 then c1 else
   MAJ c1 c2 c3"

lemma opt_MAJ_helper_is_sound: 
  "simulate (opt_MAJ_helper c1 c2 c3) \<rho> = simulate (MAJ c1 c2 c3) \<rho>"
  by (smt (verit, ccfv_threshold) inverses_simulate maj.simps opt_MAJ_helper_def simulate.simps(7))

text \<open>The following function traverses the whole circuit, applying "opt_MAJ_helper" 
  on all the MAJ gates it encounters. It also optimises "MAJ (NOT a) (NOT b) (NOT c)"
  to "NOT (MAJ a b c)".
\<close>

fun opt_MAJ where
  "opt_MAJ (NOT c) = NOT (opt_MAJ c)"
| "opt_MAJ (AND c1 c2) = undefined" (* assume no AND gates remain by the time we call opt_MAJ *)
| "opt_MAJ (OR c1 c2) = undefined" (* assume no OR gates remain by the time we call opt_MAJ *)
| "opt_MAJ TRUE = TRUE"
| "opt_MAJ FALSE = FALSE"
| "opt_MAJ (INPUT i) = INPUT i"
| "opt_MAJ (MAJ (NOT c1) (NOT c2) (NOT c3)) = NOT (opt_MAJ_helper (opt_MAJ c1) (opt_MAJ c2) (opt_MAJ c3))"
| "opt_MAJ (MAJ c1 c2 c3) = opt_MAJ_helper (opt_MAJ c1) (opt_MAJ c2) (opt_MAJ c3)"

theorem opt_MAJ_is_sound: 
  "no_ANDs_ORs c \<longrightarrow> simulate (opt_MAJ c) \<rho> = simulate c \<rho>"
  by (induct rule: opt_MAJ.induct) (auto simp add:opt_MAJ_helper_is_sound)

end
