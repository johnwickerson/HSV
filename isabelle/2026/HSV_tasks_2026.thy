theory HSV_tasks_2026 imports Main begin

section \<open> Task 1: Some simple arithmetic properties. \<close>

text \<open> (a) Prove that for any integer n \<ge> 2, n*2 lies between n+2 and n^2. \<close>

theorem n2bounds:
  fixes n::nat
  assumes "n \<ge> 2"
  shows "(n+2 \<le> n*2) \<and> (n*2 \<le> n^2)"
  oops

text \<open> (b) Prove that for any integer n \<ge> 2, n*3 lies between n+3 and n^3. \<close>

section \<open> Task 2: A divisibility theorem. \<close>

text \<open> Prove that for any integer n\<ge>0, 2026^n - 21^n is divisible by 2005. \<close>

(* NB: I've annotated "2005" as having "int" type because numeric literals in Isabelle 
   are polymorphic. *)
theorem "(2005::int) dvd (2026^n - 21^n)"
  oops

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

text \<open>Here are a few example circuits.

  (b) Write three more circuits, each using at least one of your new MAJ gates.
\<close>

definition "circuit1 == AND (INPUT 1) (INPUT 2)"
definition "circuit2 == OR (NOT circuit1) FALSE"
definition "circuit3 == NOT (NOT circuit2)"
definition "circuit4 == AND circuit3 (INPUT 3)"

text \<open>Here is a function that simulates a circuit, given a valuation for each input wire.

  (c) Add a new clause to the function for simulating your new MAJ gates. [Hint: you
  might find it convenient to first define a helper function called "maj" (of type
  "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool") that captures MAJ's desired truth-table.]
\<close>

fun simulate where
  "simulate (AND c1 c2) \<rho> = ((simulate c1 \<rho>) \<and> (simulate c2 \<rho>))"
| "simulate (OR c1 c2) \<rho> = ((simulate c1 \<rho>) \<or> (simulate c2 \<rho>))"
| "simulate (NOT c) \<rho> = (\<not> (simulate c \<rho>))"
| "simulate TRUE \<rho> = True"
| "simulate FALSE \<rho> = False"
| "simulate (INPUT i) \<rho> = \<rho> i"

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

text \<open>(e) Write a function called convert_to_MAJ (of type "circuit \<Rightarrow> circuit") that traverses 
  a given circuit, turning all its AND and OR gates into equivalent MAJ gates.

  AND c1 c2 \<longrightarrow> MAJ c1 c2 FALSE
  OR c1 c2 \<longrightarrow> MAJ c1 c2 TRUE
\<close>

text \<open>(f) Write tests that check that convert_to_MAJ works as intended on the 
  following three circuits:

  AND TRUE (INPUT 1)
  
  OR (INPUT 1) (AND FALSE (INPUT 2))
  
  NOT (AND (INPUT 1) FALSE)
\<close>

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

text \<open>(h) Use the "no_ANDs_ORs" function to state a theorem that convert_to_MAJ really does
  remove _all_ AND and OR gates. Prove the theorem.\<close>

text \<open>(i) State and prove a theorem that convert_to_MAJ doesn't change the _behaviour_ of a circuit.\<close>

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

end
