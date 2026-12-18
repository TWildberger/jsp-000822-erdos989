module

public import Solution

/-!
# Axiom Audit for `JSP-000822` (Erdős Problem #989)

Verifies that all five exported challenge theorems depend exclusively on Lean's three standard
propositional/classical/quotient axioms (`[propext, Classical.choice, Quot.sound]`), with zero
`Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`) or custom axioms.
-/

#print axioms Erdos989Challenge.erdos_989
#print axioms Erdos989Challenge.erdos_989.variants.lower
#print axioms Erdos989Challenge.erdos_989.variants.upper
#print axioms Erdos989Challenge.erdos_989.variants.upper_global
#print axioms Erdos989Challenge.erdos_989_unbounded
#print axioms Erdos989Challenge.beck_1987_lower_bound_sqrt
#print axioms Erdos989Challenge.beck_1987_lower_bound
#print axioms Erdos989Challenge.beck_1987_upper_bound
#print axioms Erdos989Challenge.beck_1987_upper_bound_explicit
#print axioms Erdos989Challenge.jsp_000822_erdos_989_two_sided
