module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
import Erdos989

/-!
# Proof of Erdős Problem #989 (`JSP-000822`) — Palomar Solution Module

Authors: Tyler Wildberger (ORCID: 0009-0004-8896-0539) and Anugya Sood (Department of Philosophy,
The Hebrew University of Jerusalem, ORCID: 0009-0007-0497-5998)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

The public definitions and theorem statements below match `Challenge.lean` verbatim (`0` dependency
on `Challenge`, as required by `lake comparator`). All ten exported challenge theorems — including
direct stock-Mathlib counterparts of all three theorems in `FormalConjectures/ErdosProblems/989.lean`
(`erdos_989`, `erdos_989.variants.lower` at sharp `c * √r`, and `erdos_989.variants.upper`) plus the
strengthened global-set uniform running-radius bound `erdos_989.variants.upper_global` and the
`ℝ≥0∞`-valued complete-lattice theorems — are proved unconditionally (`0` `sorry`s, `0` custom
axioms, `0` `native_decide`) via `Erdos989.LowerBound`, `Erdos989.UpperBound`, and `Erdos989.Basic`.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace Erdos989Challenge

/-- The Euclidean plane `ℝ²` equipped with the standard `L²` metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `A ⊆ ℝ²` is an infinite locally-finite (infinite discrete) planar point set if `A` is infinite
and every closed disk meets `A` in finitely many points. -/
def IsLocallyFinitePointSet (A : Set Plane) : Prop :=
  A.Infinite ∧ ∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite

/-- Alias matching `FormalConjectures/ErdosProblems/989.lean` (`Erdos989.IsInfiniteDiscrete`). -/
abbrev IsInfiniteDiscrete (A : Set Plane) : Prop :=
  IsLocallyFinitePointSet A

/-- Real-valued closed-disk discrepancy `||A ∩ B(x, r)| - π r²|` matching
`FormalConjectures/ErdosProblems/989.lean` (`Erdos989.discrepancy`). -/
noncomputable def discrepancy (A : Set Plane) (x : Plane) (r : ℝ) : ℝ :=
  |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2|

/-- Extended-nonnegative-real discrepancy of `A` on the closed disk `closedBall x r`:
`||A ∩ B(x, r)| - π r²|` when `A ∩ B(x, r)` is finite, and `⊤` (`+∞`) otherwise. -/
noncomputable def diskDiscrepancyAt (A : Set Plane) (x : Plane) (r : ℝ) : ℝ≥0∞ :=
  open Classical in
  if (A ∩ Metric.closedBall x r).Finite then
    ENNReal.ofReal |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2|
  else
    ⊤

/-- Erdős's planar circle discrepancy function `f_A(r) = sup_{x ∈ ℝ²} ||A ∩ B(x, r)| - π r²|`
valued in the complete lattice `ℝ≥0∞`. -/
noncomputable def circleDiscrepancy (A : Set Plane) (r : ℝ) : ℝ≥0∞ :=
  ⨆ x : Plane, diskDiscrepancyAt A x r

private lemma isLocallyFinitePointSet_eq :
    @IsLocallyFinitePointSet = @Erdos989.IsLocallyFinitePointSet :=
  rfl

private lemma diskDiscrepancyAt_eq :
    @diskDiscrepancyAt = @Erdos989.diskDiscrepancyAt :=
  rfl

private lemma circleDiscrepancy_eq :
    @circleDiscrepancy = @Erdos989.circleDiscrepancy :=
  rfl

/-- **`FormalConjectures/ErdosProblems/989.lean` (`erdos_989`) Main Question:**
Discharged unconditionally via `Erdos989.erdos_989_formal_conjectures`. -/
theorem erdos_989 :
    ∀ A : Set Plane, IsInfiniteDiscrete A → ∀ M : ℝ,
      ∃ r > (0 : ℝ), ∃ x : Plane, M < discrepancy A x r :=
  Erdos989.erdos_989_formal_conjectures

/-- **`FormalConjectures/ErdosProblems/989.lean` (`erdos_989.variants.lower`) Sharp `√r` Lower Bound
(Beck 1987, Theorem 2A):**
Discharged unconditionally via `Erdos989.erdos_989_variants_lower`. -/
theorem erdos_989.variants.lower :
    ∃ c > (0 : ℝ), ∀ A : Set Plane, IsInfiniteDiscrete A → ∀ r ≥ (1 : ℝ),
      ∃ ρ ∈ Set.Ioc (0 : ℝ) r, ∃ x : Plane, c * Real.sqrt r < discrepancy A x ρ :=
  Erdos989.erdos_989_variants_lower

/-- **`FormalConjectures/ErdosProblems/989.lean` (`erdos_989.variants.upper`) Upper Bound
(Beck 1987, Theorem 2B):**
Discharged unconditionally via `Erdos989.erdos_989_variants_upper`. -/
theorem erdos_989.variants.upper :
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, ∃ A : Set Plane, IsInfiniteDiscrete A ∧
      ∀ ρ ∈ Set.Ioc (0 : ℝ) r, ∀ x : Plane,
        discrepancy A x ρ < C * Real.sqrt (r * Real.log r) :=
  Erdos989.erdos_989_variants_upper

/-- **Strengthened Global-Set Uniform Running-Radius Upper Bound (Beck 1987, Theorem 2B):**
Discharged unconditionally via `Erdos989.erdos_989_variants_upper_global`. -/
theorem erdos_989.variants.upper_global :
    ∃ (A : Set Plane) (C : ℝ),
      IsInfiniteDiscrete A ∧ 0 < C ∧
        ∀ᶠ r : ℝ in atTop,
          ∀ ρ ∈ Set.Ioc (0 : ℝ) r, ∀ x : Plane,
            discrepancy A x ρ < C * Real.sqrt (r * Real.log r) :=
  Erdos989.erdos_989_variants_upper_global

/-- **Beck (1987, Theorem 2A) Sharp Universal `√R` Running-Radius Lower Bound (`ℝ≥0∞` Form):**
Discharged unconditionally via `Erdos989.beck_1987_lower_bound_sqrt` (`Erdos989/LowerBound.lean`). -/
theorem beck_1987_lower_bound_sqrt :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane,
        ∀ᶠ R : ℝ in atTop,
          ENNReal.ofReal (c * Real.sqrt R) ≤
            ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r :=
  Erdos989.beck_1987_lower_bound_sqrt

/-- **Beck (1987, Theorem 2A) Universal `R^(1/4)` Running-Radius Lower Bound (`ℝ≥0∞` Corollary):**
Discharged unconditionally via `Erdos989.beck_1987_lower_bound` (`Erdos989/LowerBound.lean`). -/
theorem beck_1987_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane,
        ∀ᶠ R : ℝ in atTop,
          ENNReal.ofReal (c * R ^ ((1 : ℝ) / 4)) ≤
            ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r :=
  Erdos989.beck_1987_lower_bound

/-- **Erdős Problem #989, Part 1 (Universal Unboundedness of `f_A(r)` over Arbitrary `A ⊆ ℝ²`):**
Discharged unconditionally from `beck_1987_lower_bound` via `Erdos989.erdos_989_unbounded_of_beck_lower`. -/
theorem erdos_989_unbounded :
    ∀ A : Set Plane,
      ¬ ∃ M : ℝ, ∀ r : ℝ, 0 < r → circleDiscrepancy A r ≤ ENNReal.ofReal M :=
  Erdos989.erdos_989_unbounded_of_beck_lower beck_1987_lower_bound

/-- **Beck (1987, Theorem 2B) Global Point-Set `√(r log r)` Upper Bound (Explicit `Set.ncard` Form):**
Discharged unconditionally via `Erdos989.beck_1987_upper_bound_explicit` (`Erdos989/UpperBound.lean`). -/
theorem beck_1987_upper_bound_explicit :
    ∃ (A : Set Plane) (C : ℝ),
      A.Infinite ∧
      (∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite) ∧
      0 < C ∧
      ∀ᶠ r : ℝ in atTop,
        ∀ x : Plane,
          |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| ≤
            C * Real.sqrt (r * Real.log r) :=
  Erdos989.beck_1987_upper_bound_explicit

/-- **Beck (1987, Theorem 2B) Global Point-Set `√(r log r)` Upper Bound (`ℝ≥0∞` Form):**
Discharged unconditionally from `beck_1987_upper_bound_explicit` via `Erdos989.beck_1987_upper_bound_of_explicit`. -/
theorem beck_1987_upper_bound :
    ∃ (A : Set Plane) (C : ℝ),
      IsLocallyFinitePointSet A ∧ 0 < C ∧
        ∀ᶠ r : ℝ in atTop,
          circleDiscrepancy A r ≤ ENNReal.ofReal (C * Real.sqrt (r * Real.log r)) :=
  Erdos989.beck_1987_upper_bound_of_explicit beck_1987_upper_bound_explicit

/-- **`JSP-000822` / Erdős Problem #989 Complete Sharp Two-Sided Scale Resolution:**
Discharged unconditionally from `beck_1987_lower_bound_sqrt` and `beck_1987_upper_bound_explicit`. -/
theorem jsp_000822_erdos_989_two_sided :
    (∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane,
        ∀ᶠ R : ℝ in atTop,
          ENNReal.ofReal (c * Real.sqrt R) ≤
            ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r) ∧
    (∃ (A : Set Plane) (C : ℝ),
      A.Infinite ∧
      (∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite) ∧
      0 < C ∧
      ∀ᶠ r : ℝ in atTop,
        ∀ x : Plane,
          |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| ≤
            C * Real.sqrt (r * Real.log r)) :=
  ⟨beck_1987_lower_bound_sqrt, beck_1987_upper_bound_explicit⟩

end Erdos989Challenge
