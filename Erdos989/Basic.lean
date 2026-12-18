module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Foundational `ℝ ↔ ℝ≥0∞` Discrepancy Bridges & Theorem Reductions for Erdős #989 (`JSP-000822`)

Defines `Plane`, `IsLocallyFinitePointSet`, `diskDiscrepancyAt`, and `circleDiscrepancy` directly on
stock Mathlib (`0` dependency on `Challenge.lean`, as required by `lake comparator`) and proves
`sorry`-free bridge lemmas reducing all five challenge theorems to the two core analytical
milestones of Beck (1987, *Acta Mathematica* **159**, 1–49):
1. **`beck_1987_lower_bound`** (`Theorem 2A`: $\sup_{0 < r \le R} f_A(r) \ge c R^{1/4}$), from which
   **`erdos_989_unbounded`** follows automatically (`erdos_989_unbounded_of_beck_lower`).
2. **`beck_1987_upper_bound_explicit`** (`Theorem 2B`: global infinite locally-finite point set
   $A \subset \mathbb{R}^2$ with $||A \cap B(x, r)| - \pi r^2| \le C \sqrt{r \log r}$), from which
   **`beck_1987_upper_bound`** and **`jsp_000822_erdos_989_two_sided`** follow automatically
   (`beck_1987_upper_bound_of_explicit`).
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace Erdos989

/-- The Euclidean plane `ℝ²` equipped with the standard `L²` metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `A ⊆ ℝ²` is an infinite locally-finite planar point set if `A` is infinite and every closed
disk meets `A` in finitely many points. -/
def IsLocallyFinitePointSet (A : Set Plane) : Prop :=
  A.Infinite ∧ ∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite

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

lemma diskDiscrepancyAt_of_finite {A : Set Plane} {x : Plane} {r : ℝ}
    (hfin : (A ∩ Metric.closedBall x r).Finite) :
    diskDiscrepancyAt A x r =
      ENNReal.ofReal |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| := by
  simp [diskDiscrepancyAt, hfin]

lemma circleDiscrepancy_le_ofReal_of_pointwise {A : Set Plane} {r B : ℝ}
    (hfin : ∀ x : Plane, (A ∩ Metric.closedBall x r).Finite)
    (hbd : ∀ x : Plane, |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ B) :
    circleDiscrepancy A r ≤ ENNReal.ofReal B := by
  unfold circleDiscrepancy
  refine iSup_le fun x => ?_
  rw [diskDiscrepancyAt_of_finite (hfin x)]
  exact ENNReal.ofReal_le_ofReal (hbd x)

/-- `beck_1987_upper_bound` (`ℝ≥0∞` `circleDiscrepancy` form) follows unconditionally from
`beck_1987_upper_bound_explicit` (`Set.ncard` form). -/
theorem beck_1987_upper_bound_of_explicit
    (hexp :
      ∃ (A : Set Plane) (C : ℝ),
        A.Infinite ∧
        (∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite) ∧
        0 < C ∧
        ∀ᶠ r : ℝ in atTop,
          ∀ x : Plane,
            |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| ≤
              C * Real.sqrt (r * Real.log r)) :
    ∃ (A : Set Plane) (C : ℝ),
      IsLocallyFinitePointSet A ∧ 0 < C ∧
        ∀ᶠ r : ℝ in atTop,
          circleDiscrepancy A r ≤ ENNReal.ofReal (C * Real.sqrt (r * Real.log r)) := by
  rcases hexp with ⟨A, C, hinf, hfin, hC, hev⟩
  refine ⟨A, C, ⟨hinf, hfin⟩, hC, ?_⟩
  exact hev.mono fun r hr => circleDiscrepancy_le_ofReal_of_pointwise (fun x => hfin x r) hr

/-- `erdos_989_unbounded` (Question 1 of Erdős #989) follows unconditionally from
`beck_1987_lower_bound` (Question 2 lower bound of Erdős #989). -/
theorem erdos_989_unbounded_of_beck_lower
    (hlow :
      ∃ c : ℝ, 0 < c ∧
        ∀ A : Set Plane,
          ∀ᶠ R : ℝ in atTop,
            ENNReal.ofReal (c * R ^ ((1 : ℝ) / 4)) ≤
              ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r) :
    ∀ A : Set Plane,
      ¬ ∃ M : ℝ, ∀ r : ℝ, 0 < r → circleDiscrepancy A r ≤ ENNReal.ofReal M := by
  rcases hlow with ⟨c, hc, hA⟩
  intro A ⟨M, hM⟩
  have hev := hA A
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨R₀, hR₀⟩
  let B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  let R : ℝ := max R₀ (max 1 ((B / c) ^ (4 : ℝ)))
  have hR_ge0 : R₀ ≤ R := le_max_left _ _
  have hR_pow : (B / c) ^ (4 : ℝ) ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hBc_nonneg : 0 ≤ B / c := div_nonneg (le_of_lt hB_pos) (le_of_lt hc)
  have hquarter : B / c ≤ R ^ ((1 : ℝ) / 4) := by
    have h1 : ((B / c) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) ≤ R ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hBc_nonneg 4) hR_pow (by norm_num)
    rw [← Real.rpow_mul hBc_nonneg] at h1
    norm_num at h1
    exact h1
  have hcR : B ≤ c * R ^ ((1 : ℝ) / 4) := by
    have hmul := mul_le_mul_of_nonneg_left hquarter (le_of_lt hc)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at hmul
  have hlowR := hR₀ R hR_ge0
  have hsup_le : (⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r) ≤ ENNReal.ofReal M :=
    iSup₂_le fun r hr => hM r hr.1
  have hle_ofReal : ENNReal.ofReal (c * R ^ ((1 : ℝ) / 4)) ≤ ENNReal.ofReal M :=
    le_trans hlowR hsup_le
  have hM_lt_B : M < B := by
    dsimp [B]
    linarith [le_max_left M 0]
  have hM_lt_cR : M < c * R ^ ((1 : ℝ) / 4) := lt_of_lt_of_le hM_lt_B hcR
  have hcR_pos : 0 < c * R ^ ((1 : ℝ) / 4) := lt_of_lt_of_le hB_pos hcR
  have hofReal_lt : ENNReal.ofReal M < ENNReal.ofReal (c * R ^ ((1 : ℝ) / 4)) :=
    (ENNReal.ofReal_lt_ofReal_iff hcR_pos).mpr hM_lt_cR
  exact not_lt_of_ge hle_ofReal hofReal_lt

end Erdos989
