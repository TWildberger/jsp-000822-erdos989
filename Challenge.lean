module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem #989 (`JSP-000822`) — Challenge Specification

Unconditional challenge statements for [Erdős Problem #989](https://www.erdosproblems.com/989)
(`JSP-000822`, *Planar circle discrepancy of infinite point sets*, resolved by J. Beck 1987):

> *If $A \subset \mathbb{R}^2$ is an infinite sequence (set) of points then let*
> $$f_A(r) = \sup_{C} \big| |A \cap C| - \pi r^2 \big|,$$
> *where the supremum is over all closed disks $C \subset \mathbb{R}^2$ of radius $r$.*
> *1. Is $f_A(r)$ unbounded for every $A$?*
> *2. How fast must $f_A(r)$ grow?*

Resolved completely by **József Beck (1987)**, *"Irregularities of distribution. I"*, *Acta
Mathematica* **159**, 1–49:
1. **Universal $R^{1/4}$ Lower Bound (Theorem 2A):** There exists an absolute constant $c > 0$ such
   that for *every* subset $A \subset \mathbb{R}^2$ and all sufficiently large $R$,
   $\sup_{0 < r \le R} f_A(r) \ge c R^{1/4}$ (hence $f_A(r)$ is unbounded for every $A$).
2. **Global Infinite Point-Set $\sqrt{r \log r}$ Upper Bound (Theorem 2B):** There exists a *single
   global* infinite locally-finite point set $A \subset \mathbb{R}^2$ and a constant $C > 0$ such
   that for all sufficiently large radii $r$, $f_A(r) \le C \sqrt{r \log r}$ uniformly over all
   disk centers $x \in \mathbb{R}^2$.

### Non-Vacuity & Quantifier-Order Design Notes
- **`ℝ≥0∞`-Valued `circleDiscrepancy` (Zero `Real.sSup` / `Set.ncard` Junk-Value Collapse):**
  In Mathlib, `Set.ncard` evaluates to `0` on infinite sets and `sSup` on `ℝ` evaluates to `0` on
  sets not bounded above. Evaluating `diskDiscrepancyAt` in the complete linear lattice `ℝ≥0∞`
  (mapping infinite `A ∩ closedBall x r` to `⊤` and taking `⨆ x : Plane` in `ℝ≥0∞`) ensures `+∞`
  discrepancy is represented faithfully as `⊤ : ℝ≥0∞` rather than collapsing to `0 : ℝ`.
- **True Global-Set Quantifier Order (`∃ A : Set Plane, ... ∀ᶠ r in atTop, ∀ x : Plane, ...`):**
  Both `beck_1987_upper_bound` and `beck_1987_upper_bound_explicit` fix a *single* infinite locally
  finite planar set `A` outside the radius quantifier `∀ᶠ r in atTop` (avoiding the radius-dependent
  `A_R` quantifier swap).

This challenge specification imports stock Mathlib exclusively (`0` project imports, `0` `sorry`s
in definitions).
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace Erdos989Challenge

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

/-- **Erdős Problem #989, Part 1 (Universal Unboundedness of `f_A(r)`):**
For every planar subset `A ⊆ ℝ²`, `f_A(r)` is unbounded over `r > 0`. -/
theorem erdos_989_unbounded :
    ∀ A : Set Plane,
      ¬ ∃ M : ℝ, ∀ r : ℝ, 0 < r → circleDiscrepancy A r ≤ ENNReal.ofReal M := by
  sorry

/-- **Beck (1987, Theorem 2A) Universal `R^(1/4)` Running-Radius Lower Bound:**
There exists an absolute constant `c > 0` such that for every planar subset `A ⊆ ℝ²` and all
sufficiently large `R : ℝ`, `sup_{r ∈ (0, R]} f_A(r) ≥ c * R^(1/4)`. -/
theorem beck_1987_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane,
        ∀ᶠ R : ℝ in atTop,
          ENNReal.ofReal (c * R ^ ((1 : ℝ) / 4)) ≤
            ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r := by
  sorry

/-- **Beck (1987, Theorem 2B) Global Point-Set `√(r log r)` Upper Bound (`ℝ≥0∞` Form):**
There exist a single global infinite locally-finite point set `A ⊆ ℝ²` and a constant `C > 0` such
that for all sufficiently large radii `r : ℝ`, `f_A(r) ≤ C * √(r * log r)`. -/
theorem beck_1987_upper_bound :
    ∃ (A : Set Plane) (C : ℝ),
      IsLocallyFinitePointSet A ∧ 0 < C ∧
        ∀ᶠ r : ℝ in atTop,
          circleDiscrepancy A r ≤ ENNReal.ofReal (C * Real.sqrt (r * Real.log r)) := by
  sorry

/-- **Beck (1987, Theorem 2B) Global Point-Set `√(r log r)` Upper Bound (Explicit `Set.ncard` Form):**
Direct `ℝ`-valued `Set.ncard` formulation with explicit global-set quantifier scope
`∃ A C, A.Infinite ∧ LocallyFinite A ∧ 0 < C ∧ ∀ᶠ r in atTop, ∀ x : ℝ², ||A ∩ B(x, r)| - π r²| ≤ C √(r log r)`. -/
theorem beck_1987_upper_bound_explicit :
    ∃ (A : Set Plane) (C : ℝ),
      A.Infinite ∧
      (∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite) ∧
      0 < C ∧
      ∀ᶠ r : ℝ in atTop,
        ∀ x : Plane,
          |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| ≤
            C * Real.sqrt (r * Real.log r) := by
  sorry

/-- **`JSP-000822` / Erdős Problem #989 Complete Two-Sided Resolution:**
Combines Beck's (1987) universal `R^(1/4)` running-radius lower bound across all planar point sets
with Beck's global infinite locally-finite planar point set achieving `f_A(r) ≤ C * √(r * log r)`
uniformly over all disk centers for all sufficiently large radii `r`. -/
theorem jsp_000822_erdos_989_two_sided :
    (∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane,
        ∀ᶠ R : ℝ in atTop,
          ENNReal.ofReal (c * R ^ ((1 : ℝ) / 4)) ≤
            ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r) ∧
    (∃ (A : Set Plane) (C : ℝ),
      A.Infinite ∧
      (∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite) ∧
      0 < C ∧
      ∀ᶠ r : ℝ in atTop,
        ∀ x : Plane,
          |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| ≤
            C * Real.sqrt (r * Real.log r)) := by
  sorry

end Erdos989Challenge
