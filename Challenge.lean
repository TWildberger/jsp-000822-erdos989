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
1. **Sharp Universal `√R` Lower Bound (Theorem 2A):** There exists an absolute constant $c > 0$ such
   that for *every* infinite discrete subset $A \subset \mathbb{R}^2$ and *every* $R \ge 1$,
   $\sup_{0 < r \le R} f_A(r) > c \sqrt{R}$ (and in `ℝ≥0∞` for arbitrary $A \subseteq \mathbb{R}^2$,
   hence $f_A(r)$ is unbounded for every $A$).
2. **Global Infinite Point-Set $\sqrt{r \log r}$ Upper Bound (Theorem 2B):** There exists a *single
   global* infinite locally-finite point set $A \subset \mathbb{R}^2$ and a constant $C > 0$ such
   that for all sufficiently large radii $r$, $\sup_{0 < \rho \le r} f_A(\rho) < C \sqrt{r \log r}$
   uniformly over all disk centers $x \in \mathbb{R}^2$.

### Alignment with `google-deepmind/formal-conjectures` & Non-Vacuity Design Notes
- **Verbatim `FormalConjectures/ErdosProblems/989.lean` Theorems (`erdos_989`,
  `erdos_989.variants.lower`, `erdos_989.variants.upper`) + Global-Set Strengthening
  (`erdos_989.variants.upper_global`):** Exports direct stock-Mathlib counterparts of all three
  theorems in `FormalConjectures/ErdosProblems/989.lean` (including the sharp `c * √r` lower bound
  for all `r ≥ 1` and uniform `ρ ∈ (0, r]` upper bound), plus the strictly stronger global-set
  quantifier scope `∃ A C, IsInfiniteDiscrete A ∧ 0 < C ∧ ∀ᶠ r in atTop, ∀ ρ ∈ (0, r], ∀ x`.
- **`ℝ≥0∞`-Valued `circleDiscrepancy` (Zero `Real.sSup` / `Set.ncard` Junk-Value Collapse):**
  In Mathlib, `Set.ncard` evaluates to `0` on infinite sets and `sSup` on `ℝ` evaluates to `0` on
  sets not bounded above. Evaluating `diskDiscrepancyAt` in the complete linear lattice `ℝ≥0∞`
  (mapping infinite `A ∩ closedBall x r` to `⊤` and taking `⨆ x : Plane` in `ℝ≥0∞`) ensures `+∞`
  discrepancy is represented faithfully as `⊤ : ℝ≥0∞` rather than collapsing to `0 : ℝ`.

This challenge specification imports stock Mathlib exclusively (`0` project imports, `0` `sorry`s
in definitions).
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

/-- **`FormalConjectures/ErdosProblems/989.lean` (`erdos_989`) Main Question:**
For every infinite discrete set `A ⊆ ℝ²` and every `M : ℝ`, some closed disk of radius `r > 0`
has discrepancy strictly greater than `M`. -/
theorem erdos_989 :
    ∀ A : Set Plane, IsInfiniteDiscrete A → ∀ M : ℝ,
      ∃ r > (0 : ℝ), ∃ x : Plane, M < discrepancy A x r := by
  sorry

/-- **`FormalConjectures/ErdosProblems/989.lean` (`erdos_989.variants.lower`) Sharp `√r` Lower Bound
(Beck 1987, Theorem 2A):**
There exists `c > 0` such that for every infinite discrete set `A ⊆ ℝ²` and every `r ≥ 1`, there is
a closed disk of radius `ρ ∈ (0, r]` with discrepancy strictly greater than `c * √r`. -/
theorem erdos_989.variants.lower :
    ∃ c > (0 : ℝ), ∀ A : Set Plane, IsInfiniteDiscrete A → ∀ r ≥ (1 : ℝ),
      ∃ ρ ∈ Set.Ioc (0 : ℝ) r, ∃ x : Plane, c * Real.sqrt r < discrepancy A x ρ := by
  sorry

/-- **`FormalConjectures/ErdosProblems/989.lean` (`erdos_989.variants.upper`) Upper Bound
(Beck 1987, Theorem 2B):**
There exists `C : ℝ` such that for all sufficiently large `r`, there is an infinite discrete set
`A ⊆ ℝ²` for which every closed disk of radius `ρ ∈ (0, r]` has discrepancy `< C * √(r * log r)`. -/
theorem erdos_989.variants.upper :
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, ∃ A : Set Plane, IsInfiniteDiscrete A ∧
      ∀ ρ ∈ Set.Ioc (0 : ℝ) r, ∀ x : Plane,
        discrepancy A x ρ < C * Real.sqrt (r * Real.log r) := by
  sorry

/-- **Strengthened Global-Set Uniform Running-Radius Upper Bound (Beck 1987, Theorem 2B):**
Strengthens `erdos_989.variants.upper` by constructing a *single fixed global* infinite discrete
planar set `A ⊆ ℝ²` independent of `r`. -/
theorem erdos_989.variants.upper_global :
    ∃ (A : Set Plane) (C : ℝ),
      IsInfiniteDiscrete A ∧ 0 < C ∧
        ∀ᶠ r : ℝ in atTop,
          ∀ ρ ∈ Set.Ioc (0 : ℝ) r, ∀ x : Plane,
            discrepancy A x ρ < C * Real.sqrt (r * Real.log r) := by
  sorry

/-- **Erdős Problem #989, Part 1 (Universal Unboundedness of `f_A(r)` over Arbitrary `A ⊆ ℝ²`):**
For every planar subset `A ⊆ ℝ²`, `f_A(r)` is unbounded over `r > 0`. -/
theorem erdos_989_unbounded :
    ∀ A : Set Plane,
      ¬ ∃ M : ℝ, ∀ r : ℝ, 0 < r → circleDiscrepancy A r ≤ ENNReal.ofReal M := by
  sorry

/-- **Beck (1987, Theorem 2A) Sharp Universal `√R` Running-Radius Lower Bound (`ℝ≥0∞` Form):**
There exists an absolute constant `c > 0` such that for every planar subset `A ⊆ ℝ²` and all
sufficiently large `R : ℝ`, `sup_{r ∈ (0, R]} f_A(r) ≥ c * √R`. -/
theorem beck_1987_lower_bound_sqrt :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane,
        ∀ᶠ R : ℝ in atTop,
          ENNReal.ofReal (c * Real.sqrt R) ≤
            ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r := by
  sorry

/-- **Beck (1987, Theorem 2A) Universal `R^(1/4)` Running-Radius Lower Bound (`ℝ≥0∞` Corollary):**
Corollary of `beck_1987_lower_bound_sqrt` for `R ≥ 1`. -/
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
Direct `ℝ`-valued `Set.ncard` formulation with explicit global-set quantifier scope. -/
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

/-- **`JSP-000822` / Erdős Problem #989 Complete Sharp Two-Sided Scale Resolution:**
Combines Beck's (1987) sharp universal `c * √R` running-radius lower bound across all planar point
sets with Beck's global infinite locally-finite planar point set achieving
`f_A(r) ≤ C * √(r * log r)` uniformly over all disk centers for all sufficiently large radii `r`. -/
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
            C * Real.sqrt (r * Real.log r)) := by
  sorry

end Erdos989Challenge
