module

public import Erdos989.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Milestone A Reductions & Fixed-Scale Integrality Lower Bound (`Erdos989.LowerReduction`)

Implements Steps A1, A3, and the final `ℝ → ℝ≥0∞` reduction of the universal lower-bound blueprint
for Erdős Problem #989 (`JSP-000822`, Beck 1987 Theorem 2A):

1. `DiskFinite A`: local finiteness of all closed-disk intersections `A ∩ closedBall x r` (without
   requiring `A.Infinite`, since `beck_1987_lower_bound` quantifies over arbitrary `A : Set Plane`).
2. `runningSup_eq_top_eventually`: whenever `¬ DiskFinite A`, enlarging a witness disk radius to
   `max 1 r₀ > 0` forces `(⨆ r ∈ Set.Ioc 0 R, circleDiscrepancy A r) = ⊤` for all `R ≥ max 1 r₀`.
3. `natCast_sub_pi_div_sixteen_abs_ge` and `diskDiscrepancyAt_quarter_ge`: at fixed radius
   `a = 1 / 4` (area `π / 16 ∈ (0, 1/4)`), integrality of `#(A ∩ B(x, 1/4)) ∈ ℕ` forces
   `|(k : ℝ) - π / 16| ≥ π / 16` uniformly at *every* center `x ∈ ℝ²` and for *every* set `A`
   (empty, finite, clustered, or infinite).
4. `beck_1987_lower_bound_of_diskFinite`: reduces `beck_1987_lower_bound` strictly to `DiskFinite`
   point sets with finite real-valued `Set.ncard` witnesses.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace Erdos989

/-- Every closed disk in `ℝ²` meets `A` in finitely many points (does not require `A.Infinite`). -/
def DiskFinite (A : Set Plane) : Prop :=
  ∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite

lemma diskDiscrepancyAt_of_infinite {A : Set Plane} {x : Plane} {r : ℝ}
    (hinf : (A ∩ Metric.closedBall x r).Infinite) :
    diskDiscrepancyAt A x r = ⊤ := by
  have hnotfin : ¬ (A ∩ Metric.closedBall x r).Finite := hinf
  simp [diskDiscrepancyAt, hnotfin]

lemma circleDiscrepancy_eq_top_of_infinite {A : Set Plane} {x : Plane} {r : ℝ}
    (hinf : (A ∩ Metric.closedBall x r).Infinite) :
    circleDiscrepancy A r = ⊤ := by
  rw [eq_top_iff]
  calc
    (⊤ : ℝ≥0∞) = diskDiscrepancyAt A x r := (diskDiscrepancyAt_of_infinite hinf).symm
    _ ≤ circleDiscrepancy A r := le_iSup (fun y : Plane => diskDiscrepancyAt A y r) x

/-- If `¬ DiskFinite A`, the running-radius supremum `⨆ r ∈ (0, R], circleDiscrepancy A r`
is identically `⊤` for all sufficiently large `R`. -/
theorem runningSup_eq_top_eventually {A : Set Plane} (hnot : ¬ DiskFinite A) :
    ∀ᶠ R : ℝ in atTop,
      (⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r) = ⊤ := by
  unfold DiskFinite at hnot
  push Not at hnot
  rcases hnot with ⟨x₀, r₀, hinf₀⟩
  let r₁ : ℝ := max 1 r₀
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 r₀)
  have hsub : A ∩ Metric.closedBall x₀ r₀ ⊆ A ∩ Metric.closedBall x₀ r₁ :=
    Set.inter_subset_inter_right A (Metric.closedBall_subset_closedBall (le_max_right 1 r₀))
  have hinf₁ : (A ∩ Metric.closedBall x₀ r₁).Infinite := hinf₀.mono hsub
  have htop₁ : circleDiscrepancy A r₁ = ⊤ := circleDiscrepancy_eq_top_of_infinite hinf₁
  rw [Filter.eventually_atTop]
  refine ⟨r₁, fun R hR => ?_⟩
  rw [eq_top_iff, ← htop₁]
  exact le_iSup₂_of_le r₁ ⟨hr₁_pos, hR⟩ le_rfl

/-- Fixed-scale integrality gap at radius `a = 1 / 4` (disk area `m = π / 16 < 1 / 4 < 1 / 2`):
for every natural number `k : ℕ`, `|(k : ℝ) - π / 16| ≥ π / 16`. -/
lemma natCast_sub_pi_div_sixteen_abs_ge (k : ℕ) :
    Real.pi / 16 ≤ |(k : ℝ) - Real.pi / 16| := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_sub, abs_neg]
    rw [abs_of_pos (by linarith)]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnonneg : 0 ≤ (k : ℝ) - Real.pi / 16 := by linarith
    rw [abs_of_nonneg hnonneg]
    linarith

/-- Pointwise fixed-radius discrepancy lower bound: at radius `r = 1 / 4`, *every* planar set `A`
and *every* center `x : Plane` has disk discrepancy at least `π / 16`. -/
theorem diskDiscrepancyAt_quarter_ge (A : Set Plane) (x : Plane) :
    ENNReal.ofReal (Real.pi / 16) ≤ diskDiscrepancyAt A x (1 / 4) := by
  by_cases hfin : (A ∩ Metric.closedBall x (1 / 4)).Finite
  · rw [diskDiscrepancyAt_of_finite hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    have harea : Real.pi * ((1 : ℝ) / 4) ^ 2 = Real.pi / 16 := by ring
    rw [harea]
    exact natCast_sub_pi_div_sixteen_abs_ge (A ∩ Metric.closedBall x (1 / 4)).ncard
  · rw [diskDiscrepancyAt_of_infinite hfin]
    exact le_top

theorem circleDiscrepancy_quarter_ge (A : Set Plane) :
    ENNReal.ofReal (Real.pi / 16) ≤ circleDiscrepancy A (1 / 4) :=
  le_trans (diskDiscrepancyAt_quarter_ge A 0)
    (le_iSup (fun x : Plane => diskDiscrepancyAt A x (1 / 4)) 0)

/-- Reduces `beck_1987_lower_bound` strictly to `DiskFinite` planar sets with explicit real-valued
`Set.ncard` discrepancy witnesses. -/
theorem beck_1987_lower_bound_of_diskFinite
    (hfin_case :
      ∃ c : ℝ, 0 < c ∧
        ∀ A : Set Plane, DiskFinite A →
          ∀ᶠ R : ℝ in atTop,
            ∃ r ∈ Set.Ioc (0 : ℝ) R, ∃ x : Plane,
              c * R ^ ((1 : ℝ) / 4) ≤
                |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2|) :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane,
        ∀ᶠ R : ℝ in atTop,
          ENNReal.ofReal (c * R ^ ((1 : ℝ) / 4)) ≤
            ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r := by
  rcases hfin_case with ⟨c, hc, hmain⟩
  refine ⟨c, hc, fun A => ?_⟩
  by_cases hA : DiskFinite A
  · refine (hmain A hA).mono fun R hR => ?_
    rcases hR with ⟨r, hrIoc, x, hxbd⟩
    calc
      ENNReal.ofReal (c * R ^ ((1 : ℝ) / 4))
          ≤ ENNReal.ofReal |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| :=
        ENNReal.ofReal_le_ofReal hxbd
      _ = diskDiscrepancyAt A x r := (diskDiscrepancyAt_of_finite (hA x r)).symm
      _ ≤ circleDiscrepancy A r := le_iSup (fun y : Plane => diskDiscrepancyAt A y r) x
      _ ≤ ⨆ s ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A s := le_iSup₂_of_le r hrIoc le_rfl
  · refine (runningSup_eq_top_eventually hA).mono fun R htop => ?_
    rw [htop]
    exact le_top

end Erdos989
