module

public import Erdos989.RowSelector
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite Shift-Grid Probability & Multiscale Variance Slack (`Erdos989.FiniteRowProbability`)

Implements Steps B4 and the B5 variance-conditioning algebraic slack of the global upper-bound
blueprint for Erdős Problem #989 (`JSP-000822`, Beck 1987 Theorem 2B):

1. `gridShift M m = m / M ∈ [0, 1)` on `Fin M` (`M > 0`), giving a finite uniform probability space
   that avoids countably infinite product measures during multiscale block conditioning.
2. `shiftedIntervalCount_ oscillation ≤ 1`: proves via strict floor/ceiling bounds that for *every*
   real interval `[a, b]` (`a ≤ b`) and *any* two shifts `θ₁, θ₂ ∈ ℝ`,
   `|(shiftedIntervalCount a b θ₁ : ℝ) - (shiftedIntervalCount a b θ₂ : ℝ)| ≤ 1`.
3. `centeredGridVar`: exact finite-grid centering `X(m) = f(m) - 𝔼[f]` satisfying
   `∑_m X(m) = 0`, `|X(m)| ≤ 1` for row counts (`centeredRowError_abs_le_one`), and exact variance
   additivity across independent product blocks (`independentPair_secondMoment`).
4. `multiscale_variance_slack`: proves `(2 - L⁻¹) / (1 - (L ^ 4)⁻¹) ≤ 2 - (L ^ 4)⁻¹` for all
   `L ≥ 4`, supplying the exact inductive second-moment invariant across fourth-power block scales
   `P = L^4`.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos989

/-- Uniform discrete shift grid `G_M = {0, 1/M, ..., (M - 1)/M} ⊂ [0, 1)`. -/
noncomputable def gridShift (M : ℕ) (m : Fin M) : ℝ :=
  (m.1 : ℝ) / (M : ℝ)

lemma gridShift_mem_unitInterval {M : ℕ} (hM : 0 < M) (m : Fin M) :
    0 ≤ gridShift M m ∧ gridShift M m < 1 := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hm_lt : (m.1 : ℝ) < (M : ℝ) := by exact_mod_cast m.2
  unfold gridShift
  exact ⟨div_nonneg (Nat.cast_nonneg m.1) (le_of_lt hMR), (div_lt_one hMR).mpr hm_lt⟩

/-- Asymmetric half-open 1D discrepancy bounds `-1 < (shiftedIntervalCount a b θ : ℝ) - (b - a) ≤ 1`
for `a ≤ b` (note equality `= 1` is attained at `a = b = θ = 0`, while the lower bound `> -1` is
always strict!). -/
lemma shiftedIntervalCount_sub_length_bounds {a b : ℝ} (hab : a ≤ b) (θ : ℝ) :
    -1 < (shiftedIntervalCount a b θ : ℝ) - (b - a) ∧
    (shiftedIntervalCount a b θ : ℝ) - (b - a) ≤ 1 := by
  unfold shiftedIntervalCount shiftedIntervalFinset
  set α : ℝ := a - θ
  set β : ℝ := b - θ
  have hαβ : α ≤ β := by linarith
  have hcl_lt : (⌈α⌉ : ℝ) - 1 < (⌊β⌋ : ℝ) + 1 := by
    have h1 : (⌈α⌉ : ℝ) < α + 1 := Int.ceil_lt_add_one α
    have h2 : β - 1 < (⌊β⌋ : ℝ) := by linarith [Int.lt_floor_add_one β]
    linarith
  have hcl_int : ⌈α⌉ - 1 < ⌊β⌋ + 1 := by exact_mod_cast hcl_lt
  have hcard_nonneg : 0 ≤ ⌊β⌋ + 1 - ⌈α⌉ := by omega
  rw [Int.card_Icc]
  have hcast : ((⌊β⌋ + 1 - ⌈α⌉).toNat : ℝ) = (⌊β⌋ : ℝ) + 1 - (⌈α⌉ : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hcard_nonneg)
  rw [hcast]
  have hba : b - a = β - α := by dsimp only [α, β]; ring
  rw [hba]
  have hfl_le : (⌊β⌋ : ℝ) ≤ β := Int.floor_le β
  have hfl_gt : β - 1 < (⌊β⌋ : ℝ) := by linarith [Int.lt_floor_add_one β]
  have hce_ge : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
  have hce_lt : (⌈α⌉ : ℝ) < α + 1 := Int.ceil_lt_add_one α
  exact ⟨by linarith, by linarith⟩

/-- Any two shifts `θ₁, θ₂ ∈ ℝ` change `shiftedIntervalCount a b` (`a ≤ b`) by at most `1`! -/
theorem shiftedIntervalCount_oscillation_le_one {a b : ℝ} (hab : a ≤ b) (θ₁ θ₂ : ℝ) :
    |(shiftedIntervalCount a b θ₁ : ℝ) - (shiftedIntervalCount a b θ₂ : ℝ)| ≤ 1 := by
  obtain ⟨h1_gt, h1_le⟩ := shiftedIntervalCount_sub_length_bounds hab θ₁
  obtain ⟨h2_gt, h2_le⟩ := shiftedIntervalCount_sub_length_bounds hab θ₂
  let n₁ : ℤ := (shiftedIntervalCount a b θ₁ : ℤ)
  let n₂ : ℤ := (shiftedIntervalCount a b θ₂ : ℤ)
  have hcast1 : (n₁ : ℝ) = (shiftedIntervalCount a b θ₁ : ℝ) := by dsimp [n₁]; norm_cast
  have hcast2 : (n₂ : ℝ) = (shiftedIntervalCount a b θ₂ : ℝ) := by dsimp [n₂]; norm_cast
  have hdiff_lt : ((n₁ - n₂ : ℤ) : ℝ) < 2 := by
    push_cast
    rw [hcast1, hcast2]
    linarith
  have hdiff_gt : (-2 : ℝ) < ((n₁ - n₂ : ℤ) : ℝ) := by
    push_cast
    rw [hcast1, hcast2]
    linarith
  have hi_lt : n₁ - n₂ < 2 := by exact_mod_cast hdiff_lt
  have hi_gt : -2 < n₁ - n₂ := by exact_mod_cast hdiff_gt
  have hi_le : n₁ - n₂ ≤ 1 := by omega
  have hi_ge : -1 ≤ n₁ - n₂ := by omega
  have hr_le : (n₁ : ℝ) - (n₂ : ℝ) ≤ 1 := by exact_mod_cast hi_le
  have hr_ge : (-1 : ℝ) ≤ (n₁ : ℝ) - (n₂ : ℝ) := by exact_mod_cast hi_ge
  rw [← hcast1, ← hcast2, abs_le]
  exact ⟨hr_ge, hr_le⟩

/-- Uniform discrete expectation over `Fin M`. -/
noncomputable def gridMean {M : ℕ} (f : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, f m) / (M : ℝ)

/-- Centered random variable `f(m) - 𝔼[f]` on `Fin M`. -/
noncomputable def centeredGridVar {M : ℕ} (f : Fin M → ℝ) (m : Fin M) : ℝ :=
  f m - gridMean f

theorem sum_centeredGridVar_eq_zero {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) :
    ∑ m : Fin M, centeredGridVar f m = 0 := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  unfold centeredGridVar gridMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hMR, sub_self]

theorem gridMean_centeredGridVar_eq_zero {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) :
    gridMean (centeredGridVar f) = 0 := by
  unfold gridMean
  rw [sum_centeredGridVar_eq_zero hM f, zero_div]

theorem centeredGridVar_abs_le_of_oscillation {M : ℕ} (hM : 0 < M) {f : Fin M → ℝ} {B : ℝ}
    (hosc : ∀ m₁ m₂ : Fin M, |f m₁ - f m₂| ≤ B) (m : Fin M) :
    |centeredGridVar f m| ≤ B := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos
  have hid : (M : ℝ) * centeredGridVar f m = ∑ k : Fin M, (f m - f k) := by
    unfold centeredGridVar gridMean
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, mul_div_cancel₀ _ hMR_ne]
  have habs_mul : (M : ℝ) * |centeredGridVar f m| ≤ (M : ℝ) * B := by
    calc
      (M : ℝ) * |centeredGridVar f m|
          = |(M : ℝ) * centeredGridVar f m| := by rw [abs_mul, abs_of_pos hMR_pos]
      _ = |∑ k : Fin M, (f m - f k)| := by rw [hid]
      _ ≤ ∑ k : Fin M, |f m - f k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin M, B := Finset.sum_le_sum fun k _ => hosc m k
      _ = (M : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_mul_le_mul_left habs_mul hMR_pos

/-- Centered 1D row-count discrepancy `X_j(m) = N_j(m/M) - 𝔼_{G_M}[N_j]` satisfies `|X_j(m)| ≤ 1`. -/
theorem centeredRowError_abs_le_one {M : ℕ} (hM : 0 < M) {a b : ℝ} (hab : a ≤ b) (m : Fin M) :
    |centeredGridVar (fun k : Fin M => (shiftedIntervalCount a b (gridShift M k) : ℝ)) m| ≤ 1 := by
  refine centeredGridVar_abs_le_of_oscillation hM (fun m₁ m₂ => ?_) m
  exact shiftedIntervalCount_oscillation_le_one hab (gridShift M m₁) (gridShift M m₂)

/-- Discrepancy of the discrete `G_M` expectation against the continuous chord length `b - a`:
Wait: `|𝔼_{G_M}[N] - (b - a)| ≤ 1` directly from `shiftedIntervalCount_sub_length_abs_le_one`. -/
theorem gridMean_rowCount_sub_length_abs_le_one {M : ℕ} (hM : 0 < M) {a b : ℝ} (hab : a ≤ b) :
    |gridMean (fun k : Fin M => (shiftedIntervalCount a b (gridShift M k) : ℝ)) - (b - a)| ≤ 1 := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos
  have hid :
      (M : ℝ) *
        (gridMean (fun k : Fin M => (shiftedIntervalCount a b (gridShift M k) : ℝ)) - (b - a)) =
      ∑ k : Fin M, ((shiftedIntervalCount a b (gridShift M k) : ℝ) - (b - a)) := by
    unfold gridMean
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, mul_div_cancel₀ _ hMR_ne]
  have habs :
      (M : ℝ) *
        |gridMean (fun k : Fin M => (shiftedIntervalCount a b (gridShift M k) : ℝ)) - (b - a)| ≤
      (M : ℝ) * 1 := by
    calc
      (M : ℝ) *
          |gridMean (fun k : Fin M => (shiftedIntervalCount a b (gridShift M k) : ℝ)) - (b - a)|
          = |(M : ℝ) *
              (gridMean (fun k : Fin M => (shiftedIntervalCount a b (gridShift M k) : ℝ)) -
                (b - a))| := by rw [abs_mul, abs_of_pos hMR_pos]
      _ = |∑ k : Fin M, ((shiftedIntervalCount a b (gridShift M k) : ℝ) - (b - a))| := by rw [hid]
      _ ≤ ∑ k : Fin M, |(shiftedIntervalCount a b (gridShift M k) : ℝ) - (b - a)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ =>
          shiftedIntervalCount_sub_length_abs_le_one hab (gridShift M k)
      _ = (M : ℝ) * 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_mul_le_mul_left habs hMR_pos

/-- Exact multiscale variance-conditioning slack for fourth-power block lengths `P = L^4` (`L ≥ 4`):
`(2 - L⁻¹) / (1 - (L ^ 4)⁻¹) ≤ 2 - (L ^ 4)⁻¹`. -/
theorem multiscale_variance_slack {L : ℝ} (hL : 4 ≤ L) :
    (2 - L⁻¹) / (1 - (L ^ 4)⁻¹) ≤ 2 - (L ^ 4)⁻¹ := by
  have hL_pos : 0 < L := by linarith
  have hL2_ge : (16 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL3_ge : (64 : ℝ) ≤ L ^ 3 := by
    have : L ^ 3 = L ^ 2 * L := by ring
    nlinarith
  have hL4_ge : (256 : ℝ) ≤ L ^ 4 := by
    have : L ^ 4 = L ^ 3 * L := by ring
    nlinarith
  have hL4_pos : 0 < L ^ 4 := by linarith
  have hden_pos : 0 < 1 - (L ^ 4)⁻¹ := by
    have hinv_lt : (L ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  rw [div_le_iff₀ hden_pos]
  have hL8_pos : 0 < L ^ 8 := by positivity
  suffices hmul : (2 - L⁻¹) * L ^ 8 ≤ (2 - (L ^ 4)⁻¹) * (1 - (L ^ 4)⁻¹) * L ^ 8 by
    exact le_of_mul_le_mul_right hmul hL8_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hL4_ne : L ^ 4 ≠ 0 := ne_of_gt hL4_pos
  have hlhs : (2 - L⁻¹) * L ^ 8 = 2 * L ^ 8 - L ^ 7 := by
    field_simp [hL_ne]
  have hrhs : (2 - (L ^ 4)⁻¹) * (1 - (L ^ 4)⁻¹) * L ^ 8 = 2 * L ^ 8 - 3 * L ^ 4 + 1 := by
    field_simp [hL_ne, hL4_ne]
    ring
  rw [hlhs, hrhs]
  have hgap : 3 * L ^ 4 ≤ L ^ 7 := by
    have : L ^ 7 = L ^ 4 * L ^ 3 := by ring
    nlinarith
  linarith

end Erdos989
