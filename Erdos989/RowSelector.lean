module

public import Erdos989.UnitCellPartition

/-!
# Horizontally Shifted Lattice-Row Selectors & Chord Slicing (`Erdos989.RowSelector`)

Implements Steps B1 and B2 of the global upper-bound blueprint for Erdős Problem #989
(`JSP-000822`, Beck 1987 Theorem 2B):

1. `planePt` and `rowSelector u p = (p.1 + u p.2, p.2)`: defines horizontally shifted integer rows
   `A_u = {(i + u_j, j) : (i, j) ∈ ℤ²}` for any shift sequence `u : ℤ → [0, 1)`.
2. `rowSelector_isUnitCellSelector` & `rowSelector_isLocallyFinitePointSet`: connects directly to
   `Erdos989.UnitCellPartition`, discharging `A_u.Infinite` and local finiteness of all disk
   intersections `A_u ∩ closedBall x r` with zero duplication.
3. `halfChord`, `chordLen`, and `rowSelector_mem_closedBall_iff`: exact horizontal chord
   characterization `(i + u_j, j) ∈ closedBall x r ↔ 0 ≤ r ∧ (j - x₁)² ≤ r² ∧ |i + u_j - x₀| ≤ h_j`.
4. `shiftedIntervalCount`, `shiftedIntervalCount_sub_length_abs_le_one`, and
   `shiftedIntervalCount_add_int`: exact 1D row count `#{i ∈ ℤ : a ≤ i + θ ≤ b}` via integer
   intervals `Finset.Icc ⌈a - θ⌉ ⌊b - θ⌋`, proving uniform discrepancy `≤ 1` and exact horizontal
   integer-shift invariance.
-/

@[expose] public section

namespace Erdos989

/-- Explicit constructor `(x₀, x₁) ∈ Plane = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePt (x₀ x₁ : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]

@[simp]
lemma planePt_apply_zero (x₀ x₁ : ℝ) : planePt x₀ x₁ 0 = x₀ := rfl

@[simp]
lemma planePt_apply_one (x₀ x₁ : ℝ) : planePt x₀ x₁ 1 = x₁ := rfl

/-- Horizontally shifted lattice-row selector `p = (i, j) ↦ (i + u_j, j) ∈ ℝ²`. -/
noncomputable def rowSelector (u : ℤ → ℝ) (p : ℤ × ℤ) : Plane :=
  planePt ((p.1 : ℝ) + u p.2) (p.2 : ℝ)

@[simp]
lemma rowSelector_apply_zero (u : ℤ → ℝ) (p : ℤ × ℤ) :
    rowSelector u p 0 = (p.1 : ℝ) + u p.2 := rfl

@[simp]
lemma rowSelector_apply_one (u : ℤ → ℝ) (p : ℤ × ℤ) :
    rowSelector u p 1 = (p.2 : ℝ) := rfl

/-- For any shift sequence `u : ℤ → [0, 1)`, `rowSelector u` selects a point inside `unitCell p`
for every `p ∈ ℤ²`. -/
lemma rowSelector_isUnitCellSelector {u : ℤ → ℝ}
    (hu : ∀ j : ℤ, 0 ≤ u j ∧ u j < 1) :
    IsUnitCellSelector (rowSelector u) := by
  intro p
  obtain ⟨hu0, hu1⟩ := hu p.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- Every `[0, 1)`-shifted row configuration `Set.range (rowSelector u)` is automatically an
infinite locally-finite planar point set (`IsLocallyFinitePointSet`). -/
theorem rowSelector_isLocallyFinitePointSet {u : ℤ → ℝ}
    (hu : ∀ j : ℤ, 0 ≤ u j ∧ u j < 1) :
    IsLocallyFinitePointSet (Set.range (rowSelector u)) :=
  (rowSelector_isUnitCellSelector hu).isLocallyFinitePointSet_range

/-- Horizontal half-chord `√(max 0 (r² - (j - y)²))` of a disk centered at height `y` on row `j`. -/
noncomputable def halfChord (y r : ℝ) (j : ℤ) : ℝ :=
  Real.sqrt (max 0 (r ^ 2 - ((j : ℝ) - y) ^ 2))

/-- Full horizontal chord length `2 * halfChord y r j` on row `j`. -/
noncomputable def chordLen (y r : ℝ) (j : ℤ) : ℝ :=
  2 * halfChord y r j

lemma halfChord_nonneg (y r : ℝ) (j : ℤ) : 0 ≤ halfChord y r j :=
  Real.sqrt_nonneg _

lemma halfChord_eq_zero_of_outside {y r : ℝ} {j : ℤ}
    (hout : r ^ 2 ≤ ((j : ℝ) - y) ^ 2) :
    halfChord y r j = 0 := by
  unfold halfChord
  rw [max_eq_left (by linarith), Real.sqrt_zero]

/-- Exact characterization of disk membership for a shifted-row point `(i + u_j, j)`. -/
theorem rowSelector_mem_closedBall_iff (u : ℤ → ℝ) (x : Plane) (r : ℝ) (p : ℤ × ℤ) :
    rowSelector u p ∈ Metric.closedBall x r ↔
      0 ≤ r ∧
      ((p.2 : ℝ) - x 1) ^ 2 ≤ r ^ 2 ∧
      |(p.1 : ℝ) + u p.2 - x 0| ≤ halfChord (x 1) r p.2 := by
  rw [Metric.mem_closedBall]
  set dx : ℝ := (p.1 : ℝ) + u p.2 - x 0
  set dy : ℝ := (p.2 : ℝ) - x 1
  have hdist_sq : dist (rowSelector u p) x = Real.sqrt (dx ^ 2 + dy ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs, dx, dy]
  rw [hdist_sq]
  constructor
  · intro hle
    have hr0 : 0 ≤ r := le_trans (Real.sqrt_nonneg _) hle
    have hsum_le : dx ^ 2 + dy ^ 2 ≤ r ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    have hdy_le : dy ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg dx]
    have hdx_le : dx ^ 2 ≤ r ^ 2 - dy ^ 2 := by linarith
    refine ⟨hr0, hdy_le, ?_⟩
    unfold halfChord
    rw [max_eq_right (by linarith), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdx_le
  · rintro ⟨hr0, hdy_le, hdx_abs⟩
    unfold halfChord at hdx_abs
    rw [max_eq_right (by linarith)] at hdx_abs
    have hdx_sq : dx ^ 2 ≤ r ^ 2 - dy ^ 2 := by
      have hmul := mul_self_le_mul_self (abs_nonneg dx) hdx_abs
      rwa [← sq, sq_abs, Real.mul_self_sqrt (by linarith)] at hmul
    have hsum_le : dx ^ 2 + dy ^ 2 ≤ r ^ 2 := by linarith
    rw [← Real.sqrt_sq hr0]
    exact Real.sqrt_le_sqrt hsum_le

/-- Finite integer set `{i ∈ ℤ : a ≤ i + θ ≤ b}` represented as `Finset.Icc ⌈a - θ⌉ ⌊b - θ⌋`. -/
noncomputable def shiftedIntervalFinset (a b θ : ℝ) : Finset ℤ :=
  Finset.Icc ⌈a - θ⌉ ⌊b - θ⌋

/-- Exact count of shifted lattice points `i + θ ∈ [a, b]`. -/
noncomputable def shiftedIntervalCount (a b θ : ℝ) : ℕ :=
  (shiftedIntervalFinset a b θ).card

lemma mem_shiftedIntervalFinset_iff (a b θ : ℝ) (i : ℤ) :
    i ∈ shiftedIntervalFinset a b θ ↔ a ≤ (i : ℝ) + θ ∧ (i : ℝ) + θ ≤ b := by
  simp only [shiftedIntervalFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Uniform 1D discrepancy bound: for every interval `[a, b]` (`a ≤ b`) and shift `θ ∈ ℝ`,
`|(shiftedIntervalCount a b θ : ℝ) - (b - a)| ≤ 1`. -/
theorem shiftedIntervalCount_sub_length_abs_le_one {a b : ℝ} (hab : a ≤ b) (θ : ℝ) :
    |(shiftedIntervalCount a b θ : ℝ) - (b - a)| ≤ 1 := by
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
  rw [hba, abs_le]
  have hfl_le : (⌊β⌋ : ℝ) ≤ β := Int.floor_le β
  have hfl_gt : β - 1 < (⌊β⌋ : ℝ) := by linarith [Int.lt_floor_add_one β]
  have hce_ge : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
  have hce_lt : (⌈α⌉ : ℝ) < α + 1 := Int.ceil_lt_add_one α
  exact ⟨by linarith, by linarith⟩

/-- Horizontal integer translation of `[a, b]` by `k ∈ ℤ` leaves the shifted lattice count invariant. -/
theorem shiftedIntervalCount_add_int (a b θ : ℝ) (k : ℤ) :
    shiftedIntervalCount (a + (k : ℝ)) (b + (k : ℝ)) θ = shiftedIntervalCount a b θ := by
  unfold shiftedIntervalCount shiftedIntervalFinset
  have ha : a + (k : ℝ) - θ = (a - θ) + (k : ℝ) := by ring
  have hb : b + (k : ℝ) - θ = (b - θ) + (k : ℝ) := by ring
  rw [ha, hb, Int.ceil_add_intCast, Int.floor_add_intCast, Int.card_Icc, Int.card_Icc]
  congr 1
  ring

end Erdos989
