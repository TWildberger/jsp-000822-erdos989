module

public import Erdos989.ChordQuadrature
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Row-Sum Disk Decomposition & `O(√r)` Concave Secant Quadrature (`Erdos989.ChordAreaApprox`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Implements Step 1 of Milestone B (`JSP-000822` / Erdős Problem #989, Beck 1987 Theorem 2B):
1. `diskRowCount` and `ncard_range_rowSelector_inter_closedBall`: decomposes the exact lattice count
   `((Set.range (rowSelector u) ∩ Metric.closedBall x r).ncard : ℝ)` into horizontal 1D row counts,
   together with integer-periodicity, shift equivariance, and 2D triangle-inequality row monotonicity
   (`diskRowCount_le_of_ball_sandwich`).
2. `integral_chordProfile_eq_pi_mul_sq`: evaluates `∫ t in (y - r)..(y + r), chordProfile y r t = π r²`
   directly via the Fundamental Theorem of Calculus (`integral_eq_sub_of_hasDerivAt_of_le`).
3. `chordProfile_concave` & `abs_sum_chordLen_sub_pi_mul_sq_le`: zero-derivative secant/midpoint
   quadrature proving `|∑_{j ∈ [⌈y - r⌉, ⌊y + r⌋]} chordLen y r j - π r²| ≤ 20 √r` for all `r ≥ 2`.
-/

@[expose] public section

open Set intervalIntegral
open scoped BigOperators

namespace Erdos989

/-- Every horizontally shifted row map `rowSelector u` is unconditionally injective on `ℤ × ℤ`
(even without restricting `u j` to `[0, 1)`). -/
lemma rowSelector_injective (u : ℤ → ℝ) : Function.Injective (rowSelector u) := by
  intro p q hpq
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := by
    simpa [rowSelector] using congrArg (fun z : Plane => z 1) hpq
  have hp2 : p.2 = q.2 := by exact_mod_cast h1
  have h0 : (p.1 : ℝ) + u p.2 = (q.1 : ℝ) + u q.2 := by
    simpa [rowSelector] using congrArg (fun z : Plane => z 0) hpq
  rw [hp2] at h0
  have hp1_real : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
  have hp1 : p.1 = q.1 := by exact_mod_cast hp1_real
  exact Prod.ext hp1 hp2

/-- Active row-count contribution of row `j` to `closedBall (x₀, y) r` under shift `θ`:
zero outside `(j - y)² ≤ r²` so empty exterior rows never contribute boundary singleton hits. -/
noncomputable def diskRowCount (x₀ y r : ℝ) (j : ℤ) (θ : ℝ) : ℝ :=
  if ((j : ℝ) - y) ^ 2 ≤ r ^ 2 then
    (shiftedIntervalCount (x₀ - halfChord y r j) (x₀ + halfChord y r j) θ : ℝ)
  else
    0

lemma diskRowCount_nonneg (x₀ y r : ℝ) (j : ℤ) (θ : ℝ) :
    0 ≤ diskRowCount x₀ y r j θ := by
  unfold diskRowCount
  split_ifs
  · positivity
  · exact le_rfl

lemma mem_Icc_ceil_floor_iff_sq_le {y r : ℝ} (hr : 0 ≤ r) (j : ℤ) :
    j ∈ Finset.Icc ⌈y - r⌉ ⌊y + r⌋ ↔ ((j : ℝ) - y) ^ 2 ≤ r ^ 2 := by
  simp only [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  have habs : ((j : ℝ) - y) ^ 2 ≤ r ^ 2 ↔ |(j : ℝ) - y| ≤ r := by
    rw [← sq_abs ((j : ℝ) - y), ← sq_abs r]
    exact sq_le_sq.trans (by simp [abs_of_nonneg hr])
  rw [habs, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

lemma diskRowCount_add_int_x (x₀ y r : ℝ) (j : ℤ) (θ : ℝ) (n : ℤ) :
    diskRowCount (x₀ + (n : ℝ)) y r j θ = diskRowCount x₀ y r j θ := by
  unfold diskRowCount
  split_ifs with h
  · have ha : x₀ + (n : ℝ) - halfChord y r j = (x₀ - halfChord y r j) + (n : ℝ) := by ring
    have hb : x₀ + (n : ℝ) + halfChord y r j = (x₀ + halfChord y r j) + (n : ℝ) := by ring
    rw [ha, hb, shiftedIntervalCount_add_int]
  · rfl

lemma shiftedIntervalFinset_shift_theta (a b θ δ : ℝ) :
    shiftedIntervalFinset a b (θ + δ) = shiftedIntervalFinset (a - δ) (b - δ) θ := by
  unfold shiftedIntervalFinset
  have ha : a - (θ + δ) = a - δ - θ := by ring
  have hb : b - (θ + δ) = b - δ - θ := by ring
  rw [ha, hb]

lemma shiftedIntervalCount_shift_theta (a b θ δ : ℝ) :
    shiftedIntervalCount a b (θ + δ) = shiftedIntervalCount (a - δ) (b - δ) θ := by
  unfold shiftedIntervalCount
  rw [shiftedIntervalFinset_shift_theta]

lemma diskRowCount_shift_theta (x₀ y r : ℝ) (j : ℤ) (θ δ : ℝ) :
    diskRowCount x₀ y r j (θ + δ) = diskRowCount (x₀ - δ) y r j θ := by
  unfold diskRowCount
  split_ifs with h
  · have ha : x₀ - halfChord y r j - δ = (x₀ - δ) - halfChord y r j := by ring
    have hb : x₀ + halfChord y r j - δ = (x₀ - δ) + halfChord y r j := by ring
    rw [shiftedIntervalCount_shift_theta, ha, hb]
  · rfl

lemma diskRowCount_add_int_theta (x₀ y r : ℝ) (j : ℤ) (θ : ℝ) (n : ℤ) :
    diskRowCount x₀ y r j (θ + (n : ℝ)) = diskRowCount x₀ y r j θ := by
  rw [diskRowCount_shift_theta]
  have hx : x₀ - (n : ℝ) = x₀ + ((-n : ℤ) : ℝ) := by push_cast; ring
  rw [hx, diskRowCount_add_int_x]

lemma halfChord_shift_row (y r : ℝ) (c j : ℤ) :
    halfChord y r (c + j) = halfChord (y - (c : ℝ)) r j := by
  unfold halfChord
  have hdiff : ((c + j : ℤ) : ℝ) - y = (j : ℝ) - (y - (c : ℝ)) := by push_cast; ring
  rw [hdiff]

lemma chordLen_shift_row (y r : ℝ) (c j : ℤ) :
    chordLen y r (c + j) = chordLen (y - (c : ℝ)) r j := by
  unfold chordLen
  rw [halfChord_shift_row]

lemma diskRowCount_shift_row (x₀ y r : ℝ) (c j : ℤ) (θ : ℝ) :
    diskRowCount x₀ y r (c + j) θ = diskRowCount x₀ (y - (c : ℝ)) r j θ := by
  unfold diskRowCount
  have hdiff : ((c + j : ℤ) : ℝ) - y = (j : ℝ) - (y - (c : ℝ)) := by push_cast; ring
  rw [hdiff, halfChord_shift_row]

/-- Explicit finite lattice set `{(i, j) ∈ ℤ² : rowSelector u (i, j) ∈ closedBall x r}` for `0 ≤ r`. -/
noncomputable def diskLatticeFinset (u : ℤ → ℝ) (x : Plane) (r : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋).biUnion fun j =>
    (shiftedIntervalFinset (x 0 - halfChord (x 1) r j) (x 0 + halfChord (x 1) r j) (u j)).image
      fun i => (i, j)

lemma mem_diskLatticeFinset_iff (u : ℤ → ℝ) (x : Plane) {r : ℝ} (hr : 0 ≤ r) (p : ℤ × ℤ) :
    p ∈ diskLatticeFinset u x r ↔ rowSelector u p ∈ Metric.closedBall x r := by
  rw [rowSelector_mem_closedBall_iff]
  simp only [diskLatticeFinset, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, i, hi, rfl⟩
    rw [mem_Icc_ceil_floor_iff_sq_le hr] at hj
    rw [mem_shiftedIntervalFinset_iff] at hi
    refine ⟨hr, hj, abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩
  · rintro ⟨_, hj, hdx⟩
    refine ⟨p.2, (mem_Icc_ceil_floor_iff_sq_le hr p.2).mpr hj, p.1, ?_, Prod.mk.eta⟩
    rw [mem_shiftedIntervalFinset_iff]
    obtain ⟨h1, h2⟩ := abs_le.mp hdx
    exact ⟨by linarith, by linarith⟩

/-- Exact row-sum decomposition of `Set.range (rowSelector u) ∩ Metric.closedBall x r` (`0 ≤ r`). -/
theorem ncard_range_rowSelector_inter_closedBall_any (u : ℤ → ℝ) (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ((Set.range (rowSelector u) ∩ Metric.closedBall x r).ncard : ℝ) =
      ∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋,
        (shiftedIntervalCount
          (x 0 - halfChord (x 1) r j) (x 0 + halfChord (x 1) r j) (u j) : ℝ) := by
  classical
  have hset :
      Set.range (rowSelector u) ∩ Metric.closedBall x r =
        ↑((diskLatticeFinset u x r).image (rowSelector u)) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨p, rfl⟩, hb⟩
      exact ⟨p, (mem_diskLatticeFinset_iff u x hr p).mpr hb, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, (mem_diskLatticeFinset_iff u x hr p).mp hp⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (rowSelector_injective u)]
  unfold diskLatticeFinset
  rw [Finset.card_biUnion]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    rfl
  · intro j₁ _ j₂ _ hj_ne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨i₁, _, rfl⟩
    rcases hp₂ with ⟨i₂, _, heq⟩
    exact hj_ne (Prod.mk.inj heq).2.symm

/-- Exact row-sum decomposition specialized to `[0, 1)` unit-cell selectors (`hu`). -/
theorem ncard_range_rowSelector_inter_closedBall {u : ℤ → ℝ}
    (_hu : ∀ j : ℤ, 0 ≤ u j ∧ u j < 1) (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ((Set.range (rowSelector u) ∩ Metric.closedBall x r).ncard : ℝ) =
      ∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋,
        (shiftedIntervalCount
          (x 0 - halfChord (x 1) r j) (x 0 + halfChord (x 1) r j) (u j) : ℝ) :=
  ncard_range_rowSelector_inter_closedBall_any u x hr

/-- Extending the row sum to any finite superset `J ⊇ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋` via `diskRowCount`. -/
theorem ncard_range_rowSelector_eq_sum_diskRowCount_of_subset (u : ℤ → ℝ) (x : Plane)
    {r : ℝ} (hr : 0 ≤ r) {J : Finset ℤ} (hJ : Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋ ⊆ J) :
    ((Set.range (rowSelector u) ∩ Metric.closedBall x r).ncard : ℝ) =
      ∑ j ∈ J, diskRowCount (x 0) (x 1) r j (u j) := by
  rw [ncard_range_rowSelector_inter_closedBall_any u x hr]
  have hcongr :
      (∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋,
        (shiftedIntervalCount
          (x 0 - halfChord (x 1) r j) (x 0 + halfChord (x 1) r j) (u j) : ℝ)) =
        ∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋, diskRowCount (x 0) (x 1) r j (u j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsq := (mem_Icc_ceil_floor_iff_sq_le hr j).mp hj
    simp [diskRowCount, hsq]
  rw [hcongr]
  refine Finset.sum_subset hJ fun j _ hj_not => ?_
  rw [mem_Icc_ceil_floor_iff_sq_le hr] at hj_not
  simp [diskRowCount, hj_not]

theorem sum_chordLen_eq_of_subset (y : ℝ) {r : ℝ} (hr : 0 ≤ r) {J : Finset ℤ}
    (hJ : Finset.Icc ⌈y - r⌉ ⌊y + r⌋ ⊆ J) :
    (∑ j ∈ Finset.Icc ⌈y - r⌉ ⌊y + r⌋, chordLen y r j) = ∑ j ∈ J, chordLen y r j := by
  refine Finset.sum_subset hJ fun j _ hj_not => ?_
  rw [mem_Icc_ceil_floor_iff_sq_le hr] at hj_not
  unfold chordLen
  rw [halfChord_eq_zero_of_outside (le_of_not_ge hj_not), mul_zero]

/-- 2D Euclidean triangle-inequality row count sandwich under shift perturbation `η` and
center/radius approximation. -/
theorem diskRowCount_le_of_ball_sandwich {x₁ y₁ r₁ x₂ y₂ r₂ : ℝ} (j : ℤ) (θ η : ℝ)
    (hr₁ : 0 ≤ r₁) (_hr₂ : 0 ≤ r₂)
    (htri : |η| + dist (planePt x₁ y₁) (planePt x₂ y₂) + r₁ ≤ r₂) :
    diskRowCount x₁ y₁ r₁ j (θ + η) ≤ diskRowCount x₂ y₂ r₂ j θ := by
  unfold diskRowCount
  split_ifs with h₁ h₂
  · refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
    have hmem₁ : rowSelector (fun _ => θ + η) (i, j) ∈ Metric.closedBall (planePt x₁ y₁) r₁ := by
      rw [rowSelector_mem_closedBall_iff]
      rw [mem_shiftedIntervalFinset_iff] at hi
      refine ⟨hr₁, by simpa using h₁, abs_le.mpr ⟨by simpa using by linarith [hi.1],
        by simpa using by linarith [hi.2]⟩⟩
    have hd_pt :
        dist (rowSelector (fun _ => θ) (i, j)) (rowSelector (fun _ => θ + η) (i, j)) = |η| := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 :
          dist (rowSelector (fun _ => θ) (i, j) 0) (rowSelector (fun _ => θ + η) (i, j) 0) = |η| := by
        simp only [rowSelector_apply_zero, Real.dist_eq]
        have : (i : ℝ) + θ - ((i : ℝ) + (θ + η)) = -η := by ring
        rw [this, abs_neg]
      have h1 :
          dist (rowSelector (fun _ => θ) (i, j) 1) (rowSelector (fun _ => θ + η) (i, j) 1) = 0 := by
        simp
      rw [h0, h1]
      simp [Real.sqrt_sq_eq_abs]
    have hmem₂ : rowSelector (fun _ => θ) (i, j) ∈ Metric.closedBall (planePt x₂ y₂) r₂ := by
      rw [Metric.mem_closedBall] at hmem₁ ⊢
      calc
        dist (rowSelector (fun _ => θ) (i, j)) (planePt x₂ y₂)
            ≤ dist (rowSelector (fun _ => θ) (i, j)) (rowSelector (fun _ => θ + η) (i, j)) +
                dist (rowSelector (fun _ => θ + η) (i, j)) (planePt x₁ y₁) +
                dist (planePt x₁ y₁) (planePt x₂ y₂) :=
              dist_triangle4 _ _ _ _
        _ ≤ |η| + r₁ + dist (planePt x₁ y₁) (planePt x₂ y₂) := by
              rw [hd_pt]
              linarith
        _ ≤ r₂ := by linarith
    rw [rowSelector_mem_closedBall_iff] at hmem₂
    rw [mem_shiftedIntervalFinset_iff]
    obtain ⟨hl, hu⟩ := abs_le.mp hmem₂.2.2
    simp only [planePt_apply_zero, planePt_apply_one] at hl hu
    exact ⟨by linarith, by linarith⟩
  · by_cases hempty :
        shiftedIntervalFinset (x₁ - halfChord y₁ r₁ j) (x₁ + halfChord y₁ r₁ j) (θ + η) = ∅
    · simp [shiftedIntervalCount, hempty]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hmem₁ : rowSelector (fun _ => θ + η) (i, j) ∈ Metric.closedBall (planePt x₁ y₁) r₁ := by
        rw [rowSelector_mem_closedBall_iff]
        rw [mem_shiftedIntervalFinset_iff] at hi
        refine ⟨hr₁, by simpa using h₁, abs_le.mpr ⟨by simpa using by linarith [hi.1],
          by simpa using by linarith [hi.2]⟩⟩
      have hd_pt :
          dist (rowSelector (fun _ => θ) (i, j)) (rowSelector (fun _ => θ + η) (i, j)) = |η| := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        have h0 :
            dist (rowSelector (fun _ => θ) (i, j) 0) (rowSelector (fun _ => θ + η) (i, j) 0) = |η| := by
          simp only [rowSelector_apply_zero, Real.dist_eq]
          have : (i : ℝ) + θ - ((i : ℝ) + (θ + η)) = -η := by ring
          rw [this, abs_neg]
        have h1 :
            dist (rowSelector (fun _ => θ) (i, j) 1) (rowSelector (fun _ => θ + η) (i, j) 1) = 0 := by
          simp
        rw [h0, h1]
        simp [Real.sqrt_sq_eq_abs]
      have hmem₂ : rowSelector (fun _ => θ) (i, j) ∈ Metric.closedBall (planePt x₂ y₂) r₂ := by
        rw [Metric.mem_closedBall] at hmem₁ ⊢
        calc
          dist (rowSelector (fun _ => θ) (i, j)) (planePt x₂ y₂)
              ≤ dist (rowSelector (fun _ => θ) (i, j)) (rowSelector (fun _ => θ + η) (i, j)) +
                  dist (rowSelector (fun _ => θ + η) (i, j)) (planePt x₁ y₁) +
                  dist (planePt x₁ y₁) (planePt x₂ y₂) :=
                dist_triangle4 _ _ _ _
          _ ≤ |η| + r₁ + dist (planePt x₁ y₁) (planePt x₂ y₂) := by
                rw [hd_pt]
                linarith
          _ ≤ r₂ := by linarith
      rw [rowSelector_mem_closedBall_iff] at hmem₂
      exact False.elim (h₂ (by simpa using hmem₂.2.1))
  · positivity
  · exact le_rfl

lemma dist_planePt_le_add_abs (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planePt x₁ y₁) (planePt x₂ y₂) ≤ |x₁ - x₂| + |y₁ - y₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [planePt_apply_zero, planePt_apply_one, Real.dist_eq]
  have hnonneg : 0 ≤ |x₁ - x₂| + |y₁ - y₂| := by positivity
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  have hmul : 0 ≤ |x₁ - x₂| * |y₁ - y₂| := by positivity
  nlinarith [sq_abs (x₁ - x₂), sq_abs (y₁ - y₂)]

/-- Hölder-`1/2` perturbation bound for `chordLen`. -/
theorem abs_chordLen_sub_chordLen_le (y₁ r₁ y₂ r₂ : ℝ) (j : ℤ) :
    |chordLen y₁ r₁ j - chordLen y₂ r₂ j| ≤
      2 * Real.sqrt (|(r₁ ^ 2 - ((j : ℝ) - y₁) ^ 2) - (r₂ ^ 2 - ((j : ℝ) - y₂) ^ 2)|) := by
  unfold chordLen halfChord
  set X₁ : ℝ := r₁ ^ 2 - ((j : ℝ) - y₁) ^ 2
  set X₂ : ℝ := r₂ ^ 2 - ((j : ℝ) - y₂) ^ 2
  set A : ℝ := max 0 X₁
  set B : ℝ := max 0 X₂
  have hA : 0 ≤ A := le_max_left 0 X₁
  have hB : 0 ≤ B := le_max_left 0 X₂
  have hfactor : |2 * Real.sqrt A - 2 * Real.sqrt B| = 2 * |Real.sqrt A - Real.sqrt B| := by
    have : 2 * Real.sqrt A - 2 * Real.sqrt B = 2 * (Real.sqrt A - Real.sqrt B) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num)]
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsqrt_diff : |Real.sqrt A - Real.sqrt B| ≤ Real.sqrt (|A - B|) := by
    have hsq : (Real.sqrt A - Real.sqrt B) ^ 2 ≤ (Real.sqrt (|A - B|)) ^ 2 := by
      rw [Real.sq_sqrt (abs_nonneg (A - B))]
      rcases le_total A B with hAB | hBA
      · have hs : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt hAB
        have hprod : 0 ≤ Real.sqrt A * (Real.sqrt B - Real.sqrt A) :=
          mul_nonneg (Real.sqrt_nonneg A) (sub_nonneg.mpr hs)
        rw [abs_of_nonpos (sub_nonpos.mpr hAB)]
        nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
      · have hs : Real.sqrt B ≤ Real.sqrt A := Real.sqrt_le_sqrt hBA
        have hprod : 0 ≤ Real.sqrt B * (Real.sqrt A - Real.sqrt B) :=
          mul_nonneg (Real.sqrt_nonneg B) (sub_nonneg.mpr hs)
        rw [abs_of_nonneg (sub_nonneg.mpr hBA)]
        nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))
  refine le_trans hsqrt_diff (Real.sqrt_le_sqrt ?_)
  dsimp only [A, B]
  rw [abs_le]
  constructor
  · have hle : max 0 X₂ ≤ max 0 X₁ + |X₁ - X₂| :=
      max_le (add_nonneg (le_max_left 0 X₁) (abs_nonneg _))
        (by linarith [neg_abs_le (X₁ - X₂), le_max_right 0 X₁])
    linarith
  · have hle : max 0 X₁ ≤ max 0 X₂ + |X₁ - X₂| :=
      max_le (add_nonneg (le_max_left 0 X₂) (abs_nonneg _))
        (by linarith [le_abs_self (X₁ - X₂), le_max_right 0 X₂])
    linarith

private lemma hasDerivAt_sq_local {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x : ℝ => (g x) ^ 2) (2 * g t * g') t := by
  have hmul : HasDerivAt (fun x : ℝ => g x * g x) (g' * g t + g t * g') t := hg.fun_mul hg
  convert hmul using 1
  · ext x
    exact sq (g x)
  · ring

lemma continuous_chordProfile (y r : ℝ) : Continuous (chordProfile y r) := by
  unfold chordProfile
  fun_prop

/-- Exact area integral of the disk chord profile: `∫_{y - r}^{y + r} chordProfile y r t dt = π r²`. -/
theorem integral_chordProfile_eq_pi_mul_sq (y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in (y - r)..(y + r), chordProfile y r t) = Real.pi * r ^ 2 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · let F : ℝ → ℝ := fun t =>
      (t - y) * Real.sqrt (r ^ 2 - (t - y) ^ 2) + r ^ 2 * Real.arcsin ((t - y) / r)
    have hF_cont : Continuous F := by
      dsimp only [F]
      fun_prop
    have hderiv : ∀ t ∈ Ioo (y - r) (y + r), HasDerivAt F (chordProfile y r t) t := by
      intro t ⟨ht_lo, ht_hi⟩
      set d : ℝ := t - y
      have hd_lo : -r < d := by dsimp [d]; linarith
      have hd_hi : d < r := by dsimp [d]; linarith
      have hrad_pos : 0 < r ^ 2 - d ^ 2 := by nlinarith
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      set s : ℝ := Real.sqrt (r ^ 2 - d ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hd_deriv : HasDerivAt (fun u : ℝ => u - y) 1 t := (hasDerivAt_id t).sub_const y
      have hsq : HasDerivAt (fun u : ℝ => (u - y) ^ 2) (2 * d) t := by
        convert hasDerivAt_sq_local hd_deriv using 1
        dsimp [d]
        ring
      have hrad_deriv : HasDerivAt (fun u : ℝ => r ^ 2 - (u - y) ^ 2) (-(2 * d)) t := by
        convert (hasDerivAt_const t (r ^ 2)).fun_sub hsq using 1
        ring
      have hsqrt_deriv :
          HasDerivAt (fun u : ℝ => Real.sqrt (r ^ 2 - (u - y) ^ 2)) (-(2 * d) / (2 * s)) t :=
        hrad_deriv.sqrt (ne_of_gt hrad_pos)
      have hterm1 :
          HasDerivAt (fun u : ℝ => (u - y) * Real.sqrt (r ^ 2 - (u - y) ^ 2))
            (1 * s + d * (-(2 * d) / (2 * s))) t :=
        hd_deriv.fun_mul hsqrt_deriv
      have hdiv_ne_neg : (t - y) / r ≠ -1 := by
        intro h
        have : d = -r := (div_eq_iff hr_ne).mp h |>.trans (by ring)
        linarith
      have hdiv_ne_one : (t - y) / r ≠ 1 := by
        intro h
        have : d = r := (div_eq_iff hr_ne).mp h |>.trans (by ring)
        linarith
      have hdiv_deriv : HasDerivAt (fun u : ℝ => (u - y) / r) (1 / r) t :=
        hd_deriv.div_const r
      have harcsin_deriv :
          HasDerivAt (fun u : ℝ => Real.arcsin ((u - y) / r))
            ((1 / Real.sqrt (1 - ((t - y) / r) ^ 2)) * (1 / r)) t :=
        HasDerivAt.comp t (Real.hasDerivAt_arcsin hdiv_ne_neg hdiv_ne_one) hdiv_deriv
      have hterm2 :
          HasDerivAt (fun u : ℝ => r ^ 2 * Real.arcsin ((u - y) / r))
            (r ^ 2 * ((1 / Real.sqrt (1 - ((t - y) / r) ^ 2)) * (1 / r))) t :=
        harcsin_deriv.const_mul (r ^ 2)
      have hsum : HasDerivAt F
          (1 * s + d * (-(2 * d) / (2 * s)) +
            r ^ 2 * ((1 / Real.sqrt (1 - ((t - y) / r) ^ 2)) * (1 / r))) t :=
        hterm1.fun_add hterm2
      have hunit_sqrt : Real.sqrt (1 - ((t - y) / r) ^ 2) = s / r := by
        have hrew : 1 - ((t - y) / r) ^ 2 = (r ^ 2 - d ^ 2) / r ^ 2 := by
          dsimp [d]
          field_simp [hr_ne]
        rw [hrew, Real.sqrt_div (le_of_lt hrad_pos), Real.sqrt_sq (le_of_lt hr_pos)]
      have hval :
          1 * s + d * (-(2 * d) / (2 * s)) +
              r ^ 2 * ((1 / Real.sqrt (1 - ((t - y) / r) ^ 2)) * (1 / r)) =
            chordProfile y r t := by
        rw [hunit_sqrt]
        unfold chordProfile
        rw [max_eq_right (le_of_lt hrad_pos)]
        have hs_sq : s ^ 2 = r ^ 2 - d ^ 2 := Real.sq_sqrt (le_of_lt hrad_pos)
        field_simp [hs_ne, hr_ne]
        nlinarith [hs_sq]
      rw [← hval]
      exact hsum
    have hint : IntervalIntegrable (chordProfile y r) MeasureTheory.volume (y - r) (y + r) :=
      (continuous_chordProfile y r).intervalIntegrable _ _
    rw [integral_eq_sub_of_hasDerivAt_of_le (by linarith) hF_cont.continuousOn hderiv hint]
    dsimp only [F]
    have htop_sub : (y + r) - y = r := by ring
    have hbot_sub : (y - r) - y = -r := by ring
    have hdiv_pos : r / r = 1 := div_self (ne_of_gt hr_pos)
    have hdiv_neg : (-r) / r = -1 := by rw [neg_div, hdiv_pos]
    rw [htop_sub, hbot_sub, sub_self, neg_sq, sub_self, Real.sqrt_zero, mul_zero, mul_zero,
      zero_add, zero_add, hdiv_pos, hdiv_neg, Real.arcsin_one, Real.arcsin_neg_one]
    ring

/-- Full `[0, 1]` concavity of `chordProfile y r` on its support `[y - r, y + r]`. -/
theorem chordProfile_concave {y r u v s : ℝ}
    (hu : (u - y) ^ 2 ≤ r ^ 2) (hv : (v - y) ^ 2 ≤ r ^ 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * chordProfile y r u + s * chordProfile y r v ≤
      chordProfile y r ((1 - s) * u + s * v) := by
  unfold chordProfile
  set du : ℝ := u - y
  set dv : ℝ := v - y
  have h1s : 0 ≤ 1 - s := by linarith
  have hcomb_sub : (1 - s) * u + s * v - y = (1 - s) * du + s * dv := by dsimp [du, dv]; ring
  rw [hcomb_sub]
  have hru : 0 ≤ r ^ 2 - du ^ 2 := by linarith
  have hrv : 0 ≤ r ^ 2 - dv ^ 2 := by linarith
  have hpar : ((1 - s) * du + s * dv) ^ 2 ≤ (1 - s) * du ^ 2 + s * dv ^ 2 := by
    have hid :
        (1 - s) * du ^ 2 + s * dv ^ 2 - ((1 - s) * du + s * dv) ^ 2 =
          s * (1 - s) * (du - dv) ^ 2 := by ring
    have hnn : 0 ≤ s * (1 - s) * (du - dv) ^ 2 := by positivity
    linarith
  have hrcomb : 0 ≤ r ^ 2 - ((1 - s) * du + s * dv) ^ 2 := by
    have hlin : (1 - s) * du ^ 2 + s * dv ^ 2 ≤ r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hu h1s
      have h2 := mul_le_mul_of_nonneg_left hv hs0
      linarith
    linarith
  rw [max_eq_right hru, max_eq_right hrv, max_eq_right hrcomb]
  set A : ℝ := Real.sqrt (r ^ 2 - du ^ 2)
  set B : ℝ := Real.sqrt (r ^ 2 - dv ^ 2)
  have hA2 : A ^ 2 = r ^ 2 - du ^ 2 := Real.sq_sqrt hru
  have hB2 : B ^ 2 = r ^ 2 - dv ^ 2 := Real.sq_sqrt hrv
  have hcs : ((1 - s) * A + s * B) ^ 2 ≤ (1 - s) * A ^ 2 + s * B ^ 2 := by
    have hid :
        (1 - s) * A ^ 2 + s * B ^ 2 - ((1 - s) * A + s * B) ^ 2 =
          s * (1 - s) * (A - B) ^ 2 := by ring
    have hnn : 0 ≤ s * (1 - s) * (A - B) ^ 2 := by positivity
    linarith
  have hsq_le :
      ((1 - s) * A + s * B) ^ 2 ≤ (Real.sqrt (r ^ 2 - ((1 - s) * du + s * dv) ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hrcomb]
    rw [hA2, hB2] at hcs
    linarith
  have hnonneg : 0 ≤ Real.sqrt (r ^ 2 - ((1 - s) * du + s * dv) ^ 2) := Real.sqrt_nonneg _
  have habs := abs_le_of_sq_le_sq' hsq_le hnonneg
  linarith [habs.2]

/-- Two-sided concave cell quadrature sandwich on `[j - 1/2, j + 1/2]` for interior lattice rows
`y - r ≤ j - 1` and `j + 1 ≤ y + r`. -/
theorem interior_cell_chordProfile_sandwich {y r : ℝ} (_hr : 0 ≤ r) {j : ℤ}
    (hjm : y - r ≤ ((j - 1 : ℤ) : ℝ)) (hjp : ((j + 1 : ℤ) : ℝ) ≤ y + r) :
    chordLen y r j -
        (1 / 8 : ℝ) * (2 * chordLen y r j - chordLen y r (j - 1) - chordLen y r (j + 1)) ≤
      (∫ u in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), chordProfile y r u) ∧
    (∫ u in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), chordProfile y r u) ≤ chordLen y r j := by
  have hcont := continuous_chordProfile y r
  have hjm_cast : ((j - 1 : ℤ) : ℝ) = (j : ℝ) - 1 := by push_cast; ring
  have hjp_cast : ((j + 1 : ℤ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hjm_cast] at hjm
  rw [hjp_cast] at hjp
  have hsup : ∀ u : ℝ, (j : ℝ) - 1 ≤ u → u ≤ (j : ℝ) + 1 → (u - y) ^ 2 ≤ r ^ 2 := by
    intro u h1 h2
    have habs : |u - y| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul := mul_self_le_mul_self (abs_nonneg (u - y)) habs
    rwa [← sq, ← sq, sq_abs] at hmul
  have hsplit :
      (∫ u in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), chordProfile y r u) =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
          (chordProfile y r ((j : ℝ) - t) + chordProfile y r ((j : ℝ) + t)) := by
    have hleft :
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), chordProfile y r ((j : ℝ) - t)) =
          ∫ u in ((j : ℝ) - 1 / 2)..(j : ℝ), chordProfile y r u := by
      have h := intervalIntegral.integral_comp_sub_left (f := chordProfile y r)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (j : ℝ)
      rwa [sub_zero] at h
    have hright :
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), chordProfile y r ((j : ℝ) + t)) =
          ∫ u in (j : ℝ)..((j : ℝ) + 1 / 2), chordProfile y r u := by
      have h := intervalIntegral.integral_comp_add_left (f := chordProfile y r)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (j : ℝ)
      rwa [add_zero] at h
    have hint1 : IntervalIntegrable (fun t => chordProfile y r ((j : ℝ) - t))
        MeasureTheory.volume (0 : ℝ) (1 / 2 : ℝ) :=
      (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t => chordProfile y r ((j : ℝ) + t))
        MeasureTheory.volume (0 : ℝ) (1 / 2 : ℝ) :=
      (hcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2, hleft, hright]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hint_sum :
      IntervalIntegrable
        (fun t => chordProfile y r ((j : ℝ) - t) + chordProfile y r ((j : ℝ) + t))
        MeasureTheory.volume (0 : ℝ) (1 / 2 : ℝ) :=
    ((hcont.comp (continuous_const.sub continuous_id)).add
      (hcont.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
  constructor
  · let lin : ℝ → ℝ := fun t =>
      2 * (1 - t) * chordLen y r j + t * (chordLen y r (j - 1) + chordLen y r (j + 1))
    have hint_lin : IntervalIntegrable lin MeasureTheory.volume (0 : ℝ) (1 / 2 : ℝ) :=
      (by dsimp [lin]; fun_prop : Continuous lin).intervalIntegrable _ _
    have hpt : ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ),
        lin t ≤ chordProfile y r ((j : ℝ) - t) + chordProfile y r ((j : ℝ) + t) := by
      rintro t ⟨ht0, ht1⟩
      have ht_le1 : t ≤ 1 := by linarith
      have hc_minus := chordProfile_concave
        (hsup (j : ℝ) (by linarith) (by linarith))
        (hsup ((j - 1 : ℤ) : ℝ) (by rw [hjm_cast]) (by rw [hjm_cast]; linarith))
        ht0 ht_le1
      have hc_plus := chordProfile_concave
        (hsup (j : ℝ) (by linarith) (by linarith))
        (hsup ((j + 1 : ℤ) : ℝ) (by rw [hjp_cast]; linarith) (by rw [hjp_cast]))
        ht0 ht_le1
      have hm_eq : (1 - t) * (j : ℝ) + t * ((j - 1 : ℤ) : ℝ) = (j : ℝ) - t := by
        rw [hjm_cast]; ring
      have hp_eq : (1 - t) * (j : ℝ) + t * ((j + 1 : ℤ) : ℝ) = (j : ℝ) + t := by
        rw [hjp_cast]; ring
      rw [hm_eq, chordProfile_int, chordProfile_int] at hc_minus
      rw [hp_eq, chordProfile_int, chordProfile_int] at hc_plus
      dsimp only [lin]
      linarith
    have hle_int := intervalIntegral.integral_mono_on (by norm_num) hint_lin hint_sum hpt
    have hlin_eval :
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), lin t) =
          chordLen y r j -
            (1 / 8 : ℝ) * (2 * chordLen y r j - chordLen y r (j - 1) - chordLen y r (j + 1)) := by
      let G : ℝ → ℝ := fun t =>
        (2 * t - t ^ 2) * chordLen y r j +
          (t ^ 2 / 2) * (chordLen y r (j - 1) + chordLen y r (j + 1))
      have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2 : ℝ), HasDerivAt G (lin t) t := by
        intro t _
        dsimp only [G, lin]
        have ht_id : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
        have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
          convert hasDerivAt_sq_local ht_id using 1
          ring
        have hd1 : HasDerivAt (fun u : ℝ => 2 * u - u ^ 2) (2 * (1 - t)) t := by
          convert (ht_id.const_mul 2).fun_sub hp2 using 1
          ring
        have hd2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
          convert hp2.div_const 2 using 1
          ring
        exact (hd1.mul_const _).fun_add (hd2.mul_const _)
      rw [integral_eq_sub_of_hasDerivAt hG_deriv hint_lin]
      dsimp only [G]
      ring
    linarith
  · have hint_const :
        IntervalIntegrable (fun _ : ℝ => 2 * chordLen y r j)
          MeasureTheory.volume (0 : ℝ) (1 / 2 : ℝ) :=
      continuous_const.intervalIntegrable _ _
    have hpt : ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ),
        chordProfile y r ((j : ℝ) - t) + chordProfile y r ((j : ℝ) + t) ≤ 2 * chordLen y r j := by
      rintro t ⟨ht0, ht1⟩
      have hmid := chordProfile_midpoint_concave
        (hsup ((j : ℝ) - t) (by linarith) (by linarith))
        (hsup ((j : ℝ) + t) (by linarith) (by linarith))
      have havg : (((j : ℝ) - t) + ((j : ℝ) + t)) / 2 = (j : ℝ) := by ring
      rw [havg, chordProfile_int] at hmid
      linarith
    have hle_int := intervalIntegral.integral_mono_on (by norm_num) hint_sum hint_const hpt
    have hconst_eval :
        (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), 2 * chordLen y r j) = chordLen y r j := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith

private lemma chordLen_le_four_mul_sqrt_of_near_two {y r : ℝ} {j : ℤ}
    (hr : 2 ≤ r) (hcap : r - 2 ≤ |(j : ℝ) - y|) :
    chordLen y r j ≤ 4 * Real.sqrt r := by
  unfold chordLen halfChord
  have hr2 : 0 ≤ r - 2 := by linarith
  have hsq : (r - 2) ^ 2 ≤ ((j : ℝ) - y) ^ 2 := by
    have hmul := mul_self_le_mul_self hr2 hcap
    rwa [← sq, ← sq, sq_abs] at hmul
  have hrad : max 0 (r ^ 2 - ((j : ℝ) - y) ^ 2) ≤ 4 * r := max_le (by linarith) (by nlinarith)
  have hle := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num : (0 : ℝ) ≤ 2)
  have h4 : 2 * Real.sqrt (4 * r) = 4 * Real.sqrt r := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  linarith

private lemma cap_integral_chordProfile_le {y r p q : ℝ} (hr : 2 ≤ r)
    (hpq : p ≤ q) (hlen : q - p ≤ 3 / 2)
    (hdist : ∀ u ∈ Icc p q, r - 3 / 2 ≤ |u - y|) :
    (∫ u in p..q, chordProfile y r u) ≤ 3 * Real.sqrt (3 * r) := by
  have hcont := continuous_chordProfile y r
  have hr32 : 0 ≤ r - 3 / 2 := by linarith
  have hpt : ∀ u ∈ Icc p q, chordProfile y r u ≤ 2 * Real.sqrt (3 * r) := by
    intro u hu
    unfold chordProfile
    have hmul := mul_self_le_mul_self hr32 (hdist u hu)
    rw [← sq, ← sq, sq_abs] at hmul
    have hrad : max 0 (r ^ 2 - (u - y) ^ 2) ≤ 3 * r := max_le (by linarith) (by nlinarith)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hpq
    (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hsqrt_nn : 0 ≤ 2 * Real.sqrt (3 * r) := by positivity
  have hmul_len := mul_le_mul_of_nonneg_right hlen hsqrt_nn
  linarith

/-- Deterministic `O(√r)` concave secant quadrature of horizontal disk chord sums against `π r²`. -/
theorem abs_sum_chordLen_sub_pi_mul_sq_le (y : ℝ) {r : ℝ} (hr : 2 ≤ r) :
    |(∑ j ∈ Finset.Icc ⌈y - r⌉ ⌊y + r⌋, chordLen y r j) - Real.pi * r ^ 2| ≤
      20 * Real.sqrt r := by
  have hr0 : 0 ≤ r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hcont := continuous_chordProfile y r
  set c_lo : ℤ := ⌈y - r⌉
  set c_hi : ℤ := ⌊y + r⌋
  set a : ℤ := c_lo + 1
  set b : ℤ := c_hi - 1
  have hc_lo_ge : y - r ≤ (c_lo : ℝ) := Int.le_ceil (y - r)
  have hc_lo_lt : (c_lo : ℝ) < y - r + 1 := Int.ceil_lt_add_one (y - r)
  have hc_hi_le : (c_hi : ℝ) ≤ y + r := Int.floor_le (y + r)
  have hc_hi_gt : y + r - 1 < (c_hi : ℝ) := by linarith [Int.lt_floor_add_one (y + r)]
  have ha_cast : (a : ℝ) = (c_lo : ℝ) + 1 := by dsimp [a]; push_cast; rfl
  have hb_cast : (b : ℝ) = (c_hi : ℝ) - 1 := by dsimp [b]; push_cast; rfl
  have hab_real : (a : ℝ) < (b : ℝ) := by linarith
  have hab_int : a < b := by exact_mod_cast hab_real
  have hab_le : a ≤ b := le_of_lt hab_int
  set n : ℕ := (b + 1 - a).toNat
  have hn_cast : (n : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
  have han_eq : a + (n : ℤ) = b + 1 := by omega
  have hsum_split :
      (∑ j ∈ Finset.Icc c_lo c_hi, chordLen y r j) =
        chordLen y r c_lo +
          (∑ k ∈ Finset.range n, chordLen y r (a + (k : ℤ))) +
          chordLen y r c_hi := by
    have h1 : c_lo ≤ c_hi := by omega
    have h_ins_left :
        Finset.Icc c_lo c_hi = insert c_lo (Finset.Icc a c_hi) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, a]
      omega
    have h_not_left : c_lo ∉ Finset.Icc a c_hi := by
      simp only [Finset.mem_Icc, a]; omega
    have h_ins_right :
        Finset.Icc a c_hi = insert c_hi (Finset.Icc a b) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, b]
      omega
    have h_not_right : c_hi ∉ Finset.Icc a b := by
      simp only [Finset.mem_Icc, b]; omega
    rw [h_ins_left, Finset.sum_insert h_not_left, h_ins_right, Finset.sum_insert h_not_right]
    have h_range_eq :
        (∑ j ∈ Finset.Icc a b, chordLen y r j) =
          ∑ k ∈ Finset.range n, chordLen y r (a + (k : ℤ)) := by
      symm
      refine Finset.sum_bij (fun k _ => a + (k : ℤ)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ heq
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨(j - a).toNat, ?_, ?_⟩
        · rw [Finset.mem_range]
          have hnn : 0 ≤ j - a := by omega
          have hlt : (j - a) < (n : ℤ) := by omega
          omega
        · have hnn : 0 ≤ j - a := by omega
          rw [Int.toNat_of_nonneg hnn]
          ring
      · intros; rfl
    rw [h_range_eq]
    ring
  have hcell_bounds :
      ∀ k ∈ Finset.range n,
        chordLen y r (a + (k : ℤ)) -
            (1 / 8 : ℝ) *
              (2 * chordLen y r (a + (k : ℤ)) -
                chordLen y r (a + (k : ℤ) - 1) -
                chordLen y r (a + (k : ℤ) + 1)) ≤
          (∫ u in (((a + (k : ℤ) : ℤ) : ℝ) - 1 / 2)..(((a + (k : ℤ) : ℤ) : ℝ) + 1 / 2),
            chordProfile y r u) ∧
        (∫ u in (((a + (k : ℤ) : ℤ) : ℝ) - 1 / 2)..(((a + (k : ℤ) : ℤ) : ℝ) + 1 / 2),
            chordProfile y r u) ≤
          chordLen y r (a + (k : ℤ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : (k : ℤ) ≤ n - 1 := by omega
    refine interior_cell_chordProfile_sandwich hr0 ?_ ?_
    · have : c_lo ≤ a + (k : ℤ) - 1 := by omega
      have hcast : (c_lo : ℝ) ≤ ((a + (k : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    · have : a + (k : ℤ) + 1 ≤ c_hi := by omega
      have hcast : ((a + (k : ℤ) + 1 : ℤ) : ℝ) ≤ (c_hi : ℝ) := by exact_mod_cast this
      linarith
  have hint_cells :
      (∑ k ∈ Finset.range n,
        ∫ u in (((a + (k : ℤ) : ℤ) : ℝ) - 1 / 2)..(((a + (k : ℤ) : ℤ) : ℝ) + 1 / 2),
          chordProfile y r u) =
        ∫ u in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), chordProfile y r u := by
    let pts : ℕ → ℝ := fun k => (a : ℝ) + (k : ℝ) - 1 / 2
    have hcongr :
        (∑ k ∈ Finset.range n,
          ∫ u in (((a + (k : ℤ) : ℤ) : ℝ) - 1 / 2)..(((a + (k : ℤ) : ℤ) : ℝ) + 1 / 2),
            chordProfile y r u) =
          ∑ k ∈ Finset.range n, ∫ u in (pts k)..(pts (k + 1)), chordProfile y r u := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (((a + (k : ℤ) : ℤ) : ℝ) - 1 / 2) = pts k := by dsimp [pts]; push_cast; ring
      have h2 : (((a + (k : ℤ) : ℤ) : ℝ) + 1 / 2) = pts (k + 1) := by dsimp [pts]; push_cast; ring
      rw [h1, h2]
    rw [hcongr, intervalIntegral.sum_integral_adjacent_intervals
      (fun _ _ => hcont.intervalIntegrable _ _)]
    have hp0 : pts 0 = (a : ℝ) - 1 / 2 := by dsimp [pts]; ring
    have hpn : pts n = (b : ℝ) + 1 / 2 := by
      dsimp [pts]
      have hnr : (n : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        have : ((n : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by exact_mod_cast hn_cast
        push_cast at this
        exact this
      linarith
    rw [hp0, hpn]
  have hint_total :
      (∫ u in (y - r)..(y + r), chordProfile y r u) =
        (∫ u in (y - r)..((a : ℝ) - 1 / 2), chordProfile y r u) +
          (∫ u in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), chordProfile y r u) +
          (∫ u in ((b : ℝ) + 1 / 2)..(y + r), chordProfile y r u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := y - r) (b := (a : ℝ) - 1 / 2) (c := (b : ℝ) + 1 / 2)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := y - r) (b := (b : ℝ) + 1 / 2) (c := y + r)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    linarith
  have hcap_left_int_nonneg :
      0 ≤ ∫ u in (y - r)..((a : ℝ) - 1 / 2), chordProfile y r u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => chordProfile_nonneg y r u
  have hcap_right_int_nonneg :
      0 ≤ ∫ u in ((b : ℝ) + 1 / 2)..(y + r), chordProfile y r u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => chordProfile_nonneg y r u
  have hcap_left_int_le :
      (∫ u in (y - r)..((a : ℝ) - 1 / 2), chordProfile y r u) ≤ 3 * Real.sqrt (3 * r) :=
    cap_integral_chordProfile_le hr (by linarith) (by linarith) fun u ⟨_, hu2⟩ => by
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hcap_right_int_le :
      (∫ u in ((b : ℝ) + 1 / 2)..(y + r), chordProfile y r u) ≤ 3 * Real.sqrt (3 * r) :=
    cap_integral_chordProfile_le hr (by linarith) (by linarith) fun u ⟨hu1, _⟩ => by
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hchord_clo : chordLen y r c_lo ≤ 2 * Real.sqrt (2 * r) :=
    chordLen_le_two_sqrt_two_mul_r_of_near_cap hr1 (by
      rw [abs_of_nonpos (by linarith)]
      linarith)
  have hchord_chi : chordLen y r c_hi ≤ 2 * Real.sqrt (2 * r) :=
    chordLen_le_two_sqrt_two_mul_r_of_near_cap hr1 (by
      rw [abs_of_nonneg (by linarith)]
      linarith)
  have hchord_a : chordLen y r a ≤ 4 * Real.sqrt r :=
    chordLen_le_four_mul_sqrt_of_near_two hr (by
      rw [abs_of_nonpos (by linarith)]
      linarith)
  have hchord_b : chordLen y r b ≤ 4 * Real.sqrt r :=
    chordLen_le_four_mul_sqrt_of_near_two hr (by
      rw [abs_of_nonneg (by linarith)]
      linarith)
  have hsum_int_le :
      (∫ u in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), chordProfile y r u) ≤
        ∑ k ∈ Finset.range n, chordLen y r (a + (k : ℤ)) := by
    rw [← hint_cells]
    exact Finset.sum_le_sum fun k hk => (hcell_bounds k hk).2
  have hsum_int_ge :
      (∑ k ∈ Finset.range n, chordLen y r (a + (k : ℤ))) - Real.sqrt r ≤
        ∫ u in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), chordProfile y r u := by
    rw [← hint_cells]
    have hsum1 := Finset.sum_le_sum fun k hk => (hcell_bounds k hk).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum1
    have hsd := sum_second_diff_range_le_endpoints (f := chordLen y r)
      (fun j => mul_nonneg (by norm_num) (halfChord_nonneg y r j)) a n
    have han_sub : a + (n : ℤ) - 1 = b := by omega
    rw [han_sub] at hsd
    linarith
  have hsqrt2r : Real.sqrt (2 * r) ≤ 2 * Real.sqrt r := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg r)
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt3r : Real.sqrt (3 * r) ≤ 2 * Real.sqrt r := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg r)
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hclo_nn : 0 ≤ chordLen y r c_lo := mul_nonneg (by norm_num) (halfChord_nonneg y r c_lo)
  have hchi_nn : 0 ≤ chordLen y r c_hi := mul_nonneg (by norm_num) (halfChord_nonneg y r c_hi)
  rw [← integral_chordProfile_eq_pi_mul_sq y hr0, hsum_split, hint_total, abs_le]
  exact ⟨by linarith, by linarith⟩

end Erdos989
