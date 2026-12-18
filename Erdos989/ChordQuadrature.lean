module

public import Erdos989.RowSelector
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Concave Chord Midpoint-Inequality & Second-Difference Telescoping (`Erdos989.ChordQuadrature`)

Implements Step B3's core algebraic and concavity machinery for Erdős Problem #989
(`JSP-000822`, Beck 1987 Theorem 2B):

1. `chord_midpoint_concave`: zero-calculus Cauchy-Schwarz proof that the horizontal circle chord
   `t ↦ 2 √(r² - (t - y)²)` satisfies exact midpoint concavity
   `(f(u) + f(v)) / 2 ≤ f((u + v) / 2)` across its entire support `|u - y| ≤ r, |v - y| ≤ r`.
2. `chordLen_le_two_sqrt_two_mul_r_of_near_cap`: near the top and bottom caps of the disk
   (`r - 1 ≤ |j - y| ≤ r` with `1 ≤ r`), the chord length is bounded by `2 √(2 r) = O(√r)`.
3. `sum_second_diff_Ico_eq` and `sum_second_diff_le_endpoints`: exact telescoping of second
   differences `∑_{j ∈ [a, b)} (2 f(j) - f(j - 1) - f(j + 1)) = (f(a) - f(a - 1)) - (f(b) - f(b - 1))`
   and uniform endpoint bound `≤ f(a) + f(b - 1)` whenever `f ≥ 0`.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos989

/-- Continuous horizontal disk chord `2 * √(max 0 (r² - (t - y)²))` at height `t ∈ ℝ`. -/
noncomputable def chordProfile (y r t : ℝ) : ℝ :=
  2 * Real.sqrt (max 0 (r ^ 2 - (t - y) ^ 2))

lemma chordProfile_nonneg (y r t : ℝ) : 0 ≤ chordProfile y r t := by
  unfold chordProfile
  positivity

@[simp]
lemma chordProfile_int (y r : ℝ) (j : ℤ) : chordProfile y r (j : ℝ) = chordLen y r j := rfl

/-- Zero-calculus Cauchy-Schwarz proof of midpoint concavity of the disk chord profile on its
support `[y - r, y + r]`: `(f(u) + f(v)) / 2 ≤ f((u + v) / 2)`. -/
theorem chordProfile_midpoint_concave {y r u v : ℝ}
    (hu : (u - y) ^ 2 ≤ r ^ 2) (hv : (v - y) ^ 2 ≤ r ^ 2) :
    (chordProfile y r u + chordProfile y r v) / 2 ≤ chordProfile y r ((u + v) / 2) := by
  unfold chordProfile
  set du : ℝ := u - y
  set dv : ℝ := v - y
  have hmid_id : (u + v) / 2 - y = (du + dv) / 2 := by simp [du, dv]; ring
  rw [hmid_id]
  have hru : 0 ≤ r ^ 2 - du ^ 2 := by linarith
  have hrv : 0 ≤ r ^ 2 - dv ^ 2 := by linarith
  have hrmid : 0 ≤ r ^ 2 - ((du + dv) / 2) ^ 2 := by
    have : ((du + dv) / 2) ^ 2 ≤ (du ^ 2 + dv ^ 2) / 2 := by nlinarith [sq_nonneg (du - dv)]
    linarith
  rw [max_eq_right hru, max_eq_right hrv, max_eq_right hrmid]
  have hsum_simp :
      (2 * Real.sqrt (r ^ 2 - du ^ 2) + 2 * Real.sqrt (r ^ 2 - dv ^ 2)) / 2 =
      Real.sqrt (r ^ 2 - du ^ 2) + Real.sqrt (r ^ 2 - dv ^ 2) := by ring
  rw [hsum_simp]
  set A : ℝ := Real.sqrt (r ^ 2 - du ^ 2)
  set B : ℝ := Real.sqrt (r ^ 2 - dv ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = r ^ 2 - du ^ 2 := Real.sq_sqrt hru
  have hB2 : B ^ 2 = r ^ 2 - dv ^ 2 := Real.sq_sqrt hrv
  have hsq_le : (A + B) ^ 2 ≤ (2 * Real.sqrt (r ^ 2 - ((du + dv) / 2) ^ 2)) ^ 2 := by
    have hrhs_sq :
        (2 * Real.sqrt (r ^ 2 - ((du + dv) / 2) ^ 2)) ^ 2 = 4 * (r ^ 2 - ((du + dv) / 2) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hrmid]
      ring
    rw [hrhs_sq]
    have hcs : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
    have hpar : 2 * ((r ^ 2 - du ^ 2) + (r ^ 2 - dv ^ 2)) ≤ 4 * (r ^ 2 - ((du + dv) / 2) ^ 2) := by
      nlinarith [sq_nonneg (du - dv)]
    linarith
  have habs := abs_le_of_sq_le_sq' hsq_le (by positivity)
  exact habs.2

/-- Discrete second-difference concavity inequality `f(j - 1) + f(j + 1) ≤ 2 * f(j)` for interior
lattice rows `|(j - 1) - y| ≤ r` and `|(j + 1) - y| ≤ r`. -/
theorem chordLen_second_diff_nonneg {y r : ℝ} {j : ℤ}
    (hjm : (((j - 1 : ℤ) : ℝ) - y) ^ 2 ≤ r ^ 2)
    (hjp : (((j + 1 : ℤ) : ℝ) - y) ^ 2 ≤ r ^ 2) :
    0 ≤ 2 * chordLen y r j - chordLen y r (j - 1) - chordLen y r (j + 1) := by
  have hmid := chordProfile_midpoint_concave hjm hjp
  have havg : (((j - 1 : ℤ) : ℝ) + ((j + 1 : ℤ) : ℝ)) / 2 = (j : ℝ) := by
    push_cast
    ring
  rw [havg, chordProfile_int, chordProfile_int, chordProfile_int] at hmid
  linarith

/-- Near-cap chord height bound: whenever `1 ≤ r` and `r - 1 ≤ |(j : ℝ) - y|`,
`chordLen y r j ≤ 2 * √(2 * r)`. -/
theorem chordLen_le_two_sqrt_two_mul_r_of_near_cap {y r : ℝ} {j : ℤ}
    (hr1 : 1 ≤ r) (hcap : r - 1 ≤ |(j : ℝ) - y|) :
    chordLen y r j ≤ 2 * Real.sqrt (2 * r) := by
  unfold chordLen halfChord
  have hr0 : 0 ≤ r - 1 := by linarith
  have hsq : (r - 1) ^ 2 ≤ ((j : ℝ) - y) ^ 2 := by
    have hmul := mul_self_le_mul_self hr0 hcap
    rwa [← sq, ← sq, sq_abs] at hmul
  have hrad_le : max 0 (r ^ 2 - ((j : ℝ) - y) ^ 2) ≤ 2 * r := by
    refine max_le (by linarith) (by nlinarith)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_le) (by norm_num)

/-- Exact second-difference telescoping over `n` consecutive lattice rows `a, a + 1, ..., a + n - 1`:
`∑ k ∈ Finset.range n, (2 f (a + k) - f (a + k - 1) - f (a + k + 1)) = (f a - f (a - 1)) - (f (a + n) - f (a + n - 1))`. -/
theorem sum_second_diff_range (f : ℤ → ℝ) (a : ℤ) :
    ∀ n : ℕ,
      (∑ k ∈ Finset.range n,
        (2 * f (a + (k : ℤ)) - f (a + (k : ℤ) - 1) - f (a + (k : ℤ) + 1))) =
        (f a - f (a - 1)) - (f (a + (n : ℤ)) - f (a + (n : ℤ) - 1))
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_second_diff_range f a n]
    have hstep : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by push_cast; ring
    have hprev : a + (n : ℤ) + 1 - 1 = a + (n : ℤ) := by ring
    rw [hstep, hprev]
    ring

/-- If `f : ℤ → ℝ` is everywhere nonnegative, the telescoped second-difference sum over `n`
consecutive lattice rows starting at `a` is bounded above by `f a + f (a + n - 1)`. -/
theorem sum_second_diff_range_le_endpoints {f : ℤ → ℝ} (hf : ∀ j : ℤ, 0 ≤ f j) (a : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      (2 * f (a + (k : ℤ)) - f (a + (k : ℤ) - 1) - f (a + (k : ℤ) + 1))) ≤
      f a + f (a + (n : ℤ) - 1) := by
  rw [sum_second_diff_range f a n]
  have h1 := hf (a - 1)
  have h2 := hf (a + (n : ℤ))
  linarith

end Erdos989
