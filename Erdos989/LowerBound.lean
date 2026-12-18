module

public import Erdos989.Basic
public import Erdos989.DiskFourier
public import Erdos989.LowerReduction
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Beck's (1987, Theorem 2A) Universal `R^(1/4)` Planar Circle Discrepancy Lower Bound

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Proves `Erdos989.beck_1987_lower_bound` unconditionally on stock Mathlib with zero custom axioms
and zero `L²(ℝ²)` Plancherel imports via a finite periodic Fourier box argument on `[-2L, 2L]²`
(`L = ⌈R⁶⌉₊`, mode grid `[-8L, 8L]²`):
1. **Discrete Cassels–Montgomery Fejér Lower Bound (`sum_norm_sq_phiMode_ge`):** Weighting the
   point-set Fourier coefficients `phiMode L P m` on `modeBox (8 * L_nat)` by 2D discrete Fejér
   tent weights yields `∑ m ∈ modeBox (8 * L_nat), ‖phiMode L P m‖² ≥ 16 L² + 2 #P ≥ 16 L²` for
   *every* finite set `P` regardless of cardinality or clustering.
2. **Finite-Sum Bessel Inequality (`bessel_boxInt_le`):** Elementary `L²([-2L, 2L]²)` expansion
   `0 ≤ ∬ ‖f - ∑_{m ∈ S} c_m e_m‖²` bounds `∑_{m ∈ S} ‖c_m‖² ≤ ∬ f²` for any bounded strongly
   measurable `f : ℝ → ℝ → ℝ`.
3. **9-Shift Periodic Disk Factorization & Frame Contradiction (`beck_1987_lower_bound`):** The
   9-shift periodic discrepancy `perDisc L r P` factors each mode cleanly as
   `c_m(perDisc L r P) = r² * diskRadial (omegaNorm L m * r) * phiMode L P m`, agrees verbatim with
   `#(A ∩ closedBall x r) - π r²` on the interior `[-(2L - 2R), 2L - 2R]²`, and is bounded by
   `10 π R² + 9 B` on the thin `32 L R` boundary frame. Integrating the finite mode sum over
   `r ∈ [R / 2, R]` against `exists_dyadic_radial_integral_lower` forces a contradiction at
   `L = ⌈R⁶⌉₊` whenever uniform discrepancy `< c R^(1/4)` is assumed.
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal BigOperators Interval

namespace Erdos989

private lemma intervalIntegrable_vol {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

private lemma intervalIntegrable_sum_finset {ι E : Type*}
    [NormedAddCommGroup E] {a b : ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i₀ s hi₀ ih =>
    have h1 := hf i₀ (Finset.mem_insert_self i₀ s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1
    ext x
    exact Finset.sum_insert hi₀

private lemma intervalIntegral_sum_finset {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have h1 : IntervalIntegrable (f i₀) volume a b := hf i₀ (Finset.mem_insert_self i₀ s)
    have h2 : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      intervalIntegrable_sum_finset s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hcongr : (∫ x in a..b, ∑ i ∈ insert i₀ s, f i x) =
        ∫ x in a..b, (f i₀ x + ∑ i ∈ s, f i x) :=
      intervalIntegral.integral_congr fun x _ => Finset.sum_insert hi₀
    rw [hcongr, intervalIntegral.integral_add h1 h2,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hi₀]

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re :=
  map_sum Complex.reCLM g s

private noncomputable def mkPlane (x₀ x₁ : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]

@[simp]
private lemma mkPlane_zero (x₀ x₁ : ℝ) : mkPlane x₀ x₁ 0 = x₀ := rfl

@[simp]
private lemma mkPlane_one (x₀ x₁ : ℝ) : mkPlane x₀ x₁ 1 = x₁ := rfl

private lemma mem_closedBall_iff_sq {y x : Plane} {r : ℝ} (hr : 0 ≤ r) :
    y ∈ Metric.closedBall x r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  have hrad_nonneg : 0 ≤ (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by positivity
  have hsym : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by ring
  rw [hsym] at hrad_nonneg ⊢
  constructor
  · intro hle
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    rwa [Real.mul_self_sqrt hrad_nonneg, ← sq] at hsq
  · intro hle
    rw [← Real.sqrt_sq hr]
    exact Real.sqrt_le_sqrt hle

/-! ### Part 1: Complex Circle Exponentials & Discrete Cassels–Montgomery Fejér Bound -/

private noncomputable def expI (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

private lemma expI_zero : expI 0 = 1 := by
  simp [expI]

private lemma expI_add (α β : ℝ) : expI (α + β) = expI α * expI β := by
  unfold expI
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private lemma expI_sub (α β : ℝ) : expI (α - β) = expI α * expI (-β) := by
  rw [sub_eq_add_neg, expI_add]

private lemma expI_euler (θ : ℝ) :
    expI θ = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
  unfold expI
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma conj_expI (θ : ℝ) : (starRingEnd ℂ) (expI θ) = expI (-θ) := by
  rw [expI_euler θ, expI_euler (-θ), Real.cos_neg, Real.sin_neg]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma norm_expI (θ : ℝ) : ‖expI θ‖ = 1 := by
  have hsq : ‖expI θ‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, expI_euler]
    have hre : (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I).re = Real.cos θ := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    have him : (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I).im = Real.sin θ := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    rw [Complex.normSq_apply, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hn : 0 ≤ ‖expI θ‖ := norm_nonneg _
  nlinarith

private lemma expI_two_pi_int (n : ℤ) : expI (2 * Real.pi * (n : ℝ)) = 1 := by
  rw [expI_euler]
  have harg : 2 * Real.pi * (n : ℝ) = 0 + (n : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_periodic.int_mul n 0, Real.sin_periodic.int_mul n 0,
    Real.cos_zero, Real.sin_zero]
  simp

private lemma continuous_expI_comp {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    (hg : Continuous g) : Continuous (fun x => expI (g x)) := by
  unfold expI
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hg))

private lemma integral_expI_mode {L : ℝ} (hL : 0 < L) (k : ℤ) :
    (∫ x in (-2 * L)..(2 * L), expI (2 * Real.pi * (k : ℝ) * x / (4 * L))) =
      if k = 0 then ((4 * L : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, expI_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · simp only [hk, ↓reduceIte]
    set ω : ℝ := 2 * Real.pi * (k : ℝ) / (4 * L)
    have hω_ne : ω ≠ 0 := by
      dsimp [ω]
      have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have h4L : 4 * L ≠ 0 := by linarith
      exact div_ne_zero (mul_ne_zero (by positivity) hk_real) h4L
    have hc_ne : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω_ne)
    have hcongr : (fun x : ℝ => expI (2 * Real.pi * (k : ℝ) * x / (4 * L))) =
        fun x : ℝ => Complex.exp ((Complex.I * (ω : ℂ)) * (x : ℂ)) := by
      ext x
      unfold expI
      congr 1
      dsimp [ω]
      push_cast
      ring
    rw [hcongr, integral_exp_mul_complex hc_ne]
    have hend : Complex.exp ((Complex.I * (ω : ℂ)) * ((2 * L : ℝ) : ℂ)) =
        Complex.exp ((Complex.I * (ω : ℂ)) * ((-2 * L : ℝ) : ℂ)) := by
      have h1 : Complex.exp ((Complex.I * (ω : ℂ)) * ((2 * L : ℝ) : ℂ)) =
          expI (Real.pi * (k : ℝ)) := by
        unfold expI
        congr 1
        dsimp [ω]
        have h4L : (4 * L : ℝ) ≠ 0 := by linarith
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hL)]
        ring
      have h2 : Complex.exp ((Complex.I * (ω : ℂ)) * ((-2 * L : ℝ) : ℂ)) =
          expI (-(Real.pi * (k : ℝ))) := by
        unfold expI
        congr 1
        dsimp [ω]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hL)]
        ring
      have hsplit_eq : expI (Real.pi * (k : ℝ)) = expI (-(Real.pi * (k : ℝ))) := by
        conv_lhs =>
          rw [show Real.pi * (k : ℝ) = -(Real.pi * (k : ℝ)) + 2 * Real.pi * (k : ℝ) by ring]
        rw [expI_add, expI_two_pi_int k, mul_one]
      rw [h1, h2, hsplit_eq]
    rw [hend, sub_self, zero_div]

private lemma Icc_neg_succ_succ (N : ℕ) :
    Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert (-((N + 1 : ℕ) : ℤ))
        (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_Icc_symm_range (f : ℤ → ℂ) :
    ∀ N : ℕ,
      (∑ i ∈ Finset.range N, f ((i : ℤ) + 1)) + f 0 +
        (∑ i ∈ Finset.range N, f (-((i : ℤ) + 1))) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Icc_neg_succ_succ N]
    have hnot1 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, ← sum_Icc_symm_range f N]
    have hp : ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hp]
    ring

private lemma sum_range_sub_eq_range (f : ℤ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, f ((N : ℤ) - (j : ℤ))) =
      ∑ i ∈ Finset.range N, f ((i : ℤ) + 1) := by
  rw [← Finset.sum_range_reflect (fun i => f ((i : ℤ) + 1)) N]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  omega

private lemma sum_range_sub_eq_range_neg (f : ℤ → ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, f ((k : ℤ) - (N : ℤ))) =
      ∑ i ∈ Finset.range N, f (-((i : ℤ) + 1)) := by
  rw [← Finset.sum_range_reflect (fun i => f (-((i : ℤ) + 1))) N]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  congr 1
  omega

private lemma sum_range_sub_range_eq_fejer (f : ℤ → ℂ) :
    ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, f ((k : ℤ) - (j : ℤ))) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (((N : ℝ) - |(m : ℝ)| : ℝ) : ℂ) * f m
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ]
    have hsplit : (∑ x ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1), f ((x : ℤ) - (j : ℤ))) =
        (∑ x ∈ Finset.range N, ∑ j ∈ Finset.range N, f ((x : ℤ) - (j : ℤ))) +
          ∑ x ∈ Finset.range N, f ((x : ℤ) - (N : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_range_succ _ N
    rw [hsplit, Finset.sum_range_succ (fun j => f ((N : ℤ) - (j : ℤ))) N, sub_self,
      sum_range_sub_range_eq_fejer f N, sum_range_sub_eq_range f N,
      sum_range_sub_eq_range_neg f N]
    rw [Icc_neg_succ_succ N]
    have hnot1 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have hzero1 : (((N + 1 : ℕ) : ℝ) - |Int.cast (-Nat.cast (N + 1))|) = 0 := by
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      ring
    have hzero2 : (((N + 1 : ℕ) : ℝ) - |Int.cast (Nat.cast (N + 1))|) = 0 := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [hzero1, hzero2]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    have hstep_sum : (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((((N + 1 : ℕ) : ℝ) - |(m : ℝ)| : ℝ) : ℂ) * f m) =
        (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (((N : ℝ) - |(m : ℝ)| : ℝ) : ℂ) * f m) +
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring
    rw [hstep_sum, ← sum_Icc_symm_range f N]
    ring

private noncomputable def fejerW1 (N : ℕ) (m : ℤ) : ℝ :=
  1 - |(m : ℝ)| / (N : ℝ)

private noncomputable def fejerW2 (N : ℕ) (m : ℤ × ℤ) : ℝ :=
  fejerW1 N m.1 * fejerW1 N m.2

private def modeBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma fejerW1_bounds {N : ℕ} (hN : 1 ≤ N) {m : ℤ}
    (hm : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    0 ≤ fejerW1 N m ∧ fejerW1 N m ≤ 1 := by
  rw [Finset.mem_Icc] at hm
  unfold fejerW1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have habs_le : |(m : ℝ)| ≤ (N : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
  have hdiv_nonneg : 0 ≤ |(m : ℝ)| / (N : ℝ) := div_nonneg (abs_nonneg _) (le_of_lt hN_pos)
  have hdiv_le1 : |(m : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr habs_le
  exact ⟨by linarith, by linarith⟩

private lemma fejerW2_bounds {N : ℕ} (hN : 1 ≤ N) {m : ℤ × ℤ} (hm : m ∈ modeBox N) :
    0 ≤ fejerW2 N m ∧ fejerW2 N m ≤ 1 := by
  rw [modeBox, Finset.mem_product] at hm
  obtain ⟨h10, h11⟩ := fejerW1_bounds hN hm.1
  obtain ⟨h20, h21⟩ := fejerW1_bounds hN hm.2
  unfold fejerW2
  refine ⟨mul_nonneg h10 h20, ?_⟩
  calc
    fejerW1 N m.1 * fejerW1 N m.2 ≤ 1 * fejerW1 N m.2 :=
      mul_le_mul_of_nonneg_right h11 h20
    _ ≤ 1 := by linarith

private lemma fejerW2_zero {N : ℕ} : fejerW2 N (0, 0) = 1 := by
  unfold fejerW2 fejerW1
  simp

private lemma fejer1D_expI_eq {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) :
    (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (fejerW1 N m : ℂ) * expI (-(2 * Real.pi * (m : ℝ) * δ))) =
      ((‖∑ k ∈ Finset.range N, expI (-(2 * Real.pi * (k : ℝ) * δ))‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) := by
  have hN_ne : (N : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hN))
  set S : ℂ := ∑ k ∈ Finset.range N, expI (-(2 * Real.pi * (k : ℝ) * δ))
  have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * (starRingEnd ℂ) S := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hprod : S * (starRingEnd ℂ) S =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        expI (-(2 * Real.pi * (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * δ)) := by
    dsimp [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conj_expI, neg_neg, ← expI_add]
    congr 1
    push_cast
    ring
  rw [hprod, sum_range_sub_range_eq_fejer (fun m => expI (-(2 * Real.pi * (m : ℝ) * δ))) N]
    at hnorm
  calc
    (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (fejerW1 N m : ℂ) * expI (-(2 * Real.pi * (m : ℝ) * δ)))
      = (((N : ℝ) : ℂ))⁻¹ *
          (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (((N : ℝ) - |(m : ℝ)| : ℝ) : ℂ) * expI (-(2 * Real.pi * (m : ℝ) * δ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold fejerW1
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hNc]
    _ = (((N : ℝ) : ℂ))⁻¹ * ((‖S‖ ^ 2 : ℝ) : ℂ) := by rw [← hnorm]
    _ = ((‖S‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring

private noncomputable def xiCoord (L : ℝ) (k : ℤ) : ℝ :=
  (k : ℝ) / (4 * L)

private noncomputable def phiMode (L : ℝ) (P : Finset Plane) (m : ℤ × ℤ) : ℂ :=
  ((1 / (4 * L) : ℝ) : ℂ) *
    ((∑ p ∈ P, expI (-(2 * Real.pi * (xiCoord L m.1 * p 0 + xiCoord L m.2 * p 1)))) -
      if m = (0, 0) then ((16 * L ^ 2 : ℝ) : ℂ) else 0)

/-- **Cassels–Montgomery Discrete Fejér Lower Bound:** For every `L_nat ≥ 1` (`L = (L_nat : ℝ)`,
`N = 8 * L_nat`) and *every* finite set `P : Finset Plane`,
`16 * L ^ 2 ≤ ∑ m ∈ modeBox N, ‖phiMode L P m‖ ^ 2`. -/
private theorem sum_norm_sq_phiMode_ge {L_nat : ℕ} (hL_nat : 1 ≤ L_nat) (P : Finset Plane) :
    let L : ℝ := (L_nat : ℝ)
    let N : ℕ := 8 * L_nat
    16 * L ^ 2 ≤ ∑ m ∈ modeBox N, ‖phiMode L P m‖ ^ 2 := by
  intro L N
  have hL_pos : 0 < L := by
    dsimp [L]
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hL_nat)
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have h0_mem : ((0 : ℤ), (0 : ℤ)) ∈ modeBox N := by
    simp only [modeBox, Finset.mem_product, Finset.mem_Icc]
    omega
  let E : ℤ × ℤ → ℂ := fun m =>
    ∑ p ∈ P, expI (-(2 * Real.pi * (xiCoord L m.1 * p 0 + xiCoord L m.2 * p 1)))
  have hw_le : ∑ m ∈ modeBox N, fejerW2 N m * ‖phiMode L P m‖ ^ 2 ≤
      ∑ m ∈ modeBox N, ‖phiMode L P m‖ ^ 2 := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hwb := fejerW2_bounds hN1 hm
    calc
      fejerW2 N m * ‖phiMode L P m‖ ^ 2 ≤ 1 * ‖phiMode L P m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hwb.2 (sq_nonneg _)
      _ = ‖phiMode L P m‖ ^ 2 := one_mul _
  have hE0 : E (0, 0) = ((P.card : ℝ) : ℂ) := by
    dsimp [E, xiCoord]
    simp [expI_zero]
  have hphi_ne0 : ∀ m : ℤ × ℤ, m ≠ (0, 0) →
      ‖phiMode L P m‖ ^ 2 = (1 / (16 * L ^ 2)) * ‖E m‖ ^ 2 := by
    intro m hm
    unfold phiMode
    simp only [hm, ↓reduceIte, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < 1 / (4 * L) by positivity)]
    change (1 / (4 * L) * ‖E m‖) ^ 2 = _
    ring
  have hphi_0 : ‖phiMode L P (0, 0)‖ ^ 2 =
      ((P.card : ℝ) - 16 * L ^ 2) ^ 2 / (16 * L ^ 2) := by
    unfold phiMode
    change ‖((1 / (4 * L) : ℝ) : ℂ) * (E (0, 0) - if ((0 : ℤ), (0 : ℤ)) = (0, 0) then
      ((16 * L ^ 2 : ℝ) : ℂ) else 0)‖ ^ 2 = _
    simp only [↓reduceIte, hE0]
    have hcast : (((P.card : ℝ) : ℂ) - ((16 * L ^ 2 : ℝ) : ℂ)) =
        ((((P.card : ℝ) - 16 * L ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp [ne_of_gt hL_pos]
    ring
  have hE0_norm : ‖E (0, 0)‖ ^ 2 = (P.card : ℝ) ^ 2 := by
    rw [hE0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsplit_phi : (∑ m ∈ modeBox N, fejerW2 N m * ‖phiMode L P m‖ ^ 2) =
      (‖phiMode L P (0, 0)‖ ^ 2 - (1 / (16 * L ^ 2)) * ‖E (0, 0)‖ ^ 2) +
        (1 / (16 * L ^ 2)) * ∑ m ∈ modeBox N, fejerW2 N m * ‖E m‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ h0_mem,
      ← Finset.add_sum_erase (modeBox N) (fun m => fejerW2 N m * ‖E m‖ ^ 2) h0_mem,
      fejerW2_zero, one_mul, one_mul]
    have herase_eq : (∑ m ∈ (modeBox N).erase (0, 0), fejerW2 N m * ‖phiMode L P m‖ ^ 2) =
        (1 / (16 * L ^ 2)) * ∑ m ∈ (modeBox N).erase (0, 0), fejerW2 N m * ‖E m‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hphi_ne0 m (Finset.ne_of_mem_erase hm)]
      ring
    rw [herase_eq]
    ring
  have hsum_E_ge : (P.card : ℝ) * (N : ℝ) ^ 2 ≤ ∑ m ∈ modeBox N, fejerW2 N m * ‖E m‖ ^ 2 := by
    have hEm_expand : ∀ m : ℤ × ℤ, ‖E m‖ ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P,
          (expI (-(2 * Real.pi *
            ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
             (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re := by
      intro m
      rw [← Complex.normSq_eq_norm_sq]
      have hmc : ((Complex.normSq (E m) : ℝ) : ℂ) = E m * (starRingEnd ℂ) (E m) :=
        (Complex.mul_conj (E m)).symm
      have hre := congrArg Complex.re hmc
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      dsimp [E]
      rw [map_sum, Finset.sum_mul, complex_re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, complex_re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [conj_expI, neg_neg, ← expI_add]
      congr 2
      dsimp [xiCoord]
      ring
    have hswap : (∑ m ∈ modeBox N, fejerW2 N m * ‖E m‖ ^ 2) =
        ∑ p ∈ P, ∑ q ∈ P,
          ∑ m ∈ modeBox N,
            fejerW2 N m *
              (expI (-(2 * Real.pi *
                ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
                 (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re := by
      simp_rw [hEm_expand, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    rw [hswap]
    have hpair_eval : ∀ p q : Plane,
        (∑ m ∈ modeBox N,
          fejerW2 N m *
            (expI (-(2 * Real.pi *
              ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
               (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re) =
          (‖∑ k ∈ Finset.range N, expI (-(2 * Real.pi * (k : ℝ) * ((p 0 - q 0) / (4 * L))))‖ ^ 2 /
            (N : ℝ)) *
          (‖∑ k ∈ Finset.range N, expI (-(2 * Real.pi * (k : ℝ) * ((p 1 - q 1) / (4 * L))))‖ ^ 2 /
            (N : ℝ)) := by
      intro p q
      set δ₀ : ℝ := (p 0 - q 0) / (4 * L)
      set δ₁ : ℝ := (p 1 - q 1) / (4 * L)
      have h2d_c : (∑ m ∈ modeBox N,
            (fejerW2 N m : ℂ) * expI (-(2 * Real.pi * ((m.1 : ℝ) * δ₀ + (m.2 : ℝ) * δ₁)))) =
          ((∑ m₁ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (fejerW1 N m₁ : ℂ) * expI (-(2 * Real.pi * (m₁ : ℝ) * δ₀))) *
            (∑ m₂ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (fejerW1 N m₂ : ℂ) * expI (-(2 * Real.pi * (m₂ : ℝ) * δ₁)))) := by
        unfold modeBox
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        unfold fejerW2
        have hexp_split : expI (-(2 * Real.pi * ((m₁ : ℝ) * δ₀ + (m₂ : ℝ) * δ₁))) =
            expI (-(2 * Real.pi * (m₁ : ℝ) * δ₀)) * expI (-(2 * Real.pi * (m₂ : ℝ) * δ₁)) := by
          rw [← expI_add]
          congr 1
          ring
        rw [hexp_split]
        push_cast
        ring
      rw [fejer1D_expI_eq hN1 δ₀, fejer1D_expI_eq hN1 δ₁, ← Complex.ofReal_mul] at h2d_c
      have hre := congrArg Complex.re h2d_c
      simp only [Complex.ofReal_re] at hre
      rw [← hre, complex_re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Complex.mul_re]
    have hdiag_le : ∀ p ∈ P,
        (N : ℝ) ^ 2 ≤
          ∑ q ∈ P,
            ∑ m ∈ modeBox N,
              fejerW2 N m *
                (expI (-(2 * Real.pi *
                  ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
                   (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re := by
      intro p hp
      rw [← Finset.add_sum_erase _ _ hp]
      have hdiag : (∑ m ∈ modeBox N,
            fejerW2 N m *
              (expI (-(2 * Real.pi *
                ((m.1 : ℝ) * ((p 0 - p 0) / (4 * L)) +
                 (m.2 : ℝ) * ((p 1 - p 1) / (4 * L)))))).re) = (N : ℝ) ^ 2 := by
        rw [hpair_eval p p]
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hN1))
        simp only [sub_self, zero_div, mul_zero, neg_zero, expI_zero, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
        field_simp [hN_ne]
      have hoff : 0 ≤ ∑ q ∈ P.erase p,
            ∑ m ∈ modeBox N,
              fejerW2 N m *
                (expI (-(2 * Real.pi *
                  ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
                   (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re := by
        refine Finset.sum_nonneg fun q _ => ?_
        rw [hpair_eval p q]
        positivity
      linarith
    calc
      (P.card : ℝ) * (N : ℝ) ^ 2 = ∑ _p ∈ P, (N : ℝ) ^ 2 := by
        simp
      _ ≤ ∑ p ∈ P, ∑ q ∈ P,
            ∑ m ∈ modeBox N,
              fejerW2 N m *
                (expI (-(2 * Real.pi *
                  ((m.1 : ℝ) * ((p 0 - q 0) / (4 * L)) +
                   (m.2 : ℝ) * ((p 1 - q 1) / (4 * L)))))).re :=
        Finset.sum_le_sum hdiag_le
  have hN_eq : (N : ℝ) = 8 * L := by
    dsimp [N, L]
    push_cast
    ring
  have hcomb : 16 * L ^ 2 ≤ ∑ m ∈ modeBox N, fejerW2 N m * ‖phiMode L P m‖ ^ 2 := by
    rw [hsplit_phi, hphi_0, hE0_norm]
    have hmul_E := mul_le_mul_of_nonneg_left hsum_E_ge (show 0 ≤ 1 / (16 * L ^ 2) by positivity)
    have halg : ((P.card : ℝ) - 16 * L ^ 2) ^ 2 / (16 * L ^ 2) -
        (1 / (16 * L ^ 2)) * (P.card : ℝ) ^ 2 +
        (1 / (16 * L ^ 2)) * ((P.card : ℝ) * (N : ℝ) ^ 2) =
        16 * L ^ 2 + 2 * (P.card : ℝ) := by
      rw [hN_eq]
      field_simp [ne_of_gt hL_pos]
      ring
    have hcard_nonneg : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    linarith
  exact le_trans hcomb hw_le

/-! ### Part 2: 2D Box Integral `boxInt` & Elementary Finite-Sum Bessel Inequality -/

private def BoxNice {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ → E) : Prop :=
  StronglyMeasurable (Function.uncurry f) ∧ ∃ M : ℝ, ∀ x₀ x₁ : ℝ, ‖f x₀ x₁‖ ≤ M

private noncomputable def boxInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (f : ℝ → ℝ → E) : E :=
  ∫ x₀ in (-2 * L)..(2 * L), ∫ x₁ in (-2 * L)..(2 * L), f x₀ x₁

private lemma BoxNice.inner_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → ℝ → E} (hf : BoxNice f) (x₀ a b : ℝ) :
    IntervalIntegrable (f x₀) volume a b := by
  rcases hf with ⟨hsm, M, hM⟩
  have hm : StronglyMeasurable (f x₀) :=
    hsm.comp_measurable (measurable_const.prodMk measurable_id)
  exact (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ => M) volume a b).mono_fun'
    hm.aestronglyMeasurable (ae_of_all _ fun x₁ => hM x₀ x₁)

private lemma BoxNice.outer_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : BoxNice f) (a b c d : ℝ) :
    IntervalIntegrable (fun x₀ : ℝ => ∫ x₁ in a..b, f x₀ x₁) volume c d := by
  rcases hf with ⟨hsm, M, hM⟩
  set B : ℝ := max M 0
  have hsm_out : StronglyMeasurable (fun x₀ : ℝ => ∫ x₁ in a..b, f x₀ x₁) := by
    have h1 : StronglyMeasurable (fun x₀ : ℝ => ∫ x₁ in Ioc a b, f x₀ x₁) :=
      hsm.integral_prod_right'
    have h2 : StronglyMeasurable (fun x₀ : ℝ => ∫ x₁ in Ioc b a, f x₀ x₁) :=
      hsm.integral_prod_right'
    exact h1.sub h2
  refine (continuous_const.intervalIntegrable c d :
      IntervalIntegrable (fun _ => B * |b - a|) volume c d).mono_fun'
    hsm_out.aestronglyMeasurable (ae_of_all _ fun x₀ => ?_)
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x₁ _ =>
    (hM x₀ x₁).trans (le_max_left M 0)

private lemma boxNice_const {E : Type*} [NormedAddCommGroup E] (c : E) :
    BoxNice (fun _ _ => c) :=
  ⟨stronglyMeasurable_const, ‖c‖, fun _ _ => le_rfl⟩

private lemma BoxNice.add {E : Type*} [NormedAddCommGroup E] {f g : ℝ → ℝ → E}
    (hf : BoxNice f) (hg : BoxNice g) : BoxNice (fun x₀ x₁ => f x₀ x₁ + g x₀ x₁) := by
  rcases hf with ⟨hsmf, Mf, hMf⟩
  rcases hg with ⟨hsmg, Mg, hMg⟩
  exact ⟨hsmf.add hsmg, Mf + Mg, fun x₀ x₁ =>
    (norm_add_le _ _).trans (add_le_add (hMf x₀ x₁) (hMg x₀ x₁))⟩

private lemma BoxNice.sub {E : Type*} [NormedAddCommGroup E] {f g : ℝ → ℝ → E}
    (hf : BoxNice f) (hg : BoxNice g) : BoxNice (fun x₀ x₁ => f x₀ x₁ - g x₀ x₁) := by
  rcases hf with ⟨hsmf, Mf, hMf⟩
  rcases hg with ⟨hsmg, Mg, hMg⟩
  exact ⟨hsmf.sub hsmg, Mf + Mg, fun x₀ x₁ =>
    (norm_sub_le _ _).trans (add_le_add (hMf x₀ x₁) (hMg x₀ x₁))⟩

private lemma BoxNice.const_mul_complex {f : ℝ → ℝ → ℂ} (c : ℂ) (hf : BoxNice f) :
    BoxNice (fun x₀ x₁ => c * f x₀ x₁) := by
  rcases hf with ⟨hsm, M, hM⟩
  refine ⟨stronglyMeasurable_const.mul hsm, ‖c‖ * max M 0, fun x₀ x₁ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM x₀ x₁).trans (le_max_left M 0)) (norm_nonneg c)

private lemma BoxNice.mul_complex {f g : ℝ → ℝ → ℂ} (hf : BoxNice f) (hg : BoxNice g) :
    BoxNice (fun x₀ x₁ => f x₀ x₁ * g x₀ x₁) := by
  rcases hf with ⟨hsmf, Mf, hMf⟩
  rcases hg with ⟨hsmg, Mg, hMg⟩
  refine ⟨hsmf.mul hsmg, max Mf 0 * max Mg 0, fun x₀ x₁ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hMf x₀ x₁).trans (le_max_left Mf 0))
    ((hMg x₀ x₁).trans (le_max_left Mg 0)) (norm_nonneg _) (le_max_right Mf 0)

private lemma BoxNice.mul_real {f g : ℝ → ℝ → ℝ} (hf : BoxNice f) (hg : BoxNice g) :
    BoxNice (fun x₀ x₁ => f x₀ x₁ * g x₀ x₁) := by
  rcases hf with ⟨hsmf, Mf, hMf⟩
  rcases hg with ⟨hsmg, Mg, hMg⟩
  refine ⟨hsmf.mul hsmg, max Mf 0 * max Mg 0, fun x₀ x₁ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hMf x₀ x₁).trans (le_max_left Mf 0))
    ((hMg x₀ x₁).trans (le_max_left Mg 0)) (norm_nonneg _) (le_max_right Mf 0)

private lemma BoxNice.ofReal {f : ℝ → ℝ → ℝ} (hf : BoxNice f) :
    BoxNice (fun x₀ x₁ => ((f x₀ x₁ : ℝ) : ℂ)) := by
  rcases hf with ⟨hsm, M, hM⟩
  refine ⟨Complex.continuous_ofReal.comp_stronglyMeasurable hsm, M, fun x₀ x₁ => ?_⟩
  simpa only [Complex.norm_real] using hM x₀ x₁

private lemma BoxNice.re {f : ℝ → ℝ → ℂ} (hf : BoxNice f) :
    BoxNice (fun x₀ x₁ => (f x₀ x₁).re) := by
  rcases hf with ⟨hsm, M, hM⟩
  refine ⟨Complex.continuous_re.comp_stronglyMeasurable hsm, M, fun x₀ x₁ => ?_⟩
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (f x₀ x₁)).trans (hM x₀ x₁)

private lemma BoxNice.conj {f : ℝ → ℝ → ℂ} (hf : BoxNice f) :
    BoxNice (fun x₀ x₁ => (starRingEnd ℂ) (f x₀ x₁)) := by
  rcases hf with ⟨hsm, M, hM⟩
  refine ⟨Complex.conjCLE.continuous.comp_stronglyMeasurable hsm, M, fun x₀ x₁ => ?_⟩
  simpa only [RCLike.norm_conj] using hM x₀ x₁

private lemma boxNice_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → ℝ → E} (hf : ∀ i ∈ s, BoxNice (f i)) :
    BoxNice (fun x₀ x₁ => ∑ i ∈ s, f i x₀ x₁) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using boxNice_const (0 : E)
  | @insert a s ha ih =>
    have hfa : BoxNice (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : BoxNice (fun x₀ x₁ => ∑ i ∈ s, f i x₀ x₁) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := hfa.add hfs
    convert hadd using 1
    ext x₀ x₁
    exact Finset.sum_insert ha

private lemma boxNice_diskInd_shift (r a₀ a₁ : ℝ) :
    BoxNice (fun x₀ x₁ => diskInd r (x₀ + a₀) (x₁ + a₁)) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | (q.1 + a₀) ^ 2 + (q.2 + a₁) ^ 2 ≤ r ^ 2}
  have hclosed : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hfun : Function.uncurry (fun x₀ x₁ => diskInd r (x₀ + a₀) (x₁ + a₁)) =
      S.indicator (fun _ => (1 : ℝ)) := by
    ext ⟨x₀, x₁⟩
    unfold diskInd
    by_cases h : (x₀ + a₀) ^ 2 + (x₁ + a₁) ^ 2 ≤ r ^ 2
    · simp [S, h]
    · simp [S, h]
  refine ⟨?_, 1, fun x₀ x₁ => ?_⟩
  · rw [hfun]
    exact stronglyMeasurable_const.indicator hclosed.measurableSet
  · dsimp only [diskInd]
    split_ifs <;> norm_num

private lemma boxInt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℝ) {f g : ℝ → ℝ → E} (hf : BoxNice f) (hg : BoxNice g) :
    boxInt L (fun x₀ x₁ => f x₀ x₁ + g x₀ x₁) = boxInt L f + boxInt L g := by
  unfold boxInt
  have hcongr : (fun x₀ : ℝ => ∫ x₁ in (-2 * L)..(2 * L), (f x₀ x₁ + g x₀ x₁)) =
      fun x₀ : ℝ => (∫ x₁ in (-2 * L)..(2 * L), f x₀ x₁) +
        (∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) := by
    ext x₀
    exact intervalIntegral.integral_add (hf.inner_integrable x₀ _ _) (hg.inner_integrable x₀ _ _)
  rw [intervalIntegral.integral_congr fun x₀ _ => congrFun hcongr x₀]
  exact intervalIntegral.integral_add (hf.outer_integrable _ _ _ _) (hg.outer_integrable _ _ _ _)

private lemma boxInt_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℝ) {f g : ℝ → ℝ → E} (hf : BoxNice f) (hg : BoxNice g) :
    boxInt L (fun x₀ x₁ => f x₀ x₁ - g x₀ x₁) = boxInt L f - boxInt L g := by
  unfold boxInt
  have hcongr : (fun x₀ : ℝ => ∫ x₁ in (-2 * L)..(2 * L), (f x₀ x₁ - g x₀ x₁)) =
      fun x₀ : ℝ => (∫ x₁ in (-2 * L)..(2 * L), f x₀ x₁) -
        (∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) := by
    ext x₀
    exact intervalIntegral.integral_sub (hf.inner_integrable x₀ _ _) (hg.inner_integrable x₀ _ _)
  rw [intervalIntegral.integral_congr fun x₀ _ => congrFun hcongr x₀]
  exact intervalIntegral.integral_sub (hf.outer_integrable _ _ _ _) (hg.outer_integrable _ _ _ _)

private lemma boxInt_const_mul_complex (L : ℝ) (c : ℂ) (f : ℝ → ℝ → ℂ) :
    boxInt L (fun x₀ x₁ => c * f x₀ x₁) = c * boxInt L f := by
  unfold boxInt
  simp_rw [intervalIntegral.integral_const_mul]

private lemma boxInt_const_mul_real (L : ℝ) (c : ℝ) (f : ℝ → ℝ → ℝ) :
    boxInt L (fun x₀ x₁ => c * f x₀ x₁) = c * boxInt L f := by
  unfold boxInt
  simp_rw [intervalIntegral.integral_const_mul]

private lemma boxInt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (s : Finset ι) {f : ι → ℝ → ℝ → E}
    (hf : ∀ i ∈ s, BoxNice (f i)) :
    boxInt L (fun x₀ x₁ => ∑ i ∈ s, f i x₀ x₁) = ∑ i ∈ s, boxInt L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold boxInt
    simp
  | @insert a s ha ih =>
    have hfa : BoxNice (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : BoxNice (fun x₀ x₁ => ∑ i ∈ s, f i x₀ x₁) :=
      boxNice_finset_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hcongr : boxInt L (fun x₀ x₁ => ∑ i ∈ insert a s, f i x₀ x₁) =
        boxInt L (fun x₀ x₁ => f a x₀ x₁ + ∑ i ∈ s, f i x₀ x₁) := by
      unfold boxInt
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => Finset.sum_insert ha
    rw [hcongr, boxInt_add L hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private lemma boxInt_re (L : ℝ) {f : ℝ → ℝ → ℂ} (hf : BoxNice f) :
    boxInt L (fun x₀ x₁ => (f x₀ x₁).re) = (boxInt L f).re := by
  unfold boxInt
  have hinner : ∀ x₀ : ℝ,
      (∫ x₁ in (-2 * L)..(2 * L), (f x₀ x₁).re) =
        (∫ x₁ in (-2 * L)..(2 * L), f x₀ x₁).re := fun x₀ =>
    Complex.reCLM.intervalIntegral_comp_comm (hf.inner_integrable x₀ _ _)
  rw [intervalIntegral.integral_congr fun x₀ _ => hinner x₀]
  exact Complex.reCLM.intervalIntegral_comp_comm (hf.outer_integrable _ _ _ _)

private lemma boxInt_nonneg {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ}
    (hf : ∀ x₀ x₁ : ℝ, 0 ≤ f x₀ x₁) :
    0 ≤ boxInt L f := by
  unfold boxInt
  have hab : -2 * L ≤ 2 * L := by linarith
  refine intervalIntegral.integral_nonneg hab fun x₀ _ => ?_
  exact intervalIntegral.integral_nonneg hab fun x₁ _ => hf x₀ x₁

private noncomputable def basisMode (L : ℝ) (m : ℤ × ℤ) (x₀ x₁ : ℝ) : ℂ :=
  ((1 / (4 * L) : ℝ) : ℂ) * expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁))

private noncomputable def conjBasisMode (L : ℝ) (m : ℤ × ℤ) (x₀ x₁ : ℝ) : ℂ :=
  ((1 / (4 * L) : ℝ) : ℂ) * expI (-(2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)))

private lemma conj_basisMode (L : ℝ) (m : ℤ × ℤ) (x₀ x₁ : ℝ) :
    (starRingEnd ℂ) (basisMode L m x₀ x₁) = conjBasisMode L m x₀ x₁ := by
  unfold basisMode conjBasisMode
  rw [map_mul, Complex.conj_ofReal, conj_expI]

private lemma boxNice_basisMode (L : ℝ) (m : ℤ × ℤ) : BoxNice (basisMode L m) := by
  refine ⟨?_, |1 / (4 * L)|, fun x₀ x₁ => ?_⟩
  · have hcont : Continuous (Function.uncurry (basisMode L m)) := by
      change Continuous (fun p : ℝ × ℝ =>
        ((1 / (4 * L) : ℝ) : ℂ) *
          expI (2 * Real.pi * (xiCoord L m.1 * p.1 + xiCoord L m.2 * p.2)))
      exact continuous_const.mul (continuous_expI_comp (by dsimp [xiCoord]; fun_prop))
    exact hcont.stronglyMeasurable
  · unfold basisMode
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_expI, mul_one]

private lemma boxNice_conjBasisMode (L : ℝ) (m : ℤ × ℤ) : BoxNice (conjBasisMode L m) := by
  have h := (boxNice_basisMode L m).conj
  convert h using 1
  ext x₀ x₁
  exact (conj_basisMode L m x₀ x₁).symm

private noncomputable def fourierCoeff (L : ℝ) (f : ℝ → ℝ → ℝ) (m : ℤ × ℤ) : ℂ :=
  boxInt L (fun x₀ x₁ => ((f x₀ x₁ : ℝ) : ℂ) * conjBasisMode L m x₀ x₁)

private lemma boxInt_basisMode_mul_conj {L : ℝ} (hL : 0 < L) (m n : ℤ × ℤ) :
    boxInt L (fun x₀ x₁ => basisMode L m x₀ x₁ * conjBasisMode L n x₀ x₁) =
      if m = n then 1 else 0 := by
  unfold boxInt basisMode conjBasisMode
  have hprod : ∀ x₀ x₁ : ℝ,
      (((1 / (4 * L) : ℝ) : ℂ) * expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁))) *
        (((1 / (4 * L) : ℝ) : ℂ) *
          expI (-(2 * Real.pi * (xiCoord L n.1 * x₀ + xiCoord L n.2 * x₁)))) =
        ((1 / (16 * L ^ 2) : ℝ) : ℂ) *
          expI (2 * Real.pi * ((m.1 - n.1 : ℤ) : ℝ) * x₀ / (4 * L)) *
          expI (2 * Real.pi * ((m.2 - n.2 : ℤ) : ℝ) * x₁ / (4 * L)) := by
    intro x₀ x₁
    have hexp : expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)) *
        expI (-(2 * Real.pi * (xiCoord L n.1 * x₀ + xiCoord L n.2 * x₁))) =
        expI (2 * Real.pi * ((m.1 - n.1 : ℤ) : ℝ) * x₀ / (4 * L)) *
          expI (2 * Real.pi * ((m.2 - n.2 : ℤ) : ℝ) * x₁ / (4 * L)) := by
      rw [← expI_add, ← expI_add]
      congr 1
      dsimp [xiCoord]
      push_cast
      ring
    calc
      (((1 / (4 * L) : ℝ) : ℂ) * expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁))) *
          (((1 / (4 * L) : ℝ) : ℂ) *
            expI (-(2 * Real.pi * (xiCoord L n.1 * x₀ + xiCoord L n.2 * x₁))))
        = (((1 / (4 * L) : ℝ) : ℂ) * ((1 / (4 * L) : ℝ) : ℂ)) *
            (expI (2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)) *
              expI (-(2 * Real.pi * (xiCoord L n.1 * x₀ + xiCoord L n.2 * x₁)))) := by ring
      _ = ((1 / (16 * L ^ 2) : ℝ) : ℂ) *
            expI (2 * Real.pi * ((m.1 - n.1 : ℤ) : ℝ) * x₀ / (4 * L)) *
            expI (2 * Real.pi * ((m.2 - n.2 : ℤ) : ℝ) * x₁ / (4 * L)) := by
            rw [hexp]
            push_cast
            ring
  simp_rw [hprod, intervalIntegral.integral_const_mul, integral_expI_mode hL (m.2 - n.2),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_expI_mode hL (m.1 - n.1)]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ↓reduceIte]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL)
    push_cast
    field_simp [hLc]
    ring
  · simp only [hmn, ↓reduceIte]
    have hne : m.1 - n.1 ≠ 0 ∨ m.2 - n.2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hmn
      ext
      · omega
      · omega
    rcases hne with h1 | h2
    · simp [h1]
    · simp [h2]

/-- **Elementary Finite-Sum Bessel Inequality on `[-2L, 2L]²`:** For any `0 < L`, any bounded
strongly measurable `f : ℝ → ℝ → ℝ`, and any finite mode set `S : Finset (ℤ × ℤ)`,
`∑ m ∈ S, ‖fourierCoeff L f m‖ ^ 2 ≤ boxInt L (fun x₀ x₁ => (f x₀ x₁) ^ 2)`. -/
private theorem bessel_boxInt_le {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ} (hf : BoxNice f)
    (S : Finset (ℤ × ℤ)) :
    (∑ m ∈ S, ‖fourierCoeff L f m‖ ^ 2) ≤ boxInt L (fun x₀ x₁ => (f x₀ x₁) ^ 2) := by
  let P : ℝ → ℝ → ℂ := fun x₀ x₁ => ∑ m ∈ S, fourierCoeff L f m * basisMode L m x₀ x₁
  have hP_nice : BoxNice P :=
    boxNice_finset_sum S fun m _ => (boxNice_basisMode L m).const_mul_complex _
  have hf2_nice : BoxNice (fun x₀ x₁ => (f x₀ x₁) ^ 2) := by
    convert hf.mul_real hf using 1
    ext x₀ x₁
    exact sq (f x₀ x₁)
  have hcross_nice : BoxNice (fun x₀ x₁ =>
      (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) :=
    (hf.ofReal.mul_complex hP_nice.conj).re
  have hP2_nice : BoxNice (fun x₀ x₁ => (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re) :=
    (hP_nice.mul_complex hP_nice.conj).re
  have hpt : ∀ x₀ x₁ : ℝ,
      ‖((f x₀ x₁ : ℝ) : ℂ) - P x₀ x₁‖ ^ 2 =
        (f x₀ x₁) ^ 2 - 2 * (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re +
          (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re := by
    intro x₀ x₁
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnonneg : 0 ≤ boxInt L (fun x₀ x₁ => ‖((f x₀ x₁ : ℝ) : ℂ) - P x₀ x₁‖ ^ 2) :=
    boxInt_nonneg (le_of_lt hL) fun _ _ => sq_nonneg _
  have hexpand : boxInt L (fun x₀ x₁ => ‖((f x₀ x₁ : ℝ) : ℂ) - P x₀ x₁‖ ^ 2) =
      boxInt L (fun x₀ x₁ => (f x₀ x₁) ^ 2) -
        2 * boxInt L (fun x₀ x₁ => (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) +
        boxInt L (fun x₀ x₁ => (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re) := by
    have hcongr : boxInt L (fun x₀ x₁ => ‖((f x₀ x₁ : ℝ) : ℂ) - P x₀ x₁‖ ^ 2) =
        boxInt L (fun x₀ x₁ =>
          ((f x₀ x₁) ^ 2 - 2 * (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) +
            (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re) := by
      unfold boxInt
      exact intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => hpt x₀ x₁
    have h2cross : BoxNice (fun x₀ x₁ =>
        2 * (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) :=
      (boxNice_const (2 : ℝ)).mul_real hcross_nice
    rw [hcongr, boxInt_add L (hf2_nice.sub h2cross) hP2_nice,
      boxInt_sub L hf2_nice h2cross, boxInt_const_mul_real]
  have hcross_eval : boxInt L (fun x₀ x₁ =>
      (((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)).re) =
      ∑ m ∈ S, ‖fourierCoeff L f m‖ ^ 2 := by
    rw [boxInt_re L (hf.ofReal.mul_complex hP_nice.conj)]
    have hsum_eq : boxInt L (fun x₀ x₁ => ((f x₀ x₁ : ℝ) : ℂ) * (starRingEnd ℂ) (P x₀ x₁)) =
        boxInt L (fun x₀ x₁ =>
          ∑ m ∈ S, (starRingEnd ℂ) (fourierCoeff L f m) *
            (((f x₀ x₁ : ℝ) : ℂ) * conjBasisMode L m x₀ x₁)) := by
      unfold boxInt
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => ?_
      dsimp [P]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, conj_basisMode]
      ring
    rw [hsum_eq, boxInt_finset_sum L S fun m _ =>
      (hf.ofReal.mul_complex (boxNice_conjBasisMode L m)).const_mul_complex _]
    rw [complex_re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [boxInt_const_mul_complex]
    change ((starRingEnd ℂ) (fourierCoeff L f m) * fourierCoeff L f m).re = _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hP2_eval : boxInt L (fun x₀ x₁ => (P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)).re) =
      ∑ m ∈ S, ‖fourierCoeff L f m‖ ^ 2 := by
    rw [boxInt_re L (hP_nice.mul_complex hP_nice.conj)]
    have hsum_eq : boxInt L (fun x₀ x₁ => P x₀ x₁ * (starRingEnd ℂ) (P x₀ x₁)) =
        boxInt L (fun x₀ x₁ =>
          ∑ m ∈ S, ∑ n ∈ S,
            (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
              (basisMode L m x₀ x₁ * conjBasisMode L n x₀ x₁)) := by
      unfold boxInt
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => ?_
      dsimp [P]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, conj_basisMode]
      ring
    rw [hsum_eq, boxInt_finset_sum L S fun m _ =>
      boxNice_finset_sum S fun n _ =>
        ((boxNice_basisMode L m).mul_complex (boxNice_conjBasisMode L n)).const_mul_complex _]
    rw [complex_re_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [boxInt_finset_sum L S fun n _ =>
      ((boxNice_basisMode L m).mul_complex (boxNice_conjBasisMode L n)).const_mul_complex _]
    have horth : (∑ n ∈ S, boxInt L (fun x₀ x₁ =>
          (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
            (basisMode L m x₀ x₁ * conjBasisMode L n x₀ x₁))) =
        fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f m) := by
      calc
        (∑ n ∈ S, boxInt L (fun x₀ x₁ =>
            (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
              (basisMode L m x₀ x₁ * conjBasisMode L n x₀ x₁)))
          = ∑ n ∈ S, (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
              (if m = n then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [boxInt_const_mul_complex, boxInt_basisMode_mul_conj hL m n]
        _ = fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f m) := by
            rw [← Finset.add_sum_erase _ _ hm]
            simp only [↓reduceIte, mul_one]
            have hzero : (∑ n ∈ S.erase m,
                (fourierCoeff L f m * (starRingEnd ℂ) (fourierCoeff L f n)) *
                  (if m = n then (1 : ℂ) else 0)) = 0 := by
              refine Finset.sum_eq_zero fun n hn => ?_
              have hne : m ≠ n := (Finset.ne_of_mem_erase hn).symm
              simp [hne]
            rw [hzero, add_zero]
    rw [horth, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  linarith

/-! ### Part 3: Periodic 9-Shift Discrepancy, Factorization, Frame Split & `beck_1987_lower_bound` -/

private def shifts3 : Finset ℤ := {-1, 0, 1}

private lemma sum_shifts3 {E : Type*} [AddCommMonoid E] (g : ℤ → E) :
    ∑ k ∈ shifts3, g k = g (-1) + g 0 + g 1 := by
  unfold shifts3
  have h1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
  have h2 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]

private noncomputable def perKernel (L r u₀ u₁ : ℝ) : ℝ :=
  ∑ k₀ ∈ shifts3, ∑ k₁ ∈ shifts3,
    diskInd r (u₀ + 4 * L * (k₀ : ℝ)) (u₁ + 4 * L * (k₁ : ℝ))

private noncomputable def perDisc (L r : ℝ) (P : Finset Plane) (x₀ x₁ : ℝ) : ℝ :=
  (∑ p ∈ P, perKernel L r (x₀ - p 0) (x₁ - p 1)) - Real.pi * r ^ 2

private lemma boxNice_perKernel_shift (L r p₀ p₁ : ℝ) :
    BoxNice (fun x₀ x₁ => perKernel L r (x₀ - p₀) (x₁ - p₁)) := by
  unfold perKernel
  refine boxNice_finset_sum shifts3 fun k₀ _ =>
    boxNice_finset_sum shifts3 fun k₁ _ => ?_
  have h := boxNice_diskInd_shift r (-p₀ + 4 * L * (k₀ : ℝ)) (-p₁ + 4 * L * (k₁ : ℝ))
  convert h using 1
  ext x₀ x₁
  congr 1 <;> ring

private lemma boxNice_perDisc (L r : ℝ) (P : Finset Plane) :
    BoxNice (perDisc L r P) :=
  (boxNice_finset_sum P fun p _ => boxNice_perKernel_shift L r (p 0) (p 1)).sub
    (boxNice_const (Real.pi * r ^ 2))

private noncomputable def omegaNorm (L : ℝ) (m : ℤ × ℤ) : ℝ :=
  Real.sqrt ((2 * Real.pi * xiCoord L m.1) ^ 2 + (2 * Real.pi * xiCoord L m.2) ^ 2)

private lemma omegaNorm_nonneg (L : ℝ) (m : ℤ × ℤ) : 0 ≤ omegaNorm L m :=
  Real.sqrt_nonneg _

private lemma omegaNorm_zero (L : ℝ) : omegaNorm L (0, 0) = 0 := by
  unfold omegaNorm xiCoord
  simp

private lemma omegaNorm_le_thirty_two {L_nat : ℕ} (hL_nat : 1 ≤ L_nat)
    {m : ℤ × ℤ} (hm : m ∈ modeBox (8 * L_nat)) :
    omegaNorm (L_nat : ℝ) m ≤ 32 := by
  set L : ℝ := (L_nat : ℝ)
  have hL_pos : 0 < L := by
    dsimp [L]
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hL_nat)
  rw [modeBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hm
  have h8L_cast : (((8 * L_nat : ℕ) : ℤ) : ℝ) = 8 * L := by
    dsimp [L]
    push_cast
    ring
  have hm1 : |(m.1 : ℝ)| ≤ 8 * L := by
    have h1 : (-(((8 * L_nat : ℕ) : ℤ)) : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast hm.1.1
    have h2 : (m.1 : ℝ) ≤ (((8 * L_nat : ℕ) : ℤ) : ℝ) := by exact_mod_cast hm.1.2
    rw [h8L_cast] at h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hm2 : |(m.2 : ℝ)| ≤ 8 * L := by
    have h1 : (-(((8 * L_nat : ℕ) : ℤ)) : ℝ) ≤ (m.2 : ℝ) := by exact_mod_cast hm.2.1
    have h2 : (m.2 : ℝ) ≤ (((8 * L_nat : ℕ) : ℤ) : ℝ) := by exact_mod_cast hm.2.2
    rw [h8L_cast] at h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hxi1 : |xiCoord L m.1| ≤ 2 := by
    unfold xiCoord
    rw [abs_div, abs_of_pos (by linarith : 0 < 4 * L), div_le_iff₀ (by linarith : 0 < 4 * L)]
    linarith
  have hxi2 : |xiCoord L m.2| ≤ 2 := by
    unfold xiCoord
    rw [abs_div, abs_of_pos (by linarith : 0 < 4 * L), div_le_iff₀ (by linarith : 0 < 4 * L)]
    linarith
  have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have h1_le : |2 * Real.pi * xiCoord L m.1| ≤ 16 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [abs_nonneg (xiCoord L m.1), Real.pi_pos]
  have h2_le : |2 * Real.pi * xiCoord L m.2| ≤ 16 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [abs_nonneg (xiCoord L m.2), Real.pi_pos]
  have hsq1 : (2 * Real.pi * xiCoord L m.1) ^ 2 ≤ 256 := by
    have hmul := mul_self_le_mul_self (abs_nonneg (2 * Real.pi * xiCoord L m.1)) h1_le
    rw [← sq, sq_abs] at hmul
    linarith
  have hsq2 : (2 * Real.pi * xiCoord L m.2) ^ 2 ≤ 256 := by
    have hmul := mul_self_le_mul_self (abs_nonneg (2 * Real.pi * xiCoord L m.2)) h2_le
    rw [← sq, sq_abs] at hmul
    linarith
  unfold omegaNorm
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
  refine Real.sqrt_le_sqrt ?_
  linarith

private lemma boxInt_perKernel_expI {L r : ℝ} (hr : 0 < r) (hrL : r ≤ L)
    {p₀ p₁ : ℝ} (hp₀l : -2 * L ≤ p₀) (hp₀u : p₀ ≤ 2 * L)
    (hp₁l : -2 * L ≤ p₁) (hp₁u : p₁ ≤ 2 * L) (m : ℤ × ℤ) :
    boxInt L (fun x₀ x₁ =>
      ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) *
        expI (-(2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)))) =
      expI (-(2 * Real.pi * (xiCoord L m.1 * p₀ + xiCoord L m.2 * p₁))) *
        ((r ^ 2 * diskRadial (omegaNorm L m * r) : ℝ) : ℂ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hr hrL
  set ω₀ : ℝ := 2 * Real.pi * xiCoord L m.1
  set ω₁ : ℝ := 2 * Real.pi * xiCoord L m.2
  let g : ℝ × ℝ → ℂ := fun q => Complex.exp (-Complex.I * ((ω₀ * q.1 + ω₁ * q.2 : ℝ) : ℂ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_eq_expI : ∀ z₀ z₁ : ℝ, g (z₀, z₁) = expI (-(ω₀ * z₀ + ω₁ * z₁)) := by
    intro z₀ z₁
    unfold g expI
    congr 1
    push_cast
    ring
  have hsum_pull : boxInt L (fun x₀ x₁ =>
      ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) * expI (-(ω₀ * x₀ + ω₁ * x₁))) =
      ∑ k₀ ∈ shifts3, ∑ k₁ ∈ shifts3,
        boxInt L (fun x₀ x₁ =>
          (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
            expI (-(ω₀ * x₀ + ω₁ * x₁))) := by
    have hnice : ∀ k₀ ∈ shifts3, ∀ k₁ ∈ shifts3,
        BoxNice (fun x₀ x₁ =>
          (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
            expI (-(ω₀ * x₀ + ω₁ * x₁))) := by
      intro k₀ _ k₁ _
      have hd : BoxNice (fun x₀ x₁ =>
          diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ))) := by
        have h := boxNice_diskInd_shift r (-p₀ + 4 * L * (k₀ : ℝ)) (-p₁ + 4 * L * (k₁ : ℝ))
        convert h using 1
        ext x₀ x₁
        congr 1 <;> ring
      have he : BoxNice (fun x₀ x₁ => expI (-(ω₀ * x₀ + ω₁ * x₁))) :=
        ⟨(continuous_expI_comp (g := fun q : ℝ × ℝ => -(ω₀ * q.1 + ω₁ * q.2))
          (by fun_prop)).stronglyMeasurable, 1, fun x₀ x₁ => le_of_eq (norm_expI _)⟩
      exact hd.ofReal.mul_complex he
    have hcongr : boxInt L (fun x₀ x₁ =>
        ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) * expI (-(ω₀ * x₀ + ω₁ * x₁))) =
        boxInt L (fun x₀ x₁ =>
          ∑ k₀ ∈ shifts3, ∑ k₁ ∈ shifts3,
            (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
              expI (-(ω₀ * x₀ + ω₁ * x₁))) := by
      unfold boxInt perKernel
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_mul _ _ _
    rw [hcongr, boxInt_finset_sum L shifts3 fun k₀ hk₀ =>
      boxNice_finset_sum shifts3 fun k₁ hk₁ => hnice k₀ hk₀ k₁ hk₁]
    refine Finset.sum_congr rfl fun k₀ hk₀ =>
      boxInt_finset_sum L shifts3 fun k₁ hk₁ => hnice k₀ hk₀ k₁ hk₁
  have hgoal_eq : boxInt L (fun x₀ x₁ =>
      ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) *
        expI (-(2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)))) =
      boxInt L (fun x₀ x₁ =>
        ((perKernel L r (x₀ - p₀) (x₁ - p₁) : ℝ) : ℂ) * expI (-(ω₀ * x₀ + ω₁ * x₁))) := by
    unfold boxInt
    refine intervalIntegral.integral_congr fun x₀ _ =>
      intervalIntegral.integral_congr fun x₁ _ => ?_
    have harg : 2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁) =
        ω₀ * x₀ + ω₁ * x₁ := by
      dsimp [ω₀, ω₁]
      ring
    dsimp only
    rw [harg]
  have hp_omega : 2 * Real.pi * (xiCoord L m.1 * p₀ + xiCoord L m.2 * p₁) =
      ω₀ * p₀ + ω₁ * p₁ := by
    dsimp [ω₀, ω₁]
    ring
  rw [hgoal_eq, hp_omega, hsum_pull]
  have hterm_shift : ∀ k₀ k₁ : ℤ,
      boxInt L (fun x₀ x₁ =>
        (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
          expI (-(ω₀ * x₀ + ω₁ * x₁))) =
      expI (-(ω₀ * p₀ + ω₁ * p₁)) *
        (∫ z₀ in (-2 * L + 4 * L * (k₀ : ℝ) - p₀)..(2 * L + 4 * L * (k₀ : ℝ) - p₀),
          ∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
            (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) := by
    intro k₀ k₁
    have hphase : ∀ x₀ x₁ : ℝ,
        expI (-(ω₀ * x₀ + ω₁ * x₁)) =
          expI (-(ω₀ * p₀ + ω₁ * p₁)) *
            g (x₀ + (4 * L * (k₀ : ℝ) - p₀), x₁ + (4 * L * (k₁ : ℝ) - p₁)) := by
      intro x₀ x₁
      rw [hg_eq_expI, ← expI_add]
      have hdiff : -(ω₀ * p₀ + ω₁ * p₁) +
          (-(ω₀ * (x₀ + (4 * L * (k₀ : ℝ) - p₀)) + ω₁ * (x₁ + (4 * L * (k₁ : ℝ) - p₁)))) =
          -(ω₀ * x₀ + ω₁ * x₁) + 2 * Real.pi * ((-(m.1 * k₀ + m.2 * k₁) : ℤ) : ℝ) := by
        dsimp [ω₀, ω₁, xiCoord]
        have h4L : (4 * L : ℝ) ≠ 0 := by linarith
        push_cast
        field_simp [h4L]
        ring
      rw [hdiff, expI_add, expI_two_pi_int, mul_one]
    unfold boxInt
    have hpull_const : (∫ x₀ in (-2 * L)..(2 * L), ∫ x₁ in (-2 * L)..(2 * L),
        (diskInd r (x₀ - p₀ + 4 * L * (k₀ : ℝ)) (x₁ - p₁ + 4 * L * (k₁ : ℝ)) : ℂ) *
          expI (-(ω₀ * x₀ + ω₁ * x₁))) =
        expI (-(ω₀ * p₀ + ω₁ * p₁)) *
          (∫ x₀ in (-2 * L)..(2 * L), ∫ x₁ in (-2 * L)..(2 * L),
            (diskInd r (x₀ + (4 * L * (k₀ : ℝ) - p₀)) (x₁ + (4 * L * (k₁ : ℝ) - p₁)) : ℂ) *
              g (x₀ + (4 * L * (k₀ : ℝ) - p₀), x₁ + (4 * L * (k₁ : ℝ) - p₁))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x₀ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x₁ _ => ?_
      rw [hphase x₀ x₁]
      have hsub0 : x₀ - p₀ + 4 * L * (k₀ : ℝ) = x₀ + (4 * L * (k₀ : ℝ) - p₀) := by ring
      have hsub1 : x₁ - p₁ + 4 * L * (k₁ : ℝ) = x₁ + (4 * L * (k₁ : ℝ) - p₁) := by ring
      rw [hsub0, hsub1]
      ring
    rw [hpull_const]
    congr 1
    have hinner_shift : ∀ x₀ : ℝ,
        (∫ x₁ in (-2 * L)..(2 * L),
          (diskInd r (x₀ + (4 * L * (k₀ : ℝ) - p₀)) (x₁ + (4 * L * (k₁ : ℝ) - p₁)) : ℂ) *
            g (x₀ + (4 * L * (k₀ : ℝ) - p₀), x₁ + (4 * L * (k₁ : ℝ) - p₁))) =
        (∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
          (diskInd r (x₀ + (4 * L * (k₀ : ℝ) - p₀)) z₁ : ℂ) *
            g (x₀ + (4 * L * (k₀ : ℝ) - p₀), z₁)) := by
      intro x₀
      have htr := intervalIntegral.integral_comp_add_right (a := -2 * L) (b := 2 * L)
        (fun z₁ : ℝ => (diskInd r (x₀ + (4 * L * (k₀ : ℝ) - p₀)) z₁ : ℂ) *
          g (x₀ + (4 * L * (k₀ : ℝ) - p₀), z₁)) (4 * L * (k₁ : ℝ) - p₁)
      have ha1 : -2 * L + (4 * L * (k₁ : ℝ) - p₁) = -2 * L + 4 * L * (k₁ : ℝ) - p₁ := by ring
      have hb1 : 2 * L + (4 * L * (k₁ : ℝ) - p₁) = 2 * L + 4 * L * (k₁ : ℝ) - p₁ := by ring
      rw [ha1, hb1] at htr
      exact htr
    simp_rw [hinner_shift]
    have htr0 := intervalIntegral.integral_comp_add_right (a := -2 * L) (b := 2 * L)
      (fun z₀ : ℝ => ∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
        (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) (4 * L * (k₀ : ℝ) - p₀)
    have ha0 : -2 * L + (4 * L * (k₀ : ℝ) - p₀) = -2 * L + 4 * L * (k₀ : ℝ) - p₀ := by ring
    have hb0 : 2 * L + (4 * L * (k₀ : ℝ) - p₀) = 2 * L + 4 * L * (k₀ : ℝ) - p₀ := by ring
    rw [ha0, hb0] at htr0
    exact htr0
  simp_rw [hterm_shift, ← Finset.mul_sum]
  congr 1
  have hglue_inner : ∀ z₀ : ℝ,
      (∑ k₁ ∈ shifts3,
        ∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
          (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
        ∫ z₁ in (-6 * L - p₁)..(6 * L - p₁), (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁) := by
    intro z₀
    rw [sum_shifts3]
    push_cast
    have e1 : -2 * L + 4 * L * (-1 : ℝ) - p₁ = -6 * L - p₁ := by ring
    have e2 : 2 * L + 4 * L * (-1 : ℝ) - p₁ = -2 * L - p₁ := by ring
    have e3 : -2 * L + 4 * L * (0 : ℝ) - p₁ = -2 * L - p₁ := by ring
    have e4 : 2 * L + 4 * L * (0 : ℝ) - p₁ = 2 * L - p₁ := by ring
    have e5 : -2 * L + 4 * L * (1 : ℝ) - p₁ = 2 * L - p₁ := by ring
    have e6 : 2 * L + 4 * L * (1 : ℝ) - p₁ = 6 * L - p₁ := by ring
    rw [e1, e2, e3, e4, e5, e6]
    have hg0 : Continuous (fun z₁ : ℝ => g (z₀, z₁)) :=
      hg_cont.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_diskInd_inner r z₀ (-6 * L - p₁) (-2 * L - p₁) hg0)
        (intervalIntegrable_diskInd_inner r z₀ (-2 * L - p₁) (2 * L - p₁) hg0),
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_diskInd_inner r z₀ (-6 * L - p₁) (2 * L - p₁) hg0)
        (intervalIntegrable_diskInd_inner r z₀ (2 * L - p₁) (6 * L - p₁) hg0)]
  have hswap_inner : ∀ k₀ : ℤ,
      (∑ k₁ ∈ shifts3,
        ∫ z₀ in (-2 * L + 4 * L * (k₀ : ℝ) - p₀)..(2 * L + 4 * L * (k₀ : ℝ) - p₀),
          ∫ z₁ in (-2 * L + 4 * L * (k₁ : ℝ) - p₁)..(2 * L + 4 * L * (k₁ : ℝ) - p₁),
            (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
        ∫ z₀ in (-2 * L + 4 * L * (k₀ : ℝ) - p₀)..(2 * L + 4 * L * (k₀ : ℝ) - p₀),
          ∫ z₁ in (-6 * L - p₁)..(6 * L - p₁), (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁) := by
    intro k₀
    rw [← intervalIntegral_sum_finset shifts3 fun k₁ _ =>
      intervalIntegrable_diskInd_outer r _ _ _ _ hg_cont]
    exact intervalIntegral.integral_congr fun z₀ _ => hglue_inner z₀
  simp_rw [hswap_inner]
  rw [sum_shifts3]
  push_cast
  have f1 : -2 * L + 4 * L * (-1 : ℝ) - p₀ = -6 * L - p₀ := by ring
  have f2 : 2 * L + 4 * L * (-1 : ℝ) - p₀ = -2 * L - p₀ := by ring
  have f3 : -2 * L + 4 * L * (0 : ℝ) - p₀ = -2 * L - p₀ := by ring
  have f4 : 2 * L + 4 * L * (0 : ℝ) - p₀ = 2 * L - p₀ := by ring
  have f5 : -2 * L + 4 * L * (1 : ℝ) - p₀ = 2 * L - p₀ := by ring
  have f6 : 2 * L + 4 * L * (1 : ℝ) - p₀ = 6 * L - p₀ := by ring
  rw [f1, f2, f3, f4, f5, f6,
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_diskInd_outer r (-6 * L - p₀) (-2 * L - p₀) (-6 * L - p₁) (6 * L - p₁) hg_cont)
      (intervalIntegrable_diskInd_outer r (-2 * L - p₀) (2 * L - p₀) (-6 * L - p₁) (6 * L - p₁) hg_cont),
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_diskInd_outer r (-6 * L - p₀) (2 * L - p₀) (-6 * L - p₁) (6 * L - p₁) hg_cont)
      (intervalIntegrable_diskInd_outer r (2 * L - p₀) (6 * L - p₀) (-6 * L - p₁) (6 * L - p₁) hg_cont)]
  rw [disk_fourier_box_eq hr (by linarith) (by linarith) (by linarith) (by linarith)]
  have homega_eq : r * Real.sqrt (ω₀ ^ 2 + ω₁ ^ 2) = omegaNorm L m * r := by
    unfold omegaNorm
    dsimp [ω₀, ω₁]
    ring
  rw [homega_eq]
  push_cast
  ring

/-- **Exact Periodic Discrepancy Fourier Factorization:** For `0 < r ≤ L` and any finite set
`P : Finset Plane` inside `[-2L, 2L]²`, every Fourier coefficient of `perDisc L r P` factors into
the radial disk multiplier times the `r`-independent point-set mode `phiMode L P m`. -/
private theorem fourierCoeff_perDisc_eq {L r : ℝ} (hr : 0 < r) (hrL : r ≤ L) {P : Finset Plane}
    (hP : ∀ p ∈ P, -2 * L ≤ p 0 ∧ p 0 ≤ 2 * L ∧ -2 * L ≤ p 1 ∧ p 1 ≤ 2 * L) (m : ℤ × ℤ) :
    fourierCoeff L (perDisc L r P) m =
      ((r ^ 2 * diskRadial (omegaNorm L m * r) : ℝ) : ℂ) * phiMode L P m := by
  have hL_pos : 0 < L := lt_of_lt_of_le hr hrL
  unfold fourierCoeff perDisc
  have hsum_nice : BoxNice (fun x₀ x₁ =>
      ∑ p ∈ P, ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) :=
    boxNice_finset_sum P fun p _ =>
      (boxNice_perKernel_shift L r (p 0) (p 1)).ofReal.mul_complex (boxNice_conjBasisMode L m)
  have hconst_nice : BoxNice (fun x₀ x₁ =>
      ((Real.pi * r ^ 2 : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) :=
    (boxNice_conjBasisMode L m).const_mul_complex _
  have hcongr : boxInt L (fun x₀ x₁ =>
      (((∑ p ∈ P, perKernel L r (x₀ - p 0) (x₁ - p 1)) - Real.pi * r ^ 2 : ℝ) : ℂ) *
        conjBasisMode L m x₀ x₁) =
      boxInt L (fun x₀ x₁ =>
        (∑ p ∈ P, ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) -
          (((Real.pi * r ^ 2 : ℝ) : ℂ) * conjBasisMode L m x₀ x₁)) := by
    unfold boxInt
    refine intervalIntegral.integral_congr fun x₀ _ =>
      intervalIntegral.integral_congr fun x₁ _ => ?_
    push_cast
    rw [sub_mul, Finset.sum_mul]
  rw [hcongr, boxInt_sub L hsum_nice hconst_nice,
    boxInt_finset_sum L P fun p _ =>
      (boxNice_perKernel_shift L r (p 0) (p 1)).ofReal.mul_complex (boxNice_conjBasisMode L m)]
  have hp_eval : ∀ p ∈ P,
      boxInt L (fun x₀ x₁ =>
        ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) =
        ((1 / (4 * L) : ℝ) : ℂ) *
          expI (-(2 * Real.pi * (xiCoord L m.1 * p 0 + xiCoord L m.2 * p 1))) *
          ((r ^ 2 * diskRadial (omegaNorm L m * r) : ℝ) : ℂ) := by
    intro p hp
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hP p hp
    have hpull : boxInt L (fun x₀ x₁ =>
        ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) =
        ((1 / (4 * L) : ℝ) : ℂ) *
          boxInt L (fun x₀ x₁ =>
            ((perKernel L r (x₀ - p 0) (x₁ - p 1) : ℝ) : ℂ) *
              expI (-(2 * Real.pi * (xiCoord L m.1 * x₀ + xiCoord L m.2 * x₁)))) := by
      rw [← boxInt_const_mul_complex]
      unfold boxInt conjBasisMode
      refine intervalIntegral.integral_congr fun x₀ _ =>
        intervalIntegral.integral_congr fun x₁ _ => by ring
    rw [hpull, boxInt_perKernel_expI hr hrL h0l h0u h1l h1u m, ← mul_assoc]
  have hconst_eval : boxInt L (fun x₀ x₁ =>
      ((Real.pi * r ^ 2 : ℝ) : ℂ) * conjBasisMode L m x₀ x₁) =
      if m = (0, 0) then
        ((1 / (4 * L) : ℝ) : ℂ) * ((16 * L ^ 2 : ℝ) : ℂ) *
          ((r ^ 2 * diskRadial (omegaNorm L m * r) : ℝ) : ℂ)
      else 0 := by
    have hone_conj : boxInt L (conjBasisMode L m) =
        if m = (0, 0) then ((4 * L : ℝ) : ℂ) else 0 := by
      have hbm := boxInt_basisMode_mul_conj hL_pos (0, 0) m
      have hbm0 : ∀ x₀ x₁ : ℝ,
          basisMode L (0, 0) x₀ x₁ * conjBasisMode L m x₀ x₁ =
            ((1 / (4 * L) : ℝ) : ℂ) * conjBasisMode L m x₀ x₁ := by
        intro x₀ x₁
        unfold basisMode xiCoord
        simp [expI_zero]
      have hcongr0 : boxInt L (fun x₀ x₁ =>
          basisMode L (0, 0) x₀ x₁ * conjBasisMode L m x₀ x₁) =
          ((1 / (4 * L) : ℝ) : ℂ) * boxInt L (conjBasisMode L m) := by
        rw [← boxInt_const_mul_complex]
        unfold boxInt
        exact intervalIntegral.integral_congr fun x₀ _ =>
          intervalIntegral.integral_congr fun x₁ _ => hbm0 x₀ x₁
      rw [hcongr0] at hbm
      by_cases hm0 : m = (0, 0)
      · subst hm0
        simp only [↓reduceIte] at hbm ⊢
        have h4Lc : ((4 * L : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith)
        have hmul := congrArg (fun z : ℂ => ((4 * L : ℝ) : ℂ) * z) hbm
        push_cast at hmul ⊢
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hL_pos)] at hmul
        linear_combination hmul
      · have h0m : ((0 : ℤ), (0 : ℤ)) ≠ m := Ne.symm hm0
        simp only [h0m, hm0, ↓reduceIte] at hbm ⊢
        have hinv_ne : ((1 / (4 * L) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        exact (mul_eq_zero.mp hbm).resolve_left hinv_ne
    rw [boxInt_const_mul_complex, hone_conj]
    by_cases hm0 : m = (0, 0)
    · subst hm0
      simp only [↓reduceIte, omegaNorm_zero, zero_mul, diskRadial_zero]
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL_pos)
      push_cast
      field_simp [hLc]
      ring
    · simp [hm0]
  rw [Finset.sum_congr rfl hp_eval, hconst_eval]
  unfold phiMode
  by_cases hm0 : m = (0, 0)
  · simp only [hm0, ↓reduceIte]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  · simp only [hm0, ↓reduceIte, sub_zero]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring

private def torusBox (L : ℝ) : Set Plane :=
  {p : Plane | -2 * L ≤ p 0 ∧ p 0 < 2 * L ∧ -2 * L ≤ p 1 ∧ p 1 < 2 * L}

private lemma torusBox_subset_closedBall {L : ℝ} :
    torusBox L ⊆ Metric.closedBall 0 (4 * L) := by
  intro p hp
  rcases hp with ⟨h0l, h0u, h1l, h1u⟩
  rw [mem_closedBall_iff_sq (by linarith)]
  simp only [PiLp.zero_apply, zero_sub, neg_sq]
  have hp0 : (p 0) ^ 2 ≤ (2 * L) ^ 2 := by nlinarith
  have hp1 : (p 1) ^ 2 ≤ (2 * L) ^ 2 := by nlinarith
  nlinarith

private lemma diskInd_eq_zero_of_fst_lt {r u v : ℝ} (hr : 0 < r) (hu : u < -r) :
    diskInd r u v = 0 := by
  unfold diskInd
  have hnot : ¬(u ^ 2 + v ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg v]
  simp only [hnot, ↓reduceIte]

private lemma diskInd_eq_zero_of_fst_gt {r u v : ℝ} (hr : 0 < r) (hu : r < u) :
    diskInd r u v = 0 := by
  unfold diskInd
  have hnot : ¬(u ^ 2 + v ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg v]
  simp only [hnot, ↓reduceIte]

private lemma diskInd_eq_zero_of_snd_lt {r u v : ℝ} (hr : 0 < r) (hv : v < -r) :
    diskInd r u v = 0 := by
  unfold diskInd
  have hnot : ¬(u ^ 2 + v ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg u]
  simp only [hnot, ↓reduceIte]

private lemma diskInd_eq_zero_of_snd_gt {r u v : ℝ} (hr : 0 < r) (hv : r < v) :
    diskInd r u v = 0 := by
  unfold diskInd
  have hnot : ¬(u ^ 2 + v ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg u]
  simp only [hnot, ↓reduceIte]

private lemma perDisc_eq_on_interior {A : Set Plane} {L R r : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) (_hRL : 2 * R ≤ L)
    (hfin : (A ∩ torusBox L).Finite)
    {x₀ x₁ : ℝ} (hx₀l : -(2 * L - 2 * R) ≤ x₀) (hx₀u : x₀ ≤ 2 * L - 2 * R)
    (hx₁l : -(2 * L - 2 * R) ≤ x₁) (hx₁u : x₁ ≤ 2 * L - 2 * R) :
    perDisc L r hfin.toFinset x₀ x₁ =
      ((A ∩ Metric.closedBall (mkPlane x₀ x₁) r).ncard : ℝ) - Real.pi * r ^ 2 := by
  classical
  unfold perDisc
  congr 1
  let P : Finset Plane := hfin.toFinset
  have hker_interior : ∀ p ∈ P,
      perKernel L r (x₀ - p 0) (x₁ - p 1) =
        if p ∈ Metric.closedBall (mkPlane x₀ x₁) r then 1 else 0 := by
    intro p hp
    have hp_mem : p ∈ A ∩ torusBox L := hfin.mem_toFinset.mp hp
    rcases hp_mem.2 with ⟨hp0l, hp0u, hp1l, hp1u⟩
    unfold perKernel
    rw [sum_shifts3]
    have hrow_m1 : ∑ k₁ ∈ shifts3,
        diskInd r (x₀ - p 0 + 4 * L * ((-1 : ℤ) : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k₁ _ =>
        diskInd_eq_zero_of_fst_lt hr0 (by push_cast; linarith)
    have hrow_p1 : ∑ k₁ ∈ shifts3,
        diskInd r (x₀ - p 0 + 4 * L * ((1 : ℤ) : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k₁ _ =>
        diskInd_eq_zero_of_fst_gt hr0 (by push_cast; linarith)
    have hcol_m1 : diskInd r (x₀ - p 0 + 4 * L * ((0 : ℤ) : ℝ))
        (x₁ - p 1 + 4 * L * ((-1 : ℤ) : ℝ)) = 0 :=
      diskInd_eq_zero_of_snd_lt hr0 (by push_cast; linarith)
    have hcol_p1 : diskInd r (x₀ - p 0 + 4 * L * ((0 : ℤ) : ℝ))
        (x₁ - p 1 + 4 * L * ((1 : ℤ) : ℝ)) = 0 :=
      diskInd_eq_zero_of_snd_gt hr0 (by push_cast; linarith)
    rw [hrow_m1, hrow_p1, zero_add, add_zero, sum_shifts3, hcol_m1, hcol_p1, zero_add, add_zero]
    unfold diskInd
    push_cast
    simp only [mul_zero, add_zero]
    rw [mem_closedBall_iff_sq (le_of_lt hr0), mkPlane_zero, mkPlane_one]
  rw [Finset.sum_congr rfl hker_interior]
  have hsum_card : (∑ p ∈ P, if p ∈ Metric.closedBall (mkPlane x₀ x₁) r then (1 : ℝ) else 0) =
      (((P.filter (fun p => p ∈ Metric.closedBall (mkPlane x₀ x₁) r)).card : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hsum_card]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [P, Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hpA, _⟩, hpb⟩
    exact ⟨hpA, hpb⟩
  · rintro ⟨hpA, hpb⟩
    refine ⟨⟨hpA, ?_⟩, hpb⟩
    have hsq := (mem_closedBall_iff_sq (le_of_lt hr0)).mp hpb
    simp only [mkPlane_zero, mkPlane_one] at hsq
    have hd0 : |x₀ - p 0| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hr0)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₁ - p 1)])
    have hd1 : |x₁ - p 1| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hr0)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₀ - p 0)])
    obtain ⟨h0a, h0b⟩ := abs_le.mp hd0
    obtain ⟨h1a, h1b⟩ := abs_le.mp hd1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma abs_perDisc_le_on_box {A : Set Plane} (hA : DiskFinite A)
    {L R r B : ℝ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hfin : (A ∩ torusBox L).Finite)
    (hbd : ∀ y : Plane, |((A ∩ Metric.closedBall y r).ncard : ℝ) - Real.pi * r ^ 2| ≤ B)
    (x₀ x₁ : ℝ) :
    |perDisc L r hfin.toFinset x₀ x₁| ≤ 10 * Real.pi * R ^ 2 + 9 * B := by
  let P : Finset Plane := hfin.toFinset
  have hsum_nonneg : 0 ≤ ∑ p ∈ P, perKernel L r (x₀ - p 0) (x₁ - p 1) := by
    refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun k₀ _ =>
      Finset.sum_nonneg fun k₁ _ => ?_
    dsimp only [diskInd]
    split_ifs <;> norm_num
  have hsum_le : (∑ p ∈ P, perKernel L r (x₀ - p 0) (x₁ - p 1)) ≤
      9 * (Real.pi * R ^ 2 + B) := by
    unfold perKernel
    rw [Finset.sum_comm]
    have hshift_le : ∀ k₀ ∈ shifts3,
        (∑ x ∈ P, ∑ k₁ ∈ shifts3,
          diskInd r (x₀ - x 0 + 4 * L * (k₀ : ℝ)) (x₁ - x 1 + 4 * L * (k₁ : ℝ))) ≤
          3 * (Real.pi * R ^ 2 + B) := by
      intro k₀ _
      rw [Finset.sum_comm]
      have hsingle_le : ∀ k₁ ∈ shifts3,
          (∑ p ∈ P, diskInd r (x₀ - p 0 + 4 * L * (k₀ : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ))) ≤
            Real.pi * R ^ 2 + B := by
        intro k₁ _
        classical
        let yk : Plane := mkPlane (x₀ + 4 * L * (k₀ : ℝ)) (x₁ + 4 * L * (k₁ : ℝ))
        have hdisk_iff : ∀ p : Plane,
            diskInd r (x₀ - p 0 + 4 * L * (k₀ : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ)) =
              if p ∈ Metric.closedBall yk r then 1 else 0 := by
          intro p
          unfold diskInd
          rw [mem_closedBall_iff_sq (le_of_lt hr0)]
          have h0 : yk 0 - p 0 = x₀ - p 0 + 4 * L * (k₀ : ℝ) := by dsimp [yk]; ring
          have h1 : yk 1 - p 1 = x₁ - p 1 + 4 * L * (k₁ : ℝ) := by dsimp [yk]; ring
          rw [h0, h1]
        simp_rw [hdisk_iff, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : ((P.filter (fun p => p ∈ Metric.closedBall yk r) : Finset Plane) : Set Plane) ⊆
            A ∩ Metric.closedBall yk r := by
          intro p hp
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, P, Set.Finite.mem_toFinset,
            Set.mem_inter_iff] at hp
          exact ⟨hp.1.1, hp.2⟩
        have hncard_le : (P.filter (fun p => p ∈ Metric.closedBall yk r)).card ≤
            (A ∩ Metric.closedBall yk r).ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (hA yk r)
        have hreal_le : (((P.filter (fun p => p ∈ Metric.closedBall yk r)).card : ℕ) : ℝ) ≤
            ((A ∩ Metric.closedBall yk r).ncard : ℝ) := by exact_mod_cast hncard_le
        have hyk_bd := (abs_le.mp (hbd yk)).2
        have hr2_le : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (le_of_lt hr0) hrR 2
        have hpi_r : Real.pi * r ^ 2 ≤ Real.pi * R ^ 2 :=
          mul_le_mul_of_nonneg_left hr2_le (le_of_lt Real.pi_pos)
        linarith
      calc
        (∑ k₁ ∈ shifts3, ∑ p ∈ P,
            diskInd r (x₀ - p 0 + 4 * L * (k₀ : ℝ)) (x₁ - p 1 + 4 * L * (k₁ : ℝ)))
          ≤ ∑ _k₁ ∈ shifts3, (Real.pi * R ^ 2 + B) := Finset.sum_le_sum hsingle_le
        _ = 3 * (Real.pi * R ^ 2 + B) := by
            rw [sum_shifts3]
            ring
    calc
      (∑ k₀ ∈ shifts3, ∑ x ∈ P, ∑ k₁ ∈ shifts3,
          diskInd r (x₀ - x 0 + 4 * L * (k₀ : ℝ)) (x₁ - x 1 + 4 * L * (k₁ : ℝ)))
        ≤ ∑ _k₀ ∈ shifts3, (3 * (Real.pi * R ^ 2 + B)) := Finset.sum_le_sum hshift_le
      _ = 9 * (Real.pi * R ^ 2 + B) := by
          rw [sum_shifts3]
          ring
  unfold perDisc
  have hr2_le : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (le_of_lt hr0) hrR 2
  have hpi_r0 : 0 ≤ Real.pi * r ^ 2 := by positivity
  have hpi_rR : Real.pi * r ^ 2 ≤ Real.pi * R ^ 2 :=
    mul_le_mul_of_nonneg_left hr2_le (le_of_lt Real.pi_pos)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma boxInt_perDisc_sq_le {A : Set Plane} (hA : DiskFinite A)
    {L R r B : ℝ} (hr0 : 0 < r) (hrR : r ≤ R) (hRL : 2 * R ≤ L) (hB0 : 0 ≤ B)
    (hfin : (A ∩ torusBox L).Finite)
    (hbd : ∀ y : Plane, |((A ∩ Metric.closedBall y r).ncard : ℝ) - Real.pi * r ^ 2| ≤ B) :
    boxInt L (fun x₀ x₁ => (perDisc L r hfin.toFinset x₀ x₁) ^ 2) ≤
      16 * L ^ 2 * B ^ 2 + 32 * L * R * (10 * Real.pi * R ^ 2 + 9 * B) ^ 2 := by
  let g : ℝ → ℝ → ℝ := fun x₀ x₁ => (perDisc L r hfin.toFinset x₀ x₁) ^ 2
  have hg_nice : BoxNice g := by
    have hd := boxNice_perDisc L r hfin.toFinset
    convert hd.mul_real hd using 1
    ext x₀ x₁
    exact sq _
  set M : ℝ := 10 * Real.pi * R ^ 2 + 9 * B
  have hM0 : 0 ≤ M := by
    dsimp [M]
    positivity
  have hg_le_M2 : ∀ x₀ x₁ : ℝ, g x₀ x₁ ≤ M ^ 2 := by
    intro x₀ x₁
    dsimp [g]
    have habs := abs_perDisc_le_on_box hA hr0 hrR hfin hbd x₀ x₁
    have hmul := mul_self_le_mul_self (abs_nonneg _) habs
    simpa [← sq, sq_abs] using hmul
  set a : ℝ := 2 * L - 2 * R
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha_le : a ≤ 2 * L := by dsimp [a]; linarith
  have hna_le : -2 * L ≤ -a := by linarith
  have hna_a : -a ≤ a := by linarith
  have hinner_le_all : ∀ x₀ : ℝ,
      (∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤ 4 * L * M ^ 2 := by
    intro x₀
    have hmono := intervalIntegral.integral_mono_on (by linarith : -2 * L ≤ 2 * L)
      (hg_nice.inner_integrable x₀ (-2 * L) (2 * L))
      (intervalIntegrable_vol continuous_const (-2 * L) (2 * L))
      (g := fun _ => M ^ 2) (fun x₁ _ => hg_le_M2 x₀ x₁)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hinner_le_mid : ∀ x₀ ∈ Icc (-a) a,
      (∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤ 4 * L * B ^ 2 + 4 * R * M ^ 2 := by
    intro x₀ hx₀
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_nice.inner_integrable x₀ (-2 * L) (-a))
        (hg_nice.inner_integrable x₀ (-a) (2 * L)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_nice.inner_integrable x₀ (-a) a)
        (hg_nice.inner_integrable x₀ a (2 * L))]
    have h1 : (∫ x₁ in (-2 * L)..(-a), g x₀ x₁) ≤ 2 * R * M ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hna_le
        (hg_nice.inner_integrable x₀ (-2 * L) (-a))
        (intervalIntegrable_vol continuous_const (-2 * L) (-a))
        (g := fun _ => M ^ 2) (fun x₁ _ => hg_le_M2 x₀ x₁)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      dsimp [a] at hm
      linarith
    have h2 : (∫ x₁ in (-a)..a, g x₀ x₁) ≤ 4 * L * B ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hna_a
        (hg_nice.inner_integrable x₀ (-a) a)
        (intervalIntegrable_vol continuous_const (-a) a)
        (g := fun _ => B ^ 2) fun x₁ hx₁ => by
          dsimp [g]
          rw [perDisc_eq_on_interior hr0 hrR hRL hfin hx₀.1 hx₀.2 hx₁.1 hx₁.2]
          have hbd_xy := hbd (mkPlane x₀ x₁)
          have hmul := mul_self_le_mul_self (abs_nonneg _) hbd_xy
          simpa [← sq, sq_abs] using hmul
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2a_le : a - -a ≤ 4 * L := by dsimp [a]; linarith
      nlinarith [sq_nonneg B]
    have h3 : (∫ x₁ in a..(2 * L), g x₀ x₁) ≤ 2 * R * M ^ 2 := by
      have hm := intervalIntegral.integral_mono_on ha_le
        (hg_nice.inner_integrable x₀ a (2 * L))
        (intervalIntegrable_vol continuous_const a (2 * L))
        (g := fun _ => M ^ 2) (fun x₁ _ => hg_le_M2 x₀ x₁)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      dsimp [a] at hm
      linarith
    linarith
  change (∫ x₀ in (-2 * L)..(2 * L), ∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-2 * L) (-a))
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-a) (2 * L)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-a) a)
      (hg_nice.outer_integrable (-2 * L) (2 * L) a (2 * L))]
  have ho1 : (∫ x₀ in (-2 * L)..(-a), ∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤
      8 * L * R * M ^ 2 := by
    have hm := intervalIntegral.integral_mono_on hna_le
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-2 * L) (-a))
      (intervalIntegrable_vol continuous_const (-2 * L) (-a))
      (g := fun _ => 4 * L * M ^ 2) (fun x₀ _ => hinner_le_all x₀)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp [a] at hm
    linarith
  have ho2 : (∫ x₀ in (-a)..a, ∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤
      16 * L ^ 2 * B ^ 2 + 16 * L * R * M ^ 2 := by
    have hm := intervalIntegral.integral_mono_on hna_a
      (hg_nice.outer_integrable (-2 * L) (2 * L) (-a) a)
      (intervalIntegrable_vol continuous_const (-a) a)
      (g := fun _ => 4 * L * B ^ 2 + 4 * R * M ^ 2) hinner_le_mid
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have h2a_le : a - -a ≤ 4 * L := by dsimp [a]; linarith
    have hR0 : 0 ≤ R := by linarith
    have hL0 : 0 ≤ L := by linarith
    have hC_nonneg : 0 ≤ 4 * L * B ^ 2 + 4 * R * M ^ 2 := by positivity
    nlinarith
  have ho3 : (∫ x₀ in a..(2 * L), ∫ x₁ in (-2 * L)..(2 * L), g x₀ x₁) ≤
      8 * L * R * M ^ 2 := by
    have hm := intervalIntegral.integral_mono_on ha_le
      (hg_nice.outer_integrable (-2 * L) (2 * L) a (2 * L))
      (intervalIntegrable_vol continuous_const a (2 * L))
      (g := fun _ => 4 * L * M ^ 2) (fun x₀ _ => hinner_le_all x₀)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp [a] at hm
    linarith
  linarith

/-- **Sharp `√R` Disk-Finite Running-Radius Lower Bound (Beck 1987, Theorem 2A, All `R ≥ 1`):**
There exists an absolute constant `c > 0` such that for every `DiskFinite` planar set `A ⊆ ℝ²` and
every `R ≥ 1`, some closed disk of radius `r ∈ (0, R]` and center `x ∈ ℝ²` has discrepancy strictly
exceeding `c * √R`. -/
theorem beck_1987_lower_bound_sqrt_diskFinite :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane, DiskFinite A →
        ∀ R : ℝ, 1 ≤ R →
          ∃ r ∈ Set.Ioc (0 : ℝ) R, ∃ x : Plane,
            c * Real.sqrt R <
              |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| := by
  obtain ⟨c_star, hc_star_pos, hradial⟩ := exists_dyadic_radial_integral_lower
  let c₁ : ℝ := min 1 (Real.sqrt (c_star / 16))
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hc₁_le1 : c₁ ≤ 1 := min_le_left _ _
  have hc₁_sq_le : 16 * c₁ ^ 2 ≤ c_star := by
    have hle : c₁ ≤ Real.sqrt (c_star / 16) := min_le_right _ _
    have hmul := mul_self_le_mul_self (le_of_lt hc₁_pos) hle
    rw [← sq, Real.mul_self_sqrt (by positivity)] at hmul
    linarith
  let R₀ : ℝ := max 64 (3000 / c_star + 1)
  have hR₀_ge64 : (64 : ℝ) ≤ R₀ := le_max_left _ _
  have hsqrtR₀_pos : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr (by linarith)
  have hlarge : ∀ A : Set Plane, DiskFinite A → ∀ R : ℝ, R₀ ≤ R →
      ∃ r ∈ Set.Ioc (0 : ℝ) R, ∃ x : Plane,
        c₁ * Real.sqrt R <
          |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| := by
    intro A hA R hR₀
    have hR64 : 64 ≤ R := le_trans (le_max_left _ _) hR₀
    have hR_large : 3000 / c_star + 1 ≤ R := le_trans (le_max_right _ _) hR₀
    by_contra hnot
    push Not at hnot
    set B : ℝ := c₁ * Real.sqrt R
    have hB_pos : 0 < B := by
      dsimp [B]
      exact mul_pos hc₁_pos (Real.sqrt_pos.mpr (by linarith))
    have hpt_bd : ∀ r ∈ Set.Ioc (0 : ℝ) R, ∀ y : Plane,
        |((A ∩ Metric.closedBall y r).ncard : ℝ) - Real.pi * r ^ 2| ≤ B := hnot
    let L_nat : ℕ := ⌈R ^ 6⌉₊
    have hR6_ge1 : (1 : ℝ) ≤ R ^ 6 := one_le_pow₀ (by linarith)
    have hL_ge_R6 : R ^ 6 ≤ (L_nat : ℝ) := Nat.le_ceil (R ^ 6)
    have hL_nat_ge1 : 1 ≤ L_nat := by
      have : (1 : ℝ) ≤ (L_nat : ℝ) := le_trans hR6_ge1 hL_ge_R6
      exact_mod_cast this
    set L : ℝ := (L_nat : ℝ)
    have hL_pos : 0 < L := by linarith
    have h2R_le_L : 2 * R ≤ L := by
      have hR5 : (2 : ℝ) ≤ R ^ 5 := by
        have : (64 : ℝ) ^ 5 ≤ R ^ 5 := pow_le_pow_left₀ (by norm_num) hR64 5
        linarith
      have hmul : 2 * R ≤ R ^ 5 * R := mul_le_mul_of_nonneg_right hR5 (by linarith)
      linarith [show R ^ 5 * R = R ^ 6 by ring]
    have hfin : (A ∩ torusBox L).Finite :=
      (hA 0 (4 * L)).subset (Set.inter_subset_inter_right A torusBox_subset_closedBall)
    let P : Finset Plane := hfin.toFinset
    have hP_box : ∀ p ∈ P, -2 * L ≤ p 0 ∧ p 0 ≤ 2 * L ∧ -2 * L ≤ p 1 ∧ p 1 ≤ 2 * L := by
      intro p hp
      have hm : p ∈ A ∩ torusBox L := hfin.mem_toFinset.mp hp
      rcases hm.2 with ⟨h0l, h0u, h1l, h1u⟩
      exact ⟨h0l, le_of_lt h0u, h1l, le_of_lt h1u⟩
    let N : ℕ := 8 * L_nat
    set U : ℝ := 16 * L ^ 2 * B ^ 2 + 32 * L * R * (10 * Real.pi * R ^ 2 + 9 * B) ^ 2
    have hmode_le_U : ∀ r ∈ Icc (R / 2) R,
        (∑ m ∈ modeBox N,
          r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2) ≤ U := by
      intro r hr
      have hrIoc : r ∈ Ioc (0 : ℝ) R := ⟨by linarith [hr.1], hr.2⟩
      have hbessel := bessel_boxInt_le hL_pos (boxNice_perDisc L r P) (modeBox N)
      have hbox_le := boxInt_perDisc_sq_le hA hrIoc.1 hrIoc.2 h2R_le_L (le_of_lt hB_pos) hfin
        (fun y => hpt_bd r hrIoc y)
      have hcoeff_eq : (∑ m ∈ modeBox N, ‖fourierCoeff L (perDisc L r P) m‖ ^ 2) =
          ∑ m ∈ modeBox N,
            r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [fourierCoeff_perDisc_eq hrIoc.1 (le_trans hrIoc.2 (by linarith)) hP_box m,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hcoeff_eq] at hbessel
      exact le_trans hbessel hbox_le
    have hmode_cont : ∀ m : ℤ × ℤ,
        Continuous (fun r : ℝ =>
          r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2) := fun m =>
      ((continuous_id.pow 4).mul
        ((isDiskRadialODESolution_diskRadial.continuous_F.comp
          (continuous_const.mul continuous_id)).pow 2)).mul continuous_const
    have hsum_cont : Continuous (fun r : ℝ =>
        ∑ m ∈ modeBox N,
          r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2) :=
      continuous_sum_finset (modeBox N) fun m _ => hmode_cont m
    have hint_le : (∫ r in (R / 2)..R,
        ∑ m ∈ modeBox N,
          r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2) ≤
        (R / 2) * U := by
      have hm := intervalIntegral.integral_mono_on (by linarith : R / 2 ≤ R)
        (intervalIntegrable_vol hsum_cont (R / 2) R)
        (intervalIntegrable_vol continuous_const (R / 2) R)
        (g := fun _ => U) hmode_le_U
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    rw [intervalIntegral_sum_finset (modeBox N) fun m _ =>
      intervalIntegrable_vol (hmode_cont m) (R / 2) R] at hint_le
    have hint_ge : 16 * c_star * L ^ 2 * R ^ 2 ≤
        ∑ m ∈ modeBox N,
          ∫ r in (R / 2)..R,
            r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2 := by
      have hterm_ge : ∀ m ∈ modeBox N,
          (c_star * R ^ 2) * ‖phiMode L P m‖ ^ 2 ≤
            ∫ r in (R / 2)..R,
              r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2 := by
        intro m hm
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right
          (hradial hR64 (omegaNorm_nonneg L m) (omegaNorm_le_thirty_two hL_nat_ge1 hm))
          (sq_nonneg _)
      calc
        16 * c_star * L ^ 2 * R ^ 2 = (c_star * R ^ 2) * (16 * L ^ 2) := by ring
        _ ≤ (c_star * R ^ 2) * (∑ m ∈ modeBox N, ‖phiMode L P m‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_norm_sq_phiMode_ge hL_nat_ge1 P) (by positivity)
        _ = ∑ m ∈ modeBox N, (c_star * R ^ 2) * ‖phiMode L P m‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ m ∈ modeBox N,
              ∫ r in (R / 2)..R,
                r ^ 4 * (diskRadial (omegaNorm L m * r)) ^ 2 * ‖phiMode L P m‖ ^ 2 :=
            Finset.sum_le_sum hterm_ge
    have hB2_eq : B ^ 2 = c₁ ^ 2 * R := by
      dsimp [B]
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ R)]
    have hRB2_le : 8 * L ^ 2 * R * B ^ 2 ≤ c_star * L ^ 2 * R ^ 2 := by
      rw [hB2_eq]
      have h1 : 8 * c₁ ^ 2 ≤ c_star := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ L ^ 2 * R ^ 2 by positivity)
      linarith [show 8 * L ^ 2 * R * (c₁ ^ 2 * R) = (8 * c₁ ^ 2) * (L ^ 2 * R ^ 2) by ring]
    have hB_le_R2 : B ≤ R ^ 2 := by
      dsimp [B]
      have hsqrt_le : Real.sqrt R ≤ R := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ R), Real.sqrt_nonneg R]
      have h1 : c₁ * Real.sqrt R ≤ 1 * R :=
        mul_le_mul hc₁_le1 hsqrt_le (Real.sqrt_nonneg R) zero_le_one
      nlinarith
    have hframe_le : 16 * L * R ^ 2 * (10 * Real.pi * R ^ 2 + 9 * B) ^ 2 ≤ 40000 * L ^ 2 := by
      have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
      have hM_le : 10 * Real.pi * R ^ 2 + 9 * B ≤ 50 * R ^ 2 := by
        have : 10 * Real.pi * R ^ 2 ≤ 40 * R ^ 2 := by nlinarith [sq_nonneg R]
        linarith
      have hM2_le : (10 * Real.pi * R ^ 2 + 9 * B) ^ 2 ≤ (50 * R ^ 2) ^ 2 := by
        have hnonneg : 0 ≤ 10 * Real.pi * R ^ 2 + 9 * B := by positivity
        have hmul := mul_self_le_mul_self hnonneg hM_le
        simpa [← sq] using hmul
      have h1 := mul_le_mul_of_nonneg_left hM2_le (show 0 ≤ 16 * L * R ^ 2 by positivity)
      have hid : (16 * L * R ^ 2) * (50 * R ^ 2) ^ 2 = 40000 * L * R ^ 6 := by ring
      rw [hid] at h1
      have h2 : 40000 * L * R ^ 6 ≤ 40000 * L * L :=
        mul_le_mul_of_nonneg_left hL_ge_R6 (by positivity)
      linarith [show 40000 * L * L = 40000 * L ^ 2 by ring]
    have hRU_le : (R / 2) * U ≤ c_star * L ^ 2 * R ^ 2 + 40000 * L ^ 2 := by
      have hRU_eq : (R / 2) * U =
          8 * L ^ 2 * R * B ^ 2 + 16 * L * R ^ 2 * (10 * Real.pi * R ^ 2 + 9 * B) ^ 2 := by
        dsimp [U]
        ring
      linarith
    have hcomb : 16 * c_star * L ^ 2 * R ^ 2 ≤ c_star * L ^ 2 * R ^ 2 + 40000 * L ^ 2 :=
      le_trans hint_ge (le_trans hint_le hRU_le)
    have h15_le : 15 * c_star * R ^ 2 ≤ 40000 := by
      have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
      have hmul : L ^ 2 * (15 * c_star * R ^ 2) ≤ L ^ 2 * 40000 := by linarith
      exact le_of_mul_le_mul_left hmul hL2_pos
    have hcR_ge : 3000 ≤ c_star * R := by
      have h1 : 3000 / c_star ≤ R := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_star_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hc_star_pos)] at h2
    have h15_gt : 40000 < 15 * c_star * R ^ 2 := by
      have hmul := mul_le_mul hcR_ge hR64 (by norm_num) (by positivity)
      linarith [show c_star * R * R = c_star * R ^ 2 by ring]
    linarith
  let c : ℝ := min c₁ ((1 / 8) / Real.sqrt R₀)
  have hc_pos : 0 < c := lt_min hc₁_pos (by positivity)
  refine ⟨c, hc_pos, fun A hA R hR1 => ?_⟩
  by_cases hR : R₀ ≤ R
  · obtain ⟨r, hrIoc, x, hx⟩ := hlarge A hA R hR
    have hcle : c * Real.sqrt R ≤ c₁ * Real.sqrt R :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg R)
    exact ⟨r, hrIoc, x, lt_of_le_of_lt hcle hx⟩
  · have hR_le : R ≤ R₀ := le_of_not_ge hR
    have hrIoc : ((1 : ℝ) / 4) ∈ Set.Ioc (0 : ℝ) R := ⟨by norm_num, by linarith⟩
    have harea : Real.pi * ((1 : ℝ) / 4) ^ 2 = Real.pi / 16 := by ring
    have hdisc_ge : Real.pi / 16 ≤
        |((A ∩ Metric.closedBall (0 : Plane) (1 / 4)).ncard : ℝ) -
          Real.pi * ((1 : ℝ) / 4) ^ 2| := by
      rw [harea]
      exact natCast_sub_pi_div_sixteen_abs_ge _
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsqrt_le : Real.sqrt R ≤ Real.sqrt R₀ := Real.sqrt_le_sqrt hR_le
    have hc_le : c ≤ (1 / 8) / Real.sqrt R₀ := min_le_right _ _
    have hmul1 : c * Real.sqrt R ≤ ((1 / 8) / Real.sqrt R₀) * Real.sqrt R₀ :=
      mul_le_mul hc_le hsqrt_le (Real.sqrt_nonneg R) (by positivity)
    rw [div_mul_cancel₀ _ (ne_of_gt hsqrtR₀_pos)] at hmul1
    exact ⟨1 / 4, hrIoc, 0, by linarith⟩

/-- **Exact `FormalConjectures/ErdosProblems/989.lean` (`erdos_989.variants.lower`) Sharp `√r`
Lower Bound (Beck 1987, Theorem 2A):**
There exists `c > 0` such that for every infinite locally-finite planar set `A ⊆ ℝ²` and every
`r ≥ 1`, some closed disk of radius `ρ ∈ (0, r]` has discrepancy strictly greater than `c * √r`. -/
theorem erdos_989_variants_lower :
    ∃ c > (0 : ℝ), ∀ A : Set Plane, IsLocallyFinitePointSet A → ∀ r ≥ (1 : ℝ),
      ∃ ρ ∈ Set.Ioc (0 : ℝ) r, ∃ x : Plane,
        c * Real.sqrt r <
          |((A ∩ Metric.closedBall x ρ).ncard : ℝ) - Real.pi * ρ ^ 2| := by
  obtain ⟨c, hc, h⟩ := beck_1987_lower_bound_sqrt_diskFinite
  exact ⟨c, hc, fun A hA r hr => h A hA.2 r hr⟩

/-- **Exact `FormalConjectures/ErdosProblems/989.lean` (`erdos_989`) Main Unboundedness Theorem:**
For every infinite locally-finite planar set `A ⊆ ℝ²` and every `M : ℝ`, some closed disk of
positive radius `r > 0` has discrepancy strictly greater than `M`. -/
theorem erdos_989_formal_conjectures :
    ∀ A : Set Plane, IsLocallyFinitePointSet A → ∀ M : ℝ,
      ∃ r > (0 : ℝ), ∃ x : Plane,
        M < |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| := by
  obtain ⟨c, hc_pos, hlow⟩ := erdos_989_variants_lower
  intro A hA M
  let K : ℝ := (max M 0 + 1) / c
  have hK_pos : 0 < K := by positivity
  let R : ℝ := max 1 (K ^ 2)
  have hR1 : (1 : ℝ) ≤ R := le_max_left _ _
  obtain ⟨ρ, hρIoc, x, hx⟩ := hlow A hA R hR1
  have hK_le : K ≤ Real.sqrt R := by
    calc
      K = Real.sqrt (K ^ 2) := (Real.sqrt_sq (le_of_lt hK_pos)).symm
      _ ≤ Real.sqrt R := Real.sqrt_le_sqrt (le_max_right _ _)
  have hM_lt : M < c * Real.sqrt R := by
    have hmul : max M 0 + 1 ≤ c * Real.sqrt R := by
      have h1 := mul_le_mul_of_nonneg_left hK_le (le_of_lt hc_pos)
      dsimp [K] at h1
      rwa [mul_div_cancel₀ _ (ne_of_gt hc_pos)] at h1
    linarith [le_max_left M 0]
  exact ⟨ρ, hρIoc.1, x, lt_trans hM_lt hx⟩

/-- **Beck's (1987, Theorem 2A) Sharp Universal `√R` Planar Circle Discrepancy Lower Bound
(`ℝ≥0∞` Complete-Lattice Form):**
There exists an absolute constant `c > 0` such that for *every* planar set `A : Set Plane` and all
sufficiently large scales `R`, `sup_{0 < r ≤ R} f_A(r) ≥ c * √R`. -/
theorem beck_1987_lower_bound_sqrt :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane,
        ∀ᶠ R : ℝ in Filter.atTop,
          ENNReal.ofReal (c * Real.sqrt R) ≤
            ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r := by
  obtain ⟨c, hc, hmain⟩ := beck_1987_lower_bound_sqrt_diskFinite
  refine ⟨c, hc, fun A => ?_⟩
  by_cases hA : DiskFinite A
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun R hR => ?_⟩
    obtain ⟨r, hrIoc, x, hxbd⟩ := hmain A hA R hR
    calc
      ENNReal.ofReal (c * Real.sqrt R)
          ≤ ENNReal.ofReal |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| :=
        ENNReal.ofReal_le_ofReal (le_of_lt hxbd)
      _ = diskDiscrepancyAt A x r := (diskDiscrepancyAt_of_finite (hA x r)).symm
      _ ≤ circleDiscrepancy A r := le_iSup (fun y : Plane => diskDiscrepancyAt A y r) x
      _ ≤ ⨆ s ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A s := le_iSup₂_of_le r hrIoc le_rfl
  · refine (runningSup_eq_top_eventually hA).mono fun R htop => ?_
    rw [htop]
    exact le_top

/-- **Beck's (1987, Theorem 2A) Universal `R^(1/4)` Planar Circle Discrepancy Lower Bound:**
Immediate corollary of `beck_1987_lower_bound_sqrt` (`R^(1/4) ≤ √R` for `R ≥ 1`). -/
theorem beck_1987_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Set Plane,
        ∀ᶠ R : ℝ in Filter.atTop,
          ENNReal.ofReal (c * R ^ ((1 : ℝ) / 4)) ≤
            ⨆ r ∈ Set.Ioc (0 : ℝ) R, circleDiscrepancy A r := by
  obtain ⟨c, hc, hsqrt⟩ := beck_1987_lower_bound_sqrt
  refine ⟨c, hc, fun A => ?_⟩
  filter_upwards [hsqrt A, Filter.eventually_ge_atTop (1 : ℝ)] with R hR hR1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hR
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (le_of_lt hc)

end Erdos989
