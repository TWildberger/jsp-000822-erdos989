module

public import Erdos989.DiskFourierODE
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# 2D Unit-Disk Radial Fourier Transform & Dyadic Lower-Bound Constant (`Erdos989.DiskFourier`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Proves Steps A4–A5 of the universal lower-bound blueprint for Erdős Problem #989 (`JSP-000822`):
1. `diskRadial t = ∫ u in (-1)..1, 2 * √(1 - u²) * cos(t u)` satisfies `diskRadial 0 = π` and solves
   the 2D radial unit-disk Fourier ODE `t F''(t) + 3 F'(t) + t F(t) = 0`
   (`isDiskRadialODESolution_diskRadial`), completely without Bessel special-function libraries.
2. `diskEnergy diskRadial diskRadial' 1 > 0` and uniform dyadic radial `L²` lower bound
   `c_star * R² ≤ ∫ r in (R / 2)..R, r⁴ * (diskRadial (ω * r))²` across all frequencies `ω ∈ [0, 32]`
   and scales `R ≥ 64` (`exists_dyadic_radial_integral_lower`).
3. 2D unit-disk Fourier factorization (`disk_fourier_box_eq`): on any rectangle `[A₀, B₀] × [A₁, B₁]`
   containing `[-r, r]²` (`r > 0`), the iterated 1D `intervalIntegral` of `diskInd r z₀ z₁ * exp(-i⟨ω, z⟩)`
   equals `r² * diskRadial (r * √(ω₀² + ω₁²))`, proved purely via 1D Fundamental Theorem of Calculus
   rotation invariance without 2D Haar/Jacobian machinery.
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

namespace Erdos989

/-- 1D radial profile `F(t) = ∫_{-1}^1 2 √(1 - u²) cos(t u) du` of the 2D unit-disk Fourier transform. -/
noncomputable def diskRadial (t : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, 2 * Real.sqrt (1 - u ^ 2) * Real.cos (t * u)

/-- First derivative `F'(t) = ∫_{-1}^1 -2 u √(1 - u²) sin(t u) du`. -/
noncomputable def diskRadial' (t : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (t * u))

/-- Second derivative `F''(t) = ∫_{-1}^1 -2 u² √(1 - u²) cos(t u) du`. -/
noncomputable def diskRadial'' (t : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, -(2 * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.cos (t * u))

/-- Closed disk indicator `(z₀, z₁) ↦ 1` if `z₀² + z₁² ≤ r²`, else `0`. -/
noncomputable def diskInd (r z₀ z₁ : ℝ) : ℝ :=
  if z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2 then 1 else 0

/-- At zero frequency, `diskRadial 0 = π` (area of the unit disk). -/
theorem diskRadial_zero : diskRadial 0 = Real.pi := by
  unfold diskRadial
  simp only [zero_mul, Real.cos_zero, mul_one, intervalIntegral.integral_const_mul,
    integral_sqrt_one_sub_sq]
  ring

private lemma intervalIntegrable_vol {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma sqrt_one_sub_sq_le_one (u : ℝ) : Real.sqrt (1 - u ^ 2) ≤ 1 := by
  have hle : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  simpa using Real.sqrt_le_sqrt hle

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  calc
    a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0
    _ = b := one_mul b
    _ ≤ 1 := hb1

private lemma two_mul_abs_mul_sqrt_le_one {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    2 * |u| * Real.sqrt (1 - u ^ 2) ≤ 1 := by
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq : 0 ≤ (|u| - Real.sqrt (1 - u ^ 2)) ^ 2 := sq_nonneg _
  have hexp : (|u| - Real.sqrt (1 - u ^ 2)) ^ 2 =
      u ^ 2 - 2 * |u| * Real.sqrt (1 - u ^ 2) + (1 - u ^ 2) := by
    rw [sub_sq, sq_abs, Real.sq_sqrt h1u]
  linarith

theorem hasDerivAt_diskRadial (t : ℝ) : HasDerivAt diskRadial (diskRadial' t) t := by
  unfold diskRadial diskRadial'
  let F : ℝ → ℝ → ℝ := fun x u => 2 * Real.sqrt (1 - u ^ 2) * Real.cos (x * u)
  let F' : ℝ → ℝ → ℝ := fun x u => -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (x * u))
  have hcontF : ∀ x : ℝ, Continuous (F x) := fun x => by
    dsimp [F]
    fun_prop
  have hcontF' : ∀ x : ℝ, Continuous (F' x) := fun x => by
    dsimp [F']
    fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (bound := fun _ => (2 : ℝ)) univ_mem
    (Eventually.of_forall fun x => (hcontF x).aestronglyMeasurable)
    ((hcontF t).intervalIntegrable _ _)
    (hcontF' t).aestronglyMeasurable ?_ (intervalIntegrable_const (μ := volume)) ?_).2
  · refine ae_of_all _ fun u hu x _ => ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have huIcc : u ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
    simp only [F', Real.norm_eq_abs, abs_neg, abs_mul]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    have hu_abs : |u| ≤ 1 := abs_le.mpr huIcc
    have hsq_abs : |Real.sqrt (1 - u ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_one_sub_sq_le_one u
    have hsin_abs : |Real.sin (x * u)| ≤ 1 := Real.abs_sin_le_one _
    rw [h2]
    have hmul1 : |u| * |Real.sqrt (1 - u ^ 2)| ≤ 1 :=
      mul_le_one_of_le_one hu_abs (abs_nonneg _) hsq_abs
    have hmul2 : (|u| * |Real.sqrt (1 - u ^ 2)|) * |Real.sin (x * u)| ≤ 1 :=
      mul_le_one_of_le_one hmul1 (abs_nonneg _) hsin_abs
    linarith
  · refine ae_of_all _ fun u _ x _ => ?_
    dsimp [F, F']
    have hlin : HasDerivAt (fun y : ℝ => y * u) u x := by
      simpa using (hasDerivAt_id x).mul_const u
    convert hlin.cos.const_mul (2 * Real.sqrt (1 - u ^ 2)) using 1
    ring

theorem hasDerivAt_diskRadial' (t : ℝ) : HasDerivAt diskRadial' (diskRadial'' t) t := by
  unfold diskRadial' diskRadial''
  let F : ℝ → ℝ → ℝ := fun x u => -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (x * u))
  let F' : ℝ → ℝ → ℝ := fun x u => -(2 * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.cos (x * u))
  have hcontF : ∀ x : ℝ, Continuous (F x) := fun x => by
    dsimp [F]
    fun_prop
  have hcontF' : ∀ x : ℝ, Continuous (F' x) := fun x => by
    dsimp [F']
    fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (bound := fun _ => (2 : ℝ)) univ_mem
    (Eventually.of_forall fun x => (hcontF x).aestronglyMeasurable)
    ((hcontF t).intervalIntegrable _ _)
    (hcontF' t).aestronglyMeasurable ?_ (intervalIntegrable_const (μ := volume)) ?_).2
  · refine ae_of_all _ fun u hu x _ => ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have huIcc : u ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
    simp only [F', Real.norm_eq_abs, abs_neg, abs_mul]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    have hu2_abs : |u ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg u)]
      nlinarith [huIcc.1, huIcc.2]
    have hsq_abs : |Real.sqrt (1 - u ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_one_sub_sq_le_one u
    have hcos_abs : |Real.cos (x * u)| ≤ 1 := Real.abs_cos_le_one _
    rw [h2]
    have hmul1 : |u ^ 2| * |Real.sqrt (1 - u ^ 2)| ≤ 1 :=
      mul_le_one_of_le_one hu2_abs (abs_nonneg _) hsq_abs
    have hmul2 : (|u ^ 2| * |Real.sqrt (1 - u ^ 2)|) * |Real.cos (x * u)| ≤ 1 :=
      mul_le_one_of_le_one hmul1 (abs_nonneg _) hcos_abs
    linarith
  · refine ae_of_all _ fun u _ x _ => ?_
    dsimp [F, F']
    have hlin : HasDerivAt (fun y : ℝ => y * u) u x := by
      simpa using (hasDerivAt_id x).mul_const u
    convert (hlin.sin.const_mul (2 * u * Real.sqrt (1 - u ^ 2))).neg using 1
    ring

/-- `diskRadial` solves the 2D radial unit-disk Fourier ODE `t F''(t) + 3 F'(t) + t F(t) = 0`. -/
theorem isDiskRadialODESolution_diskRadial :
    IsDiskRadialODESolution diskRadial diskRadial' diskRadial'' where
  hasDeriv_F := hasDerivAt_diskRadial
  hasDeriv_F' := hasDerivAt_diskRadial'
  continuous_F := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_diskRadial t).continuousAt
  continuous_F' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_diskRadial' t).continuousAt
  ode := by
    intro t
    unfold diskRadial diskRadial' diskRadial''
    let f0 : ℝ → ℝ := fun u => 2 * Real.sqrt (1 - u ^ 2) * Real.cos (t * u)
    let f1 : ℝ → ℝ := fun u => -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (t * u))
    let f2 : ℝ → ℝ := fun u => -(2 * u ^ 2 * Real.sqrt (1 - u ^ 2) * Real.cos (t * u))
    have hf0 : IntervalIntegrable f0 volume (-1 : ℝ) 1 :=
      (by dsimp [f0]; fun_prop : Continuous f0).intervalIntegrable _ _
    have hf1 : IntervalIntegrable f1 volume (-1 : ℝ) 1 :=
      (by dsimp [f1]; fun_prop : Continuous f1).intervalIntegrable _ _
    have hf2 : IntervalIntegrable f2 volume (-1 : ℝ) 1 :=
      (by dsimp [f2]; fun_prop : Continuous f2).intervalIntegrable _ _
    change t * (∫ u in (-1 : ℝ)..1, f2 u) + 3 * (∫ u in (-1 : ℝ)..1, f1 u) +
        t * (∫ u in (-1 : ℝ)..1, f0 u) = 0
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hf2.const_mul t) (hf1.const_mul 3),
      ← intervalIntegral.integral_add ((hf2.const_mul t).add (hf1.const_mul 3)) (hf0.const_mul t)]
    let ψ : ℝ → ℝ := fun u => 2 * (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) * Real.sin (t * u)
    let ψ' : ℝ → ℝ := fun u => t * f2 u + 3 * f1 u + t * f0 u
    have hψ_cont : Continuous ψ := by
      dsimp [ψ]
      fun_prop
    have hψ'_int : IntervalIntegrable ψ' volume (-1 : ℝ) 1 :=
      ((hf2.const_mul t).add (hf1.const_mul 3)).add (hf0.const_mul t)
    have hψ_deriv : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt ψ (ψ' u) u := by
      intro u hu
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1u)
      have hd_poly : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u) using 1
        ring
      have hd_2poly : HasDerivAt (fun x : ℝ => 2 * (1 - x ^ 2)) (-4 * u) u := by
        convert hd_poly.const_mul 2 using 1
        ring
      have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
          ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u :=
        hd_poly.sqrt (ne_of_gt h1u)
      have hd_prod1 : HasDerivAt (fun x : ℝ => 2 * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2))
          (-6 * u * Real.sqrt (1 - u ^ 2)) u := by
        convert hd_2poly.mul hd_sqrt using 1
        have hsq_eq : (Real.sqrt (1 - u ^ 2)) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (le_of_lt h1u)
        field_simp [hsq_ne]
        rw [hsq_eq]
        ring
      have hd_sin : HasDerivAt (fun x : ℝ => Real.sin (t * x)) (Real.cos (t * u) * t) u := by
        have hlin : HasDerivAt (fun x : ℝ => t * x) t u := by
          simpa using (hasDerivAt_id u).const_mul t
        exact hlin.sin
      convert hd_prod1.mul hd_sin using 1
      dsimp [ψ', f0, f1, f2]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (-1 : ℝ) ≤ 1) hψ_cont.continuousOn hψ_deriv hψ'_int
    dsimp [ψ'] at hftc
    rw [hftc]
    dsimp [ψ]
    norm_num

/-- Uniform derivative bound `|diskRadial' t| ≤ 2` across all `t ∈ ℝ`. -/
theorem abs_diskRadial'_le_two (t : ℝ) : |diskRadial' t| ≤ 2 := by
  unfold diskRadial'
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := (1 : ℝ)) (f := fun u => -(2 * u * Real.sqrt (1 - u ^ 2) * Real.sin (t * u))) ?_
  · simpa [Real.norm_eq_abs] using (hle.trans (by norm_num))
  · intro u hu
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have huIcc : u ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
    rw [Real.norm_eq_abs, abs_neg]
    have h1 : |2 * u * Real.sqrt (1 - u ^ 2)| ≤ 1 := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact two_mul_abs_mul_sqrt_le_one huIcc
    rw [abs_mul]
    exact mul_le_one_of_le_one h1 (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Near the origin (`t ∈ [0, 1]`), `diskRadial t ≥ 1`. -/
theorem one_le_diskRadial {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 1 ≤ diskRadial t := by
  have hint : IntervalIntegrable diskRadial' volume 0 t :=
    isDiskRadialODESolution_diskRadial.continuous_F'.intervalIntegrable 0 t
  have hftc : ∫ s in (0 : ℝ)..t, diskRadial' s = diskRadial t - diskRadial 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_diskRadial s) hint
  have hlow : ∫ _s in (0 : ℝ)..t, (-2 : ℝ) ≤ ∫ s in (0 : ℝ)..t, diskRadial' s :=
    intervalIntegral.integral_mono_on ht0 (intervalIntegrable_const (μ := volume)) hint
      (fun s _ => (abs_le.mp (abs_diskRadial'_le_two s)).1)
  have hconst : ∫ _s in (0 : ℝ)..t, (-2 : ℝ) = -2 * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst, hftc, diskRadial_zero] at hlow
  have hpi : 3 < Real.pi := Real.pi_gt_three
  linarith

/-- Strict positivity of the radial Lyapunov energy `diskEnergy diskRadial diskRadial' 1 > 0`. -/
theorem diskEnergy_diskRadial_one_pos : 0 < diskEnergy diskRadial diskRadial' 1 := by
  have h0 : diskEnergy diskRadial diskRadial' 0 = 0 := by
    unfold diskEnergy diskAuxW
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (3 / 2 : ℝ) * (diskRadial t) ^ 2) volume 0 1 :=
    (continuous_const.mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, (3 / 2 : ℝ) * (diskRadial t) ^ 2 =
      diskEnergy diskRadial diskRadial' 1 - diskEnergy diskRadial diskRadial' 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_diskEnergy isDiskRadialODESolution_diskRadial t) hint
  have hlow : ∫ _t in (0 : ℝ)..1, (3 / 2 : ℝ) ≤
      ∫ t in (0 : ℝ)..1, (3 / 2 : ℝ) * (diskRadial t) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const (μ := volume)) hint ?_
    intro t ht
    have h1 : 1 ≤ diskRadial t := one_le_diskRadial ht.1 ht.2
    nlinarith
  have hconst : ∫ _t in (0 : ℝ)..1, (3 / 2 : ℝ) = (3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

private noncomputable def dyadicPsi (T : ℝ) : ℝ :=
  ∫ t in (T / 2)..T, t ^ 4 * (diskRadial t) ^ 2

private lemma continuous_dyadicPsi : Continuous dyadicPsi := by
  let g : ℝ → ℝ := fun t => t ^ 4 * (diskRadial t) ^ 2
  have hg : Continuous g :=
    (continuous_id.pow 4).mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)
  have hprim : Continuous (fun u : ℝ => ∫ t in (0 : ℝ)..u, g t) :=
    (intervalIntegral.differentiable_integral_of_continuous hg).continuous
  have heq : dyadicPsi = fun T : ℝ => (∫ t in (0 : ℝ)..T, g t) - (∫ t in (0 : ℝ)..(T / 2), g t) := by
    ext T
    dsimp [dyadicPsi, g]
    have h1 : IntervalIntegrable g volume 0 (T / 2) := hg.intervalIntegrable _ _
    have h2 : IntervalIntegrable g volume (T / 2) T := hg.intervalIntegrable _ _
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [heq]
  exact hprim.sub (hprim.comp (continuous_id.div_const 2))

private lemma dyadicPsi_pos {T : ℝ} (h1 : 1 ≤ T) : 0 < dyadicPsi T := by
  let g : ℝ → ℝ := fun t => t ^ 4 * (diskRadial t) ^ 2
  have hg_cont : Continuous g :=
    (continuous_id.pow 4).mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t => by
    dsimp [g]
    positivity
  by_cases hT_small : T ≤ (3 / 2 : ℝ)
  · have ha : T / 2 ≤ (3 / 4 : ℝ) := by linarith
    have hb : (3 / 4 : ℝ) ≤ 1 := by norm_num
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_vol hg_cont (T / 2) (3 / 4))
      (intervalIntegrable_vol hg_cont (3 / 4) T)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_vol hg_cont (3 / 4) 1)
      (intervalIntegrable_vol hg_cont 1 T)
    have hnonneg1 : 0 ≤ ∫ t in (T / 2)..(3 / 4), g t :=
      intervalIntegral.integral_nonneg ha (fun t _ => hg_nonneg t)
    have hnonneg3 : 0 ≤ ∫ t in (1 : ℝ)..T, g t :=
      intervalIntegral.integral_nonneg h1 (fun t _ => hg_nonneg t)
    have hmid_pos : (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 4 ≤ ∫ t in (3 / 4 : ℝ)..1, g t := by
      have hmono := intervalIntegral.integral_mono_on hb
        (intervalIntegrable_vol continuous_const (3 / 4) 1)
        (intervalIntegrable_vol hg_cont (3 / 4) 1) (f := fun _ => (3 / 4 : ℝ) ^ 4) fun t ht => by
          dsimp [g]
          have hd : 1 ≤ diskRadial t := one_le_diskRadial (by linarith [ht.1]) ht.2
          have hd2 : 1 ≤ (diskRadial t) ^ 2 := by nlinarith
          have ht4 : (3 / 4 : ℝ) ^ 4 ≤ t ^ 4 :=
            pow_le_pow_left₀ (by norm_num) ht.1 4
          calc
            (3 / 4 : ℝ) ^ 4 = (3 / 4 : ℝ) ^ 4 * 1 := by ring
            _ ≤ t ^ 4 * (diskRadial t) ^ 2 :=
              mul_le_mul ht4 hd2 zero_le_one (by positivity)
      have hconst : ∫ _t in (3 / 4 : ℝ)..1, ((3 / 4 : ℝ) ^ 4) =
          (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 4 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith
    change 0 < ∫ t in (T / 2)..T, g t
    have hpos_const : (0 : ℝ) < (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ 4 := by norm_num
    linarith
  · push Not at hT_small
    set a : ℝ := max 1 (T / 2)
    have ha_ge1 : 1 ≤ a := le_max_left 1 (T / 2)
    have ha_ge_half : T / 2 ≤ a := le_max_right 1 (T / 2)
    have hab : a < T := max_lt (by linarith) (by linarith)
    by_contra hnot
    push Not at hnot
    have hsub_zero : ∫ t in a..T, g t ≤ 0 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_vol hg_cont (T / 2) a)
        (intervalIntegrable_vol hg_cont a T)
      have hleft : 0 ≤ ∫ t in (T / 2)..a, g t :=
        intervalIntegral.integral_nonneg ha_ge_half (fun t _ => hg_nonneg t)
      change ∫ t in (T / 2)..T, g t ≤ 0 at hnot
      linarith
    have hE_const : ∀ x ∈ Icc a T,
        diskEnergy diskRadial diskRadial' x = diskEnergy diskRadial diskRadial' a := by
      intro x hx
      have hftc : ∫ t in a..x, (3 / 2 : ℝ) * (diskRadial t) ^ 2 =
          diskEnergy diskRadial diskRadial' x - diskEnergy diskRadial diskRadial' a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_diskEnergy isDiskRadialODESolution_diskRadial t)
          (intervalIntegrable_vol
            (continuous_const.mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)) a x)
      have hnonneg_E : 0 ≤ ∫ t in a..x, (3 / 2 : ℝ) * (diskRadial t) ^ 2 :=
        intervalIntegral.integral_nonneg hx.1 (fun t _ => by positivity)
      have hle_g : ∫ t in a..x, (3 / 2 : ℝ) * (diskRadial t) ^ 2 ≤
          (3 / 2 : ℝ) * ∫ t in a..x, g t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hx.1
          (intervalIntegrable_vol
            (continuous_const.mul (isDiskRadialODESolution_diskRadial.continuous_F.pow 2)) a x)
          ((intervalIntegrable_vol hg_cont a x).const_mul (3 / 2)) ?_
        intro t ht
        dsimp [g]
        have ht1 : 1 ≤ t := le_trans ha_ge1 ht.1
        have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1
        nlinarith [sq_nonneg (diskRadial t)]
      have hgx_le_gT : ∫ t in a..x, g t ≤ ∫ t in a..T, g t := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_vol hg_cont a x) (intervalIntegrable_vol hg_cont x T)
        have hright : 0 ≤ ∫ t in x..T, g t :=
          intervalIntegral.integral_nonneg hx.2 (fun t _ => hg_nonneg t)
        linarith
      linarith
    have hF_zero : ∀ x ∈ Ioo a T, diskRadial x = 0 := by
      intro x hx
      have hev : diskEnergy diskRadial diskRadial' =ᶠ[𝓝 x]
          fun _ => diskEnergy diskRadial diskRadial' a := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hE_const y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hd0 : HasDerivAt (diskEnergy diskRadial diskRadial') 0 x :=
        (hasDerivAt_const x (diskEnergy diskRadial diskRadial' a)).congr_of_eventuallyEq hev
      have huniq := (hasDerivAt_diskEnergy isDiskRadialODESolution_diskRadial x).unique hd0
      have hsq0 : (diskRadial x) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    let m : ℝ := (a + T) / 2
    have hm : m ∈ Ioo a T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_ge1 : 1 ≤ m := le_trans ha_ge1 (le_of_lt hm.1)
    have hFm : diskRadial m = 0 := hF_zero m hm
    have hevF : diskRadial =ᶠ[𝓝 m] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hm.1 hm.2] with y hy
      exact hF_zero y hy
    have hdF0 : HasDerivAt diskRadial 0 m :=
      (hasDerivAt_const m (0 : ℝ)).congr_of_eventuallyEq hevF
    have hF'm : diskRadial' m = 0 := (hasDerivAt_diskRadial m).unique hdF0
    have hEm0 : diskEnergy diskRadial diskRadial' m = 0 := by
      unfold diskEnergy diskAuxW
      rw [hFm, hF'm]
      ring
    have hE1_le : diskEnergy diskRadial diskRadial' 1 ≤ diskEnergy diskRadial diskRadial' m :=
      diskEnergy_mono isDiskRadialODESolution_diskRadial hm_ge1
    linarith [diskEnergy_diskRadial_one_pos]

/-- **Uniform Dyadic Radial Integral Lower Bound:** There exists an absolute constant `c_star > 0`
such that for every scale `R ≥ 64` and every frequency `ω ∈ [0, 32]`,
`c_star * R ^ 2 ≤ ∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2`. -/
theorem exists_dyadic_radial_integral_lower :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ {R ω : ℝ}, 64 ≤ R → 0 ≤ ω → ω ≤ 32 →
        c_star * R ^ 2 ≤ ∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2 := by
  have hne : (Icc (1 : ℝ) 32).Nonempty := ⟨1, by norm_num⟩
  obtain ⟨T₀, hT₀_mem, hT₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne continuous_dyadicPsi.continuousOn
  have hμ_pos : 0 < dyadicPsi T₀ := dyadicPsi_pos hT₀_mem.1
  have hE1_pos : 0 < diskEnergy diskRadial diskRadial' 1 := diskEnergy_diskRadial_one_pos
  let c_star : ℝ :=
    min 1 (min ((diskEnergy diskRadial diskRadial' 1 / 16) / (32 : ℝ) ^ 3)
      (dyadicPsi T₀ / (32 : ℝ) ^ 3))
  have hc_pos : 0 < c_star := by
    dsimp [c_star]
    positivity
  refine ⟨c_star, hc_pos, ?_⟩
  intro R ω hR hω0 hω32
  set T : ℝ := ω * R
  have hhalf_le : R / 2 ≤ R := by linarith
  have hint_r : IntervalIntegrable (fun r : ℝ => r ^ 4 * (diskRadial (ω * r)) ^ 2) volume (R / 2) R :=
    ((continuous_id.pow 4).mul
      ((isDiskRadialODESolution_diskRadial.continuous_F.comp
        (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable _ _
  by_cases hT1 : T ≤ 1
  · have hlow : ∫ _r in (R / 2)..R, ((R / 2) ^ 4) ≤
        ∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2 := by
      refine intervalIntegral.integral_mono_on hhalf_le
        (intervalIntegrable_const (μ := volume) (c := (R / 2) ^ 4)) hint_r ?_
      intro r hr
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hωr0 : 0 ≤ ω * r := mul_nonneg hω0 hr0
      have hωr1 : ω * r ≤ 1 := by
        have : ω * r ≤ ω * R := mul_le_mul_of_nonneg_left hr.2 hω0
        linarith
      have hd1 : 1 ≤ diskRadial (ω * r) := one_le_diskRadial hωr0 hωr1
      have hd2 : 1 ≤ (diskRadial (ω * r)) ^ 2 := by nlinarith
      have hr4 : (R / 2) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by linarith) hr.1 4
      calc
        (R / 2) ^ 4 = (R / 2) ^ 4 * 1 := by ring
        _ ≤ r ^ 4 * (diskRadial (ω * r)) ^ 2 :=
          mul_le_mul hr4 hd2 zero_le_one (by positivity)
    have hconst : ∫ _r in (R / 2)..R, ((R / 2) ^ 4) = R ^ 5 / 32 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst] at hlow
    have hc1 : c_star ≤ 1 := min_le_left _ _
    have hR3 : (32 : ℝ) ≤ R ^ 3 := by
      have : (64 : ℝ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR 3
      linarith
    have hR2_le : c_star * R ^ 2 ≤ R ^ 5 / 32 := by
      have h1 : c_star * R ^ 2 ≤ 1 * R ^ 2 :=
        mul_le_mul_of_nonneg_right hc1 (sq_nonneg R)
      have h2 : 32 * R ^ 2 ≤ R ^ 3 * R ^ 2 :=
        mul_le_mul_of_nonneg_right hR3 (sq_nonneg R)
      linarith [show R ^ 3 * R ^ 2 = R ^ 5 by ring]
    exact le_trans hR2_le hlow
  · push Not at hT1
    have hω_pos : 0 < ω := by
      by_contra hle
      push Not at hle
      have hω_eq : ω = 0 := le_antisymm hle hω0
      have : T = 0 := by simp [T, hω_eq]
      linarith
    have hω5_pos : 0 < ω ^ 5 := pow_pos hω_pos 5
    have hscale : ω ^ 5 * (∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2) = dyadicPsi T := by
      have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := R / 2) (b := R)
        (f := fun t : ℝ => t ^ 4 * (diskRadial t) ^ 2) ω
      have hend1 : ω * (R / 2) = T / 2 := by dsimp [T]; ring
      have hend2 : ω * R = T := rfl
      rw [hend1, hend2] at hcomp
      change _ = ∫ t in (T / 2)..T, t ^ 4 * (diskRadial t) ^ 2
      rw [← hcomp]
      have hpull : (∫ r in (R / 2)..R, (ω * r) ^ 4 * (diskRadial (ω * r)) ^ 2) =
          ω ^ 4 * (∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ => ?_
        ring
      rw [hpull]
      ring
    by_cases hT32 : 32 ≤ T
    · have hdy := dyadic_weighted_integral_lower isDiskRadialODESolution_diskRadial hT32
      change (diskEnergy diskRadial diskRadial' 1 / 16) * T ^ 2 ≤ dyadicPsi T at hdy
      have hc2 : c_star ≤ (diskEnergy diskRadial diskRadial' 1 / 16) / (32 : ℝ) ^ 3 :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hω3_le : ω ^ 3 ≤ (32 : ℝ) ^ 3 := pow_le_pow_left₀ hω0 hω32 3
      have hmul_le : ω ^ 5 * (c_star * R ^ 2) ≤ (diskEnergy diskRadial diskRadial' 1 / 16) * T ^ 2 := by
        have h1 : c_star * (32 : ℝ) ^ 3 ≤ diskEnergy diskRadial diskRadial' 1 / 16 := by
          have := mul_le_mul_of_nonneg_right hc2 (by norm_num : (0 : ℝ) ≤ (32 : ℝ) ^ 3)
          linarith [show ((diskEnergy diskRadial diskRadial' 1 / 16) / (32 : ℝ) ^ 3) * (32 : ℝ) ^ 3 =
            diskEnergy diskRadial diskRadial' 1 / 16 by ring]
        have h2 : c_star * ω ^ 3 ≤ c_star * (32 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hω3_le (le_of_lt hc_pos)
        have h3 : c_star * ω ^ 3 ≤ diskEnergy diskRadial diskRadial' 1 / 16 := le_trans h2 h1
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg T)
        linarith [show (c_star * ω ^ 3) * T ^ 2 = ω ^ 5 * (c_star * R ^ 2) by dsimp [T]; ring]
      have hfin : ω ^ 5 * (c_star * R ^ 2) ≤
          ω ^ 5 * (∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hfin hω5_pos
    · push Not at hT32
      have hT_mem : T ∈ Icc (1 : ℝ) 32 := ⟨le_of_lt hT1, le_of_lt hT32⟩
      have hpsi_ge : dyadicPsi T₀ ≤ dyadicPsi T := hT₀_min hT_mem
      have hc3 : c_star ≤ dyadicPsi T₀ / (32 : ℝ) ^ 3 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hω5R2_le : ω ^ 5 * R ^ 2 ≤ (32 : ℝ) ^ 3 := by
        have hR3 : (32 : ℝ) ^ 2 ≤ R ^ 3 := by
          have : (64 : ℝ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR 3
          linarith
        have hT5 : T ^ 5 ≤ (32 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (le_of_lt hT32) 5
        have hmul : (32 : ℝ) ^ 2 * (ω ^ 5 * R ^ 2) ≤ R ^ 3 * (ω ^ 5 * R ^ 2) :=
          mul_le_mul_of_nonneg_right hR3 (by positivity)
        have hid : R ^ 3 * (ω ^ 5 * R ^ 2) = T ^ 5 := by dsimp [T]; ring
        rw [hid] at hmul
        linarith [le_trans hmul hT5]
      have hmul_le : ω ^ 5 * (c_star * R ^ 2) ≤ dyadicPsi T₀ := by
        have h1 : c_star * (ω ^ 5 * R ^ 2) ≤ (dyadicPsi T₀ / (32 : ℝ) ^ 3) * (ω ^ 5 * R ^ 2) :=
          mul_le_mul_of_nonneg_right hc3 (by positivity)
        have h2 : (dyadicPsi T₀ / (32 : ℝ) ^ 3) * (ω ^ 5 * R ^ 2) ≤
            (dyadicPsi T₀ / (32 : ℝ) ^ 3) * (32 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hω5R2_le (by positivity)
        linarith [show (dyadicPsi T₀ / (32 : ℝ) ^ 3) * (32 : ℝ) ^ 3 = dyadicPsi T₀ by ring]
      have hfin : ω ^ 5 * (c_star * R ^ 2) ≤
          ω ^ 5 * (∫ r in (R / 2)..R, r ^ 4 * (diskRadial (ω * r)) ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hfin hω5_pos

/-! ### Step 2: 2D Unit-Disk Fourier Factorization via 1D FTC Rotation Invariance -/

private lemma continuous_parametric_intervalIntegral {H E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : ℝ) (f : H × ℝ → E) (hf : Continuous f) :
    Continuous (fun x : H => ∫ t in a..b, f (x, t)) :=
  contDiff_zero.mp ((contDiff_zero.mpr hf).parametric_intervalIntegral)

private lemma intervalIntegrable_indicator_Icc {E : Type*}
    [NormedAddCommGroup E] {c d a b : ℝ} {g : ℝ → E} (hg : Continuous g) :
    IntervalIntegrable ((Icc c d).indicator g) volume a b := by
  have hint := intervalIntegrable_vol hg a b
  exact ⟨hint.1.indicator measurableSet_Icc, hint.2.indicator measurableSet_Icc⟩

private lemma integral_indicator_Icc_of_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A c d B : ℝ} (hAc : A ≤ c) (hcd : c ≤ d) (hdB : d ≤ B) {g : ℝ → E} (hg : Continuous g) :
    (∫ x in A..B, (Icc c d).indicator g x) = ∫ x in c..d, g x := by
  have h1 := intervalIntegrable_indicator_Icc (c := c) (d := d) (a := A) (b := c) hg
  have h2 := intervalIntegrable_indicator_Icc (c := c) (d := d) (a := c) (b := d) hg
  have h3 := intervalIntegrable_indicator_Icc (c := c) (d := d) (a := d) (b := B) hg
  have h23 := intervalIntegrable_indicator_Icc (c := c) (d := d) (a := c) (b := B) hg
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h23,
    ← intervalIntegral.integral_add_adjacent_intervals h2 h3]
  have hleft : ∫ x in A..c, (Icc c d).indicator g x = 0 := by
    rw [intervalIntegral.integral_of_le hAc, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact Set.indicator_of_notMem (fun (hmem : x ∈ Icc c d) => not_lt_of_ge hmem.1 hx.2) g
  have hmid : ∫ x in c..d, (Icc c d).indicator g x = ∫ x in c..d, g x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hcd] at hx
    exact Set.indicator_of_mem hx g
  have hright : ∫ x in d..B, (Icc c d).indicator g x = 0 := by
    rw [intervalIntegral.integral_of_le hdB]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact Set.indicator_of_notMem (fun (hmem : x ∈ Icc c d) => not_lt_of_ge hmem.2 hx.1) g
  rw [hleft, hmid, hright, zero_add, add_zero]

private lemma integral_indicator_Icc_clamp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B c d : ℝ} (hAB : A ≤ B) (hcd : c ≤ d) {g : ℝ → E} (hg : Continuous g) :
    (∫ x in A..B, (Icc c d).indicator g x) =
      ∫ x in max A (min B c)..max A (min B d), g x := by
  by_cases hdA : d ≤ A
  · have hL : max A (min B c) = A :=
      max_eq_left (le_trans (min_le_right B c) (le_trans hcd hdA))
    have hR : max A (min B d) = A :=
      max_eq_left (le_trans (min_le_right B d) hdA)
    rw [hL, hR, intervalIntegral.integral_same, intervalIntegral.integral_of_le hAB]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact Set.indicator_of_notMem
      (fun (hmem : x ∈ Icc c d) => not_lt_of_ge (le_trans hmem.2 hdA) hx.1) g
  · push Not at hdA
    by_cases hBc : B ≤ c
    · have hL : max A (min B c) = B := by
        rw [min_eq_left hBc, max_eq_right hAB]
      have hR : max A (min B d) = B := by
        rw [min_eq_left (le_trans hBc hcd), max_eq_right hAB]
      rw [hL, hR, intervalIntegral.integral_same,
        intervalIntegral.integral_of_le hAB, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      exact Set.indicator_of_notMem
        (fun (hmem : x ∈ Icc c d) => not_lt_of_ge (le_trans hBc hmem.1) hx.2) g
    · push Not at hBc
      have hL_eq : max A (min B c) = max A c := by
        rw [min_eq_right (le_of_lt hBc)]
      have hR_eq : max A (min B d) = min B d :=
        max_eq_right (le_min hAB (le_of_lt hdA))
      rw [hL_eq, hR_eq]
      set L := max A c
      set R := min B d
      have hAL : A ≤ L := le_max_left A c
      have hLR : L ≤ R := max_le (le_min hAB (le_of_lt hdA)) (le_min (le_of_lt hBc) hcd)
      have hRB : R ≤ B := min_le_left B d
      have heq_ind : ∫ x in A..B, (Icc c d).indicator g x =
          ∫ x in A..B, (Icc L R).indicator g x := by
        rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hAB,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        have hiff : x ∈ Icc c d ↔ x ∈ Icc L R := by
          simp only [mem_Icc, L, R, max_le_iff, le_min_iff]
          exact ⟨fun h => ⟨⟨le_of_lt hx.1, h.1⟩, ⟨le_of_lt hx.2, h.2⟩⟩,
            fun h => ⟨h.1.2, h.2.2⟩⟩
        by_cases hmem : x ∈ Icc c d
        · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem)]
        · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hiff.mpr hmem)]
      rw [heq_ind]
      exact integral_indicator_Icc_of_sub hAL hLR hRB hg

theorem intervalIntegrable_diskInd_inner (r z₀ A₁ B₁ : ℝ) {g : ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g z₁) volume A₁ B₁ := by
  by_cases hz : z₀ ^ 2 ≤ r ^ 2
  · set s : ℝ := Real.sqrt (r ^ 2 - z₀ ^ 2)
    have hs2 : s ^ 2 = r ^ 2 - z₀ ^ 2 := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have heq : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g z₁) = (Icc (-s) s).indicator g := by
      ext z₁
      unfold diskInd
      have hiff : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2 ↔ z₁ ∈ Icc (-s) s := by
        rw [mem_Icc, ← abs_le]
        constructor
        · intro h
          have hsq : z₁ ^ 2 ≤ s ^ 2 := by linarith
          exact (abs_le_of_sq_le_sq' hsq hs0).2 |> fun _ => by
            rw [← Real.sqrt_sq_eq_abs]
            simpa [Real.sqrt_sq hs0] using Real.sqrt_le_sqrt hsq
        · intro h
          have hsq : z₁ ^ 2 ≤ s ^ 2 := by
            have := mul_self_le_mul_self (abs_nonneg z₁) h
            simpa [← sq, sq_abs] using this
          linarith
      by_cases hm : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2
      · simp [hm, indicator_of_mem (hiff.mp hm)]
      · simp [hm, indicator_of_notMem (mt hiff.mpr hm)]
    rw [heq]
    exact intervalIntegrable_indicator_Icc hg
  · have heq : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g z₁) = fun _ => 0 := by
      ext z₁
      unfold diskInd
      have hgt : ¬(z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg z₁]
      simp [hgt]
    rw [heq]
    exact intervalIntegrable_const

/-- For any `r A₁ B₁ : ℝ` and continuous `g : ℝ × ℝ → ℂ`, the inner disk slice integral
`z₀ ↦ ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)` is continuous across all `z₀ ∈ ℝ`. -/
theorem continuous_integral_diskInd_mul (r A₁ B₁ : ℝ) {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    Continuous (fun z₀ : ℝ => ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) := by
  suffices hle_case : ∀ {a b : ℝ}, a ≤ b →
      Continuous (fun z₀ : ℝ => ∫ z₁ in a..b, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) by
    rcases le_total A₁ B₁ with hab | hba
    · exact hle_case hab
    · have hsym : (fun z₀ : ℝ => ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
          fun z₀ : ℝ => -(∫ z₁ in B₁..A₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) := by
        ext z₀
        rw [intervalIntegral.integral_symm]
      rw [hsym]
      exact (hle_case hba).neg
  intro a b hab
  let s : ℝ → ℝ := fun z₀ => Real.sqrt (r ^ 2 - z₀ ^ 2)
  let cL : ℝ → ℝ := fun z₀ => max a (min b (-s z₀))
  let cR : ℝ → ℝ := fun z₀ => max a (min b (s z₀))
  have hs_cont : Continuous s := by
    dsimp [s]
    fun_prop
  have hcL_cont : Continuous cL :=
    continuous_const.max (continuous_const.min hs_cont.neg)
  have hcR_cont : Continuous cR :=
    continuous_const.max (continuous_const.min hs_cont)
  have heq : (fun z₀ : ℝ => ∫ z₁ in a..b, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
      fun z₀ : ℝ => (cR z₀ - cL z₀) •
        ∫ t in (0 : ℝ)..1, g (z₀, cL z₀ + (cR z₀ - cL z₀) * t) := by
    ext z₀
    have hpar := (intervalIntegral.smul_integral_comp_add_mul
      (a := (0 : ℝ)) (b := 1) (f := fun z₁ => g (z₀, z₁))
      (cR z₀ - cL z₀) (cL z₀)).symm
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hpar
    rw [← hpar]
    by_cases hz : z₀ ^ 2 ≤ r ^ 2
    · have hs0 : 0 ≤ s z₀ := Real.sqrt_nonneg _
      have hs2 : (s z₀) ^ 2 = r ^ 2 - z₀ ^ 2 := Real.sq_sqrt (by linarith)
      have hind_eq : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
          (Icc (-s z₀) (s z₀)).indicator (fun z₁ => g (z₀, z₁)) := by
        ext z₁
        unfold diskInd
        have hiff : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2 ↔ z₁ ∈ Icc (-s z₀) (s z₀) := by
          rw [mem_Icc, ← abs_le]
          constructor
          · intro h
            have hsq : z₁ ^ 2 ≤ (s z₀) ^ 2 := by linarith
            rw [← Real.sqrt_sq_eq_abs]
            simpa [Real.sqrt_sq hs0] using Real.sqrt_le_sqrt hsq
          · intro h
            have hsq : z₁ ^ 2 ≤ (s z₀) ^ 2 := by
              have := mul_self_le_mul_self (abs_nonneg z₁) h
              simpa [← sq, sq_abs] using this
            linarith
        by_cases hm : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2
        · simp [hm, indicator_of_mem (hiff.mp hm)]
        · simp [hm, indicator_of_notMem (mt hiff.mpr hm)]
      rw [intervalIntegral.integral_congr fun z₁ _ => congrFun hind_eq z₁]
      exact integral_indicator_Icc_clamp hab (by linarith)
        (hg.comp (continuous_const.prodMk continuous_id))
    · have hs_zero : s z₀ = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
      have hc_eq : cL z₀ = cR z₀ := by simp [cL, cR, hs_zero]
      rw [hc_eq, intervalIntegral.integral_same]
      have hzero_fn : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) = fun _ => 0 := by
        ext z₁
        unfold diskInd
        have hgt : ¬(z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg z₁]
        simp [hgt]
      rw [hzero_fn, intervalIntegral.integral_zero]
  rw [heq]
  have hparam_cont : Continuous
      (fun p : ℝ × ℝ => g (p.1, cL p.1 + (cR p.1 - cL p.1) * p.2)) :=
    hg.comp (continuous_fst.prodMk
      ((hcL_cont.comp continuous_fst).add
        (((hcR_cont.sub hcL_cont).comp continuous_fst).mul continuous_snd)))
  exact (hcR_cont.sub hcL_cont).smul (continuous_parametric_intervalIntegral 0 1 _ hparam_cont)

theorem intervalIntegrable_diskInd_outer (r A₀ B₀ A₁ B₁ : ℝ) {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable
      (fun z₀ : ℝ => ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) volume A₀ B₀ :=
  (continuous_integral_diskInd_mul r A₁ B₁ hg).intervalIntegrable A₀ B₀

private noncomputable def diskPhi (ρ θ u w : ℝ) : ℝ :=
  ρ * (u * Real.cos θ + Real.sqrt (1 - u ^ 2) * w * Real.sin θ)

private noncomputable def diskCosAngle (ρ θ : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1,
    ∫ w in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) * Real.cos (diskPhi ρ θ u w)

private lemma diskCosAngle_zero (ρ : ℝ) : diskCosAngle ρ 0 = diskRadial ρ := by
  unfold diskCosAngle diskRadial diskPhi
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma diskCosAngle_eq_diskRadial (ρ θ : ℝ) : diskCosAngle ρ θ = diskRadial ρ := by
  let A : ℝ → ℝ → ℝ → ℝ := fun τ u w =>
    -Real.sin (diskPhi ρ τ u w) *
      (ρ * (-u * Real.sqrt (1 - u ^ 2) * Real.sin τ + (1 - u ^ 2) * w * Real.cos τ))
  let innerG : ℝ → ℝ → ℝ := fun τ u =>
    ∫ w in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) * Real.cos (diskPhi ρ τ u w)
  let innerG' : ℝ → ℝ → ℝ := fun τ u =>
    ∫ w in (-1 : ℝ)..1, A τ u w
  have hcont_innerG : Continuous (Function.uncurry innerG) := by
    change Continuous (fun p : ℝ × ℝ =>
      ∫ w in (-1 : ℝ)..1, Real.sqrt (1 - p.2 ^ 2) * Real.cos (diskPhi ρ p.1 p.2 w))
    refine continuous_parametric_intervalIntegral (-1 : ℝ) 1
      (fun q : (ℝ × ℝ) × ℝ => Real.sqrt (1 - q.1.2 ^ 2) * Real.cos (diskPhi ρ q.1.1 q.1.2 q.2)) ?_
    dsimp [diskPhi]
    fun_prop
  have hcont_innerG' : Continuous (Function.uncurry innerG') := by
    change Continuous (fun p : ℝ × ℝ => ∫ w in (-1 : ℝ)..1, A p.1 p.2 w)
    refine continuous_parametric_intervalIntegral (-1 : ℝ) 1
      (fun q : (ℝ × ℝ) × ℝ => A q.1.1 q.1.2 q.2) ?_
    dsimp [A, diskPhi]
    fun_prop
  have hderiv_inner : ∀ τ : ℝ, ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun x => innerG x u) (innerG' τ u) τ := by
    intro τ u hu
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_eq : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1 - u ^ 2 :=
      Real.mul_self_sqrt h1u
    let F : ℝ → ℝ → ℝ := fun x w => Real.sqrt (1 - u ^ 2) * Real.cos (diskPhi ρ x u w)
    let F' : ℝ → ℝ → ℝ := fun x w => A x u w
    have hcontF : ∀ x : ℝ, Continuous (F x) := fun x => by dsimp [F, diskPhi]; fun_prop
    have hcontF' : ∀ x : ℝ, Continuous (F' x) := fun x => by dsimp [F', A, diskPhi]; fun_prop
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := univ) (bound := fun _ => 2 * |ρ| + 1) univ_mem
      (Eventually.of_forall fun x => (hcontF x).aestronglyMeasurable)
      ((hcontF τ).intervalIntegrable _ _)
      (hcontF' τ).aestronglyMeasurable ?_ (intervalIntegrable_const (μ := volume)) ?_).2
    · refine ae_of_all _ fun w hw x _ => ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hw
      have hwIcc : w ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hw.1, hw.2⟩
      simp only [F', A, Real.norm_eq_abs, abs_mul, abs_neg]
      have hsin1 : |Real.sin (diskPhi ρ x u w)| ≤ 1 := Real.abs_sin_le_one _
      have hu_abs : |u| ≤ 1 := abs_le.mpr hu
      have hw_abs : |w| ≤ 1 := abs_le.mpr hwIcc
      have hsq1 : Real.sqrt (1 - u ^ 2) ≤ 1 := sqrt_one_sub_sq_le_one u
      have h1u_le : |1 - u ^ 2| ≤ 1 := by
        rw [abs_of_nonneg h1u]
        nlinarith [sq_nonneg u]
      have hterm1 : |-u * Real.sqrt (1 - u ^ 2) * Real.sin x| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_one_of_le_one
          (mul_le_one_of_le_one hu_abs (Real.sqrt_nonneg _) hsq1)
          (abs_nonneg _) (Real.abs_sin_le_one _)
      have hterm2 : |(1 - u ^ 2) * w * Real.cos x| ≤ 1 := by
        rw [abs_mul, abs_mul]
        exact mul_le_one_of_le_one
          (mul_le_one_of_le_one h1u_le (abs_nonneg _) hw_abs)
          (abs_nonneg _) (Real.abs_cos_le_one _)
      have hsum : |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      have hprod1 : |ρ| *
          |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x| ≤ 2 * |ρ| := by
        nlinarith [abs_nonneg ρ]
      have hprod2 : |Real.sin (diskPhi ρ x u w)| *
          (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|) ≤
          2 * |ρ| := by
        calc
          |Real.sin (diskPhi ρ x u w)| *
              (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|)
            ≤ 1 * (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|) :=
              mul_le_mul_of_nonneg_right hsin1 (by positivity)
          _ ≤ 2 * |ρ| := by linarith
      linarith
    · refine ae_of_all _ fun w _ x _ => ?_
      dsimp [F, F', A, diskPhi]
      have hd1 : HasDerivAt (fun y : ℝ => u * Real.cos y) (u * (-Real.sin x)) x :=
        (Real.hasDerivAt_cos x).const_mul u
      have hd2 : HasDerivAt (fun y : ℝ => Real.sqrt (1 - u ^ 2) * w * Real.sin y)
          (Real.sqrt (1 - u ^ 2) * w * Real.cos x) x :=
        (Real.hasDerivAt_sin x).const_mul (Real.sqrt (1 - u ^ 2) * w)
      have hd_phi : HasDerivAt
          (fun y : ℝ => ρ * (u * Real.cos y + Real.sqrt (1 - u ^ 2) * w * Real.sin y))
          (ρ * (u * (-Real.sin x) + Real.sqrt (1 - u ^ 2) * w * Real.cos x)) x :=
        (hd1.add hd2).const_mul ρ
      convert hd_phi.cos.const_mul (Real.sqrt (1 - u ^ 2)) using 1
      set sq := Real.sqrt (1 - u ^ 2)
      have h1u_eq : 1 - u ^ 2 = sq * sq := hsq_eq.symm
      rw [h1u_eq]
      ring
  have hderiv_G : ∀ τ : ℝ, HasDerivAt (diskCosAngle ρ) 0 τ := by
    intro τ
    have hd_outer : HasDerivAt (diskCosAngle ρ) (∫ u in (-1 : ℝ)..1, innerG' τ u) τ := by
      change HasDerivAt (fun x : ℝ => ∫ u in (-1 : ℝ)..1, innerG x u)
        (∫ u in (-1 : ℝ)..1, innerG' τ u) τ
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := innerG) (F' := innerG')
        (s := univ) (bound := fun _ => 4 * |ρ| + 2) univ_mem
        (Eventually.of_forall fun x =>
          (hcont_innerG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hcont_innerG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (hcont_innerG'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        ?_ (intervalIntegrable_const (μ := volume)) ?_).2
      · refine ae_of_all _ fun u hu x _ => ?_
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
        have huIcc : u ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
        have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [huIcc.1, huIcc.2]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
          (C := 2 * |ρ| + 1) (f := fun w => A x u w) ?_
        · have hlen : |(1 : ℝ) - -1| = 2 := by norm_num
          rw [hlen] at hle
          simpa [innerG', Real.norm_eq_abs] using (hle.trans (by linarith))
        · intro w hw
          rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hw
          have hwIcc : w ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hw.1, hw.2⟩
          simp only [A, Real.norm_eq_abs, abs_mul, abs_neg]
          have hsin1 : |Real.sin (diskPhi ρ x u w)| ≤ 1 := Real.abs_sin_le_one _
          have hu_abs : |u| ≤ 1 := abs_le.mpr huIcc
          have hw_abs : |w| ≤ 1 := abs_le.mpr hwIcc
          have hsq1 : Real.sqrt (1 - u ^ 2) ≤ 1 := sqrt_one_sub_sq_le_one u
          have h1u_le : |1 - u ^ 2| ≤ 1 := by
            rw [abs_of_nonneg h1u]
            nlinarith [sq_nonneg u]
          have hterm1 : |-u * Real.sqrt (1 - u ^ 2) * Real.sin x| ≤ 1 := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_one_of_le_one
              (mul_le_one_of_le_one hu_abs (Real.sqrt_nonneg _) hsq1)
              (abs_nonneg _) (Real.abs_sin_le_one _)
          have hterm2 : |(1 - u ^ 2) * w * Real.cos x| ≤ 1 := by
            rw [abs_mul, abs_mul]
            exact mul_le_one_of_le_one
              (mul_le_one_of_le_one h1u_le (abs_nonneg _) hw_abs)
              (abs_nonneg _) (Real.abs_cos_le_one _)
          have hsum : |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x| ≤ 2 :=
            (abs_add_le _ _).trans (by linarith)
          have hprod1 : |ρ| *
              |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x| ≤ 2 * |ρ| := by
            nlinarith [abs_nonneg ρ]
          have hprod2 : |Real.sin (diskPhi ρ x u w)| *
              (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|) ≤
              2 * |ρ| := by
            calc
              |Real.sin (diskPhi ρ x u w)| *
                  (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|)
                ≤ 1 * (|ρ| * |-u * Real.sqrt (1 - u ^ 2) * Real.sin x + (1 - u ^ 2) * w * Real.cos x|) :=
                  mul_le_mul_of_nonneg_right hsin1 (by positivity)
              _ ≤ 2 * |ρ| := by linarith
          linarith
      · refine ae_of_all _ fun u hu x _ => ?_
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
        exact hderiv_inner x u ⟨le_of_lt hu.1, hu.2⟩
    suffices hzero : ∫ u in (-1 : ℝ)..1, innerG' τ u = 0 by
      rwa [hzero] at hd_outer
    let P : ℝ → ℝ → ℝ := fun u w => (1 - u ^ 2) * w * Real.cos (diskPhi ρ τ u w)
    let P_u : ℝ → ℝ → ℝ := fun u w =>
      -2 * u * w * Real.cos (diskPhi ρ τ u w) -
        ρ * (1 - u ^ 2) * w * Real.cos τ * Real.sin (diskPhi ρ τ u w) +
        ρ * u * Real.sqrt (1 - u ^ 2) * w ^ 2 * Real.sin τ * Real.sin (diskPhi ρ τ u w)
    let Q : ℝ → ℝ → ℝ := fun u w => u * (w ^ 2 - 1) * Real.cos (diskPhi ρ τ u w)
    let Q_w : ℝ → ℝ → ℝ := fun u w =>
      2 * u * w * Real.cos (diskPhi ρ τ u w) -
        u * (w ^ 2 - 1) * Real.sin (diskPhi ρ τ u w) * (ρ * Real.sqrt (1 - u ^ 2) * Real.sin τ)
    let H : ℝ → ℝ := fun u => ∫ w in (-1 : ℝ)..1, P u w
    have hH_cont : Continuous H := by
      refine continuous_parametric_intervalIntegral (-1 : ℝ) 1
        (fun p : ℝ × ℝ => P p.1 p.2) ?_
      dsimp [P, diskPhi]
      fun_prop
    have hG'_int : IntervalIntegrable (innerG' τ) volume (-1 : ℝ) 1 :=
      intervalIntegrable_vol (hcont_innerG'.comp (continuous_const.prodMk continuous_id)) _ _
    have hH_deriv : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt H (innerG' τ u) u := by
      intro u hu
      have hQw_zero : ∫ w in (-1 : ℝ)..1, Q_w u w = 0 := by
        have hQ_deriv : ∀ w ∈ uIcc (-1 : ℝ) 1, HasDerivAt (Q u) (Q_w u w) w := by
          intro w _
          dsimp [Q, Q_w, diskPhi]
          have hd_w2 : HasDerivAt (fun y : ℝ => u * (y ^ 2 - 1)) (2 * u * w) w := by
            convert ((hasDerivAt_pow 2 w).sub_const 1).const_mul u using 1
            ring
          have hd_lin : HasDerivAt
              (fun y : ℝ => ρ * (u * Real.cos τ + Real.sqrt (1 - u ^ 2) * y * Real.sin τ))
              (ρ * Real.sqrt (1 - u ^ 2) * Real.sin τ) w := by
            have h1 : HasDerivAt (fun y : ℝ => Real.sqrt (1 - u ^ 2) * y * Real.sin τ)
                (Real.sqrt (1 - u ^ 2) * Real.sin τ) w := by
              convert ((hasDerivAt_id' w).const_mul (Real.sqrt (1 - u ^ 2))).mul_const (Real.sin τ)
                using 1
              ring
            convert (h1.const_add (u * Real.cos τ)).const_mul ρ using 1
            ring
          convert hd_w2.mul hd_lin.cos using 1
          ring
        have hQw_int : IntervalIntegrable (Q_w u) volume (-1 : ℝ) 1 :=
          (by dsimp [Q_w, diskPhi]; fun_prop : Continuous (Q_w u)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_deriv hQw_int]
        dsimp [Q]
        ring
      have hPu_eq : innerG' τ u = ∫ w in (-1 : ℝ)..1, P_u u w := by
        have hPu_int : IntervalIntegrable (P_u u) volume (-1 : ℝ) 1 :=
          (by dsimp [P_u, diskPhi]; fun_prop : Continuous (P_u u)).intervalIntegrable _ _
        have hQw_int : IntervalIntegrable (Q_w u) volume (-1 : ℝ) 1 :=
          (by dsimp [Q_w, diskPhi]; fun_prop : Continuous (Q_w u)).intervalIntegrable _ _
        have hsum_eq : innerG' τ u = ∫ w in (-1 : ℝ)..1, (P_u u w + Q_w u w) := by
          dsimp [innerG']
          refine intervalIntegral.integral_congr fun w _ => ?_
          dsimp [A, P_u, Q_w]
          ring
        rw [hsum_eq, intervalIntegral.integral_add hPu_int hQw_int, hQw_zero, add_zero]
      rw [hPu_eq]
      have hcontP : ∀ x : ℝ, Continuous (fun w => P x w) := fun x => by
        dsimp [P, diskPhi]; fun_prop
      have hcontPu : Continuous (P_u u) := by dsimp [P_u, diskPhi]; fun_prop
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Ioo (-1 : ℝ) 1) (bound := fun _ => 2 + 2 * |ρ|) (Ioo_mem_nhds hu.1 hu.2)
        (Eventually.of_forall fun x => (hcontP x).aestronglyMeasurable)
        ((hcontP u).intervalIntegrable _ _)
        hcontPu.aestronglyMeasurable ?_ (intervalIntegrable_const (μ := volume)) ?_).2
      · refine ae_of_all _ fun w hw x hx => ?_
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hw
        have hwIcc : w ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hw.1, hw.2⟩
        have hxIcc : x ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hxIcc.1, hxIcc.2]
        simp only [P_u, Real.norm_eq_abs]
        have hx_abs : |x| ≤ 1 := abs_le.mpr hxIcc
        have hw_abs : |w| ≤ 1 := abs_le.mpr hwIcc
        have hw2_abs : |w ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg w)]
          nlinarith [hwIcc.1, hwIcc.2]
        have h1x_le : |1 - x ^ 2| ≤ 1 := by
          rw [abs_of_nonneg h1x]
          nlinarith [sq_nonneg x]
        have hsq1 : Real.sqrt (1 - x ^ 2) ≤ 1 := sqrt_one_sub_sq_le_one x
        have ht1 : |-2 * x * w * Real.cos (diskPhi ρ τ x w)| ≤ 2 := by
          rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
          have hm : |x| * |w| * |Real.cos (diskPhi ρ τ x w)| ≤ 1 :=
            mul_le_one_of_le_one (mul_le_one_of_le_one hx_abs (abs_nonneg _) hw_abs)
              (abs_nonneg _) (Real.abs_cos_le_one _)
          linarith
        have ht2 : |ρ * (1 - x ^ 2) * w * Real.cos τ * Real.sin (diskPhi ρ τ x w)| ≤ |ρ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have hm : |1 - x ^ 2| * |w| * |Real.cos τ| * |Real.sin (diskPhi ρ τ x w)| ≤ 1 :=
            mul_le_one_of_le_one
              (mul_le_one_of_le_one
                (mul_le_one_of_le_one h1x_le (abs_nonneg _) hw_abs)
                (abs_nonneg _) (Real.abs_cos_le_one _))
              (abs_nonneg _) (Real.abs_sin_le_one _)
          calc
            |ρ| * |1 - x ^ 2| * |w| * |Real.cos τ| * |Real.sin (diskPhi ρ τ x w)| =
                |ρ| * (|1 - x ^ 2| * |w| * |Real.cos τ| * |Real.sin (diskPhi ρ τ x w)|) := by ring
            _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hm (abs_nonneg ρ)
            _ = |ρ| := mul_one _
        have ht3 :
            |ρ * x * Real.sqrt (1 - x ^ 2) * w ^ 2 * Real.sin τ * Real.sin (diskPhi ρ τ x w)| ≤
              |ρ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          have hm :
              |x| * Real.sqrt (1 - x ^ 2) * |w ^ 2| * |Real.sin τ| *
                |Real.sin (diskPhi ρ τ x w)| ≤ 1 :=
            mul_le_one_of_le_one
              (mul_le_one_of_le_one
                (mul_le_one_of_le_one
                  (mul_le_one_of_le_one hx_abs (Real.sqrt_nonneg _) hsq1)
                  (abs_nonneg _) hw2_abs)
                (abs_nonneg _) (Real.abs_sin_le_one _))
              (abs_nonneg _) (Real.abs_sin_le_one _)
          calc
            |ρ| * |x| * Real.sqrt (1 - x ^ 2) * |w ^ 2| * |Real.sin τ| *
                |Real.sin (diskPhi ρ τ x w)| =
              |ρ| * (|x| * Real.sqrt (1 - x ^ 2) * |w ^ 2| * |Real.sin τ| *
                |Real.sin (diskPhi ρ τ x w)|) := by ring
            _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hm (abs_nonneg ρ)
            _ = |ρ| := mul_one _
        have hsub_add := (abs_add_le
          (-2 * x * w * Real.cos (diskPhi ρ τ x w) -
            ρ * (1 - x ^ 2) * w * Real.cos τ * Real.sin (diskPhi ρ τ x w))
          (ρ * x * Real.sqrt (1 - x ^ 2) * w ^ 2 * Real.sin τ * Real.sin (diskPhi ρ τ x w))).trans
          (add_le_add (abs_sub _ _) le_rfl)
        linarith
      · refine ae_of_all _ fun w _ x hx => ?_
        have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1x)
        have hsq_eq : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (le_of_lt h1x)
        dsimp [P, P_u, diskPhi]
        have hd_poly : HasDerivAt (fun y : ℝ => (1 - y ^ 2) * w) (-2 * x * w) x := by
          convert ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).mul_const w using 1
          ring
        have hd_sqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2))
            ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x := by
          have hp : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
            convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1
            ring
          exact hp.sqrt (ne_of_gt h1x)
        have hd_phi : HasDerivAt
            (fun y : ℝ => ρ * (y * Real.cos τ + Real.sqrt (1 - y ^ 2) * w * Real.sin τ))
            (ρ * (Real.cos τ + ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) * w * Real.sin τ)) x := by
          have h1 : HasDerivAt (fun y : ℝ => y * Real.cos τ) (Real.cos τ) x := by
            simpa using (hasDerivAt_id x).mul_const (Real.cos τ)
          have h2 : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2) * w * Real.sin τ)
              (((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) * w * Real.sin τ) x :=
            (hd_sqrt.mul_const w).mul_const (Real.sin τ)
          exact (h1.add h2).const_mul ρ
        convert hd_poly.mul hd_phi.cos using 1
        field_simp [hsq_ne]
        set sq := Real.sqrt (1 - x ^ 2)
        have h1x_eq : 1 - x ^ 2 = sq ^ 2 := hsq_eq.symm
        rw [h1x_eq]
        ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (-1 : ℝ) ≤ 1) hH_cont.continuousOn hH_deriv hG'_int
    rw [hftc]
    dsimp [H, P]
    norm_num
  have hftc_θ : ∫ _s in (0 : ℝ)..θ, (0 : ℝ) = diskCosAngle ρ θ - diskCosAngle ρ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv_G s) (intervalIntegrable_const (μ := volume))
  rw [intervalIntegral.integral_zero] at hftc_θ
  linarith [diskCosAngle_zero ρ]

private lemma exists_polar_coords (a b : ℝ) :
    ∃ θ : ℝ, Real.sqrt (a ^ 2 + b ^ 2) * Real.cos θ = a ∧
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin θ = b := by
  set ρ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hρ : ρ = 0
  · have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    exact ⟨0, by simp [hρ, ha], by simp [hρ, hb]⟩
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ)
    set s : ℝ := b / ρ
    set c : ℝ := a / ρ
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      field_simp [hρ]
      linarith
    have hs_le : -1 ≤ s ∧ s ≤ 1 := by
      rw [← abs_le]
      have hsq : s ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg c]
      simpa using Real.sqrt_le_sqrt hsq
    set φ : ℝ := Real.arcsin s
    have hsinφ : Real.sin φ = s := Real.sin_arcsin hs_le.1 hs_le.2
    have hcosφ : Real.cos φ = |c| := by
      rw [Real.cos_arcsin]
      have : 1 - s ^ 2 = c ^ 2 := by linarith
      rw [this, Real.sqrt_sq_eq_abs]
    by_cases hc : 0 ≤ c
    · refine ⟨φ, ?_, ?_⟩
      · rw [hcosφ, abs_of_nonneg hc]
        dsimp [c]
        field_simp [hρ]
      · rw [hsinφ]
        dsimp [s]
        field_simp [hρ]
    · push Not at hc
      refine ⟨Real.pi - φ, ?_, ?_⟩
      · rw [Real.cos_pi_sub, hcosφ, abs_of_neg hc, neg_neg]
        dsimp [c]
        field_simp [hρ]
      · rw [Real.sin_pi_sub, hsinφ]
        dsimp [s]
        field_simp [hρ]

private lemma unit_disk_sin_integral_zero (a b : ℝ) :
    (∫ u in (-1 : ℝ)..1,
      ∫ w in (-1 : ℝ)..1,
        Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w)) = 0 := by
  let f : ℝ → ℝ := fun u =>
    ∫ w in (-1 : ℝ)..1,
      Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w)
  have hf_inner : ∀ u : ℝ, f u =
      Real.sqrt (1 - u ^ 2) * Real.sin (a * u) *
        (∫ w in (-1 : ℝ)..1, Real.cos (b * Real.sqrt (1 - u ^ 2) * w)) := by
    intro u
    dsimp [f]
    have hexp : (fun w : ℝ =>
        Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w)) =
        fun w : ℝ =>
          (Real.sqrt (1 - u ^ 2) * Real.sin (a * u) *
            Real.cos (b * Real.sqrt (1 - u ^ 2) * w)) +
          (Real.sqrt (1 - u ^ 2) * Real.cos (a * u) *
            Real.sin (b * Real.sqrt (1 - u ^ 2) * w)) := by
      ext w
      rw [Real.sin_add]
      ring
    rw [hexp, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hodd_w : ∫ w in (-1 : ℝ)..1, Real.sin (b * Real.sqrt (1 - u ^ 2) * w) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg
        (a := (-1 : ℝ)) (b := 1) (fun w : ℝ => Real.sin (b * Real.sqrt (1 - u ^ 2) * w))
      simp only [neg_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg] at hneg
      linarith
    rw [hodd_w, mul_zero, add_zero]
  have hf_odd : ∀ u : ℝ, f (-u) = -f u := by
    intro u
    rw [hf_inner (-u), hf_inner u]
    have hsq : (-u) ^ 2 = u ^ 2 := by ring
    rw [hsq, mul_neg, Real.sin_neg]
    ring
  change ∫ u in (-1 : ℝ)..1, f u = 0
  have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg] at hneg
  have hcongr : ∫ u in (-1 : ℝ)..1, f (-u) = -(∫ u in (-1 : ℝ)..1, f u) := by
    have : (fun u : ℝ => f (-u)) = fun u : ℝ => -f u := funext hf_odd
    rw [this, intervalIntegral.integral_neg]
  linarith

/-- **2D Disk Fourier Transform Factorization:** On any box `[A₀, B₀] × [A₁, B₁]` containing
`[-r, r]²` (`r > 0`), the iterated 1D `intervalIntegral` of `diskInd r z₀ z₁ * exp(-i(ω₀ z₀ + ω₁ z₁))`
evaluates cleanly to `r² * diskRadial (r * √(ω₀² + ω₁²))`. -/
theorem disk_fourier_box_eq {r A₀ B₀ A₁ B₁ ω₀ ω₁ : ℝ}
    (hr : 0 < r) (hA₀ : A₀ ≤ -r) (hB₀ : r ≤ B₀) (hA₁ : A₁ ≤ -r) (hB₁ : r ≤ B₁) :
    (∫ z₀ in A₀..B₀, ∫ z₁ in A₁..B₁,
      (diskInd r z₀ z₁ : ℂ) * Complex.exp (-Complex.I * ((ω₀ * z₀ + ω₁ * z₁ : ℝ) : ℂ))) =
      ((r ^ 2 * diskRadial (r * Real.sqrt (ω₀ ^ 2 + ω₁ ^ 2)) : ℝ) : ℂ) := by
  let g : ℝ × ℝ → ℂ := fun p => Complex.exp (-Complex.I * ((ω₀ * p.1 + ω₁ * p.2 : ℝ) : ℂ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  let inner_scaled : ℝ → ℂ := fun z₀ =>
    Real.sqrt (r ^ 2 - z₀ ^ 2) •
      ∫ w in (-1 : ℝ)..1, g (z₀, Real.sqrt (r ^ 2 - z₀ ^ 2) * w)
  have hinner_cont : Continuous inner_scaled := by
    have hs : Continuous (fun z₀ : ℝ => Real.sqrt (r ^ 2 - z₀ ^ 2)) := by fun_prop
    have hp : Continuous (fun p : ℝ × ℝ => g (p.1, Real.sqrt (r ^ 2 - p.1 ^ 2) * p.2)) :=
      hg_cont.comp (continuous_fst.prodMk ((hs.comp continuous_fst).mul continuous_snd))
    exact hs.smul (continuous_parametric_intervalIntegral (-1 : ℝ) 1 _ hp)
  have hslice : (fun z₀ : ℝ => ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
      (Icc (-r) r).indicator inner_scaled := by
    ext z₀
    by_cases hz : z₀ ∈ Icc (-r) r
    · rw [indicator_of_mem hz]
      have hz2 : z₀ ^ 2 ≤ r ^ 2 := by
        have habs : |z₀| ≤ r := abs_le.mpr hz
        have := mul_self_le_mul_self (abs_nonneg z₀) habs
        simpa [← sq, sq_abs] using this
      set s : ℝ := Real.sqrt (r ^ 2 - z₀ ^ 2)
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : s ^ 2 = r ^ 2 - z₀ ^ 2 := Real.sq_sqrt (by linarith)
      have hs_le_r : s ≤ r := by
        have : r ^ 2 - z₀ ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg z₀]
        simpa [Real.sqrt_sq (le_of_lt hr)] using Real.sqrt_le_sqrt this
      have hind_eq : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) =
          (Icc (-s) s).indicator (fun z₁ => g (z₀, z₁)) := by
        ext z₁
        unfold diskInd
        have hiff : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2 ↔ z₁ ∈ Icc (-s) s := by
          rw [mem_Icc, ← abs_le]
          constructor
          · intro h
            have hsq : z₁ ^ 2 ≤ s ^ 2 := by linarith
            rw [← Real.sqrt_sq_eq_abs]
            simpa [Real.sqrt_sq hs0] using Real.sqrt_le_sqrt hsq
          · intro h
            have hsq : z₁ ^ 2 ≤ s ^ 2 := by
              have := mul_self_le_mul_self (abs_nonneg z₁) h
              simpa [← sq, sq_abs] using this
            linarith
        by_cases hm : z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2
        · simp [hm, indicator_of_mem (hiff.mp hm)]
        · simp [hm, indicator_of_notMem (mt hiff.mpr hm)]
      rw [intervalIntegral.integral_congr fun z₁ _ => congrFun hind_eq z₁,
        integral_indicator_Icc_of_sub (by linarith) (by linarith) (by linarith)
          (g := fun z₁ => g (z₀, z₁)) (by fun_prop)]
      have hsc := (intervalIntegral.smul_integral_comp_mul_left
        (a := (-1 : ℝ)) (b := 1) (fun z₁ => g (z₀, z₁)) s).symm
      simpa [inner_scaled, s] using hsc
    · rw [indicator_of_notMem hz]
      have hz2 : r ^ 2 < z₀ ^ 2 := by
        have habs : r < |z₀| := not_le.mp (fun h => hz (abs_le.mp h))
        have := mul_self_lt_mul_self (le_of_lt hr) habs
        simpa [← sq, sq_abs] using this
      have hzero : (fun z₁ : ℝ => (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) = fun _ => 0 := by
        ext z₁
        unfold diskInd
        have hgt : ¬(z₀ ^ 2 + z₁ ^ 2 ≤ r ^ 2) := by nlinarith [sq_nonneg z₁]
        simp [hgt]
      rw [hzero, intervalIntegral.integral_zero]
  change (∫ z₀ in A₀..B₀, ∫ z₁ in A₁..B₁, (diskInd r z₀ z₁ : ℂ) * g (z₀, z₁)) = _
  rw [intervalIntegral.integral_congr fun z₀ _ => congrFun hslice z₀,
    integral_indicator_Icc_of_sub hA₀ (by linarith) hB₀ hinner_cont]
  have hsc_outer := (intervalIntegral.smul_integral_comp_mul_left
    (a := (-1 : ℝ)) (b := 1) inner_scaled r).symm
  simp only [mul_neg, mul_one] at hsc_outer
  rw [hsc_outer]
  have hsqrt_scale : ∀ u : ℝ, Real.sqrt (r ^ 2 - (r * u) ^ 2) = r * Real.sqrt (1 - u ^ 2) := by
    intro u
    have : r ^ 2 - (r * u) ^ 2 = r ^ 2 * (1 - u ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]
  set a : ℝ := r * ω₀
  set b : ℝ := r * ω₁
  have hexp_euler : ∀ θ : ℝ,
      Complex.exp (-Complex.I * (θ : ℂ)) =
        ((Real.cos θ : ℝ) : ℂ) - Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    intro θ
    have hid : -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hid, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hinner_rewrite : ∀ u : ℝ, inner_scaled (r * u) =
      r • (((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) -
        Complex.I * ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) := by
    intro u
    dsimp [inner_scaled, g]
    rw [hsqrt_scale u, Complex.ofReal_mul, mul_assoc ((r : ℂ)),
      ← intervalIntegral.integral_const_mul]
    have hcongr : (∫ w in (-1 : ℝ)..1,
        ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((ω₀ * (r * u) + ω₁ * (r * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))) =
        (∫ w in (-1 : ℝ)..1,
          (((Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) -
            Complex.I * ((Real.sqrt (1 - u ^ 2) *
              Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))) := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      have harg : ω₀ * (r * u) + ω₁ * (r * Real.sqrt (1 - u ^ 2) * w) =
          a * u + b * Real.sqrt (1 - u ^ 2) * w := by dsimp [a, b]; ring
      rw [harg, hexp_euler]
      push_cast
      ring
    rw [hcongr]
    have hc_int : IntervalIntegrable
        (fun w : ℝ => Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w))
        volume (-1 : ℝ) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hs_int : IntervalIntegrable
        (fun w : ℝ => Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w))
        volume (-1 : ℝ) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc_c : IntervalIntegrable
        (fun w : ℝ => ((Real.sqrt (1 - u ^ 2) *
          Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))
        volume (-1 : ℝ) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hs_c : IntervalIntegrable
        (fun w : ℝ => Complex.I * ((Real.sqrt (1 - u ^ 2) *
          Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))
        volume (-1 : ℝ) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc_comm : (∫ w in (-1 : ℝ)..1,
        ((Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) =
        ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hc_int
    have hs_comm : (∫ w in (-1 : ℝ)..1,
        ((Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) =
        ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hs_int
    rw [intervalIntegral.integral_sub hc_c hs_c, intervalIntegral.integral_const_mul,
      hc_comm, hs_comm]
  have houter_congr : (∫ u in (-1 : ℝ)..1, inner_scaled (r * u)) =
      r • (((∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) -
        Complex.I * ((∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) := by
    have hfun : (fun u : ℝ => inner_scaled (r * u)) = fun u : ℝ =>
        r • (((∫ w in (-1 : ℝ)..1,
            Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) -
          Complex.I * ((∫ w in (-1 : ℝ)..1,
            Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) :=
      funext hinner_rewrite
    rw [hfun, intervalIntegral.integral_smul]
    congr 1
    have hfc_cont : Continuous (fun u : ℝ => ∫ w in (-1 : ℝ)..1,
        Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w)) :=
      continuous_parametric_intervalIntegral (-1 : ℝ) 1
        (fun p : ℝ × ℝ =>
          Real.sqrt (1 - p.1 ^ 2) * Real.cos (a * p.1 + b * Real.sqrt (1 - p.1 ^ 2) * p.2))
        (by fun_prop)
    have hfs_cont : Continuous (fun u : ℝ => ∫ w in (-1 : ℝ)..1,
        Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w)) :=
      continuous_parametric_intervalIntegral (-1 : ℝ) 1
        (fun p : ℝ × ℝ =>
          Real.sqrt (1 - p.1 ^ 2) * Real.sin (a * p.1 + b * Real.sqrt (1 - p.1 ^ 2) * p.2))
        (by fun_prop)
    have hfc_int : IntervalIntegrable _ volume (-1 : ℝ) 1 := intervalIntegrable_vol hfc_cont (-1) 1
    have hfs_int : IntervalIntegrable _ volume (-1 : ℝ) 1 := intervalIntegrable_vol hfs_cont (-1) 1
    have hfc_c : IntervalIntegrable
        (fun u : ℝ => ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))
        volume (-1 : ℝ) 1 :=
      (Complex.continuous_ofReal.comp hfc_cont).intervalIntegrable _ _
    have hfs_c : IntervalIntegrable
        (fun u : ℝ => Complex.I * ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ))
        volume (-1 : ℝ) 1 :=
      ((Complex.continuous_ofReal.comp hfs_cont).intervalIntegrable _ _).const_mul Complex.I
    have hfc_comm : (∫ u in (-1 : ℝ)..1,
        ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) =
        ((∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hfc_int
    have hfs_comm : (∫ u in (-1 : ℝ)..1,
        ((∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ)) =
        ((∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
          Real.sqrt (1 - u ^ 2) * Real.sin (a * u + b * Real.sqrt (1 - u ^ 2) * w) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hfs_int
    rw [intervalIntegral.integral_sub hfc_c hfs_c, intervalIntegral.integral_const_mul,
      hfc_comm, hfs_comm]
  rw [houter_congr, unit_disk_sin_integral_zero a b]
  obtain ⟨θ, hθa, hθb⟩ := exists_polar_coords a b
  set ρ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hcos_eq : (∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1,
      Real.sqrt (1 - u ^ 2) * Real.cos (a * u + b * Real.sqrt (1 - u ^ 2) * w)) =
      diskCosAngle ρ θ := by
    unfold diskCosAngle diskPhi
    refine intervalIntegral.integral_congr fun u _ =>
      intervalIntegral.integral_congr fun w _ => ?_
    congr 2
    calc
      a * u + b * Real.sqrt (1 - u ^ 2) * w =
          (ρ * Real.cos θ) * u + (ρ * Real.sin θ) * Real.sqrt (1 - u ^ 2) * w := by
        rw [hθa, hθb]
      _ = ρ * (u * Real.cos θ + Real.sqrt (1 - u ^ 2) * w * Real.sin θ) := by ring
  have hρ_eq : ρ = r * Real.sqrt (ω₀ ^ 2 + ω₁ ^ 2) := by
    dsimp [ρ, a, b]
    have : (r * ω₀) ^ 2 + (r * ω₁) ^ 2 = r ^ 2 * (ω₀ ^ 2 + ω₁ ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]
  rw [hcos_eq, diskCosAngle_eq_diskRadial, hρ_eq, Complex.real_smul]
  push_cast
  rw [Complex.real_smul]
  ring

end Erdos989
