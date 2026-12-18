module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Bessel Disk Fourier ODE Energy & Dyadic Lower-Bound Calculus (`Erdos989.DiskFourierODE`)

Implements Step A4 of the universal lower-bound blueprint for Erdős Problem #989
(`JSP-000822`, Beck 1987 Theorem 2A) completely without Bessel-function special-function libraries!

Any radial solution `F : ℝ → ℝ` to the 2D unit-disk Fourier differential equation
  `t * F''(t) + 3 * F'(t) + t * F(t) = 0`
(such as `F(t) = ∫_{-1}^1 2 √(1 - u²) cos(t u) du`) satisfies four exact algebraic/differential
identities proved `sorry`-free below:

1. **Monotone Energy Functional:** For `w(t) = t F'(t) + (3/2) F(t)` and
   `E(t) = t w(t)² + t (t² - 3/4) F(t)²`,
   `E'(t) = (3/2) F(t)² ≥ 0`, so `E(1) ≤ E(t)` for all `t ≥ 1`.
2. **Antitone Scaled Energy & Pointwise `t⁻³` Decay:** For `Q(t) = 4 t² E(t) / (4 t² - 3)`,
   `Q'(t) = -24 t² w(t)² / (4 t² - 3)² ≤ 0` on `[1, ∞)`, yielding `E(t) ≤ 4 E(1)` and
   `F(t)² ≤ 16 E(1) / t³` for all `t ≥ 1`.
3. **Virial Differential Identity & AM-GM Bound:** For `H(t) = t² F(t) w(t)`,
   `E(t) - H'(t) = 2 t (t² - 3/4) F(t)²` and `|H(t)| ≤ E(t) ≤ 4 E(1)` for all `t ≥ 1`.
4. **Dyadic Weighted `L²` Lower Estimate:** Integrating `E(t) - H'(t)` over `[T / 2, T]` (`T ≥ 32`)
   via the Fundamental Theorem of Calculus yields
   `(E(1) / 16) * T² ≤ ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2`.
-/

@[expose] public section

open Set intervalIntegral

namespace Erdos989

/-- First- and second-derivative specification for any solution `F : ℝ → ℝ` of the 2D radial
unit-disk Fourier ODE `t F''(t) + 3 F'(t) + t F(t) = 0`. -/
structure IsDiskRadialODESolution (F F' F'' : ℝ → ℝ) : Prop where
  hasDeriv_F : ∀ t : ℝ, HasDerivAt F (F' t) t
  hasDeriv_F' : ∀ t : ℝ, HasDerivAt F' (F'' t) t
  continuous_F : Continuous F
  continuous_F' : Continuous F'
  ode : ∀ t : ℝ, t * F'' t + 3 * F' t + t * F t = 0

/-- Auxiliary weighted radial derivative `w(t) = t F'(t) + (3 / 2) F(t)`. -/
noncomputable def diskAuxW (F F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * F' t + (3 / 2 : ℝ) * F t

/-- Lyapunov energy functional `E(t) = t w(t)² + t (t² - 3/4) F(t)²`. -/
noncomputable def diskEnergy (F F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * (diskAuxW F F' t) ^ 2 + t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2

/-- Scaled upper-envelope quotient `Q(t) = 4 t² E(t) / (4 t² - 3)` for `t ≥ 1`. -/
noncomputable def diskScaledEnergy (F F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (4 * t ^ 2 * diskEnergy F F' t) / (4 * t ^ 2 - 3)

/-- Virial antiderivative functional `H(t) = t² F(t) w(t)` separating oscillatory energy. -/
noncomputable def diskVirialH (F F' : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ 2 * F t * diskAuxW F F' t

private lemma hasDerivAt_sq {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x : ℝ => (g x) ^ 2) (2 * g t * g') t := by
  have hmul : HasDerivAt (fun x : ℝ => g x * g x) (g' * g t + g t * g') t := hg.mul hg
  convert hmul using 1
  · ext x
    exact sq (g x)
  · ring

lemma hasDerivAt_diskAuxW {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'') (t : ℝ) :
    HasDerivAt (diskAuxW F F') (-t * F t - (1 / 2 : ℝ) * F' t) t := by
  unfold diskAuxW
  have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h1 : HasDerivAt (fun x : ℝ => x * F' x) (1 * F' t + t * F'' t) t :=
    ht.mul (h.hasDeriv_F' t)
  have h2 : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * F x) ((3 / 2 : ℝ) * F' t) t :=
    (h.hasDeriv_F t).const_mul (3 / 2 : ℝ)
  convert h1.add h2 using 1
  have hode := h.ode t
  linarith

/-- **Exact Energy Derivative Identity:** `E'(t) = (3 / 2) * F(t)²`. -/
theorem hasDerivAt_diskEnergy {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'') (t : ℝ) :
    HasDerivAt (diskEnergy F F') ((3 / 2 : ℝ) * (F t) ^ 2) t := by
  unfold diskEnergy
  have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hw : HasDerivAt (diskAuxW F F') (-t * F t - (1 / 2 : ℝ) * F' t) t :=
    hasDerivAt_diskAuxW h t
  have hw2 : HasDerivAt (fun x : ℝ => (diskAuxW F F' x) ^ 2)
      (2 * diskAuxW F F' t * (-t * F t - (1 / 2 : ℝ) * F' t)) t :=
    hasDerivAt_sq hw
  have hterm1 : HasDerivAt (fun x : ℝ => x * (diskAuxW F F' x) ^ 2)
      (1 * (diskAuxW F F' t) ^ 2 + t * (2 * diskAuxW F F' t * (-t * F t - (1 / 2 : ℝ) * F' t))) t :=
    ht.mul hw2
  have hpoly : HasDerivAt (fun x : ℝ => x * (x ^ 2 - (3 / 4 : ℝ))) (3 * t ^ 2 - (3 / 4 : ℝ)) t := by
    have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      convert hasDerivAt_sq ht using 1
      ring
    have hsub : HasDerivAt (fun x : ℝ => x ^ 2 - (3 / 4 : ℝ)) (2 * t) t := hx2.sub_const _
    have hmul : HasDerivAt (fun x : ℝ => x * (x ^ 2 - (3 / 4 : ℝ)))
        (1 * (t ^ 2 - (3 / 4 : ℝ)) + t * (2 * t)) t := ht.mul hsub
    convert hmul using 1
    ring
  have hF2 : HasDerivAt (fun x : ℝ => (F x) ^ 2) (2 * F t * F' t) t :=
    hasDerivAt_sq (h.hasDeriv_F t)
  have hterm2 : HasDerivAt (fun x : ℝ => x * (x ^ 2 - (3 / 4 : ℝ)) * (F x) ^ 2)
      ((3 * t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2 + t * (t ^ 2 - (3 / 4 : ℝ)) * (2 * F t * F' t)) t :=
    hpoly.mul hF2
  convert hterm1.add hterm2 using 1
  unfold diskAuxW
  ring

/-- `E(t)` is monotonically nondecreasing across `ℝ` (`t₁ ≤ t₂ → E(t₁) ≤ E(t₂)`), proved directly
via the Fundamental Theorem of Calculus `E(t₂) - E(t₁) = ∫ x in t₁..t₂, (3/2) F(x)² ≥ 0`. -/
theorem diskEnergy_mono {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'') :
    Monotone (diskEnergy F F') := by
  intro a b hab
  have hint : IntervalIntegrable (fun x : ℝ => (3 / 2 : ℝ) * (F x) ^ 2) MeasureTheory.volume a b :=
    (continuous_const.mul (h.continuous_F.pow 2)).intervalIntegrable a b
  have hftc : ∫ x in a..b, (3 / 2 : ℝ) * (F x) ^ 2 = diskEnergy F F' b - diskEnergy F F' a :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_diskEnergy h x) hint
  have hnonneg : 0 ≤ ∫ x in a..b, (3 / 2 : ℝ) * (F x) ^ 2 :=
    integral_nonneg hab (fun x _ => by positivity)
  linarith

/-- **Exact Scaled-Energy Derivative Identity:** For `4 t² ≠ 3` (in particular all `t ≥ 1`),
`Q'(t) = -24 t² w(t)² / (4 t² - 3)² ≤ 0`. -/
theorem hasDerivAt_diskScaledEnergy {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'')
    {t : ℝ} (ht_den : 4 * t ^ 2 - 3 ≠ 0) :
    HasDerivAt (diskScaledEnergy F F')
      (-(24 * t ^ 2 * (diskAuxW F F' t) ^ 2) / (4 * t ^ 2 - 3) ^ 2) t := by
  unfold diskScaledEnergy
  have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert hasDerivAt_sq ht using 1
    ring
  have h4t2 : HasDerivAt (fun x : ℝ => 4 * x ^ 2) (8 * t) t := by
    convert ht2.const_mul 4 using 1
    ring
  have hnum : HasDerivAt (fun x : ℝ => 4 * x ^ 2 * diskEnergy F F' x)
      (8 * t * diskEnergy F F' t + 4 * t ^ 2 * ((3 / 2 : ℝ) * (F t) ^ 2)) t :=
    h4t2.mul (hasDerivAt_diskEnergy h t)
  have hden : HasDerivAt (fun x : ℝ => 4 * x ^ 2 - 3) (8 * t) t := h4t2.sub_const 3
  convert hnum.div hden ht_den using 1
  unfold diskEnergy
  congr 1
  ring

/-- Two-sided energy trapping on `[1, ∞)`: `E(1) ≤ E(t) ∧ E(t) ≤ 4 * E(1)`. -/
theorem diskEnergy_bounds_on_ge_one {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'')
    {t : ℝ} (ht : 1 ≤ t) :
    diskEnergy F F' 1 ≤ diskEnergy F F' t ∧ diskEnergy F F' t ≤ 4 * diskEnergy F F' 1 := by
  refine ⟨diskEnergy_mono h ht, ?_⟩
  have hcont_w : Continuous (diskAuxW F F') := by
    unfold diskAuxW
    exact (continuous_id.mul h.continuous_F').add (continuous_const.mul h.continuous_F)
  let dQ : ℝ → ℝ := fun x => -(24 * x ^ 2 * (diskAuxW F F' x) ^ 2) / (4 * x ^ 2 - 3) ^ 2
  have hcont_dQ : ContinuousOn dQ (uIcc (1 : ℝ) t) := by
    rw [uIcc_of_le ht]
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_const.mul (continuous_id.pow 2)).mul (hcont_w.pow 2)).neg.continuousOn
    · exact (((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).pow 2).continuousOn
    · intro x hx
      have hx1 : 1 ≤ x := hx.1
      have hpos : 0 < 4 * x ^ 2 - 3 := by nlinarith
      exact pow_ne_zero 2 (ne_of_gt hpos)
  have hint_dQ : IntervalIntegrable dQ MeasureTheory.volume (1 : ℝ) t :=
    hcont_dQ.intervalIntegrable
  have hderiv_dQ : ∀ x ∈ uIcc (1 : ℝ) t, HasDerivAt (diskScaledEnergy F F') (dQ x) x := by
    rw [uIcc_of_le ht]
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    have hden : 4 * x ^ 2 - 3 ≠ 0 := by nlinarith
    exact hasDerivAt_diskScaledEnergy h hden
  have hftc : ∫ x in (1 : ℝ)..t, dQ x = diskScaledEnergy F F' t - diskScaledEnergy F F' 1 :=
    integral_eq_sub_of_hasDerivAt hderiv_dQ hint_dQ
  have hnonpos : ∫ x in (1 : ℝ)..t, dQ x ≤ 0 := by
    have hneg_nonneg : 0 ≤ ∫ x in (1 : ℝ)..t, -dQ x := by
      refine integral_nonneg ht (fun x hx => ?_)
      dsimp [dQ]
      have hx1 : 1 ≤ x := hx.1
      have hnum_pos : 0 ≤ 24 * x ^ 2 * (diskAuxW F F' x) ^ 2 := by positivity
      have hden_pos : 0 < (4 * x ^ 2 - 3) ^ 2 := by
        have : 0 < 4 * x ^ 2 - 3 := by nlinarith
        positivity
      have : -(-(24 * x ^ 2 * (diskAuxW F F' x) ^ 2) / (4 * x ^ 2 - 3) ^ 2) =
          (24 * x ^ 2 * (diskAuxW F F' x) ^ 2) / (4 * x ^ 2 - 3) ^ 2 := by ring
      rw [this]
      exact div_nonneg hnum_pos (le_of_lt hden_pos)
    rw [integral_neg] at hneg_nonneg
    linarith
  have hQle : diskScaledEnergy F F' t ≤ diskScaledEnergy F F' 1 := by linarith
  unfold diskScaledEnergy at hQle
  have hden_pos : 0 < 4 * t ^ 2 - 3 := by nlinarith
  have hQ1 : (4 * (1 : ℝ) ^ 2 * diskEnergy F F' 1) / (4 * (1 : ℝ) ^ 2 - 3) = 4 * diskEnergy F F' 1 := by
    ring
  rw [hQ1, div_le_iff₀ hden_pos] at hQle
  have hE_nonneg : 0 ≤ diskEnergy F F' 1 := by
    unfold diskEnergy
    positivity
  have ht2_pos : 0 < 4 * t ^ 2 := by positivity
  have hmul : 4 * t ^ 2 * diskEnergy F F' t ≤ 4 * t ^ 2 * (4 * diskEnergy F F' 1) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul ht2_pos

/-- **Pointwise Zero-Bessel `t⁻³` Upper Decay:** For every `t ≥ 1`, `F(t)² ≤ 16 E(1) / t³`. -/
theorem diskRadial_sq_le_sixteen_energy_div_cube {F F' F'' : ℝ → ℝ}
    (h : IsDiskRadialODESolution F F' F'') {t : ℝ} (ht : 1 ≤ t) :
    (F t) ^ 2 ≤ (16 * diskEnergy F F' 1) / t ^ 3 := by
  have hE_le := (diskEnergy_bounds_on_ge_one h ht).2
  set E1 : ℝ := diskEnergy F F' 1
  change diskEnergy F F' t ≤ 4 * E1 at hE_le
  have ht3_pos : 0 < t ^ 3 := by positivity
  rw [le_div_iff₀ ht3_pos]
  have hw_nonneg : 0 ≤ t * (diskAuxW F F' t) ^ 2 := by positivity
  have hcoef : (1 / 4 : ℝ) * t ^ 3 ≤ t * (t ^ 2 - (3 / 4 : ℝ)) := by nlinarith
  have hF2_nonneg : 0 ≤ (F t) ^ 2 := sq_nonneg (F t)
  have h1 : (1 / 4 : ℝ) * t ^ 3 * (F t) ^ 2 ≤ t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef hF2_nonneg
  have hEt : diskEnergy F F' t =
      t * (diskAuxW F F' t) ^ 2 + t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2 := rfl
  rw [hEt] at hE_le
  linarith

/-- **Exact Virial Derivative Identity:** `H'(t) = t w(t)² - t (t² - 3/4) F(t)²`. -/
theorem hasDerivAt_diskVirialH {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'') (t : ℝ) :
    HasDerivAt (diskVirialH F F')
      (t * (diskAuxW F F' t) ^ 2 - t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2) t := by
  unfold diskVirialH
  have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert hasDerivAt_sq ht using 1
    ring
  have ht2F : HasDerivAt (fun x : ℝ => x ^ 2 * F x) (2 * t * F t + t ^ 2 * F' t) t :=
    ht2.mul (h.hasDeriv_F t)
  have hw := hasDerivAt_diskAuxW h t
  have hmul : HasDerivAt (fun x : ℝ => x ^ 2 * F x * diskAuxW F F' x)
      ((2 * t * F t + t ^ 2 * F' t) * diskAuxW F F' t +
        t ^ 2 * F t * (-t * F t - (1 / 2 : ℝ) * F' t)) t :=
    ht2F.mul hw
  convert hmul using 1
  unfold diskAuxW
  ring

/-- AM-GM bound `|H(t)| ≤ E(t)` for all `t ≥ 1`. -/
theorem abs_diskVirialH_le_diskEnergy (F F' : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |diskVirialH F F' t| ≤ diskEnergy F F' t := by
  unfold diskVirialH diskEnergy
  have hsq : 0 ≤ (|diskAuxW F F' t| - (t / 2) * |F t|) ^ 2 := sq_nonneg _
  have hamgm : t * |F t| * |diskAuxW F F' t| ≤ (diskAuxW F F' t) ^ 2 + (t ^ 2 / 4) * (F t) ^ 2 := by
    have : (|diskAuxW F F' t| - (t / 2) * |F t|) ^ 2 =
        (diskAuxW F F' t) ^ 2 - t * |F t| * |diskAuxW F F' t| + (t ^ 2 / 4) * (F t) ^ 2 := by
      rw [sub_sq, sq_abs, mul_pow, sq_abs]
      ring
    linarith
  have habs_eq : |t ^ 2 * F t * diskAuxW F F' t| = t * (t * |F t| * |diskAuxW F F' t|) := by
    have ht0 : 0 ≤ t := by linarith
    have ht20 : 0 ≤ t ^ 2 := sq_nonneg t
    rw [abs_mul, abs_mul, abs_of_nonneg ht20]
    ring
  rw [habs_eq]
  have hmul := mul_le_mul_of_nonneg_left hamgm (by linarith : 0 ≤ t)
  have hgap : (t ^ 3 / 4) * (F t) ^ 2 ≤ t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2 := by
    have : t ^ 3 / 4 ≤ t * (t ^ 2 - (3 / 4 : ℝ)) := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg (F t))
  nlinarith

/-- **Dyadic Weighted `L²` Lower Estimate:** For every `T ≥ 32`,
`(E(1) / 16) * T² ≤ ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2`. -/
theorem dyadic_weighted_integral_lower {F F' F'' : ℝ → ℝ} (h : IsDiskRadialODESolution F F' F'')
    {T : ℝ} (hT : 32 ≤ T) :
    (diskEnergy F F' 1 / 16) * T ^ 2 ≤ ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2 := by
  set E1 : ℝ := diskEnergy F F' 1
  have hE1_nonneg : 0 ≤ E1 := by
    dsimp [E1, diskEnergy]
    positivity
  have hThalf_ge1 : 1 ≤ T / 2 := by linarith
  have hle_T : T / 2 ≤ T := by linarith
  let dH : ℝ → ℝ := fun t => t * (diskAuxW F F' t) ^ 2 - t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2
  have hcont_w : Continuous (diskAuxW F F') := by
    unfold diskAuxW
    exact (continuous_id.mul h.continuous_F').add (continuous_const.mul h.continuous_F)
  have hcont_E : Continuous (diskEnergy F F') := by
    unfold diskEnergy
    exact (continuous_id.mul (hcont_w.pow 2)).add
      ((continuous_id.mul ((continuous_id.pow 2).sub continuous_const)).mul (h.continuous_F.pow 2))
  have hcont_dH : Continuous dH := by
    dsimp [dH]
    exact (continuous_id.mul (hcont_w.pow 2)).sub
      ((continuous_id.mul ((continuous_id.pow 2).sub continuous_const)).mul (h.continuous_F.pow 2))
  have hcont_t4F2 : Continuous (fun t : ℝ => t ^ 4 * (F t) ^ 2) :=
    (continuous_id.pow 4).mul (h.continuous_F.pow 2)
  have hint_E : IntervalIntegrable (diskEnergy F F') MeasureTheory.volume (T / 2) T :=
    hcont_E.intervalIntegrable _ _
  have hint_dH : IntervalIntegrable dH MeasureTheory.volume (T / 2) T :=
    hcont_dH.intervalIntegrable _ _
  have hint_t4F2 : IntervalIntegrable (fun t : ℝ => t ^ 4 * (F t) ^ 2) MeasureTheory.volume (T / 2) T :=
    hcont_t4F2.intervalIntegrable _ _
  have hftc : ∫ t in (T / 2)..T, dH t = diskVirialH F F' T - diskVirialH F F' (T / 2) :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_diskVirialH h x) hint_dH
  have hconst_int : ∫ _t in (T / 2)..T, E1 = (T - T / 2) * E1 := by
    simp
  have hE_lower : (T / 2) * E1 ≤ ∫ t in (T / 2)..T, diskEnergy F F' t := by
    have hpt : ∀ t ∈ Icc (T / 2) T, E1 ≤ diskEnergy F F' t := fun t ht =>
      (diskEnergy_bounds_on_ge_one h (le_trans hThalf_ge1 ht.1)).1
    have hmono := integral_mono_on hle_T (intervalIntegrable_const) hint_E hpt
    linarith
  have hpointwise_upper :
      ∀ t ∈ Icc (T / 2) T, diskEnergy F F' t - dH t ≤ (4 / T) * (t ^ 4 * (F t) ^ 2) := by
    intro t ht
    have hdiff : diskEnergy F F' t - dH t = 2 * t * (t ^ 2 - (3 / 4 : ℝ)) * (F t) ^ 2 := by
      dsimp [diskEnergy, dH]
      ring
    rw [hdiff]
    have ht_ge : T / 2 ≤ t := ht.1
    have ht_pos : 0 < t := by linarith
    have hT_pos : 0 < T := by linarith
    have h1 : 2 * t * (t ^ 2 - (3 / 4 : ℝ)) ≤ 2 * t ^ 3 := by nlinarith
    have h2 : 2 * t ^ 3 ≤ (4 / T) * t ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hT_pos]
      have : 2 * t ^ 3 * T ≤ 2 * t ^ 3 * (2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show 2 * t ^ 3 * (2 * t) = 4 * t ^ 4 by ring]
    have hcoef : 2 * t * (t ^ 2 - (3 / 4 : ℝ)) ≤ (4 / T) * t ^ 4 := le_trans h1 h2
    have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (F t))
    linarith [show (4 / T) * t ^ 4 * (F t) ^ 2 = (4 / T) * (t ^ 4 * (F t) ^ 2) by ring]
  have hint_sub := hint_E.sub hint_dH
  have hint_scaled := hint_t4F2.const_mul (4 / T)
  have hdiff_le := integral_mono_on hle_T hint_sub hint_scaled hpointwise_upper
  rw [integral_sub hint_E hint_dH, hftc, integral_const_mul] at hdiff_le
  have hHT : |diskVirialH F F' T| ≤ 4 * E1 :=
    le_trans (abs_diskVirialH_le_diskEnergy F F' (by linarith))
      (diskEnergy_bounds_on_ge_one h (by linarith)).2
  have hHT2 : |diskVirialH F F' (T / 2)| ≤ 4 * E1 :=
    le_trans (abs_diskVirialH_le_diskEnergy F F' hThalf_ge1)
      (diskEnergy_bounds_on_ge_one h hThalf_ge1).2
  have hH_bound : diskVirialH F F' T - diskVirialH F F' (T / 2) ≤ 8 * E1 := by
    have h1 := (abs_le.mp hHT).2
    have h2 := (abs_le.mp hHT2).1
    linarith
  have hT_quarter : (T / 4) * E1 ≤ (4 / T) * ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2 := by
    have h32 : 8 * E1 ≤ (T / 4) * E1 :=
      mul_le_mul_of_nonneg_right (by linarith) hE1_nonneg
    linarith
  have hT_pos : 0 < T := by linarith
  have hmul_T := mul_le_mul_of_nonneg_left hT_quarter (le_of_lt hT_pos)
  have hcancel : T * ((4 / T) * ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2) =
      4 * ∫ t in (T / 2)..T, t ^ 4 * (F t) ^ 2 := by
    field_simp [ne_of_gt hT_pos]
  rw [hcancel] at hmul_T
  linarith

end Erdos989
