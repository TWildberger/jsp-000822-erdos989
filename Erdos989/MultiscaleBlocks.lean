module

public import Erdos989.ChordAreaApprox
public import Erdos989.FiniteRowProbability
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Growing-Grid Multiscale Block Probability Law (`Erdos989.MultiscaleBlocks`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Implements Step 2 of Milestone B (`JSP-000822` / Erdős Problem #989, Beck 1987 Theorem 2B):
1. `abs_gridMean_shiftedIntervalCount_sub_le`: pure `Int.floor` proof of the exact `1 / M` (`≤ 2 / M`)
   discrete shift-grid expectation bias, eliminating linear bias across scales via growing grids
   `M_k = L_k^3` (`L_0 = 243`, `L_{k+1} = L_k^4`).
2. `subBlockEquiv`, `digitEquiv`, and `refineConfigEquiv`: odd-base symmetric sub-block tiling of
   `I_{k+1} = [-L_k^4, L_k^4)` into `L_k^3` disjoint translates of `I_k = [-L_k, L_k)` (`t = H_k`
   centered directly on `I_k`) together with exact coarse-to-fine grid refinement
   `Fin (L_k^3) × Fin (L_k^9) ≃ Fin (L_{k+1}^3)`.
3. `FinLaw` and `blockPackage : ∀ k : ℕ, BlockPackage k`: zero-measure-theory finite probability
   distributions carrying exact single-row uniformity (`Invariant I`), `(2 - L_k⁻¹)` centered
   second-moment control (`Invariant II`), ancestral sub-block discrepancy decomposition
   (`Invariant III`), and `(1 - L_k⁻⁴)⁻¹` shifted-refinement domination (`Invariant IV`) across all
   fourth-power scales `k : ℕ`.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos989

/-! ### 1. Exact `1 / M` (`≤ 2 / M`) Discrete Shift-Grid Expectation Bias -/

lemma sum_fin_ite_le_eq {M : ℕ} {r₀ : ℕ} (hr₀ : r₀ < M) :
    (∑ m : Fin M, (if m.1 ≤ r₀ then (1 : ℝ) else 0)) = (r₀ : ℝ) + 1 := by
  have hfilter :
      (∑ m : Fin M, (if m.1 ≤ r₀ then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun m : Fin M => m.1 ≤ r₀).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hfilter]
  have hcard : (Finset.univ.filter fun m : Fin M => m.1 ≤ r₀).card = r₀ + 1 := by
    rw [← Finset.card_range (r₀ + 1)]
    refine Finset.card_bij (fun (m : Fin M) _ => m.1) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ _ m₂ _ heq
      exact Fin.ext heq
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hcard]
  push_cast
  ring

/-- Exact floor sum bounds across the uniform grid `G_M = {m / M : m ∈ Fin M}` (`M > 0`):
`M * γ < ∑_{m : Fin M} (⌊γ - m / M⌋ + 1) ≤ M * γ + 1`. -/
lemma sum_floor_sub_gridShift_bounds {M : ℕ} (hM : 0 < M) (γ : ℝ) :
    (M : ℝ) * γ < ∑ m : Fin M, ((⌊γ - gridShift M m⌋ : ℝ) + 1) ∧
    (∑ m : Fin M, ((⌊γ - gridShift M m⌋ : ℝ) + 1)) ≤ (M : ℝ) * γ + 1 := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set q : ℤ := ⌊γ⌋
  have hq_le : (q : ℝ) ≤ γ := Int.floor_le γ
  have hq_gt : γ < (q : ℝ) + 1 := Int.lt_floor_add_one γ
  set x : ℝ := (M : ℝ) * (γ - (q : ℝ))
  have hx_nn : 0 ≤ x := mul_nonneg (le_of_lt hMR_pos) (sub_nonneg.mpr hq_le)
  have hx_lt : x < (M : ℝ) := by
    dsimp [x]
    nlinarith
  have hfl_nn : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx_nn
  set r₀ : ℕ := ⌊x⌋.toNat
  have hr₀_int : (r₀ : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg hfl_nn
  have hr₀_le_x : (r₀ : ℝ) ≤ x := by
    have : ((r₀ : ℤ) : ℝ) ≤ x := by rw [hr₀_int]; exact Int.floor_le x
    exact_mod_cast this
  have hr₀_gt_x : x - 1 < (r₀ : ℝ) := by
    have : x - 1 < ((r₀ : ℤ) : ℝ) := by rw [hr₀_int]; linarith [Int.lt_floor_add_one x]
    exact_mod_cast this
  have hr₀_lt_M : r₀ < M := by
    have : (r₀ : ℝ) < (M : ℝ) := lt_of_le_of_lt hr₀_le_x hx_lt
    exact_mod_cast this
  have hterm : ∀ m : Fin M,
      ((⌊γ - gridShift M m⌋ : ℝ) + 1) =
        (q : ℝ) + (if m.1 ≤ r₀ then (1 : ℝ) else 0) := by
    intro m
    unfold gridShift
    by_cases hm : m.1 ≤ r₀
    · simp only [hm, ↓reduceIte]
      have hm_le_x : (m.1 : ℝ) ≤ x := le_trans (by exact_mod_cast hm) hr₀_le_x
      have hdiv_le : (m.1 : ℝ) / (M : ℝ) ≤ γ - (q : ℝ) := by
        rw [div_le_iff₀ hMR_pos]
        simpa [x, mul_comm] using hm_le_x
      have hm_nn : (0 : ℝ) ≤ (m.1 : ℝ) / (M : ℝ) := by positivity
      have hfl_eq : ⌊γ - (m.1 : ℝ) / (M : ℝ)⌋ = q :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [hfl_eq]
    · simp only [hm, ↓reduceIte]
      have hr1_le : r₀ + 1 ≤ m.1 := by omega
      have hx_lt_m : x < (m.1 : ℝ) := by
        have : (r₀ : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast hr1_le
        linarith
      have hdiv_gt : γ - (q : ℝ) < (m.1 : ℝ) / (M : ℝ) := by
        rw [lt_div_iff₀ hMR_pos]
        simpa [x, mul_comm] using hx_lt_m
      have hm_lt1 : (m.1 : ℝ) / (M : ℝ) < 1 := (div_lt_one hMR_pos).mpr (by exact_mod_cast m.2)
      have hfl_eq : ⌊γ - (m.1 : ℝ) / (M : ℝ)⌋ = q - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith⟩
      rw [hfl_eq]
      push_cast
      ring
  have hsum :
      (∑ m : Fin M, ((⌊γ - gridShift M m⌋ : ℝ) + 1)) =
        (M : ℝ) * (q : ℝ) + ((r₀ : ℝ) + 1) := by
    rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_fin_ite_le_eq hr₀_lt_M]
  rw [hsum]
  dsimp [x] at hr₀_le_x hr₀_gt_x
  exact ⟨by linarith, by linarith⟩

lemma int_ceil_eq_neg_floor_neg (z : ℝ) : ⌈z⌉ = -⌊-z⌋ := by
  refine le_antisymm ?_ ?_
  · rw [Int.ceil_le]
    have h := Int.floor_le (-z)
    push_cast
    linarith
  · have h : -⌈z⌉ ≤ ⌊-z⌋ := Int.le_floor.mpr (by
      have hc := Int.le_ceil z
      push_cast
      linarith)
    omega

/-- Exact ceiling sum bounds across `G_M`:
`M * α ≤ ∑_{m : Fin M} ⌈α - m / M⌉ < M * α + 1`. -/
lemma sum_ceil_sub_gridShift_bounds {M : ℕ} (hM : 0 < M) (α : ℝ) :
    (M : ℝ) * α ≤ ∑ m : Fin M, (⌈α - gridShift M m⌉ : ℝ) ∧
    (∑ m : Fin M, (⌈α - gridShift M m⌉ : ℝ)) < (M : ℝ) * α + 1 := by
  have : NeZero M := ⟨ne_of_gt hM⟩
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos
  have hterm : ∀ m : Fin M,
      (⌈α - gridShift M m⌉ : ℝ) =
        (if m = 0 then (1 : ℝ) else 0) - ((⌊(-α) - gridShift M (-m)⌋ : ℝ) + 1) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      have hg0 : gridShift M (0 : Fin M) = 0 := by simp [gridShift]
      have hneg0 : -(0 : Fin M) = 0 := by simp
      simp only [↓reduceIte, hneg0, hg0, sub_zero, int_ceil_eq_neg_floor_neg]
      push_cast
      ring
    · simp only [hm0, ↓reduceIte]
      have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero fun h => hm0 (Fin.ext h)
      have hneg_val : (-m).1 = M - m.1 := by
        rw [Fin.neg_def]
        exact Nat.mod_eq_of_lt (Nat.sub_lt hM hm_pos)
      have hg_sum : gridShift M m + gridShift M (-m) = 1 := by
        unfold gridShift
        rw [hneg_val, Nat.cast_sub (le_of_lt m.2)]
        field_simp [hMR_ne]
        ring
      have harg : -(α - gridShift M m) = ((-α) - gridShift M (-m)) + (1 : ℤ) := by
        push_cast
        linarith
      rw [int_ceil_eq_neg_floor_neg, harg, Int.floor_add_intCast]
      push_cast
      ring
  have hsum_ite : (∑ m : Fin M, (if m = (0 : Fin M) then (1 : ℝ) else 0)) = 1 := by
    simp
  have hsum_neg :
      (∑ m : Fin M, ((⌊(-α) - gridShift M (-m)⌋ : ℝ) + 1)) =
        ∑ m : Fin M, ((⌊(-α) - gridShift M m⌋ : ℝ) + 1) :=
    Equiv.sum_comp (Equiv.neg (Fin M)) (fun m => ((⌊(-α) - gridShift M m⌋ : ℝ) + 1))
  have hrew :
      (∑ m : Fin M, (⌈α - gridShift M m⌉ : ℝ)) =
        1 - ∑ m : Fin M, ((⌊(-α) - gridShift M m⌋ : ℝ) + 1) := by
    rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_sub_distrib, hsum_ite, hsum_neg]
  rw [hrew]
  obtain ⟨hfl_gt, hfl_le⟩ := sum_floor_sub_gridShift_bounds hM (-α)
  exact ⟨by linarith, by linarith⟩

/-- **Exact `2 / M` Grid-Mean Bias Lemma:** On `G_M` (`M > 0`), the uniform grid expectation of
`shiftedIntervalCount a b` (`a ≤ b`) differs from `b - a` by at most `1 / M ≤ 2 / M`. -/
theorem abs_gridMean_shiftedIntervalCount_sub_le {M : ℕ} (hM : 0 < M) {a b : ℝ} (hab : a ≤ b) :
    |gridMean (fun m : Fin M => (shiftedIntervalCount a b (gridShift M m) : ℝ)) - (b - a)| ≤
      2 / (M : ℝ) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos
  have hpoint : ∀ m : Fin M,
      (shiftedIntervalCount a b (gridShift M m) : ℝ) =
        ((⌊b - gridShift M m⌋ : ℝ) + 1) - (⌈a - gridShift M m⌉ : ℝ) := by
    intro m
    unfold shiftedIntervalCount shiftedIntervalFinset
    set α : ℝ := a - gridShift M m
    set β : ℝ := b - gridShift M m
    have hcl_lt : (⌈α⌉ : ℝ) - 1 < (⌊β⌋ : ℝ) + 1 := by
      have h1 : (⌈α⌉ : ℝ) < α + 1 := Int.ceil_lt_add_one α
      have h2 : β - 1 < (⌊β⌋ : ℝ) := by linarith [Int.lt_floor_add_one β]
      have hαβ : α ≤ β := by dsimp [α, β]; linarith
      linarith
    have hcl_int : ⌈α⌉ - 1 < ⌊β⌋ + 1 := by exact_mod_cast hcl_lt
    have hcard_nn : 0 ≤ ⌊β⌋ + 1 - ⌈α⌉ := by omega
    rw [Int.card_Icc]
    have hcast : ((⌊β⌋ + 1 - ⌈α⌉).toNat : ℝ) = (⌊β⌋ : ℝ) + 1 - (⌈α⌉ : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hcard_nn)
    rw [hcast]
  obtain ⟨hfl_gt, hfl_le⟩ := sum_floor_sub_gridShift_bounds hM b
  obtain ⟨hce_ge, hce_lt⟩ := sum_ceil_sub_gridShift_bounds hM a
  have hsum_eq :
      (∑ m : Fin M, (shiftedIntervalCount a b (gridShift M m) : ℝ)) =
        (∑ m : Fin M, ((⌊b - gridShift M m⌋ : ℝ) + 1)) -
          ∑ m : Fin M, (⌈a - gridShift M m⌉ : ℝ) := by
    rw [Finset.sum_congr rfl fun m _ => hpoint m, Finset.sum_sub_distrib]
  unfold gridMean
  have hdiff_bounds :
      |(∑ m : Fin M, (shiftedIntervalCount a b (gridShift M m) : ℝ)) - (M : ℝ) * (b - a)| ≤ 2 := by
    rw [hsum_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hquot :
      (∑ m : Fin M, (shiftedIntervalCount a b (gridShift M m) : ℝ)) / (M : ℝ) - (b - a) =
        ((∑ m : Fin M, (shiftedIntervalCount a b (gridShift M m) : ℝ)) -
          (M : ℝ) * (b - a)) / (M : ℝ) := by
    field_simp [hMR_ne]
  rw [hquot, abs_div, abs_of_pos hMR_pos]
  exact div_le_div_of_nonneg_right hdiff_bounds (le_of_lt hMR_pos)

/-- Uniform `2 / M` expectation bias between `diskRowCount` and `chordLen` across all rows `j : ℤ`. -/
theorem abs_gridMean_diskRowCount_sub_chordLen_le {M : ℕ} (hM : 0 < M)
    (x₀ y r : ℝ) (j : ℤ) :
    |gridMean (fun m : Fin M => diskRowCount x₀ y r j (gridShift M m)) - chordLen y r j| ≤
      2 / (M : ℝ) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  unfold diskRowCount
  by_cases h : ((j : ℝ) - y) ^ 2 ≤ r ^ 2
  · simp only [h, ↓reduceIte]
    have hlen : (x₀ + halfChord y r j) - (x₀ - halfChord y r j) = chordLen y r j := by
      unfold chordLen; ring
    rw [← hlen]
    exact abs_gridMean_shiftedIntervalCount_sub_le hM
      (by linarith [halfChord_nonneg y r j])
  · simp only [h, ↓reduceIte]
    have hmean0 : gridMean (fun _ : Fin M => (0 : ℝ)) = 0 := by simp [gridMean]
    have hchord0 : chordLen y r j = 0 := by
      unfold chordLen
      rw [halfChord_eq_zero_of_outside (le_of_not_ge h), mul_zero]
    rw [hmean0, hchord0, sub_self, abs_zero]
    positivity

/-! ### 2. Fourth-Power Odd Scale Hierarchy, Symmetric Sub-Block Tiling & Digit Refinement -/

/-- Fourth-power odd block scale `L_0 = 243`, `L_{k+1} = L_k^4`. -/
def scaleL : ℕ → ℕ
  | 0 => 243
  | k + 1 => (scaleL k) ^ 4

@[simp]
lemma scaleL_zero : scaleL 0 = 243 := rfl

lemma scaleL_succ (k : ℕ) : scaleL (k + 1) = (scaleL k) ^ 4 := rfl

/-- Grid resolution `M_k = L_k^3`. -/
def gridRes (k : ℕ) : ℕ := (scaleL k) ^ 3

/-- Per-step digit refinement factor `R_k = L_k^9` (`gridRes (k + 1) = gridRes k * refineFactor k`). -/
def refineFactor (k : ℕ) : ℕ := (scaleL k) ^ 9

lemma scaleL_ge_243 : ∀ k : ℕ, 243 ≤ scaleL k
  | 0 => le_rfl
  | k + 1 => by
    have hk := scaleL_ge_243 k
    dsimp [scaleL]
    have h1 : 243 ≤ (scaleL k) ^ 1 := by simpa using hk
    have h2 : 1 ≤ (scaleL k) ^ 3 := Nat.one_le_pow 3 (scaleL k) (by omega)
    nlinarith [show (scaleL k) ^ 4 = (scaleL k) ^ 1 * (scaleL k) ^ 3 by ring]

lemma scaleL_pos (k : ℕ) : 0 < scaleL k :=
  lt_of_lt_of_le (by norm_num) (scaleL_ge_243 k)

lemma scaleL_lt_succ (k : ℕ) : scaleL k < scaleL (k + 1) := by
  have hk := scaleL_ge_243 k
  dsimp [scaleL]
  have h3 : 2 ≤ (scaleL k) ^ 3 := by
    have : 243 ^ 3 ≤ (scaleL k) ^ 3 := Nat.pow_le_pow_left hk 3
    omega
  nlinarith [show (scaleL k) ^ 4 = scaleL k * (scaleL k) ^ 3 by ring]

lemma scaleL_ge_add (k : ℕ) : 243 + k ≤ scaleL k := by
  induction k with
  | zero => exact scaleL_ge_243 0
  | succ k ih =>
    have hlt := scaleL_lt_succ k
    omega

lemma scaleL_odd : ∀ k : ℕ, Odd (scaleL k)
  | 0 => ⟨121, by decide⟩
  | k + 1 => Odd.pow (scaleL_odd k)

lemma gridRes_pos (k : ℕ) : 0 < gridRes k :=
  pow_pos (scaleL_pos k) 3

instance instNeZeroGridRes (k : ℕ) : NeZero (gridRes k) :=
  ⟨ne_of_gt (gridRes_pos k)⟩

lemma refineFactor_pos (k : ℕ) : 0 < refineFactor k :=
  pow_pos (scaleL_pos k) 9

instance instNeZeroRefineFactor (k : ℕ) : NeZero (refineFactor k) :=
  ⟨ne_of_gt (refineFactor_pos k)⟩

lemma gridRes_odd (k : ℕ) : Odd (gridRes k) :=
  Odd.pow (scaleL_odd k)

lemma gridRes_succ_eq (k : ℕ) : gridRes (k + 1) = gridRes k * refineFactor k := by
  unfold gridRes refineFactor
  rw [scaleL_succ]
  ring

/-- Odd-quotient divisibility between any two scales `n ≤ k`: `scaleL k = (2 * u + 1) * scaleL n`. -/
lemma scaleL_odd_mul_of_le {n k : ℕ} (hnk : n ≤ k) :
    ∃ u : ℕ, scaleL k = (2 * u + 1) * scaleL n := by
  induction k with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨0, by simp⟩
  | succ k ih =>
    rcases Nat.of_le_succ hnk with hle | rfl
    · obtain ⟨u, hu⟩ := ih hle
      obtain ⟨v, hv⟩ := Odd.pow (n := 3) (scaleL_odd k)
      refine ⟨2 * v * u + v + u, ?_⟩
      calc
        scaleL (k + 1) = (scaleL k) ^ 3 * scaleL k := by dsimp [scaleL]; ring
        _ = (2 * v + 1) * ((2 * u + 1) * scaleL n) := by rw [hv, hu]
        _ = (2 * (2 * v * u + v + u) + 1) * scaleL n := by ring
    · exact ⟨0, by simp⟩

/-- Centered integer block `I_k = [-L_k, L_k)` of cardinality `2 * L_k`. -/
def blockFinset (k : ℕ) : Finset ℤ :=
  Finset.Ico (-(scaleL k : ℤ)) (scaleL k : ℤ)

lemma card_blockFinset (k : ℕ) : (blockFinset k).card = 2 * scaleL k := by
  unfold blockFinset
  rw [Int.card_Ico]
  omega

/-- Row index subtype `↥I_k`. -/
abbrev BlockIdx (k : ℕ) : Type := ↥(blockFinset k)

instance instNonemptyBlockIdx (k : ℕ) : Nonempty (BlockIdx k) :=
  ⟨⟨0, by
    simp only [blockFinset, Finset.mem_Ico]
    have hk : (0 : ℤ) < (scaleL k : ℤ) := by exact_mod_cast (scaleL_pos k)
    omega⟩⟩

/-- Finite row-shift configuration `ω : I_k → Fin (L_k^3)`. -/
abbrev BlockConfig (k : ℕ) : Type := BlockIdx k → Fin (gridRes k)

/-- Half-index `H_k = (L_k^3 - 1) / 2` so `2 * H_k + 1 = L_k^3`. -/
def halfGridRes (k : ℕ) : ℕ := (gridRes k - 1) / 2

lemma two_mul_halfGridRes_add_one (k : ℕ) : 2 * halfGridRes k + 1 = gridRes k := by
  obtain ⟨h, hh⟩ := gridRes_odd k
  unfold halfGridRes
  omega

/-- Central sub-block index `t = H_k` whose offset is `0` (`I_k ⊆ I_{k+1}`). -/
def centerSubBlock (k : ℕ) : Fin (gridRes k) :=
  ⟨halfGridRes k, by
    have := two_mul_halfGridRes_add_one k
    omega⟩

/-- Integer translation offset `2 * (t - H_k) * L_k` of the `t`-th `L_k`-sub-block of `I_{k+1}`. -/
def subBlockOffset (k : ℕ) (t : Fin (gridRes k)) : ℤ :=
  2 * ((t.1 : ℤ) - (halfGridRes k : ℤ)) * (scaleL k : ℤ)

@[simp]
lemma subBlockOffset_center (k : ℕ) : subBlockOffset k (centerSubBlock k) = 0 := by
  simp [subBlockOffset, centerSubBlock]

/-- Exact symmetric sub-block tiling bijection `Fin (L_k^3) × I_k ≃ I_{k+1}`. -/
def subBlockEquiv (k : ℕ) : (Fin (gridRes k) × BlockIdx k) ≃ BlockIdx (k + 1) where
  toFun p :=
    ⟨subBlockOffset k p.1 + p.2.1, by
      have hj := p.2.2
      simp only [blockFinset, Finset.mem_Ico] at hj ⊢
      have hH : (2 : ℤ) * (halfGridRes k : ℤ) + 1 = (gridRes k : ℤ) := by
        exact_mod_cast (two_mul_halfGridRes_add_one k)
      have hL4 : (scaleL (k + 1) : ℤ) = (gridRes k : ℤ) * (scaleL k : ℤ) := by
        unfold gridRes
        rw [scaleL_succ]
        push_cast
        ring
      have ht_lt : (p.1.1 : ℤ) ≤ 2 * (halfGridRes k : ℤ) := by
        have : p.1.1 < gridRes k := p.1.2
        have hH_nat := two_mul_halfGridRes_add_one k
        omega
      have ht_nn : (0 : ℤ) ≤ (p.1.1 : ℤ) := Nat.cast_nonneg _
      have hL_pos : (0 : ℤ) < (scaleL k : ℤ) := by exact_mod_cast (scaleL_pos k)
      unfold subBlockOffset
      rw [hL4, ← hH]
      constructor <;> nlinarith⟩
  invFun j' :=
    let n : ℕ := (j'.1 + (scaleL (k + 1) : ℤ)).toNat
    (⟨n / (2 * scaleL k), by
        have hj' := j'.2
        simp only [blockFinset, Finset.mem_Ico] at hj'
        have hn_lt : n < gridRes k * (2 * scaleL k) := by
          have hnn : 0 ≤ j'.1 + (scaleL (k + 1) : ℤ) := by omega
          have hup : j'.1 + (scaleL (k + 1) : ℤ) < 2 * (scaleL (k + 1) : ℤ) := by omega
          have h2L4 : 2 * (scaleL (k + 1) : ℤ) = ((gridRes k * (2 * scaleL k) : ℕ) : ℤ) := by
            unfold gridRes
            rw [scaleL_succ]
            push_cast
            ring
          rw [h2L4] at hup
          have : (n : ℤ) < ((gridRes k * (2 * scaleL k) : ℕ) : ℤ) := by
            dsimp [n]
            rwa [Int.toNat_of_nonneg hnn]
          exact_mod_cast this
        exact Nat.div_lt_of_lt_mul (by linarith)⟩,
     ⟨((n % (2 * scaleL k) : ℕ) : ℤ) - (scaleL k : ℤ), by
        simp only [blockFinset, Finset.mem_Ico]
        have h2L : 0 < 2 * scaleL k := by have := scaleL_pos k; omega
        have hmod : n % (2 * scaleL k) < 2 * scaleL k := Nat.mod_lt n h2L
        have hmod_int : ((n % (2 * scaleL k) : ℕ) : ℤ) < 2 * (scaleL k : ℤ) := by
          exact_mod_cast hmod
        have hmod_nn : (0 : ℤ) ≤ ((n % (2 * scaleL k) : ℕ) : ℤ) := Nat.cast_nonneg _
        omega⟩)
  left_inv := by
    rintro ⟨t, ⟨j, hj⟩⟩
    simp only [blockFinset, Finset.mem_Ico] at hj
    have hL_pos : 0 < scaleL k := scaleL_pos k
    have hH : (2 : ℤ) * (halfGridRes k : ℤ) + 1 = (gridRes k : ℤ) := by
      exact_mod_cast (two_mul_halfGridRes_add_one k)
    have hL4 : (scaleL (k + 1) : ℤ) = (gridRes k : ℤ) * (scaleL k : ℤ) := by
      unfold gridRes; rw [scaleL_succ]; push_cast; ring
    have hrem_nn : 0 ≤ j + (scaleL k : ℤ) := by omega
    set rem : ℕ := (j + (scaleL k : ℤ)).toNat
    have hrem_cast : (rem : ℤ) = j + (scaleL k : ℤ) := Int.toNat_of_nonneg hrem_nn
    have hrem_lt : rem < 2 * scaleL k := by
      have : (rem : ℤ) < ((2 * scaleL k : ℕ) : ℤ) := by
        rw [hrem_cast]; push_cast; omega
      exact_mod_cast this
    have hsum_eq :
        subBlockOffset k t + j + (scaleL (k + 1) : ℤ) =
          ((t.1 * (2 * scaleL k) + rem : ℕ) : ℤ) := by
      unfold subBlockOffset
      rw [hL4, ← hH]
      push_cast
      rw [hrem_cast]
      ring
    have htoNat :
        (subBlockOffset k t + j + (scaleL (k + 1) : ℤ)).toNat = t.1 * (2 * scaleL k) + rem := by
      rw [hsum_eq, Int.toNat_natCast]
    have h2L_pos : 0 < 2 * scaleL k := by omega
    have hdiv : (t.1 * (2 * scaleL k) + rem) / (2 * scaleL k) = t.1 := by
      rw [mul_comm t.1 (2 * scaleL k), Nat.mul_add_div h2L_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
    have hmod : (t.1 * (2 * scaleL k) + rem) % (2 * scaleL k) = rem := by
      rw [mul_comm t.1 (2 * scaleL k), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    ext
    · dsimp
      rw [htoNat, hdiv]
    · have hmod_int :
          ((t.1 * (2 * scaleL k) + rem : ℕ) : ℤ) % (2 * (scaleL k : ℤ)) = (rem : ℤ) := by
        exact_mod_cast hmod
      dsimp
      rw [htoNat, hmod_int, hrem_cast]
      ring
  right_inv := by
    rintro ⟨j', hj'⟩
    simp only [blockFinset, Finset.mem_Ico] at hj'
    have hnn : 0 ≤ j' + (scaleL (k + 1) : ℤ) := by omega
    set n : ℕ := (j' + (scaleL (k + 1) : ℤ)).toNat
    have hn_cast : (n : ℤ) = j' + (scaleL (k + 1) : ℤ) := Int.toNat_of_nonneg hnn
    have hH : (2 : ℤ) * (halfGridRes k : ℤ) + 1 = (gridRes k : ℤ) := by
      exact_mod_cast (two_mul_halfGridRes_add_one k)
    have hL4 : (scaleL (k + 1) : ℤ) = (gridRes k : ℤ) * (scaleL k : ℤ) := by
      unfold gridRes; rw [scaleL_succ]; push_cast; ring
    have hdiv_mod : (2 * scaleL k) * (n / (2 * scaleL k)) + n % (2 * scaleL k) = n :=
      Nat.div_add_mod n (2 * scaleL k)
    have hdiv_mod_int :
        2 * (scaleL k : ℤ) * Nat.cast (n / (2 * scaleL k)) +
          Nat.cast (n % (2 * scaleL k)) = Nat.cast n := by
      exact_mod_cast hdiv_mod
    ext
    change 2 * (Nat.cast (n / (2 * scaleL k)) - (halfGridRes k : ℤ)) * (scaleL k : ℤ) +
      (Nat.cast (n % (2 * scaleL k)) - (scaleL k : ℤ)) = j'
    calc
      2 * (Nat.cast (n / (2 * scaleL k)) - (halfGridRes k : ℤ)) * (scaleL k : ℤ) +
          (Nat.cast (n % (2 * scaleL k)) - (scaleL k : ℤ))
          = (2 * (scaleL k : ℤ) * Nat.cast (n / (2 * scaleL k)) + Nat.cast (n % (2 * scaleL k))) -
              (2 * (halfGridRes k : ℤ) + 1) * (scaleL k : ℤ) := by ring
      _ = Nat.cast n - (gridRes k : ℤ) * (scaleL k : ℤ) := by rw [hdiv_mod_int, hH]
      _ = j' := by linarith

@[simp]
lemma subBlockEquiv_apply_coe (k : ℕ) (t : Fin (gridRes k)) (j : BlockIdx k) :
    ((subBlockEquiv k (t, j)) : ℤ) = subBlockOffset k t + j.1 := rfl

@[simp]
lemma subBlockEquiv_center_coe (k : ℕ) (j : BlockIdx k) :
    ((subBlockEquiv k (centerSubBlock k, j)) : ℤ) = j.1 := by
  simp [subBlockOffset_center]

/-- Exact coarse-to-fine digit bijection `Fin (L_k^3) × Fin (L_k^9) ≃ Fin (L_{k+1}^3)`. -/
def digitEquiv (k : ℕ) : (Fin (gridRes k) × Fin (refineFactor k)) ≃ Fin (gridRes (k + 1)) where
  toFun p :=
    ⟨p.1.1 * refineFactor k + p.2.1, by
      rw [gridRes_succ_eq]
      have hm := p.1.2
      have hd := p.2.2
      have hR := refineFactor_pos k
      have hle : p.1.1 + 1 ≤ gridRes k := by omega
      calc
        p.1.1 * refineFactor k + p.2.1 < p.1.1 * refineFactor k + refineFactor k := by omega
        _ = (p.1.1 + 1) * refineFactor k := by ring
        _ ≤ gridRes k * refineFactor k := Nat.mul_le_mul_right _ hle⟩
  invFun x :=
    (⟨x.1 / refineFactor k, by
        have hx : x.1 < refineFactor k * gridRes k := by
          have h1 := x.2
          have h2 := gridRes_succ_eq k
          linarith
        exact Nat.div_lt_of_lt_mul hx⟩,
     ⟨x.1 % refineFactor k, Nat.mod_lt x.1 (refineFactor_pos k)⟩)
  left_inv := by
    rintro ⟨m, d⟩
    have hR := refineFactor_pos k
    ext
    · dsimp
      rw [mul_comm m.1 (refineFactor k), Nat.mul_add_div hR, Nat.div_eq_of_lt d.2, add_zero]
    · dsimp
      rw [mul_comm m.1 (refineFactor k), Nat.mul_add_mod, Nat.mod_eq_of_lt d.2]
  right_inv := by
    intro x
    ext
    dsimp
    have h := Nat.div_add_mod x.1 (refineFactor k)
    linarith

/-- Coarse digit projection `Fin (L_{k+1}^3) → Fin (L_k^3)` (`x ↦ x / L_k^9`). -/
def coarseDigit (k : ℕ) (x : Fin (gridRes (k + 1))) : Fin (gridRes k) :=
  ((digitEquiv k).symm x).1

/-- Exact telescoping proximity between fine and coarse shift digits:
`0 ≤ gridShift M_{k+1} x - gridShift M_k (coarseDigit k x) ≤ 1 / M_k - 1 / M_{k+1}`. -/
theorem gridShift_sub_coarseDigit_bounds (k : ℕ) (x : Fin (gridRes (k + 1))) :
    0 ≤ gridShift (gridRes (k + 1)) x - gridShift (gridRes k) (coarseDigit k x) ∧
    gridShift (gridRes (k + 1)) x - gridShift (gridRes k) (coarseDigit k x) ≤
      1 / (gridRes k : ℝ) - 1 / (gridRes (k + 1) : ℝ) := by
  set M : ℕ := gridRes k
  set R : ℕ := refineFactor k
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (gridRes_pos k)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (refineFactor_pos k)
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  have hMR_eq : (gridRes (k + 1) : ℝ) = (M : ℝ) * (R : ℝ) := by
    exact_mod_cast (gridRes_succ_eq k)
  have hdiv_mod : (x.1 / R) * R + (x.1 % R) = x.1 := by
    have := Nat.div_add_mod x.1 R
    linarith
  have hdiv_mod_real : ((x.1 / R : ℕ) : ℝ) * (R : ℝ) + ((x.1 % R : ℕ) : ℝ) = (x.1 : ℝ) := by
    exact_mod_cast hdiv_mod
  have hrem_le : ((x.1 % R : ℕ) : ℝ) ≤ (R : ℝ) - 1 := by
    have hlt : x.1 % R < R := Nat.mod_lt x.1 (refineFactor_pos k)
    have hle_nat : x.1 % R + 1 ≤ R := by omega
    have hle_real : ((x.1 % R : ℕ) : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hle_nat
    linarith
  have hdiff :
      gridShift (gridRes (k + 1)) x - gridShift (gridRes k) (coarseDigit k x) =
        ((x.1 % R : ℕ) : ℝ) / ((M : ℝ) * (R : ℝ)) := by
    have hcd : (coarseDigit k x).1 = x.1 / R := rfl
    have hM_def : (gridRes k : ℝ) = (M : ℝ) := rfl
    unfold gridShift
    rw [hcd, hMR_eq, hM_def, ← hdiv_mod_real]
    field_simp [hM_ne, hR_ne]
    ring
  rw [hdiff, hMR_eq]
  constructor
  · positivity
  · have hrhs :
        1 / (M : ℝ) - 1 / ((M : ℝ) * (R : ℝ)) = ((R : ℝ) - 1) / ((M : ℝ) * (R : ℝ)) := by
      field_simp [hM_ne, hR_ne]
    rw [hrhs]
    exact div_le_div_of_nonneg_right hrem_le (by positivity)

/-- Full configuration refinement bijection:
`L_k^3` sub-block configurations × independent fine digits `≃` one scale-`(k + 1)` configuration. -/
def refineConfigEquiv (k : ℕ) :
    ((Fin (gridRes k) → BlockConfig k) × (BlockIdx (k + 1) → Fin (refineFactor k))) ≃
      BlockConfig (k + 1) where
  toFun p j' :=
    let tj := (subBlockEquiv k).symm j'
    digitEquiv k (p.1 tj.1 tj.2, p.2 j')
  invFun ω' :=
    (fun t j => coarseDigit k (ω' (subBlockEquiv k (t, j))),
     fun j' => ((digitEquiv k).symm (ω' j')).2)
  left_inv := by
    rintro ⟨β, δ⟩
    ext t j
    · dsimp [coarseDigit]
      simp
    · dsimp
      simp
  right_inv := by
    intro ω'
    ext j'
    dsimp [coarseDigit]
    simp

/-- Extract the `t`-th coarse sub-block configuration from `ω' : BlockConfig (k + 1)`. -/
def unrefineBlocks (k : ℕ) (ω' : BlockConfig (k + 1)) (t : Fin (gridRes k)) : BlockConfig k :=
  ((refineConfigEquiv k).symm ω').1 t

lemma unrefineBlocks_apply (k : ℕ) (ω' : BlockConfig (k + 1)) (t : Fin (gridRes k))
    (j : BlockIdx k) :
    unrefineBlocks k ω' t j = coarseDigit k (ω' (subBlockEquiv k (t, j))) := rfl

/-! ### 3. Zero-Measure-Theory Finite Probability Distributions (`FinLaw`) -/

/-- Explicit finite probability mass function on a `Fintype`. -/
structure FinLaw (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ ω : α, 0 ≤ pmf ω
  sum_eq_one : ∑ ω : α, pmf ω = 1

/-- Finite expectation `𝔼_μ[f] = ∑_ω μ(ω) f(ω)`. -/
noncomputable def FinLaw.expect {α : Type*} [Fintype α] (μ : FinLaw α) (f : α → ℝ) : ℝ :=
  ∑ ω : α, μ.pmf ω * f ω

/-- Classical indicator function `1_P(ω) ∈ {0, 1}` avoiding `Decidable` instance drift. -/
noncomputable def indFn {α : Type*} (P : α → Prop) (ω : α) : ℝ :=
  open Classical in
  if P ω then 1 else 0

lemma indFn_of_pos {α : Type*} {P : α → Prop} {ω : α} (h : P ω) : indFn P ω = 1 := by
  simp only [indFn, h, ↓reduceIte]

lemma indFn_of_neg {α : Type*} {P : α → Prop} {ω : α} (h : ¬ P ω) : indFn P ω = 0 := by
  simp only [indFn, h, ↓reduceIte]

lemma indFn_nonneg {α : Type*} (P : α → Prop) (ω : α) : 0 ≤ indFn P ω := by
  by_cases h : P ω
  · rw [indFn_of_pos h]; norm_num
  · rw [indFn_of_neg h]

/-- Finite event probability `ℙ_μ(P)`. -/
noncomputable def FinLaw.prob {α : Type*} [Fintype α] (μ : FinLaw α) (P : α → Prop) : ℝ :=
  μ.expect (indFn P)

lemma FinLaw.expect_const {α : Type*} [Fintype α] (μ : FinLaw α) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  unfold FinLaw.expect
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

lemma FinLaw.expect_add {α : Type*} [Fintype α] (μ : FinLaw α) (f g : α → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  unfold FinLaw.expect
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

lemma FinLaw.expect_sub {α : Type*} [Fintype α] (μ : FinLaw α) (f g : α → ℝ) :
    μ.expect (fun ω => f ω - g ω) = μ.expect f - μ.expect g := by
  unfold FinLaw.expect
  simp_rw [mul_sub]
  exact Finset.sum_sub_distrib _ _

lemma FinLaw.expect_mul_const {α : Type*} [Fintype α] (μ : FinLaw α) (c : ℝ) (f : α → ℝ) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  unfold FinLaw.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma FinLaw.expect_sum {α ι : Type*} [Fintype α] (μ : FinLaw α) (s : Finset ι)
    (f : ι → α → ℝ) :
    μ.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.expect (f i) := by
  unfold FinLaw.expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma FinLaw.expect_mono {α : Type*} [Fintype α] (μ : FinLaw α) {f g : α → ℝ}
    (hfg : ∀ ω : α, f ω ≤ g ω) : μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (μ.nonneg ω)

lemma FinLaw.expect_nonneg {α : Type*} [Fintype α] (μ : FinLaw α) {f : α → ℝ}
    (hf : ∀ ω : α, 0 ≤ f ω) : 0 ≤ μ.expect f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hf ω)

lemma FinLaw.prob_nonneg {α : Type*} [Fintype α] (μ : FinLaw α) (P : α → Prop) :
    0 ≤ μ.prob P :=
  μ.expect_nonneg (indFn_nonneg P)

lemma FinLaw.prob_compl {α : Type*} [Fintype α] (μ : FinLaw α) (P : α → Prop) :
    μ.prob P + μ.prob (fun ω => ¬ P ω) = 1 := by
  unfold FinLaw.prob
  rw [← μ.expect_add]
  have h1 : (fun ω : α => indFn P ω + indFn (fun x => ¬ P x) ω) = fun _ => 1 := by
    ext ω
    by_cases h : P ω <;> simp [indFn, h]
  rw [h1, μ.expect_const]

lemma FinLaw.prob_le_of_pointwise {α : Type*} [Fintype α] (μ : FinLaw α)
    (P : α → Prop) {g : α → ℝ}
    (hnn : ∀ ω : α, 0 ≤ g ω) (hP : ∀ ω : α, P ω → 1 ≤ g ω) :
    μ.prob P ≤ μ.expect g := by
  refine μ.expect_mono fun ω => ?_
  by_cases h : P ω
  · rw [indFn_of_pos h]
    exact hP ω h
  · rw [indFn_of_neg h]
    exact hnn ω

lemma FinLaw.prob_dom_le {α : Type*} [Fintype α] (μ ν : FinLaw α) {C : ℝ}
    (hdom : ∀ ω : α, μ.pmf ω ≤ C * ν.pmf ω) (P : α → Prop) :
    μ.prob P ≤ C * ν.prob P := by
  unfold FinLaw.prob FinLaw.expect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hmul := mul_le_mul_of_nonneg_right (hdom ω) (indFn_nonneg P ω)
  linarith

lemma FinLaw.prob_union_fintype {α ι : Type*} [Fintype α] [Fintype ι]
    (μ : FinLaw α) (P : α → Prop) (Q : ι → α → Prop)
    (hcov : ∀ ω : α, P ω → ∃ i : ι, Q i ω) :
    μ.prob P ≤ ∑ i : ι, μ.prob (Q i) := by
  have hpt := μ.prob_le_of_pointwise P (g := fun ω => ∑ i : ι, indFn (Q i) ω)
    (fun ω => Finset.sum_nonneg fun i _ => indFn_nonneg (Q i) ω)
    (fun ω hP => by
      obtain ⟨i₀, hi₀⟩ := hcov ω hP
      have h1 : (1 : ℝ) ≤ indFn (Q i₀) ω := by rw [indFn_of_pos hi₀]
      exact le_trans h1
        (Finset.single_le_sum (fun i _ => indFn_nonneg (Q i) ω) (Finset.mem_univ i₀)))
  rwa [FinLaw.expect_sum] at hpt

lemma FinLaw.exists_pmf_pos {α : Type*} [Fintype α] (μ : FinLaw α) :
    ∃ ω : α, 0 < μ.pmf ω := by
  by_contra h
  push Not at h
  have h0 : ∀ ω : α, μ.pmf ω = 0 := fun ω => le_antisymm (h ω) (μ.nonneg ω)
  have hsum : ∑ ω : α, μ.pmf ω = 0 := Finset.sum_eq_zero fun ω _ => h0 ω
  linarith [μ.sum_eq_one]

lemma FinLaw.pmf_eq_one_div_card_of_const {α : Type*} [Fintype α] (μ : FinLaw α)
    (hconst : ∀ x y : α, μ.pmf x = μ.pmf y) (ω : α) :
    μ.pmf ω = 1 / (Fintype.card α : ℝ) := by
  have : Nonempty α := ⟨ω⟩
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ x : α, μ.pmf x) = (Fintype.card α : ℝ) * μ.pmf ω := by
    rw [Finset.sum_congr rfl fun x _ => hconst x ω, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have h1 : (Fintype.card α : ℝ) * μ.pmf ω = 1 := hsum.symm.trans μ.sum_eq_one
  rw [eq_div_iff (ne_of_gt hpos), mul_comm]
  exact h1

/-- Uniform probability distribution on a nonempty `Fintype`. -/
noncomputable def FinLaw.uniform (α : Type*) [Fintype α] [Nonempty α] : FinLaw α where
  pmf _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hpos)]

lemma FinLaw.uniform_fin_expect {M : ℕ} [NeZero M] (f : Fin M → ℝ) :
    (FinLaw.uniform (Fin M)).expect f = gridMean f := by
  unfold FinLaw.uniform FinLaw.expect gridMean
  dsimp
  rw [Fintype.card_fin, ← Finset.mul_sum]
  ring

/-- Bijective pushforward of a `FinLaw` along an `Equiv`. -/
noncomputable def FinLaw.mapEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (μ : FinLaw α) : FinLaw β where
  pmf b := μ.pmf (e.symm b)
  nonneg b := μ.nonneg (e.symm b)
  sum_eq_one := by
    rw [Equiv.sum_comp e.symm]
    exact μ.sum_eq_one

lemma FinLaw.mapEquiv_expect {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (μ : FinLaw α) (f : β → ℝ) :
    (μ.mapEquiv e).expect f = μ.expect (fun a => f (e a)) := by
  unfold FinLaw.mapEquiv FinLaw.expect
  dsimp
  rw [← Equiv.sum_comp e]
  simp

/-- Binary product of two `FinLaw`s. -/
noncomputable def FinLaw.prod {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinLaw α) (ν : FinLaw β) : FinLaw (α × β) where
  pmf p := μ.pmf p.1 * ν.pmf p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

lemma FinLaw.prod_expect {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinLaw α) (ν : FinLaw β) (f : α × β → ℝ) :
    (μ.prod ν).expect f = μ.expect (fun a => ν.expect (fun b => f (a, b))) := by
  unfold FinLaw.prod FinLaw.expect
  dsimp
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Independent finite `Π`-product of `FinLaw`s. -/
noncomputable def FinLaw.pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinLaw (α i)) : FinLaw (∀ i, α i) where
  pmf β := ∏ i : ι, (μ i).pmf (β i)
  nonneg β := Finset.prod_nonneg fun i _ => (μ i).nonneg (β i)
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (μ i).sum_eq_one

lemma FinLaw.pi_expect_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinLaw (α i))
    (f : ∀ i, α i → ℝ) :
    (FinLaw.pi μ).expect (fun β => ∏ i : ι, f i (β i)) =
      ∏ i : ι, (μ i).expect (f i) := by
  unfold FinLaw.pi FinLaw.expect
  dsimp
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i ω => (μ i).pmf ω * f i ω).symm

lemma FinLaw.pi_expect_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinLaw (α i))
    (i₀ : ι) (f : α i₀ → ℝ) :
    (FinLaw.pi μ).expect (fun β => f (β i₀)) = (μ i₀).expect f := by
  let F : ∀ i : ι, α i → ℝ := fun i x => if h : i = i₀ then f (h ▸ x) else 1
  have hprod : (fun β : ∀ i, α i => f (β i₀)) = fun β => ∏ i : ι, F i (β i) := by
    ext β
    rw [Finset.prod_eq_single i₀]
    · simp [F]
    · intro i _ hi
      simp [F, hi]
    · intro h
      exact False.elim (h (Finset.mem_univ i₀))
  rw [hprod, FinLaw.pi_expect_prod μ F]
  rw [Finset.prod_eq_single i₀]
  · simp [F]
  · intro i _ hi
    simp [F, hi, FinLaw.expect_const]
  · intro h
    exact False.elim (h (Finset.mem_univ i₀))

lemma FinLaw.pi_expect_mul_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinLaw (α i))
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (f₁ : α i₁ → ℝ) (f₂ : α i₂ → ℝ) :
    (FinLaw.pi μ).expect (fun β => f₁ (β i₁) * f₂ (β i₂)) =
      (μ i₁).expect f₁ * (μ i₂).expect f₂ := by
  let F : ∀ i : ι, α i → ℝ := fun i x =>
    if h1 : i = i₁ then f₁ (h1 ▸ x)
    else if h2 : i = i₂ then f₂ (h2 ▸ x) else 1
  have hprod : (fun β : ∀ i, α i => f₁ (β i₁) * f₂ (β i₂)) = fun β => ∏ i : ι, F i (β i) := by
    ext β
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, F i (β i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Finset.mem_erase] at hi
      simp [F, hi.1, hi.2.1]
    rw [hrest, mul_one]
    simp [F, hne.symm]
  rw [hprod, FinLaw.pi_expect_prod μ F]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
  have hrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, (μ i).expect (F i) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [Finset.mem_erase] at hi
    simp [F, hi.1, hi.2.1, FinLaw.expect_const]
  rw [hrest, mul_one]
  simp [F, hne.symm]

/-- Exact variance additivity for zero-mean independent summands under `FinLaw.pi`. -/
theorem FinLaw.pi_secondMoment_zeroMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, FinLaw (α i))
    (Y : ∀ i, α i → ℝ) (hzero : ∀ i : ι, (μ i).expect (Y i) = 0) :
    (FinLaw.pi μ).expect (fun β => (∑ i : ι, Y i (β i)) ^ 2) =
      ∑ i : ι, (μ i).expect (fun x => (Y i x) ^ 2) := by
  have hexpand :
      (fun β : ∀ i, α i => (∑ i : ι, Y i (β i)) ^ 2) =
        fun β => ∑ i : ι, ∑ j : ι, Y i (β i) * Y j (β j) := by
    ext β
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hexpand, FinLaw.expect_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FinLaw.expect_sum, Finset.sum_eq_single i]
  · rw [ ← FinLaw.pi_expect_coord μ i (fun x => (Y i x) ^ 2)]
    refine congrArg _ (funext fun β => sq (Y i (β i)) |>.symm)
  · intro j _ hji
    rw [FinLaw.pi_expect_mul_ne μ hji.symm, hzero i, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ i))

/-- Conditioned `FinLaw` on an event `G` of strictly positive probability. -/
noncomputable def FinLaw.cond {α : Type*} [Fintype α] (μ : FinLaw α)
    (G : α → Prop) (hG : 0 < μ.prob G) : FinLaw α where
  pmf ω := (μ.pmf ω * indFn G ω) / μ.prob G
  nonneg ω := div_nonneg (mul_nonneg (μ.nonneg ω) (indFn_nonneg G ω)) (le_of_lt hG)
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hG)

lemma FinLaw.cond_pmf_pos_iff {α : Type*} [Fintype α] (μ : FinLaw α)
    (G : α → Prop) (hG : 0 < μ.prob G) (ω : α) :
    0 < (μ.cond G hG).pmf ω ↔ G ω ∧ 0 < μ.pmf ω := by
  unfold FinLaw.cond
  dsimp
  rw [div_pos_iff_of_pos_right hG]
  by_cases h : G ω
  · rw [indFn_of_pos h, mul_one]
    simp [h]
  · rw [indFn_of_neg h, mul_zero]
    simp [h]

lemma FinLaw.cond_pmf_le {α : Type*} [Fintype α] (μ : FinLaw α)
    (G : α → Prop) (hG : 0 < μ.prob G) (ω : α) :
    (μ.cond G hG).pmf ω ≤ (μ.prob G)⁻¹ * μ.pmf ω := by
  unfold FinLaw.cond
  dsimp
  by_cases h : G ω
  · rw [indFn_of_pos h, mul_one, div_eq_inv_mul]
  · rw [indFn_of_neg h, mul_zero, zero_div]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hG)) (μ.nonneg ω)

lemma FinLaw.cond_expect_nonneg_le {α : Type*} [Fintype α] (μ : FinLaw α)
    (G : α → Prop) (hG : 0 < μ.prob G) {f : α → ℝ} (hf : ∀ ω : α, 0 ≤ f ω) :
    (μ.cond G hG).expect f ≤ (μ.prob G)⁻¹ * μ.expect f := by
  unfold FinLaw.expect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hpmf := μ.cond_pmf_le G hG ω
  have hmul := mul_le_mul_of_nonneg_right hpmf (hf ω)
  linarith

/-! ### 3b. Direct Common-Shift Averaging & Equiv-Refinement Variance Preservation -/

/-- Average of `μ : FinLaw (BlockConfig k)` over a uniform common horizontal shift `s : Fin M_k`. -/
noncomputable def avgShiftLaw (k : ℕ) (μ : FinLaw (BlockConfig k)) : FinLaw (BlockConfig k) where
  pmf ω := (∑ s : Fin (gridRes k), μ.pmf (fun j => ω j - s)) / (gridRes k : ℝ)
  nonneg ω := div_nonneg (Finset.sum_nonneg fun s _ => μ.nonneg _) (Nat.cast_nonneg _)
  sum_eq_one := by
    have hM_pos : (0 : ℝ) < (gridRes k : ℝ) := by exact_mod_cast (gridRes_pos k)
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ s : Fin (gridRes k),
        (∑ ω : BlockConfig k, μ.pmf (fun j => ω j - s)) = 1 := by
      intro s
      let e : BlockConfig k ≃ BlockConfig k :=
        { toFun := fun ω j => ω j - s
          invFun := fun ω j => ω j + s
          left_inv := fun ω => funext fun j => sub_add_cancel (ω j) s
          right_inv := fun ω => funext fun j => add_sub_cancel_right (ω j) s }
      rw [show (∑ ω : BlockConfig k, μ.pmf (fun j => ω j - s)) = ∑ ω, μ.pmf (e ω) from rfl]
      rw [Equiv.sum_comp e]
      exact μ.sum_eq_one
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self (ne_of_gt hM_pos)]

lemma avgShiftLaw_expect (k : ℕ) (μ : FinLaw (BlockConfig k)) (f : BlockConfig k → ℝ) :
    (avgShiftLaw k μ).expect f =
      (∑ s : Fin (gridRes k), μ.expect (fun ω => f (fun j => ω j + s))) / (gridRes k : ℝ) := by
  unfold avgShiftLaw FinLaw.expect
  dsimp
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  let e : BlockConfig k ≃ BlockConfig k :=
    { toFun := fun ω j => ω j + s
      invFun := fun ω j => ω j - s
      left_inv := fun ω => funext fun j => add_sub_cancel_right (ω j) s
      right_inv := fun ω => funext fun j => sub_add_cancel (ω j) s }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp [e]
  simp only [add_sub_cancel_right]

lemma avgShiftLaw_pmf_pos_iff (k : ℕ) (μ : FinLaw (BlockConfig k)) (ω : BlockConfig k) :
    0 < (avgShiftLaw k μ).pmf ω ↔
      ∃ (ω' : BlockConfig k) (s : Fin (gridRes k)),
        0 < μ.pmf ω' ∧ ω = fun j => ω' j + s := by
  have hM_pos : (0 : ℝ) < (gridRes k : ℝ) := by exact_mod_cast (gridRes_pos k)
  unfold avgShiftLaw
  rw [div_pos_iff_of_pos_right hM_pos]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have h0 : ∑ s : Fin (gridRes k), μ.pmf (fun j => ω j - s) ≤ 0 := by
      refine Finset.sum_nonpos fun s _ => ?_
      by_contra hlt
      push Not at hlt
      exact hall (fun j => ω j - s) s hlt (funext fun j => (sub_add_cancel (ω j) s).symm)
    linarith
  · rintro ⟨ω', s₀, hω', rfl⟩
    have hsub : (fun j => (ω' j + s₀) - s₀) = ω' := funext fun j => add_sub_cancel_right (ω' j) s₀
    have hle : μ.pmf ω' ≤ ∑ s : Fin (gridRes k), μ.pmf (fun j => (ω' j + s₀) - s) := by
      have hterm : μ.pmf ω' = μ.pmf (fun j => (ω' j + s₀) - s₀) := congrArg μ.pmf hsub.symm
      rw [hterm]
      exact Finset.single_le_sum (f := fun s : Fin (gridRes k) => μ.pmf (fun j => (ω' j + s₀) - s))
        (fun s _ => μ.nonneg _) (Finset.mem_univ s₀)
    exact lt_of_lt_of_le hω' hle

/-- **Invariant I Generator:** Common uniform horizontal shift averaging makes every single-row
marginal of `avgShiftLaw k μ` *exact* uniform on `Fin (gridRes k)`. -/
theorem avgShiftLaw_row_uniform (k : ℕ) (μ : FinLaw (BlockConfig k))
    (j₀ : BlockIdx k) (g : Fin (gridRes k) → ℝ) :
    (avgShiftLaw k μ).expect (fun ω => g (ω j₀)) = gridMean g := by
  rw [avgShiftLaw_expect]
  unfold FinLaw.expect
  have hswap :
      (∑ s : Fin (gridRes k), ∑ ω : BlockConfig k, μ.pmf ω * g (ω j₀ + s)) =
        ∑ ω : BlockConfig k, μ.pmf ω * (∑ s : Fin (gridRes k), g (ω j₀ + s)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hshift : ∀ m : Fin (gridRes k),
      (∑ s : Fin (gridRes k), g (m + s)) = ∑ x : Fin (gridRes k), g x :=
    fun m => Equiv.sum_comp (Equiv.addLeft m) g
  simp_rw [hshift, ← Finset.sum_mul, μ.sum_eq_one, one_mul]
  rfl

/-- Fiber mean of `g : Fin N → ℝ` along any bijection `e : Fin M × β ≃ Fin N`. -/
lemma gridMean_equiv_fiber {M N : ℕ} [NeZero M] [NeZero N]
    {β : Type*} [Fintype β] [Nonempty β]
    (e : (Fin M × β) ≃ Fin N) (g : Fin N → ℝ) :
    gridMean (fun m : Fin M => (FinLaw.uniform β).expect (fun b => g (e (m, b)))) =
      gridMean g := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne M))
  have hB_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard : N = M * Fintype.card β := by
    have h := Fintype.card_congr e.symm
    simpa [Fintype.card_prod, Fintype.card_fin] using h
  have hNR : (N : ℝ) = (M : ℝ) * (Fintype.card β : ℝ) := by exact_mod_cast hcard
  unfold gridMean FinLaw.uniform FinLaw.expect
  dsimp
  simp_rw [← Finset.mul_sum]
  have hsum : (∑ x : Fin M, ∑ b : β, g (e (x, b))) = ∑ y : Fin N, g y :=
    (Fintype.sum_prod_type (fun p : Fin M × β => g (e p))).symm.trans (Equiv.sum_comp e g)
  rw [hsum, hNR]
  field_simp [ne_of_gt hM_pos, ne_of_gt hB_pos]

/-- **Universal Fiber-Refinement Second-Moment Lemma:** Refining a block law `μ` (which has uniform
row marginals and variance factor `C ≥ 1`) with i.i.d. uniform fine fibers `β` along *any*
bijection `e : Fin M × β ≃ Fin N` preserves exact zero-mean marginals and variance factor `C`! -/
theorem equivRefine_secondMoment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : ℕ} [NeZero M] [NeZero N] {β : Type*} [Fintype β] [Nonempty β]
    (e : ι → ((Fin M × β) ≃ Fin N))
    (μ : FinLaw (ι → Fin M))
    (hunif : ∀ (j : ι) (h : Fin M → ℝ), μ.expect (fun ω => h (ω j)) = gridMean h)
    {C : ℝ} (hC : 1 ≤ C)
    (hvar : ∀ h : ι → Fin M → ℝ, (∀ j, gridMean (h j) = 0) →
      μ.expect (fun ω => (∑ j : ι, h j (ω j)) ^ 2) ≤
        C * ∑ j : ι, gridMean (fun m : Fin M => (h j m) ^ 2))
    (g : ι → Fin N → ℝ) (hg0 : ∀ j : ι, gridMean (g j) = 0) :
    (μ.prod (FinLaw.pi (fun _ : ι => FinLaw.uniform β))).expect
        (fun p => ∑ j : ι, g j (e j (p.1 j, p.2 j))) = 0 ∧
    (μ.prod (FinLaw.pi (fun _ : ι => FinLaw.uniform β))).expect
        (fun p => (∑ j : ι, g j (e j (p.1 j, p.2 j))) ^ 2) ≤
      C * ∑ j : ι, gridMean (fun x : Fin N => (g j x) ^ 2) := by
  let νβ : FinLaw (ι → β) := FinLaw.pi (fun _ : ι => FinLaw.uniform β)
  let bar : ι → Fin M → ℝ := fun j m =>
    (FinLaw.uniform β).expect (fun b => g j (e j (m, b)))
  have hbar0 : ∀ j : ι, gridMean (bar j) = 0 := fun j => by
    dsimp [bar]
    rw [gridMean_equiv_fiber (e j) (g j), hg0 j]
  constructor
  · rw [FinLaw.prod_expect]
    have hinner : ∀ ω : ι → Fin M,
        νβ.expect (fun δ => ∑ j : ι, g j (e j (ω j, δ j))) = ∑ j : ι, bar j (ω j) := by
      intro ω
      rw [FinLaw.expect_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact FinLaw.pi_expect_coord (fun _ : ι => FinLaw.uniform β) j
        (fun b => g j (e j (ω j, b)))
    have hcongr1 :
        μ.expect (fun ω => (FinLaw.pi (fun _ : ι => FinLaw.uniform β)).expect
          (fun δ => ∑ j : ι, g j (e j (ω j, δ j)))) =
          μ.expect (fun ω => ∑ j : ι, bar j (ω j)) :=
      congrArg μ.expect (funext hinner)
    rw [hcongr1, FinLaw.expect_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hunif j (bar j), hbar0 j]
  · rw [FinLaw.prod_expect]
    have hcond : ∀ ω : ι → Fin M,
        νβ.expect (fun δ => (∑ j : ι, g j (e j (ω j, δ j))) ^ 2) =
          (∑ j : ι, bar j (ω j)) ^ 2 +
            ∑ j : ι,
              ((FinLaw.uniform β).expect (fun b => (g j (e j (ω j, b))) ^ 2) -
                (bar j (ω j)) ^ 2) := by
      intro ω
      let Z : ι → β → ℝ := fun j b => g j (e j (ω j, b)) - bar j (ω j)
      have hZ0 : ∀ j : ι, (FinLaw.uniform β).expect (Z j) = 0 := by
        intro j
        dsimp [Z]
        rw [FinLaw.expect_sub, FinLaw.expect_const]
        dsimp [bar]
        ring
      have hsplit : ∀ δ : ι → β,
          (∑ j : ι, g j (e j (ω j, δ j))) ^ 2 =
            (∑ j : ι, bar j (ω j)) ^ 2 +
              2 * (∑ j : ι, bar j (ω j)) * (∑ j : ι, Z j (δ j)) +
              (∑ j : ι, Z j (δ j)) ^ 2 := by
        intro δ
        have hsumZ :
            (∑ j : ι, g j (e j (ω j, δ j))) =
              (∑ j : ι, bar j (ω j)) + ∑ j : ι, Z j (δ j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by dsimp [Z]; ring
        rw [hsumZ]
        ring
      simp_rw [hsplit]
      rw [FinLaw.expect_add, FinLaw.expect_add, FinLaw.expect_const, FinLaw.expect_mul_const]
      have hsumZ_exp : νβ.expect (fun δ => ∑ j : ι, Z j (δ j)) = 0 := by
        rw [FinLaw.expect_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [FinLaw.pi_expect_coord, hZ0 j]
      rw [hsumZ_exp, mul_zero, add_zero]
      rw [FinLaw.pi_secondMoment_zeroMean _ Z hZ0]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hZsq : ∀ b : β,
          (Z j b) ^ 2 =
            (g j (e j (ω j, b))) ^ 2 - 2 * bar j (ω j) * g j (e j (ω j, b)) + (bar j (ω j)) ^ 2 :=
        fun b => by dsimp [Z]; ring
      simp_rw [hZsq]
      rw [FinLaw.expect_add, FinLaw.expect_sub, FinLaw.expect_mul_const, FinLaw.expect_const]
      dsimp [bar]
      ring
    have hcongr2 :
        μ.expect (fun ω => (FinLaw.pi (fun _ : ι => FinLaw.uniform β)).expect
          (fun δ => (∑ j : ι, g j (e j (ω j, δ j))) ^ 2)) =
          μ.expect (fun ω =>
            (∑ j : ι, bar j (ω j)) ^ 2 +
              ∑ j : ι,
                ((FinLaw.uniform β).expect (fun b => (g j (e j (ω j, b))) ^ 2) -
                  (bar j (ω j)) ^ 2)) :=
      congrArg μ.expect (funext hcond)
    rw [hcongr2, FinLaw.expect_add, FinLaw.expect_sum]
    have hcoarse := hvar bar hbar0
    have hfine : ∀ j : ι,
        μ.expect (fun ω =>
          (FinLaw.uniform β).expect (fun b => (g j (e j (ω j, b))) ^ 2) - (bar j (ω j)) ^ 2) =
          gridMean (fun x : Fin N => (g j x) ^ 2) - gridMean (fun m : Fin M => (bar j m) ^ 2) := by
      intro j
      rw [FinLaw.expect_sub,
        hunif j (fun m => (FinLaw.uniform β).expect (fun b => (g j (e j (m, b))) ^ 2)),
        hunif j (fun m => (bar j m) ^ 2)]
      rw [gridMean_equiv_fiber (e j) (fun x => (g j x) ^ 2)]
    simp_rw [hfine]
    have hbar_le : ∀ j : ι,
        gridMean (fun m : Fin M => (bar j m) ^ 2) ≤ gridMean (fun x : Fin N => (g j x) ^ 2) := by
      intro j
      rw [← gridMean_equiv_fiber (e j) (fun x => (g j x) ^ 2)]
      unfold gridMean
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ?_) (Nat.cast_nonneg _)
      have hnn : 0 ≤ (FinLaw.uniform β).expect (fun b => (g j (e j (m, b)) - bar j m) ^ 2) :=
        FinLaw.expect_nonneg _ fun b => sq_nonneg _
      have hexp :
          (FinLaw.uniform β).expect (fun b => (g j (e j (m, b)) - bar j m) ^ 2) =
            (FinLaw.uniform β).expect (fun b => (g j (e j (m, b))) ^ 2) - (bar j m) ^ 2 := by
        have hid : ∀ b : β,
            (g j (e j (m, b)) - bar j m) ^ 2 =
              (g j (e j (m, b))) ^ 2 - 2 * bar j m * g j (e j (m, b)) + (bar j m) ^ 2 :=
          fun b => by ring
        simp_rw [hid]
        rw [FinLaw.expect_add, FinLaw.expect_sub, FinLaw.expect_mul_const, FinLaw.expect_const]
        dsimp [bar]
        ring
      linarith
    have hsum_ineq :
        C * (∑ j : ι, gridMean (fun m : Fin M => (bar j m) ^ 2)) +
            ∑ j : ι,
              (gridMean (fun x : Fin N => (g j x) ^ 2) -
                gridMean (fun m : Fin M => (bar j m) ^ 2)) ≤
          C * ∑ j : ι, gridMean (fun x : Fin N => (g j x) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle := hbar_le j
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ C - 1 by linarith)
      linarith
    linarith

/-! ### 4. Finite Band Net, Shift-Invariant `GoodBand_k`, and MGF Tail Bound -/

/-- Horizontal net `x₀ ∈ {0, 1/P^6, ..., 1 - 1/P^6}`. -/
noncomputable def netX (P : ℕ) (ix : Fin (P ^ 6)) : ℝ :=
  (ix.1 : ℝ) / ((P ^ 6 : ℕ) : ℝ)

/-- Vertical net `y₀ ∈ [-3P, 3P]` at mesh `1 / P^6`. -/
noncomputable def netY (P : ℕ) (iy : Fin (6 * P ^ 7 + 1)) : ℝ :=
  ((iy.1 : ℝ) - (3 * (P ^ 7 : ℕ) : ℝ)) / ((P ^ 6 : ℕ) : ℝ)

/-- Radius net `r₀ ∈ [L - 1, L + P + 2)` at mesh `1 / P^6`. -/
noncomputable def netR (L P : ℕ) (ir : Fin ((P + 3) * P ^ 6)) : ℝ :=
  ((L - 1 : ℕ) : ℝ) + (ir.1 : ℝ) / ((P ^ 6 : ℕ) : ℝ)

/-- Centered 1D row-count variable at scale `k + 1` for a net query `(ix, iy, ir)`. -/
noncomputable def bandRowCentered (k : ℕ)
    (ix : Fin ((scaleL (k + 1)) ^ 6))
    (iy : Fin (6 * (scaleL (k + 1)) ^ 7 + 1))
    (ir : Fin ((scaleL (k + 1) + 3) * (scaleL (k + 1)) ^ 6))
    (j : BlockIdx (k + 1)) (m : Fin (gridRes (k + 1))) : ℝ :=
  centeredGridVar
    (fun m' : Fin (gridRes (k + 1)) =>
      diskRowCount (netX (scaleL (k + 1)) ix) (netY (scaleL (k + 1)) iy)
        (netR (scaleL k) (scaleL (k + 1)) ir) j.1 (gridShift (gridRes (k + 1)) m'))
    m

/-- Scale-`k` band discrepancy good event on `Ω_{k+1}` across all `(1 / P^6)`-net queries. -/
def GoodBand (k : ℕ) (ω : BlockConfig (k + 1)) : Prop :=
  ∀ (ix : Fin ((scaleL (k + 1)) ^ 6))
    (iy : Fin (6 * (scaleL (k + 1)) ^ 7 + 1))
    (ir : Fin ((scaleL (k + 1) + 3) * (scaleL (k + 1)) ^ 6)),
    |∑ j : BlockIdx (k + 1), bandRowCentered k ix iy ir j (ω j)| ≤
      40 * Real.sqrt (netR (scaleL k) (scaleL (k + 1)) ir * Real.log (scaleL (k + 1) : ℝ))

lemma bandRowCentered_gridMean_eq_zero (k : ℕ)
    (ix : Fin ((scaleL (k + 1)) ^ 6))
    (iy : Fin (6 * (scaleL (k + 1)) ^ 7 + 1))
    (ir : Fin ((scaleL (k + 1) + 3) * (scaleL (k + 1)) ^ 6))
    (j : BlockIdx (k + 1)) :
    gridMean (bandRowCentered k ix iy ir j) = 0 :=
  gridMean_centeredGridVar_eq_zero (gridRes_pos (k + 1)) _

lemma bandRowCentered_abs_le (k : ℕ)
    (ix : Fin ((scaleL (k + 1)) ^ 6))
    (iy : Fin (6 * (scaleL (k + 1)) ^ 7 + 1))
    (ir : Fin ((scaleL (k + 1) + 3) * (scaleL (k + 1)) ^ 6))
    (j : BlockIdx (k + 1)) (m : Fin (gridRes (k + 1))) :
    |bandRowCentered k ix iy ir j m| ≤
      if ((j.1 : ℝ) - netY (scaleL (k + 1)) iy) ^ 2 ≤
          (netR (scaleL k) (scaleL (k + 1)) ir) ^ 2 then 1 else 0 := by
  unfold bandRowCentered
  by_cases h : ((j.1 : ℝ) - netY (scaleL (k + 1)) iy) ^ 2 ≤
      (netR (scaleL k) (scaleL (k + 1)) ir) ^ 2
  · simp only [diskRowCount, h, ↓reduceIte]
    have hab :
        netX (scaleL (k + 1)) ix -
            halfChord (netY (scaleL (k + 1)) iy) (netR (scaleL k) (scaleL (k + 1)) ir) j.1 ≤
          netX (scaleL (k + 1)) ix +
            halfChord (netY (scaleL (k + 1)) iy) (netR (scaleL k) (scaleL (k + 1)) ir) j.1 := by
      linarith [halfChord_nonneg (netY (scaleL (k + 1)) iy)
        (netR (scaleL k) (scaleL (k + 1)) ir) j.1]
    exact centeredRowError_abs_le_one (gridRes_pos (k + 1)) hab m
  · simp only [diskRowCount, h, ↓reduceIte]
    have hc0 : centeredGridVar (fun _ : Fin (gridRes (k + 1)) => (0 : ℝ)) m = 0 := by
      simp [centeredGridVar, gridMean]
    rw [hc0, abs_zero]

lemma sum_bandRowCentered_gridMean_sq_le (k : ℕ)
    (ix : Fin ((scaleL (k + 1)) ^ 6))
    (iy : Fin (6 * (scaleL (k + 1)) ^ 7 + 1))
    (ir : Fin ((scaleL (k + 1) + 3) * (scaleL (k + 1)) ^ 6)) :
    (∑ j : BlockIdx (k + 1), gridMean (fun m => (bandRowCentered k ix iy ir j m) ^ 2)) ≤
      3 * netR (scaleL k) (scaleL (k + 1)) ir := by
  set y₀ : ℝ := netY (scaleL (k + 1)) iy
  set r₀ : ℝ := netR (scaleL k) (scaleL (k + 1)) ir
  have hr₀_ge : (242 : ℝ) ≤ r₀ := by
    unfold r₀ netR
    have hL := scaleL_ge_243 k
    have hL1 : (242 : ℝ) ≤ ((scaleL k - 1 : ℕ) : ℝ) := by
      have : 242 ≤ scaleL k - 1 := by omega
      exact_mod_cast this
    have hdiv : (0 : ℝ) ≤ (ir.1 : ℝ) / (((scaleL (k + 1)) ^ 6 : ℕ) : ℝ) := by positivity
    linarith
  have hr₀_nn : 0 ≤ r₀ := by linarith
  have hrow : ∀ j : BlockIdx (k + 1),
      gridMean (fun m => (bandRowCentered k ix iy ir j m) ^ 2) ≤
        if ((j.1 : ℝ) - y₀) ^ 2 ≤ r₀ ^ 2 then 1 else 0 := by
    intro j
    have hM_pos : (0 : ℝ) < (gridRes (k + 1) : ℝ) := by exact_mod_cast (gridRes_pos (k + 1))
    unfold gridMean
    have hpt : ∀ m : Fin (gridRes (k + 1)),
        (bandRowCentered k ix iy ir j m) ^ 2 ≤
          if ((j.1 : ℝ) - y₀) ^ 2 ≤ r₀ ^ 2 then 1 else 0 := by
      intro m
      have habs := bandRowCentered_abs_le k ix iy ir j m
      change |bandRowCentered k ix iy ir j m| ≤
        if ((j.1 : ℝ) - y₀) ^ 2 ≤ r₀ ^ 2 then 1 else 0 at habs
      by_cases h : ((j.1 : ℝ) - y₀) ^ 2 ≤ r₀ ^ 2
      · simp only [h, ↓reduceIte] at habs ⊢
        have hmul := mul_self_le_mul_self (abs_nonneg _) habs
        rwa [← sq, sq_abs, mul_one] at hmul
      · simp only [h, ↓reduceIte] at habs ⊢
        have h0 : bandRowCentered k ix iy ir j m = 0 := abs_nonpos_iff.mp habs
        rw [h0]
        norm_num
    calc
      (∑ m : Fin (gridRes (k + 1)), (bandRowCentered k ix iy ir j m) ^ 2) /
          (gridRes (k + 1) : ℝ)
          ≤ (∑ _m : Fin (gridRes (k + 1)),
              (if ((j.1 : ℝ) - y₀) ^ 2 ≤ r₀ ^ 2 then (1 : ℝ) else 0)) /
              (gridRes (k + 1) : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => hpt m) (le_of_lt hM_pos)
      _ = if ((j.1 : ℝ) - y₀) ^ 2 ≤ r₀ ^ 2 then 1 else 0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel_left₀ _ (ne_of_gt hM_pos)]
  calc
    (∑ j : BlockIdx (k + 1), gridMean (fun m => (bandRowCentered k ix iy ir j m) ^ 2))
        ≤ ∑ j : BlockIdx (k + 1), (if ((j.1 : ℝ) - y₀) ^ 2 ≤ r₀ ^ 2 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ => hrow j
    _ ≤ ((Finset.Icc ⌈y₀ - r₀⌉ ⌊y₀ + r₀⌋).card : ℝ) := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
          refine Finset.card_le_card_of_injOn (fun j : BlockIdx (k + 1) => j.1) ?_ ?_
          · intro j hj
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
            exact (mem_Icc_ceil_floor_iff_sq_le hr₀_nn j.1).mpr hj
          · intro j₁ _ j₂ _ heq
            exact Subtype.ext heq
    _ ≤ 3 * r₀ := by
          rw [Int.card_Icc]
          have hfl : (⌊y₀ + r₀⌋ : ℝ) ≤ y₀ + r₀ := Int.floor_le (y₀ + r₀)
          have hce : y₀ - r₀ ≤ (⌈y₀ - r₀⌉ : ℝ) := Int.le_ceil (y₀ - r₀)
          by_cases hnn : 0 ≤ ⌊y₀ + r₀⌋ + 1 - ⌈y₀ - r₀⌉
          · have hcast : ((⌊y₀ + r₀⌋ + 1 - ⌈y₀ - r₀⌉).toNat : ℝ) =
                (⌊y₀ + r₀⌋ : ℝ) + 1 - (⌈y₀ - r₀⌉ : ℝ) := by
              exact_mod_cast (Int.toNat_of_nonneg hnn)
            rw [hcast]
            linarith
          · have h0 : (⌊y₀ + r₀⌋ + 1 - ⌈y₀ - r₀⌉).toNat = 0 := Int.toNat_of_nonpos (by omega)
            rw [h0]
            push_cast
            linarith

/-- Exact horizontal shift invariance of `GoodBand k` under common `Fin (L_{k+1}^3)` grid shifts
(because `1 / P^3 = P^3 * (1 / P^6)` permutes the `Fin (P^6)` horizontal net onto itself!). -/
theorem goodBand_shift_iff (k : ℕ) (ω : BlockConfig (k + 1)) (s : Fin (gridRes (k + 1))) :
    GoodBand k (fun j => ω j + s) ↔ GoodBand k ω := by
  suffices hdir : ∀ (ω₀ : BlockConfig (k + 1)) (s₀ : Fin (gridRes (k + 1))),
      GoodBand k ω₀ → GoodBand k (fun j => ω₀ j + s₀) by
    refine ⟨fun h => ?_, fun h => hdir ω s h⟩
    have hback := hdir (fun j => ω j + s) (-s) h
    have hfun : (fun j => (ω j + s) + (-s)) = ω :=
      funext fun j => add_neg_cancel_right (ω j) s
    rwa [hfun] at hback
  intro ω₀ s₀ hgood
  unfold GoodBand
  set P : ℕ := scaleL (k + 1)
  intro ix iy ir
  have hP_pos : 0 < P := scaleL_pos (k + 1)
  have hPR_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hP3_pos : (0 : ℝ) < (gridRes (k + 1) : ℝ) := by exact_mod_cast (gridRes_pos (k + 1))
  have hstep_lt : s₀.1 * P ^ 3 < P ^ 6 := by
    have hs : s₀.1 < P ^ 3 := s₀.2
    calc
      s₀.1 * P ^ 3 < P ^ 3 * P ^ 3 := Nat.mul_lt_mul_of_pos_right hs (pow_pos hP_pos 3)
      _ = P ^ 6 := by ring
  let ix' : Fin (P ^ 6) :=
    ⟨(ix.1 + P ^ 6 - s₀.1 * P ^ 3) % (P ^ 6), Nat.mod_lt _ (pow_pos hP_pos 6)⟩
  have hnet_shift :
      ∃ zx : ℤ, netX P ix - gridShift (gridRes (k + 1)) s₀ = netX P ix' + (zx : ℝ) := by
    unfold netX gridShift
    have hgrid_eq : (gridRes (k + 1) : ℝ) = (P : ℝ) ^ 3 := by
      unfold gridRes; dsimp [P]; push_cast; rfl
    by_cases hle : s₀.1 * P ^ 3 ≤ ix.1
    · refine ⟨0, ?_⟩
      have hmod : (ix.1 + P ^ 6 - s₀.1 * P ^ 3) % (P ^ 6) = ix.1 - s₀.1 * P ^ 3 := by
        have hrew : ix.1 + P ^ 6 - s₀.1 * P ^ 3 = P ^ 6 + (ix.1 - s₀.1 * P ^ 3) := by omega
        have hix : ix.1 < P ^ 6 := ix.2
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      dsimp [ix']
      rw [hmod, Nat.cast_sub hle, hgrid_eq]
      push_cast
      field_simp [ne_of_gt hPR_pos]
      ring
    · refine ⟨-1, ?_⟩
      have hlt : ix.1 < s₀.1 * P ^ 3 := by omega
      have hmod : (ix.1 + P ^ 6 - s₀.1 * P ^ 3) % (P ^ 6) = ix.1 + P ^ 6 - s₀.1 * P ^ 3 :=
        Nat.mod_eq_of_lt (by omega)
      dsimp [ix']
      rw [hmod, Nat.cast_sub (by omega), hgrid_eq]
      push_cast
      field_simp [ne_of_gt hPR_pos]
      ring
  obtain ⟨zx, hzx⟩ := hnet_shift
  have hgrid_add : ∀ m' : Fin (gridRes (k + 1)),
      ∃ zm : ℤ,
        gridShift (gridRes (k + 1)) (m' + s₀) =
          gridShift (gridRes (k + 1)) m' + gridShift (gridRes (k + 1)) s₀ + (zm : ℝ) := by
    intro m'
    unfold gridShift
    by_cases hlt : m'.1 + s₀.1 < gridRes (k + 1)
    · refine ⟨0, ?_⟩
      have hval : (m' + s₀).1 = m'.1 + s₀.1 := by
        rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
      rw [hval]
      push_cast
      ring
    · refine ⟨-1, ?_⟩
      have hlt2 : m'.1 + s₀.1 - gridRes (k + 1) < gridRes (k + 1) := by
        have := m'.2; have := s₀.2; omega
      have hrew : m'.1 + s₀.1 = gridRes (k + 1) + (m'.1 + s₀.1 - gridRes (k + 1)) := by omega
      have hval : (m' + s₀).1 = m'.1 + s₀.1 - gridRes (k + 1) := by
        conv_lhs => rw [Fin.val_add, hrew, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      rw [hval, Nat.cast_sub (by omega)]
      push_cast
      field_simp [ne_of_gt hP3_pos]
      ring
  have hrow_eq : ∀ (j : BlockIdx (k + 1)) (m' : Fin (gridRes (k + 1))),
      diskRowCount (netX P ix) (netY P iy) (netR (scaleL k) P ir) j.1
          (gridShift (gridRes (k + 1)) (m' + s₀)) =
        diskRowCount (netX P ix') (netY P iy) (netR (scaleL k) P ir) j.1
          (gridShift (gridRes (k + 1)) m') := by
    intro j m'
    obtain ⟨zm, hzm⟩ := hgrid_add m'
    rw [hzm, diskRowCount_add_int_theta, diskRowCount_shift_theta, hzx, diskRowCount_add_int_x]
  have hcent_eq : ∀ j : BlockIdx (k + 1),
      bandRowCentered k ix iy ir j (ω₀ j + s₀) = bandRowCentered k ix' iy ir j (ω₀ j) := by
    intro j
    unfold bandRowCentered centeredGridVar
    dsimp only
    rw [hrow_eq j (ω₀ j)]
    congr 1
    unfold gridMean
    congr 1
    have hsum_add :
        (∑ m' : Fin (gridRes (k + 1)),
          diskRowCount (netX P ix) (netY P iy)
            (netR (scaleL k) P ir) j.1 (gridShift (gridRes (k + 1)) m')) =
        ∑ m' : Fin (gridRes (k + 1)),
          diskRowCount (netX P ix) (netY P iy)
            (netR (scaleL k) P ir) j.1 (gridShift (gridRes (k + 1)) (m' + s₀)) :=
      (Equiv.sum_comp (Equiv.addRight s₀) fun m' =>
        diskRowCount (netX P ix) (netY P iy)
          (netR (scaleL k) P ir) j.1 (gridShift (gridRes (k + 1)) m')).symm
    rw [hsum_add]
    exact Finset.sum_congr rfl fun m' _ => hrow_eq j m'
  have hsum_cent :
      (∑ j : BlockIdx (k + 1), bandRowCentered k ix iy ir j (ω₀ j + s₀)) =
        ∑ j : BlockIdx (k + 1), bandRowCentered k ix' iy ir j (ω₀ j) :=
    Finset.sum_congr rfl fun j _ => hcent_eq j
  dsimp only
  rw [hsum_cent]
  exact hgood ix' iy ir

/-- Elementary exponential quadratic bound `e^z ≤ 1 + z + 2 z²` for all `z ≤ 1 / 2`,
derived directly from `Real.add_one_le_exp (-z)` with zero Taylor series imports! -/
lemma exp_le_one_add_add_two_mul_sq {z : ℝ} (hz : z ≤ 1 / 2) :
    Real.exp z ≤ 1 + z + 2 * z ^ 2 := by
  have hq_pos : 0 < 1 + z + 2 * z ^ 2 := by nlinarith [sq_nonneg (z + 1 / 4)]
  have hprod_ge : 1 ≤ (1 - z) * (1 + z + 2 * z ^ 2) := by
    have hid : (1 - z) * (1 + z + 2 * z ^ 2) = 1 + z ^ 2 * (1 - 2 * z) := by ring
    have hnn : 0 ≤ z ^ 2 * (1 - 2 * z) := mul_nonneg (sq_nonneg z) (by linarith)
    linarith
  have hexp_neg : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have hmul : 1 ≤ Real.exp (-z) * (1 + z + 2 * z ^ 2) :=
    le_trans hprod_ge (mul_le_mul_of_nonneg_right hexp_neg (le_of_lt hq_pos))
  have hexp_mul := mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos z))
  have hcancel : Real.exp z * (Real.exp (-z) * (1 + z + 2 * z ^ 2)) = 1 + z + 2 * z ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  simpa [hcancel] using hexp_mul

/-- Bernoulli lower inequality `1 - n * a ≤ (1 - a)^n` for `0 ≤ a ≤ 1`. -/
lemma one_sub_nat_mul_le_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have ih := one_sub_nat_mul_le_pow ha0 ha1 n
    have hmul := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - a by linarith)
    push_cast
    nlinarith [sq_nonneg a]

/-- Single-query MGF + Markov concentration bound for a sum of independent zero-mean bounded
`b`-block variables `Y_i` (`|Y_i| ≤ 2 b`, `∑ 𝔼[Y_i²] ≤ 6 r₀`). -/
theorem independent_blocks_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (μ : ∀ i, FinLaw (α i)) (Y : ∀ i, α i → ℝ)
    {b P : ℕ} {r₀ : ℝ}
    (hb : 243 ≤ b) (hP_eq : P = b ^ 16)
    (hr₀ : ((b ^ 4 : ℕ) : ℝ) / 2 ≤ r₀)
    (hmean : ∀ i : ι, (μ i).expect (Y i) = 0)
    (hbdd : ∀ (i : ι) (x : α i), |Y i x| ≤ 2 * (b : ℝ))
    (hvar : (∑ i : ι, (μ i).expect (fun x => (Y i x) ^ 2)) ≤ 6 * r₀) :
    (FinLaw.pi μ).prob
      (fun β => ¬ (|∑ i : ι, Y i (β i)| ≤ 40 * Real.sqrt (r₀ * Real.log (P : ℝ)))) ≤
      2 / ((P : ℝ) ^ 28) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hP_ge : 243 ≤ P := by
    rw [hP_eq]
    have h1 : 243 ≤ b ^ 1 := by simpa using hb
    have h2 : 1 ≤ b ^ 15 := Nat.one_le_pow 15 b (by omega)
    nlinarith [show b ^ 16 = b ^ 1 * b ^ 15 by ring]
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_gt1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos hP_gt1
  have hr₀_pos : 0 < r₀ := by
    have hb4 : (0 : ℝ) < ((b ^ 4 : ℕ) : ℝ) / 2 := by positivity
    linarith
  set lam : ℝ := Real.sqrt (Real.log (P : ℝ) / r₀)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hlogP_pos hr₀_pos)
  have hlam_sq : lam ^ 2 = Real.log (P : ℝ) / r₀ :=
    Real.sq_sqrt (le_of_lt (div_pos hlogP_pos hr₀_pos))
  have hstep_small : 2 * (b : ℝ) * lam ≤ 1 / 2 := by
    have hlogb_le : Real.log (b : ℝ) ≤ 2 * Real.sqrt (b : ℝ) := by
      have hsq : (b : ℝ) = (Real.sqrt (b : ℝ)) ^ 2 := (Real.sq_sqrt (le_of_lt hb_pos)).symm
      have h1 : Real.log (b : ℝ) = 2 * Real.log (Real.sqrt (b : ℝ)) := by
        conv_lhs => rw [hsq]
        rw [Real.log_pow]
        norm_num
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hb_pos)
      linarith
    have hlogP_le : Real.log (P : ℝ) ≤ 32 * Real.sqrt (b : ℝ) := by
      have hPR : (P : ℝ) = (b : ℝ) ^ 16 := by exact_mod_cast hP_eq
      rw [hPR, Real.log_pow]
      norm_num
      linarith
    have hr₀_ge : (b : ℝ) ^ 4 / 2 ≤ r₀ := by simpa using hr₀
    have hdiv_le : Real.log (P : ℝ) / r₀ ≤ (32 * Real.sqrt (b : ℝ)) / ((b : ℝ) ^ 4 / 2) := by
      calc
        Real.log (P : ℝ) / r₀ ≤ (32 * Real.sqrt (b : ℝ)) / r₀ :=
          div_le_div_of_nonneg_right hlogP_le (le_of_lt hr₀_pos)
        _ ≤ (32 * Real.sqrt (b : ℝ)) / ((b : ℝ) ^ 4 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hr₀_ge
    have h1024 : 1024 * Real.sqrt (b : ℝ) ≤ (b : ℝ) ^ 2 := by
      have hsq_le : (1024 * Real.sqrt (b : ℝ)) ^ 2 ≤ ((b : ℝ) ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hb_pos)]
        have hbR : (243 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have hb3 : (243 : ℝ) ^ 3 ≤ (b : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hbR 3
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    have hsq_quarter : (2 * (b : ℝ) * lam) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hlhs : (2 * (b : ℝ) * lam) ^ 2 = 4 * (b : ℝ) ^ 2 * (Real.log (P : ℝ) / r₀) := by
        rw [mul_pow, mul_pow, hlam_sq]
        ring
      rw [hlhs]
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (show 0 ≤ 4 * (b : ℝ) ^ 2 by positivity)
      have hsimp :
          4 * (b : ℝ) ^ 2 * ((32 * Real.sqrt (b : ℝ)) / ((b : ℝ) ^ 4 / 2)) =
            (256 * Real.sqrt (b : ℝ)) / (b : ℝ) ^ 2 := by
        field_simp [ne_of_gt hb_pos]
        ring
      rw [hsimp] at hmul
      have hq : (256 * Real.sqrt (b : ℝ)) / (b : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (pow_pos hb_pos 2)]
        linarith
      norm_num
      exact le_trans hmul hq
    exact (abs_le_of_sq_le_sq' hsq_quarter (by norm_num)).2
  have hmgf_sign : ∀ sgn : ℝ, |sgn| = 1 →
      (FinLaw.pi μ).expect (fun β => Real.exp (sgn * lam * ∑ i : ι, Y i (β i))) ≤
        (P : ℝ) ^ 12 := by
    intro sgn hsgn
    have hprod_fn :
        (fun β : ∀ i, α i => Real.exp (sgn * lam * ∑ i : ι, Y i (β i))) =
          fun β => ∏ i : ι, Real.exp (sgn * lam * Y i (β i)) := by
      ext β
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hprod_fn, FinLaw.pi_expect_prod μ (fun i x => Real.exp (sgn * lam * Y i x))]
    have hblock : ∀ i : ι,
        (μ i).expect (fun x => Real.exp (sgn * lam * Y i x)) ≤
          Real.exp (2 * lam ^ 2 * (μ i).expect (fun x => (Y i x) ^ 2)) := by
      intro i
      have hpt : ∀ x : α i,
          Real.exp (sgn * lam * Y i x) ≤
            1 + sgn * lam * Y i x + 2 * lam ^ 2 * (Y i x) ^ 2 := by
        intro x
        have hz : sgn * lam * Y i x ≤ 1 / 2 := by
          have habs : |sgn * lam * Y i x| ≤ 1 / 2 := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hlam_pos]
            calc
              lam * |Y i x| ≤ lam * (2 * (b : ℝ)) :=
                mul_le_mul_of_nonneg_left (hbdd i x) (le_of_lt hlam_pos)
              _ = 2 * (b : ℝ) * lam := by ring
              _ ≤ 1 / 2 := hstep_small
          exact le_trans (le_abs_self _) habs
        have hq := exp_le_one_add_add_two_mul_sq hz
        have hsq_sgn : (sgn * lam * Y i x) ^ 2 = lam ^ 2 * (Y i x) ^ 2 := by
          calc
            (sgn * lam * Y i x) ^ 2 = sgn ^ 2 * (lam ^ 2 * (Y i x) ^ 2) := by ring
            _ = 1 * (lam ^ 2 * (Y i x) ^ 2) := by rw [← sq_abs sgn, hsgn]; norm_num
            _ = lam ^ 2 * (Y i x) ^ 2 := one_mul _
        linarith
      calc
        (μ i).expect (fun x => Real.exp (sgn * lam * Y i x))
            ≤ (μ i).expect (fun x => 1 + sgn * lam * Y i x + 2 * lam ^ 2 * (Y i x) ^ 2) :=
              (μ i).expect_mono hpt
        _ = 1 + sgn * lam * (μ i).expect (Y i) +
              2 * lam ^ 2 * (μ i).expect (fun x => (Y i x) ^ 2) := by
              rw [FinLaw.expect_add, FinLaw.expect_add, FinLaw.expect_const,
                FinLaw.expect_mul_const, FinLaw.expect_mul_const]
        _ = 1 + 2 * lam ^ 2 * (μ i).expect (fun x => (Y i x) ^ 2) := by
              rw [hmean i, mul_zero, add_zero]
        _ ≤ Real.exp (2 * lam ^ 2 * (μ i).expect (fun x => (Y i x) ^ 2)) := by
              linarith [Real.add_one_le_exp (2 * lam ^ 2 * (μ i).expect (fun x => (Y i x) ^ 2))]
    calc
      ∏ i : ι, (μ i).expect (fun x => Real.exp (sgn * lam * Y i x))
          ≤ ∏ i : ι, Real.exp (2 * lam ^ 2 * (μ i).expect (fun x => (Y i x) ^ 2)) :=
            Finset.prod_le_prod₀
              (fun i _ => (μ i).expect_nonneg fun _ => le_of_lt (Real.exp_pos _))
              (fun i _ => hblock i)
      _ = Real.exp (2 * lam ^ 2 * ∑ i : ι, (μ i).expect (fun x => (Y i x) ^ 2)) := by
            rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (2 * lam ^ 2 * (6 * r₀)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar (by positivity))
      _ = (P : ℝ) ^ 12 := by
            have hexp12 : 2 * lam ^ 2 * (6 * r₀) = (12 : ℕ) * Real.log (P : ℝ) := by
              rw [hlam_sq]
              push_cast
              field_simp [ne_of_gt hr₀_pos]
              ring
            rw [hexp12, Real.exp_nat_mul, Real.exp_log hP_pos]
  set T : ℝ := 40 * Real.sqrt (r₀ * Real.log (P : ℝ))
  have hexpT : Real.exp (lam * T) = (P : ℝ) ^ 40 := by
    have hlamT : lam * T = (40 : ℕ) * Real.log (P : ℝ) := by
      dsimp [lam, T]
      have hrew :
          Real.sqrt (Real.log (P : ℝ) / r₀) * (40 * Real.sqrt (r₀ * Real.log (P : ℝ))) =
            40 * (Real.sqrt (Real.log (P : ℝ) / r₀) * Real.sqrt (r₀ * Real.log (P : ℝ))) := by
        ring
      rw [hrew, ← Real.sqrt_mul (le_of_lt (div_pos hlogP_pos hr₀_pos))]
      have hmul_in : (Real.log (P : ℝ) / r₀) * (r₀ * Real.log (P : ℝ)) =
          (Real.log (P : ℝ)) ^ 2 := by
        field_simp [ne_of_gt hr₀_pos]
      rw [hmul_in, Real.sqrt_sq (le_of_lt hlogP_pos)]
    rw [hlamT, Real.exp_nat_mul, Real.exp_log hP_pos]
  have hprob_markov :
      (FinLaw.pi μ).prob (fun β => ¬ (|∑ i : ι, Y i (β i)| ≤ T)) * (P : ℝ) ^ 40 ≤
        2 * (P : ℝ) ^ 12 := by
    have hpt_le := (FinLaw.pi μ).prob_le_of_pointwise
      (fun β => ¬ (|∑ i : ι, Y i (β i)| ≤ T))
      (g := fun β =>
        (Real.exp (1 * lam * ∑ i : ι, Y i (β i)) +
          Real.exp ((-1) * lam * ∑ i : ι, Y i (β i))) / (P : ℝ) ^ 40)
      (fun β => by positivity)
      (fun β hbad => by
        set S : ℝ := ∑ i : ι, Y i (β i)
        have hP40_pos : 0 < (P : ℝ) ^ 40 := pow_pos hP_pos 40
        rw [one_le_div hP40_pos, ← hexpT]
        have hlt : T < |S| := lt_of_not_ge hbad
        have hexp_le : Real.exp (lam * T) ≤ Real.exp (lam * |S|) :=
          Real.exp_le_exp.mpr (le_of_lt (mul_lt_mul_of_pos_left hlt hlam_pos))
        rcases le_total 0 S with hS | hS
        · rw [abs_of_nonneg hS] at hexp_le
          have hpos_neg := Real.exp_pos ((-1) * lam * S)
          have h1 : 1 * lam * S = lam * S := by ring
          rw [h1]
          linarith
        · rw [abs_of_nonpos hS] at hexp_le
          have hpos_pos := Real.exp_pos (1 * lam * S)
          have h1 : (-1) * lam * S = lam * (-S) := by ring
          rw [h1]
          linarith)
    have hP40_pos : 0 < (P : ℝ) ^ 40 := pow_pos hP_pos 40
    have hmul := mul_le_mul_of_nonneg_right hpt_le (le_of_lt hP40_pos)
    have hrhs_eq :
        (FinLaw.pi μ).expect
            (fun β =>
              (Real.exp (1 * lam * ∑ i : ι, Y i (β i)) +
                Real.exp ((-1) * lam * ∑ i : ι, Y i (β i))) / (P : ℝ) ^ 40) *
            (P : ℝ) ^ 40 =
          (FinLaw.pi μ).expect (fun β => Real.exp (1 * lam * ∑ i : ι, Y i (β i))) +
            (FinLaw.pi μ).expect (fun β => Real.exp ((-1) * lam * ∑ i : ι, Y i (β i))) := by
      rw [← FinLaw.expect_add]
      unfold FinLaw.expect
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      field_simp [ne_of_gt hP40_pos]
    rw [hrhs_eq] at hmul
    have hpos_mgf := hmgf_sign 1 (by norm_num)
    have hneg_mgf := hmgf_sign (-1) (by norm_num)
    linarith
  have hP40_pos : 0 < (P : ℝ) ^ 40 := pow_pos hP_pos 40
  rw [← le_div_iff₀ hP40_pos] at hprob_markov
  refine le_trans hprob_markov ?_
  have hdiv_eq : (2 * (P : ℝ) ^ 12) / (P : ℝ) ^ 40 = 2 / (P : ℝ) ^ 28 := by
    field_simp [ne_of_gt hP_pos]
  rw [hdiv_eq]

/-! ### 5. Inductive Multiscale Block Package (`k = 0, 1, 2, ...`) -/

/-- Candidate unconditioned refinement law `ν_{k+1}` on `Ω_{k+1}` formed from `L_k^3` independent
copies of `μ_k` and independent uniform fine digits `Fin (L_k^9)`. -/
noncomputable def candidateRefinedLaw (k : ℕ) (μ : FinLaw (BlockConfig k)) :
    FinLaw (BlockConfig (k + 1)) :=
  ((FinLaw.pi (fun _ : Fin (gridRes k) => μ)).prod
    (FinLaw.pi (fun _ : BlockIdx (k + 1) => FinLaw.uniform (Fin (refineFactor k))))).mapEquiv
    (refineConfigEquiv k)

lemma candidateRefinedLaw_pmf_pos_iff (k : ℕ) (μ : FinLaw (BlockConfig k))
    (ω' : BlockConfig (k + 1)) :
    0 < (candidateRefinedLaw k μ).pmf ω' ↔
      ∀ t : Fin (gridRes k), 0 < μ.pmf (unrefineBlocks k ω' t) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (refineFactor k)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  change
    0 < (∏ t : Fin (gridRes k), μ.pmf (((refineConfigEquiv k).symm ω').1 t)) *
        (∏ _j : BlockIdx (k + 1), (1 / (Fintype.card (Fin (refineFactor k)) : ℝ))) ↔
      ∀ t : Fin (gridRes k), 0 < μ.pmf (((refineConfigEquiv k).symm ω').1 t)
  have hfine_pos :
      0 < ∏ _j : BlockIdx (k + 1), (1 / (Fintype.card (Fin (refineFactor k)) : ℝ)) :=
    Finset.prod_pos fun _ _ => div_pos one_pos hcard_pos
  rw [mul_pos_iff_of_pos_right hfine_pos]
  constructor
  · intro hprod t
    by_contra hle
    push Not at hle
    have h0 : μ.pmf (((refineConfigEquiv k).symm ω').1 t) = 0 :=
      le_antisymm hle (μ.nonneg _)
    have hprod0 :
        ∏ t' : Fin (gridRes k), μ.pmf (((refineConfigEquiv k).symm ω').1 t') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) h0
    linarith
  · intro hall
    exact Finset.prod_pos fun t _ => hall t

lemma one_lt_pow_four_of_ge_two {x : ℝ} (hx : 2 ≤ x) : 1 < x ^ 4 ∧ x ≤ x ^ 4 := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have h3 : (2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  exact ⟨by linarith, by nlinarith [show x ^ 4 = x * x ^ 3 by ring]⟩

/-- Inductive invariants carried by the multiscale distribution `μ_k` on `Ω_k`. -/
structure BlockPackage (k : ℕ) where
  law : FinLaw (BlockConfig k)
  /-- **Invariant I:** Exact single-row uniformity on `Fin (L_k^3)`. -/
  row_uniform :
    ∀ (j : BlockIdx k) (g : Fin (gridRes k) → ℝ),
      law.expect (fun ω => g (ω j)) = gridMean g
  /-- **Invariant II:** `(2 - L_k⁻¹)` centered second-moment control. -/
  second_moment :
    ∀ g : BlockIdx k → Fin (gridRes k) → ℝ,
      (∀ j : BlockIdx k, gridMean (g j) = 0) →
        law.expect (fun ω => (∑ j : BlockIdx k, g j (ω j)) ^ 2) ≤
          (2 - (scaleL k : ℝ)⁻¹) * ∑ j : BlockIdx k, gridMean (fun m => (g j m) ^ 2)
  /-- **Invariant III:** Ancestral sub-block discrepancy decomposition for all bands `1 ≤ m < k`. -/
  ancestral_good :
    ∀ (ω : BlockConfig k), 0 < law.pmf ω →
      ∀ (m : ℕ), 1 ≤ m → m + 1 ≤ k →
        ∀ (q : ℤ)
          (hq_lo : -(scaleL k : ℤ) ≤ 2 * q * (scaleL (m + 1) : ℤ) - (scaleL (m + 1) : ℤ))
          (hq_hi : 2 * q * (scaleL (m + 1) : ℤ) + (scaleL (m + 1) : ℤ) ≤ (scaleL k : ℤ)),
          ∃ (ω_good : BlockConfig (m + 1)) (Δ : ℝ),
            GoodBand m ω_good ∧
            ∀ j : BlockIdx (m + 1),
              ∃ (ε : ℝ) (z : ℤ),
                0 ≤ ε ∧
                ε ≤ 1 / (gridRes (m + 1) : ℝ) - 1 / (gridRes k : ℝ) ∧
                gridShift (gridRes k)
                  (ω ⟨2 * q * (scaleL (m + 1) : ℤ) + j.1, by
                    have hj := j.2
                    simp only [blockFinset, Finset.mem_Ico] at hj ⊢
                    omega⟩) =
                  gridShift (gridRes (m + 1)) (ω_good j) + Δ + ε + (z : ℝ)

/-- Extended package for `k ≥ 1` adding **Invariant IV** (domination by shifted `μ_{k-1}` refinement). -/
structure BlockPackagePair (k : ℕ) where
  prev : BlockPackage k
  curr : BlockPackage (k + 1)
  /-- **Invariant IV:** Pointwise domination of `μ_{k+1}` by the shift-averaged refinement of `μ_k`. -/
  dom_shifted_refined :
    ∀ ω : BlockConfig (k + 1),
      curr.law.pmf ω ≤
        (1 - 1 / ((scaleL (k + 1) : ℝ) ^ 4))⁻¹ *
          (avgShiftLaw (k + 1) (candidateRefinedLaw k prev.law)).pmf ω

/-- Uniform distribution on `Ω_k` satisfies `BlockPackage k` for `k ≤ 1` (`k = 0` and `k = 1`). -/
noncomputable def uniformBlockPackage (k : ℕ) (hk : k ≤ 1) : BlockPackage k where
  law := FinLaw.pi (fun _ : BlockIdx k => FinLaw.uniform (Fin (gridRes k)))
  row_uniform := fun j g => by
    rw [FinLaw.pi_expect_coord, FinLaw.uniform_fin_expect]
  second_moment := fun g hg0 => by
    have hzero : ∀ j : BlockIdx k, (FinLaw.uniform (Fin (gridRes k))).expect (g j) = 0 :=
      fun j => by rw [FinLaw.uniform_fin_expect, hg0 j]
    rw [FinLaw.pi_secondMoment_zeroMean _ g hzero]
    simp_rw [FinLaw.uniform_fin_expect]
    have hsum_nn : 0 ≤ ∑ j : BlockIdx k, gridMean (fun m => (g j m) ^ 2) :=
      Finset.sum_nonneg fun j _ => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Nat.cast_nonneg _)
    have hfactor : (1 : ℝ) ≤ 2 - (scaleL k : ℝ)⁻¹ := by
      have hL1 : (1 : ℝ) ≤ (scaleL k : ℝ) := by
        have := scaleL_ge_243 k
        exact_mod_cast (show 1 ≤ scaleL k by omega)
      have hinv : (scaleL k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      linarith
    calc
      (∑ j : BlockIdx k, gridMean (fun m => (g j m) ^ 2))
          = 1 * ∑ j : BlockIdx k, gridMean (fun m => (g j m) ^ 2) := (one_mul _).symm
      _ ≤ (2 - (scaleL k : ℝ)⁻¹) * ∑ j : BlockIdx k, gridMean (fun m => (g j m) ^ 2) :=
            mul_le_mul_of_nonneg_right hfactor hsum_nn
  ancestral_good := fun _ _ m hm1 hmk => by omega

/-- Base pair `(μ_0, μ_1)` (`k = 0`) with exact uniform laws on `Ω_0` and `Ω_1`. -/
noncomputable def baseBlockPackagePair : BlockPackagePair 0 where
  prev := uniformBlockPackage 0 (by norm_num)
  curr := uniformBlockPackage 1 (by norm_num)
  dom_shifted_refined := fun ω => by
    have hpmf_eq :
        (avgShiftLaw 1 (candidateRefinedLaw 0 (uniformBlockPackage 0 (by norm_num)).law)).pmf ω =
          (uniformBlockPackage 1 (by norm_num)).law.pmf ω := by
      have hall_const :
          ∀ ω' : BlockConfig 1,
            (candidateRefinedLaw 0 (uniformBlockPackage 0 (by norm_num)).law).pmf ω' =
              1 / (Fintype.card (BlockConfig 1) : ℝ) := by
        intro ω'
        refine (candidateRefinedLaw 0 (uniformBlockPackage 0 (by norm_num)).law).pmf_eq_one_div_card_of_const
          (fun x y => ?_) ω'
        simp only [candidateRefinedLaw, uniformBlockPackage, FinLaw.mapEquiv, FinLaw.prod,
          FinLaw.pi, FinLaw.uniform]
      have hunif1 :
          (uniformBlockPackage 1 (by norm_num)).law.pmf ω =
            1 / (Fintype.card (BlockConfig 1) : ℝ) := by
        refine (uniformBlockPackage 1 (by norm_num)).law.pmf_eq_one_div_card_of_const
          (fun x y => ?_) ω
        unfold uniformBlockPackage FinLaw.pi FinLaw.uniform
        dsimp
      unfold avgShiftLaw
      dsimp
      simp_rw [hall_const, hunif1]
      have hM_pos : (0 : ℝ) < (gridRes 1 : ℝ) := by exact_mod_cast (gridRes_pos 1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (ne_of_gt hM_pos)]
    rw [hpmf_eq]
    have hL1_ge : (243 : ℝ) ≤ (scaleL 1 : ℝ) := by exact_mod_cast (scaleL_ge_243 1)
    have hden_pos : 0 < 1 - 1 / ((scaleL 1 : ℝ) ^ 4) := by
      have hgt1 : (1 : ℝ) < (scaleL 1 : ℝ) ^ 4 :=
        (one_lt_pow_four_of_ge_two (by linarith)).1
      have hlt1 : 1 / ((scaleL 1 : ℝ) ^ 4) < 1 := (div_lt_one (by positivity)).mpr hgt1
      linarith
    have hden_le1 : 1 - 1 / ((scaleL 1 : ℝ) ^ 4) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((scaleL 1 : ℝ) ^ 4) := by positivity
      linarith
    have hinv_ge1 : (1 : ℝ) ≤ (1 - 1 / ((scaleL 1 : ℝ) ^ 4))⁻¹ :=
      one_le_inv_iff₀.mpr ⟨hden_pos, hden_le1⟩
    calc
      (uniformBlockPackage 1 (by norm_num)).law.pmf ω
          = 1 * (uniformBlockPackage 1 (by norm_num)).law.pmf ω := (one_mul _).symm
      _ ≤ (1 - 1 / ((scaleL 1 : ℝ) ^ 4))⁻¹ * (uniformBlockPackage 1 (by norm_num)).law.pmf ω :=
            mul_le_mul_of_nonneg_right hinv_ge1
              ((uniformBlockPackage 1 (by norm_num)).law.nonneg ω)

/-- Candidate refinement `ν_{n+1}` preserves the `(2 - L_n⁻¹)` second-moment invariant. -/
lemma candidateRefinedLaw_secondMoment_le (n : ℕ) (pkg : BlockPackage n)
    (g : BlockIdx (n + 1) → Fin (gridRes (n + 1)) → ℝ)
    (hg0 : ∀ j : BlockIdx (n + 1), gridMean (g j) = 0) :
    (candidateRefinedLaw n pkg.law).expect
        (fun ω' => (∑ j' : BlockIdx (n + 1), g j' (ω' j')) ^ 2) ≤
      (2 - (scaleL n : ℝ)⁻¹) *
        ∑ j' : BlockIdx (n + 1), gridMean (fun x => (g j' x) ^ 2) := by
  unfold candidateRefinedLaw
  rw [FinLaw.mapEquiv_expect]
  let νdigit_sub : FinLaw (BlockIdx n → Fin (refineFactor n)) :=
    FinLaw.pi (fun _ : BlockIdx n => FinLaw.uniform (Fin (refineFactor n)))
  let μsub : FinLaw (BlockConfig n × (BlockIdx n → Fin (refineFactor n))) :=
    pkg.law.prod νdigit_sub
  let prodSubEquiv :
      (Fin (gridRes n) → (BlockConfig n × (BlockIdx n → Fin (refineFactor n)))) ≃
        ((Fin (gridRes n) → BlockConfig n) × (BlockIdx (n + 1) → Fin (refineFactor n))) :=
    { toFun := fun f =>
        (fun t => (f t).1,
         fun j' =>
           let tj := (subBlockEquiv n).symm j'
           (f tj.1).2 tj.2)
      invFun := fun p t => (p.1 t, fun j => p.2 (subBlockEquiv n (t, j)))
      left_inv := fun f => by ext t j <;> simp
      right_inv := fun p => by
        rcases p with ⟨β, δ⟩
        ext t j
        · rfl
        · dsimp
          simp }
  have hlaw_eq :
      ∀ F : ((Fin (gridRes n) → BlockConfig n) × (BlockIdx (n + 1) → Fin (refineFactor n))) → ℝ,
        ((FinLaw.pi (fun _ : Fin (gridRes n) => pkg.law)).prod
          (FinLaw.pi (fun _ : BlockIdx (n + 1) => FinLaw.uniform (Fin (refineFactor n))))).expect F =
        (FinLaw.pi (fun _ : Fin (gridRes n) => μsub)).expect (fun f => F (prodSubEquiv f)) := by
    intro F
    unfold FinLaw.expect
    rw [← Equiv.sum_comp prodSubEquiv]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1
    change
      (∏ t : Fin (gridRes n), pkg.law.pmf (f t).1) *
          (∏ j' : BlockIdx (n + 1),
            (FinLaw.uniform (Fin (refineFactor n))).pmf
              ((f ((subBlockEquiv n).symm j').1).2 ((subBlockEquiv n).symm j').2)) =
        ∏ t : Fin (gridRes n),
          (pkg.law.pmf (f t).1 *
            ∏ j : BlockIdx n, (FinLaw.uniform (Fin (refineFactor n))).pmf ((f t).2 j))
    rw [Finset.prod_mul_distrib]
    congr 1
    have hprod_equiv :
        (∏ j' : BlockIdx (n + 1), (FinLaw.uniform (Fin (refineFactor n))).pmf
          ((f ((subBlockEquiv n).symm j').1).2 ((subBlockEquiv n).symm j').2)) =
        ∏ p : Fin (gridRes n) × BlockIdx n,
          (FinLaw.uniform (Fin (refineFactor n))).pmf ((f p.1).2 p.2) := by
      rw [← Equiv.prod_comp (subBlockEquiv n)]
      simp
    rw [hprod_equiv, Fintype.prod_prod_type]
  rw [hlaw_eq]
  have hC1 : (1 : ℝ) ≤ 2 - (scaleL n : ℝ)⁻¹ := by
    have hL1 : (1 : ℝ) ≤ (scaleL n : ℝ) := by
      have := scaleL_ge_243 n
      exact_mod_cast (show 1 ≤ scaleL n by omega)
    linarith [inv_le_one_of_one_le₀ hL1]
  let gsub : Fin (gridRes n) → BlockIdx n → Fin (gridRes (n + 1)) → ℝ :=
    fun t j => g (subBlockEquiv n (t, j))
  let Y : Fin (gridRes n) → (BlockConfig n × (BlockIdx n → Fin (refineFactor n))) → ℝ :=
    fun t q => ∑ j : BlockIdx n, gsub t j (digitEquiv n (q.1 j, q.2 j))
  have hsum_split : ∀ f : Fin (gridRes n) → (BlockConfig n × (BlockIdx n → Fin (refineFactor n))),
      (∑ j' : BlockIdx (n + 1), g j' (refineConfigEquiv n (prodSubEquiv f) j')) =
        ∑ t : Fin (gridRes n), Y t (f t) := by
    intro f
    rw [← Equiv.sum_comp (subBlockEquiv n), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [Y, gsub, refineConfigEquiv, prodSubEquiv]
    simp
  simp_rw [hsum_split]
  have hblock := fun t : Fin (gridRes n) =>
    equivRefine_secondMoment_le (fun _ : BlockIdx n => digitEquiv n) pkg.law
      pkg.row_uniform hC1 pkg.second_moment (gsub t) (fun j => hg0 _)
  rw [FinLaw.pi_secondMoment_zeroMean _ Y (fun t => (hblock t).1)]
  calc
    (∑ t : Fin (gridRes n), μsub.expect (fun q => (Y t q) ^ 2))
        ≤ ∑ t : Fin (gridRes n),
            (2 - (scaleL n : ℝ)⁻¹) * ∑ j : BlockIdx n, gridMean (fun x => (gsub t j x) ^ 2) :=
          Finset.sum_le_sum fun t _ => (hblock t).2
    _ = (2 - (scaleL n : ℝ)⁻¹) *
          ∑ j' : BlockIdx (n + 1), gridMean (fun x => (g j' x) ^ 2) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← Equiv.sum_comp (subBlockEquiv n), Fintype.sum_prod_type]

/-- Single net-query tail bound `≤ 2 / P^28` under the two-step shifted domination law `νdom`. -/
lemma dominatedRefinedLaw_singleQuery_prob_le (k : ℕ) (pair : BlockPackagePair k)
    (ix : Fin ((scaleL (k + 1 + 1)) ^ 6))
    (iy : Fin (6 * (scaleL (k + 1 + 1)) ^ 7 + 1))
    (ir : Fin ((scaleL (k + 1 + 1) + 3) * (scaleL (k + 1 + 1)) ^ 6)) :
    (candidateRefinedLaw (k + 1)
      (avgShiftLaw (k + 1) (candidateRefinedLaw k pair.prev.law))).prob
      (fun ω' =>
        ¬ (|∑ j' : BlockIdx (k + 1 + 1), bandRowCentered (k + 1) ix iy ir j' (ω' j')| ≤
            40 * Real.sqrt
              (netR (scaleL (k + 1)) (scaleL (k + 1 + 1)) ir *
                Real.log (scaleL (k + 1 + 1) : ℝ)))) ≤
      2 / ((scaleL (k + 1 + 1) : ℝ) ^ 28) := by
  let b : ℕ := scaleL k
  let L : ℕ := scaleL (k + 1)
  let P : ℕ := scaleL (k + 1 + 1)
  have hb_ge : 243 ≤ b := scaleL_ge_243 k
  have hL_ge : 243 ≤ L := scaleL_ge_243 (k + 1)
  have hP_eq_b16 : P = b ^ 16 := by
    dsimp [P, L, b]
    rw [scaleL_succ, scaleL_succ]
    ring
  let μdom_block := avgShiftLaw (k + 1) (candidateRefinedLaw k pair.prev.law)
  let νdom := candidateRefinedLaw (k + 1) μdom_block
  let r₀ : ℝ := netR L P ir
  let T : ℝ := 40 * Real.sqrt (r₀ * Real.log (P : ℝ))
  let g : BlockIdx (k + 1 + 1) → Fin (gridRes (k + 1 + 1)) → ℝ :=
    fun j' m => bandRowCentered (k + 1) ix iy ir j' m
  let badFn : BlockConfig (k + 1 + 1) → ℝ :=
    indFn (fun ω' => ¬ (|∑ j' : BlockIdx (k + 1 + 1), g j' (ω' j')| ≤ T))
  change νdom.expect badFn ≤ 2 / ((P : ℝ) ^ 28)
  let FinePair : Type := Fin (refineFactor k) × Fin (refineFactor (k + 1))
  let BAtom : Type := BlockConfig k × (BlockIdx k → FinePair)
  let μAtom : FinLaw BAtom :=
    pair.prev.law.prod (FinLaw.pi (fun _ : BlockIdx k => FinLaw.uniform FinePair))
  let BIdx : Type := Fin (gridRes (k + 1)) × Fin (gridRes k)
  let μRaw : FinLaw (BIdx → BAtom) := FinLaw.pi (fun _ : BIdx => μAtom)
  let digitShiftEquiv (s : Fin (gridRes (k + 1))) :
      (Fin (gridRes k) × FinePair) ≃ Fin (gridRes (k + 1 + 1)) :=
    (Equiv.prodAssoc (Fin (gridRes k)) (Fin (refineFactor k)) (Fin (refineFactor (k + 1)))).symm.trans
      (((Equiv.prodCongr (digitEquiv k) (Equiv.refl _)).trans
        (Equiv.prodCongr (Equiv.addRight s) (Equiv.refl _))).trans
        (digitEquiv (k + 1)))
  let rowTwoStepEquiv : (BIdx × BlockIdx k) ≃ BlockIdx (k + 1 + 1) :=
    (Equiv.prodAssoc (Fin (gridRes (k + 1))) (Fin (gridRes k)) (BlockIdx k)).trans
      ((Equiv.prodCongr (Equiv.refl _) (subBlockEquiv k)).trans (subBlockEquiv (k + 1)))
  let assembleConfig (sVec : Fin (gridRes (k + 1)) → Fin (gridRes (k + 1)))
      (atoms : BIdx → BAtom) : BlockConfig (k + 1 + 1) :=
    fun j'' =>
      let p := rowTwoStepEquiv.symm j''
      digitShiftEquiv (sVec p.1.1) ((atoms p.1).1 p.2, (atoms p.1).2 p.2)
  have hνdom_unfold :
      νdom.expect badFn =
        (FinLaw.pi (fun _ : Fin (gridRes (k + 1)) =>
          FinLaw.uniform (Fin (gridRes (k + 1))))).expect
          (fun sVec => μRaw.expect (fun atoms => badFn (assembleConfig sVec atoms))) := by
    unfold νdom candidateRefinedLaw
    rw [FinLaw.mapEquiv_expect]
    let ν0 : FinLaw (BlockConfig (k + 1)) := candidateRefinedLaw k pair.prev.law
    have havg_pi :
        ∀ H : (Fin (gridRes (k + 1)) → BlockConfig (k + 1)) → ℝ,
          (FinLaw.pi (fun _ : Fin (gridRes (k + 1)) => μdom_block)).expect H =
            (FinLaw.pi (fun _ : Fin (gridRes (k + 1)) =>
              FinLaw.uniform (Fin (gridRes (k + 1))))).expect
              (fun sVec =>
                (FinLaw.pi (fun _ : Fin (gridRes (k + 1)) => ν0)).expect
                  (fun β => H (fun t j' => β t j' + sVec t))) := by
      intro H
      unfold FinLaw.pi FinLaw.expect μdom_block avgShiftLaw FinLaw.uniform
      dsimp
      simp_rw [div_eq_inv_mul (b := (gridRes (k + 1) : ℝ)), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, ← Finset.mul_sum]
      simp_rw [one_div]
      congr 1
      simp_rw [Fintype.prod_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sVec _ => ?_
      let eShift : (Fin (gridRes (k + 1)) → BlockConfig (k + 1)) ≃
          (Fin (gridRes (k + 1)) → BlockConfig (k + 1)) :=
        { toFun := fun β t j' => β t j' + sVec t
          invFun := fun β t j' => β t j' - sVec t
          left_inv := fun β => funext fun t => funext fun j' => add_sub_cancel_right _ _
          right_inv := fun β => funext fun t => funext fun j' => sub_add_cancel _ _ }
      rw [← Equiv.sum_comp eShift]
      refine Finset.sum_congr rfl fun β _ => ?_
      dsimp [eShift]
      simp only [add_sub_cancel_right]
      rfl
    rw [FinLaw.prod_expect, havg_pi]
    refine congrArg _ (funext fun sVec => ?_)
    rw [← FinLaw.prod_expect
      (FinLaw.pi (fun _ : Fin (gridRes (k + 1)) => ν0))
      (FinLaw.pi (fun _ : BlockIdx (k + 1 + 1) => FinLaw.uniform (Fin (refineFactor (k + 1)))))
      (fun p => badFn (refineConfigEquiv (k + 1) (fun t j' => p.1 t j' + sVec t, p.2)))]
    let rawEquiv :
        (BIdx → BAtom) ≃
          ((Fin (gridRes (k + 1)) →
            ((Fin (gridRes k) → BlockConfig k) ×
              (BlockIdx (k + 1) → Fin (refineFactor k)))) ×
            (BlockIdx (k + 1 + 1) → Fin (refineFactor (k + 1)))) :=
      { toFun := fun atoms =>
          (fun t =>
            (fun u => (atoms (t, u)).1,
             fun j' =>
               let uj := (subBlockEquiv k).symm j'
               ((atoms (t, uj.1)).2 uj.2).1),
           fun j'' =>
             let p := rowTwoStepEquiv.symm j''
             ((atoms p.1).2 p.2).2)
        invFun := fun q tu =>
          ((q.1 tu.1).1 tu.2,
           fun j =>
             ((q.1 tu.1).2 (subBlockEquiv k (tu.2, j)),
              q.2 (rowTwoStepEquiv (tu, j))))
        left_inv := fun atoms => by
          ext tu j
          · rfl
          · dsimp; simp
          · dsimp; simp
        right_inv := fun q => by
          rcases q with ⟨f1, f2⟩
          ext t u j
          · rfl
          · dsimp; simp
          · dsimp; simp }
    have hν0_map :
        ∀ Q : ((Fin (gridRes (k + 1)) → BlockConfig (k + 1)) ×
          (BlockIdx (k + 1 + 1) → Fin (refineFactor (k + 1)))) → ℝ,
          ((FinLaw.pi (fun _ : Fin (gridRes (k + 1)) => ν0)).prod
            (FinLaw.pi (fun _ : BlockIdx (k + 1 + 1) =>
              FinLaw.uniform (Fin (refineFactor (k + 1)))))).expect Q =
          μRaw.expect (fun atoms =>
            let q := rawEquiv atoms
            Q (fun t => refineConfigEquiv k (q.1 t), q.2)) := by
      intro Q
      let liftEquiv :
          ((Fin (gridRes (k + 1)) →
            ((Fin (gridRes k) → BlockConfig k) ×
              (BlockIdx (k + 1) → Fin (refineFactor k)))) ×
            (BlockIdx (k + 1 + 1) → Fin (refineFactor (k + 1)))) ≃
          ((Fin (gridRes (k + 1)) → BlockConfig (k + 1)) ×
            (BlockIdx (k + 1 + 1) → Fin (refineFactor (k + 1)))) :=
        Equiv.prodCongr (Equiv.piCongrRight fun _ => refineConfigEquiv k) (Equiv.refl _)
      unfold FinLaw.expect
      rw [← Equiv.sum_comp (rawEquiv.trans liftEquiv)]
      refine Finset.sum_congr rfl fun atoms _ => ?_
      congr 1
      dsimp only [ν0, μRaw, μAtom, liftEquiv, rawEquiv, FinePair]
      unfold candidateRefinedLaw FinLaw.prod FinLaw.pi FinLaw.mapEquiv FinLaw.uniform
      dsimp only
      simp only [Finset.prod_mul_distrib, Fintype.card_prod]
      rw [mul_assoc]
      congr 1
      · rw [Fintype.prod_prod_type (fun tu : BIdx => pair.prev.law.pmf (atoms tu).1)]
        refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun u _ => ?_
        simp
      · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hc1 :
            Fintype.card (BlockIdx k) * Fintype.card BIdx =
              Fintype.card (BlockIdx (k + 1 + 1)) := by
          rw [mul_comm, ← Fintype.card_prod]
          exact Fintype.card_congr rowTwoStepEquiv
        have hc2 :
            Fintype.card (BlockIdx (k + 1)) * gridRes (k + 1) =
              Fintype.card (BlockIdx (k + 1 + 1)) := by
          rw [mul_comm, ← Fintype.card_fin (gridRes (k + 1)), ← Fintype.card_prod]
          exact Fintype.card_congr (subBlockEquiv (k + 1))
        push_cast
        rw [← pow_mul, hc2, ← mul_pow, ← pow_mul, hc1, one_div_mul_one_div]
    rw [hν0_map]
    refine congrArg _ (funext fun atoms => congrArg badFn ?_)
    ext j''
    dsimp only [assembleConfig, refineConfigEquiv, rawEquiv, rowTwoStepEquiv, digitShiftEquiv]
    generalize (subBlockEquiv (k + 1)).symm j'' = tj'
    rcases tj' with ⟨t, j'⟩
    dsimp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, id]
    generalize (subBlockEquiv k).symm j' = uj
    rcases uj with ⟨u, j⟩
    rfl
  rw [hνdom_unfold]
  suffices hfixed_s :
      ∀ sVec : Fin (gridRes (k + 1)) → Fin (gridRes (k + 1)),
        μRaw.expect (fun atoms => badFn (assembleConfig sVec atoms)) ≤ 2 / ((P : ℝ) ^ 28) by
    calc
      (FinLaw.pi (fun _ : Fin (gridRes (k + 1)) =>
        FinLaw.uniform (Fin (gridRes (k + 1))))).expect
          (fun sVec => μRaw.expect (fun atoms => badFn (assembleConfig sVec atoms)))
          ≤ (FinLaw.pi (fun _ : Fin (gridRes (k + 1)) =>
            FinLaw.uniform (Fin (gridRes (k + 1))))).expect (fun _ => 2 / ((P : ℝ) ^ 28)) :=
            FinLaw.expect_mono _ hfixed_s
      _ = 2 / ((P : ℝ) ^ 28) := FinLaw.expect_const _ _
  intro sVec
  let gSub (tu : BIdx) (j : BlockIdx k) : Fin (gridRes (k + 1 + 1)) → ℝ :=
    g (rowTwoStepEquiv (tu, j))
  let Yblock (tu : BIdx) (atom : BAtom) : ℝ :=
    ∑ j : BlockIdx k, gSub tu j (digitShiftEquiv (sVec tu.1) (atom.1 j, atom.2 j))
  have hsum_atoms : ∀ atoms : BIdx → BAtom,
      (∑ j'' : BlockIdx (k + 1 + 1), g j'' (assembleConfig sVec atoms j'')) =
        ∑ tu : BIdx, Yblock tu (atoms tu) := by
    intro atoms
    rw [← Equiv.sum_comp rowTwoStepEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun tu _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [Yblock, gSub, assembleConfig]
    simp
  have hbad_eq :
      μRaw.expect (fun atoms => badFn (assembleConfig sVec atoms)) =
        μRaw.prob (fun atoms => ¬ (|∑ tu : BIdx, Yblock tu (atoms tu)| ≤ T)) := by
    unfold FinLaw.prob
    refine congrArg _ (funext fun atoms => ?_)
    dsimp only [badFn]
    unfold indFn
    dsimp only
    simp only [hsum_atoms]
    split_ifs <;> rfl
  rw [hbad_eq]
  have hCprev : (1 : ℝ) ≤ 2 - (b : ℝ)⁻¹ := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    linarith [inv_le_one_of_one_le₀ hb1]
  have hblock_moments : ∀ tu : BIdx,
      μAtom.expect (Yblock tu) = 0 ∧
      μAtom.expect (fun atom => (Yblock tu atom) ^ 2) ≤
        (2 - (b : ℝ)⁻¹) * ∑ j : BlockIdx k, gridMean (fun x => (gSub tu j x) ^ 2) :=
    fun tu =>
      equivRefine_secondMoment_le (fun _ : BlockIdx k => digitShiftEquiv (sVec tu.1))
        pair.prev.law pair.prev.row_uniform hCprev pair.prev.second_moment
        (gSub tu) (fun j => bandRowCentered_gridMean_eq_zero (k + 1) ix iy ir _)
  have hr₀_ge : ((b ^ 4 : ℕ) : ℝ) / 2 ≤ r₀ := by
    dsimp [r₀]
    unfold netR
    have hL_eq : L = b ^ 4 := scaleL_succ k
    rw [← hL_eq]
    have hL1 : ((L : ℝ) / 2) ≤ ((L - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ L by omega)]
      have hLR : (243 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
      linarith
    have hdiv : (0 : ℝ) ≤ (ir.1 : ℝ) / (((P ^ 6 : ℕ)) : ℝ) := by positivity
    linarith
  have hY_bdd : ∀ (tu : BIdx) (atom : BAtom), |Yblock tu atom| ≤ 2 * (b : ℝ) := by
    intro tu atom
    calc
      |∑ j : BlockIdx k, gSub tu j (digitShiftEquiv (sVec tu.1) (atom.1 j, atom.2 j))|
          ≤ ∑ j : BlockIdx k, |gSub tu j (digitShiftEquiv (sVec tu.1) (atom.1 j, atom.2 j))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : BlockIdx k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have habs := bandRowCentered_abs_le (k + 1) ix iy ir (rowTwoStepEquiv (tu, j))
              (digitShiftEquiv (sVec tu.1) (atom.1 j, atom.2 j))
            split_ifs at habs <;> linarith
      _ = 2 * (b : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_blockFinset]
            dsimp [b]
            ring
  have hvar_sum :
      (∑ tu : BIdx, μAtom.expect (fun atom => (Yblock tu atom) ^ 2)) ≤ 6 * r₀ := by
    calc
      (∑ tu : BIdx, μAtom.expect (fun atom => (Yblock tu atom) ^ 2))
          ≤ ∑ tu : BIdx,
              (2 - (b : ℝ)⁻¹) * ∑ j : BlockIdx k, gridMean (fun x => (gSub tu j x) ^ 2) :=
            Finset.sum_le_sum fun tu _ => (hblock_moments tu).2
      _ = (2 - (b : ℝ)⁻¹) *
            ∑ j'' : BlockIdx (k + 1 + 1), gridMean (fun x => (g j'' x) ^ 2) := by
            rw [← Finset.mul_sum]
            congr 1
            exact (Fintype.sum_prod_type
              (fun p : BIdx × BlockIdx k => gridMean fun x => (g (rowTwoStepEquiv p) x) ^ 2)).symm.trans
              (Equiv.sum_comp rowTwoStepEquiv (fun j'' => gridMean fun x => (g j'' x) ^ 2))
      _ ≤ 2 * (3 * r₀) := by
            have h2 : 2 - (b : ℝ)⁻¹ ≤ 2 := by
              have : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
              linarith
            have hsum3 := sum_bandRowCentered_gridMean_sq_le (k + 1) ix iy ir
            have hsum_nn :
                0 ≤ ∑ j'' : BlockIdx (k + 1 + 1), gridMean (fun x => (g j'' x) ^ 2) :=
              Finset.sum_nonneg fun _ _ => div_nonneg
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
            calc
              (2 - (b : ℝ)⁻¹) * ∑ j'' : BlockIdx (k + 1 + 1), gridMean (fun x => (g j'' x) ^ 2)
                  ≤ 2 * ∑ j'' : BlockIdx (k + 1 + 1), gridMean (fun x => (g j'' x) ^ 2) :=
                    mul_le_mul_of_nonneg_right h2 hsum_nn
              _ ≤ 2 * (3 * r₀) := mul_le_mul_of_nonneg_left hsum3 (by norm_num)
      _ = 6 * r₀ := by ring
  exact independent_blocks_tail_le (fun _ : BIdx => μAtom) Yblock hb_ge hP_eq_b16 hr₀_ge
    (fun tu => (hblock_moments tu).1) hY_bdd hvar_sum

/-- **Main Band Failure Bound (`ν(¬ GoodBand_{k+1}) ≤ P⁻⁴`):** Unpacks `Invariant IV` at scale
`k + 1` into `L_{k+1}^3 * L_k^3` independent `L_k`-blocks and applies
`dominatedRefinedLaw_singleQuery_prob_le` with union bound over the `≤ P^21` net queries. -/
theorem candidateRefinedLaw_badBand_prob_le (k : ℕ) (pair : BlockPackagePair k) :
    (candidateRefinedLaw (k + 1) pair.curr.law).prob
        (fun ω' => ¬ GoodBand (k + 1) ω') ≤
      1 / ((scaleL (k + 1 + 1) : ℝ) ^ 4) := by
  let L : ℕ := scaleL (k + 1)
  let P : ℕ := scaleL (k + 1 + 1)
  have hL_ge : 243 ≤ L := scaleL_ge_243 (k + 1)
  have hP_ge : 243 ≤ P := scaleL_ge_243 (k + 1 + 1)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (scaleL_pos (k + 1 + 1))
  let ν1 := candidateRefinedLaw (k + 1) pair.curr.law
  let μdom_block := avgShiftLaw (k + 1) (candidateRefinedLaw k pair.prev.law)
  let νdom := candidateRefinedLaw (k + 1) μdom_block
  have hfactor_le2 :
      ((1 - 1 / ((L : ℝ) ^ 4))⁻¹) ^ (gridRes (k + 1)) ≤ 2 := by
    have hLR : (243 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have hLR_pos : (0 : ℝ) < (L : ℝ) := by linarith
    have hL4_gt1 : (1 : ℝ) < (L : ℝ) ^ 4 := (one_lt_pow_four_of_ge_two (by linarith)).1
    have ha0 : (0 : ℝ) ≤ 1 / ((L : ℝ) ^ 4) := by positivity
    have ha1 : 1 / ((L : ℝ) ^ 4) ≤ 1 := (div_le_one (by positivity)).mpr (le_of_lt hL4_gt1)
    have hbern := one_sub_nat_mul_le_pow ha0 ha1 (gridRes (k + 1))
    have hmul_eq : (gridRes (k + 1) : ℝ) * (1 / ((L : ℝ) ^ 4)) = 1 / (L : ℝ) := by
      have hg : (gridRes (k + 1) : ℝ) = (L : ℝ) ^ 3 := by unfold gridRes; push_cast; rfl
      rw [hg]
      field_simp [ne_of_gt hLR_pos]
    rw [hmul_eq] at hbern
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (L : ℝ) := by
      have : 1 / (L : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 1 / ((L : ℝ) ^ 4)) ^ (gridRes (k + 1)) :=
      le_trans hhalf hbern
    rw [inv_pow]
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hpow_ge)
  have hpmf_dom : ∀ ω' : BlockConfig (k + 1 + 1), ν1.pmf ω' ≤ 2 * νdom.pmf ω' := by
    intro ω'
    unfold ν1 νdom candidateRefinedLaw FinLaw.mapEquiv FinLaw.prod FinLaw.pi
    dsimp
    have hprod_le :
        (∏ t : Fin (gridRes (k + 1)),
            pair.curr.law.pmf (((refineConfigEquiv (k + 1)).symm ω').1 t)) ≤
          ∏ t : Fin (gridRes (k + 1)),
            ((1 - 1 / ((L : ℝ) ^ 4))⁻¹ *
              μdom_block.pmf (((refineConfigEquiv (k + 1)).symm ω').1 t)) :=
      Finset.prod_le_prod₀ (fun t _ => pair.curr.law.nonneg _)
        (fun t _ => pair.dom_shifted_refined _)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
    have hfine_nn :
        0 ≤ ∏ j' : BlockIdx (k + 1 + 1),
          (FinLaw.uniform (Fin (refineFactor (k + 1)))).pmf
            (((refineConfigEquiv (k + 1)).symm ω').2 j') :=
      Finset.prod_nonneg fun _ _ => (FinLaw.uniform _).nonneg _
    have h1 := mul_le_mul_of_nonneg_right hprod_le hfine_nn
    have hdom_nn :
        0 ≤ (∏ x : Fin (gridRes (k + 1)),
          μdom_block.pmf (((refineConfigEquiv (k + 1)).symm ω').1 x)) *
          ∏ j' : BlockIdx (k + 1 + 1),
          (FinLaw.uniform (Fin (refineFactor (k + 1)))).pmf
            (((refineConfigEquiv (k + 1)).symm ω').2 j') :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => μdom_block.nonneg _) hfine_nn
    calc
      (∏ t : Fin (gridRes (k + 1)),
          pair.curr.law.pmf (((refineConfigEquiv (k + 1)).symm ω').1 t)) *
        ∏ j' : BlockIdx (k + 1 + 1),
          (FinLaw.uniform (Fin (refineFactor (k + 1)))).pmf
            (((refineConfigEquiv (k + 1)).symm ω').2 j')
          ≤ ((1 - 1 / ((L : ℝ) ^ 4))⁻¹ ^ gridRes (k + 1)) *
              ((∏ x : Fin (gridRes (k + 1)),
                μdom_block.pmf (((refineConfigEquiv (k + 1)).symm ω').1 x)) *
                ∏ j' : BlockIdx (k + 1 + 1),
                (FinLaw.uniform (Fin (refineFactor (k + 1)))).pmf
                  (((refineConfigEquiv (k + 1)).symm ω').2 j')) := by linarith
      _ ≤ 2 *
            ((∏ x : Fin (gridRes (k + 1)),
              μdom_block.pmf (((refineConfigEquiv (k + 1)).symm ω').1 x)) *
              ∏ j' : BlockIdx (k + 1 + 1),
              (FinLaw.uniform (Fin (refineFactor (k + 1)))).pmf
                (((refineConfigEquiv (k + 1)).symm ω').2 j')) :=
            mul_le_mul_of_nonneg_right hfactor_le2 hdom_nn
  have hν1_le_2νdom :
      ν1.prob (fun ω' => ¬ GoodBand (k + 1) ω') ≤
        2 * νdom.prob (fun ω' => ¬ GoodBand (k + 1) ω') :=
    FinLaw.prob_dom_le ν1 νdom hpmf_dom _
  let QueryIdx : Type := Fin (P ^ 6) × Fin (6 * P ^ 7 + 1) × Fin ((P + 3) * P ^ 6)
  let badQuery (q : QueryIdx) (ω' : BlockConfig (k + 1 + 1)) : Prop :=
    ¬ (|∑ j' : BlockIdx (k + 1 + 1), bandRowCentered (k + 1) q.1 q.2.1 q.2.2 j' (ω' j')| ≤
        40 * Real.sqrt (netR L P q.2.2 * Real.log (P : ℝ)))
  have hνdom_union :
      νdom.prob (fun ω' => ¬ GoodBand (k + 1) ω') ≤
        ((P ^ 6 : ℕ) : ℝ) * ((6 * P ^ 7 + 1 : ℕ) : ℝ) * (((P + 3) * P ^ 6 : ℕ) : ℝ) *
          (2 / ((P : ℝ) ^ 28)) := by
    have hcov :
        ∀ ω' : BlockConfig (k + 1 + 1), ¬ GoodBand (k + 1) ω' → ∃ q : QueryIdx, badQuery q ω' := by
      intro ω' hnot
      by_contra hall
      push Not at hall
      exact hnot fun ix iy ir => by
        have hq := hall (ix, iy, ir)
        dsimp [badQuery] at hq
        exact of_not_not hq
    calc
      νdom.prob (fun ω' => ¬ GoodBand (k + 1) ω')
          ≤ ∑ q : QueryIdx, νdom.prob (badQuery q) :=
            νdom.prob_union_fintype _ badQuery hcov
      _ ≤ ∑ _q : QueryIdx, (2 / ((P : ℝ) ^ 28)) :=
            Finset.sum_le_sum fun q _ =>
              dominatedRefinedLaw_singleQuery_prob_le k pair q.1 q.2.1 q.2.2
      _ = ((P ^ 6 : ℕ) : ℝ) * ((6 * P ^ 7 + 1 : ℕ) : ℝ) * (((P + 3) * P ^ 6 : ℕ) : ℝ) *
            (2 / ((P : ℝ) ^ 28)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp only [QueryIdx, Fintype.card_prod, Fintype.card_fin]
            push_cast
            ring
  have hnet_card_le :
      ((P ^ 6 : ℕ) : ℝ) * ((6 * P ^ 7 + 1 : ℕ) : ℝ) * (((P + 3) * P ^ 6 : ℕ) : ℝ) ≤
        (P : ℝ) ^ 21 := by
    have hPR : (243 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge
    have h1 : ((P ^ 6 : ℕ) : ℝ) = (P : ℝ) ^ 6 := by push_cast; rfl
    have h2 : ((6 * P ^ 7 + 1 : ℕ) : ℝ) ≤ 7 * (P : ℝ) ^ 7 := by
      push_cast
      have : (1 : ℝ) ≤ (P : ℝ) ^ 7 := one_le_pow₀ (by linarith)
      linarith
    have h3 : (((P + 3) * P ^ 6 : ℕ) : ℝ) ≤ 2 * (P : ℝ) ^ 7 := by
      push_cast
      have : (P : ℝ) + 3 ≤ 2 * (P : ℝ) := by linarith
      have hP6 : 0 < (P : ℝ) ^ 6 := pow_pos hP_pos 6
      nlinarith
    rw [h1]
    calc
      (P : ℝ) ^ 6 * ((6 * P ^ 7 + 1 : ℕ) : ℝ) * (((P + 3) * P ^ 6 : ℕ) : ℝ)
          ≤ (P : ℝ) ^ 6 * (7 * (P : ℝ) ^ 7) * (2 * (P : ℝ) ^ 7) := by
            have ha := mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt hP_pos) 6)
            exact mul_le_mul ha h3 (by positivity) (by positivity)
      _ = 14 * (P : ℝ) ^ 20 := by ring
      _ ≤ (P : ℝ) * (P : ℝ) ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (P : ℝ) ^ 21 := by ring
  calc
    ν1.prob (fun ω' => ¬ GoodBand (k + 1) ω')
        ≤ 2 * (((P ^ 6 : ℕ) : ℝ) * ((6 * P ^ 7 + 1 : ℕ) : ℝ) * (((P + 3) * P ^ 6 : ℕ) : ℝ) *
            (2 / ((P : ℝ) ^ 28))) :=
          le_trans hν1_le_2νdom (mul_le_mul_of_nonneg_left hνdom_union (by norm_num))
    _ ≤ 2 * ((P : ℝ) ^ 21 * (2 / ((P : ℝ) ^ 28))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnet_card_le (by positivity)) (by norm_num)
    _ = 4 / ((P : ℝ) ^ 7) := by
          field_simp [ne_of_gt hP_pos]
          ring
    _ ≤ 1 / ((P : ℝ) ^ 4) := by
          rw [div_le_div_iff₀ (pow_pos hP_pos 7) (pow_pos hP_pos 4)]
          have hPR : (243 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge
          have hP3 : (243 : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hPR 3
          have hsplit : (P : ℝ) ^ 7 = (P : ℝ) ^ 4 * (P : ℝ) ^ 3 := by ring
          have hP4 : 0 < (P : ℝ) ^ 4 := pow_pos hP_pos 4
          nlinarith

/-- Inductive step `(μ_k, μ_{k+1}) ↦ (μ_{k+1}, μ_{k+2})` establishing all four multiscale invariants. -/
noncomputable def stepBlockPackagePair (k : ℕ) (pair : BlockPackagePair k) :
    BlockPackagePair (k + 1) := by
  let L : ℕ := scaleL (k + 1)
  let P : ℕ := scaleL (k + 1 + 1)
  let ν := candidateRefinedLaw (k + 1) pair.curr.law
  have hbad_le : ν.prob (fun ω' => ¬ GoodBand (k + 1) ω') ≤ 1 / ((P : ℝ) ^ 4) :=
    candidateRefinedLaw_badBand_prob_le k pair
  have hP_ge : (243 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (scaleL_ge_243 (k + 1 + 1))
  have hP4_props := one_lt_pow_four_of_ge_two (x := (P : ℝ)) (by linarith)
  have hgood_ge : 1 - 1 / ((P : ℝ) ^ 4) ≤ ν.prob (GoodBand (k + 1)) := by
    have hcompl := ν.prob_compl (GoodBand (k + 1))
    linarith
  have hgood_pos : 0 < ν.prob (GoodBand (k + 1)) := by
    have hlt1 : 1 / ((P : ℝ) ^ 4) < 1 := (div_lt_one (by positivity)).mpr hP4_props.1
    linarith
  let νcond := ν.cond (GoodBand (k + 1)) hgood_pos
  let μnext := avgShiftLaw (k + 1 + 1) νcond
  refine
    { prev := pair.curr
      curr :=
        { law := μnext
          row_uniform := fun j g => avgShiftLaw_row_uniform (k + 1 + 1) νcond j g
          second_moment := fun g hg0 => ?_
          ancestral_good := fun ω hω m hm1 hmk q hq_lo hq_hi => ?_ }
      dom_shifted_refined := fun ω => ?_ }
  · -- Invariant II for `μnext = avgShiftLaw (k + 1 + 1) νcond`
    rw [avgShiftLaw_expect]
    have hM_pos : (0 : ℝ) < (gridRes (k + 1 + 1) : ℝ) := by exact_mod_cast (gridRes_pos (k + 1 + 1))
    have hfor_s : ∀ s : Fin (gridRes (k + 1 + 1)),
        νcond.expect (fun ω' => (∑ j : BlockIdx (k + 1 + 1), g j (ω' j + s)) ^ 2) ≤
          (2 - (P : ℝ)⁻¹) * ∑ j : BlockIdx (k + 1 + 1), gridMean (fun x => (g j x) ^ 2) := by
      intro s
      let gs : BlockIdx (k + 1 + 1) → Fin (gridRes (k + 1 + 1)) → ℝ := fun j x => g j (x + s)
      have hgs0 : ∀ j : BlockIdx (k + 1 + 1), gridMean (gs j) = 0 := by
        intro j
        unfold gridMean gs
        have hsum_s :
            (∑ m : Fin (gridRes (k + 1 + 1)), g j (m + s)) =
              ∑ m : Fin (gridRes (k + 1 + 1)), g j m :=
          Equiv.sum_comp (Equiv.addRight s) (g j)
        rw [hsum_s]
        exact hg0 j
      have hgs_sq : ∀ j : BlockIdx (k + 1 + 1),
          gridMean (fun x => (gs j x) ^ 2) = gridMean (fun x => (g j x) ^ 2) := by
        intro j
        unfold gridMean gs
        have hsum_s :
            (∑ m : Fin (gridRes (k + 1 + 1)), (g j (m + s)) ^ 2) =
              ∑ m : Fin (gridRes (k + 1 + 1)), (g j m) ^ 2 :=
          Equiv.sum_comp (Equiv.addRight s) (fun m => (g j m) ^ 2)
        rw [hsum_s]
      have hν_var := candidateRefinedLaw_secondMoment_le (k + 1) pair.curr gs hgs0
      simp_rw [hgs_sq] at hν_var
      have hcond_le := ν.cond_expect_nonneg_le (GoodBand (k + 1)) hgood_pos
        (f := fun ω' => (∑ j : BlockIdx (k + 1 + 1), gs j (ω' j)) ^ 2) (fun _ => sq_nonneg _)
      have hLR : (4 : ℝ) ≤ (L : ℝ) := by
        have := scaleL_ge_243 (k + 1)
        exact_mod_cast (show 4 ≤ L by omega)
      have hL4_props := one_lt_pow_four_of_ge_two (x := (L : ℝ)) (by linarith)
      have hPR_eq : (P : ℝ) = (L : ℝ) ^ 4 := by
        dsimp [P, L]; rw [scaleL_succ]; push_cast; rfl
      have hprob_ge_L4 : 1 - ((L : ℝ) ^ 4)⁻¹ ≤ ν.prob (GoodBand (k + 1)) := by
        have hinv_le : 1 / ((P : ℝ) ^ 4) ≤ 1 / (P : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) hP4_props.2
        rw [← hPR_eq, inv_eq_one_div]
        linarith
      have hden_L4_pos : 0 < 1 - ((L : ℝ) ^ 4)⁻¹ := by
        have : ((L : ℝ) ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL4_props.1
        linarith
      have hinv_prob : (ν.prob (GoodBand (k + 1)))⁻¹ ≤ (1 - ((L : ℝ) ^ 4)⁻¹)⁻¹ :=
        inv_anti₀ hden_L4_pos hprob_ge_L4
      have hslack := multiscale_variance_slack hLR
      rw [div_eq_mul_inv] at hslack
      have hsum_nn : 0 ≤ ∑ j : BlockIdx (k + 1 + 1), gridMean (fun x => (g j x) ^ 2) :=
        Finset.sum_nonneg fun _ _ =>
          div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      have hν_nn : 0 ≤ ν.expect (fun ω' => (∑ j : BlockIdx (k + 1 + 1), gs j (ω' j)) ^ 2) :=
        ν.expect_nonneg fun _ => sq_nonneg _
      calc
        νcond.expect (fun ω' => (∑ j : BlockIdx (k + 1 + 1), gs j (ω' j)) ^ 2)
            ≤ (ν.prob (GoodBand (k + 1)))⁻¹ *
                ν.expect (fun ω' => (∑ j : BlockIdx (k + 1 + 1), gs j (ω' j)) ^ 2) := hcond_le
        _ ≤ (1 - ((L : ℝ) ^ 4)⁻¹)⁻¹ *
              ((2 - (L : ℝ)⁻¹) * ∑ j : BlockIdx (k + 1 + 1), gridMean (fun x => (g j x) ^ 2)) :=
              mul_le_mul hinv_prob hν_var hν_nn (le_of_lt (inv_pos.mpr hden_L4_pos))
        _ = ((2 - (L : ℝ)⁻¹) * (1 - ((L : ℝ) ^ 4)⁻¹)⁻¹) *
              ∑ j : BlockIdx (k + 1 + 1), gridMean (fun x => (g j x) ^ 2) := by ring
        _ ≤ (2 - ((L : ℝ) ^ 4)⁻¹) *
              ∑ j : BlockIdx (k + 1 + 1), gridMean (fun x => (g j x) ^ 2) :=
              mul_le_mul_of_nonneg_right hslack hsum_nn
        _ = (2 - (P : ℝ)⁻¹) *
              ∑ j : BlockIdx (k + 1 + 1), gridMean (fun x => (g j x) ^ 2) := by rw [hPR_eq]
    calc
      (∑ s : Fin (gridRes (k + 1 + 1)),
          νcond.expect (fun ω' => (∑ j : BlockIdx (k + 1 + 1), g j (ω' j + s)) ^ 2)) /
          (gridRes (k + 1 + 1) : ℝ)
          ≤ (∑ _s : Fin (gridRes (k + 1 + 1)),
              ((2 - (P : ℝ)⁻¹) * ∑ j : BlockIdx (k + 1 + 1), gridMean (fun x => (g j x) ^ 2))) /
              (gridRes (k + 1 + 1) : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => hfor_s s) (le_of_lt hM_pos)
      _ = (2 - (P : ℝ)⁻¹) * ∑ j : BlockIdx (k + 1 + 1), gridMean (fun x => (g j x) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel_left₀ _ (ne_of_gt hM_pos)]
  · -- Invariant III: Ancestral sub-block decomposition (`m = k + 1` or `m + 1 ≤ k + 1`)
    obtain ⟨ω', s, hω'_cond, rfl⟩ := (avgShiftLaw_pmf_pos_iff (k + 1 + 1) νcond ω).mp hω
    obtain ⟨hgood_ω', hω'_ν⟩ := (ν.cond_pmf_pos_iff (GoodBand (k + 1)) hgood_pos ω').mp hω'_cond
    have hshift_add : ∀ x : Fin (gridRes (k + 1 + 1)),
        ∃ zs : ℤ,
          gridShift (gridRes (k + 1 + 1)) (x + s) =
            gridShift (gridRes (k + 1 + 1)) x + gridShift (gridRes (k + 1 + 1)) s + (zs : ℝ) := by
      intro x
      unfold gridShift
      have hM_pos : (0 : ℝ) < (gridRes (k + 1 + 1) : ℝ) := by
        exact_mod_cast (gridRes_pos (k + 1 + 1))
      by_cases hlt : x.1 + s.1 < gridRes (k + 1 + 1)
      · refine ⟨0, ?_⟩
        have hv : (x + s).1 = x.1 + s.1 := by rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
        rw [hv]; push_cast; ring
      · refine ⟨-1, ?_⟩
        have hlt2 : x.1 + s.1 - gridRes (k + 1 + 1) < gridRes (k + 1 + 1) := by
          have := x.2; have := s.2; omega
        have hrew : x.1 + s.1 = gridRes (k + 1 + 1) + (x.1 + s.1 - gridRes (k + 1 + 1)) := by
          omega
        have hv : (x + s).1 = x.1 + s.1 - gridRes (k + 1 + 1) := by
          conv_lhs => rw [Fin.val_add, hrew, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
        rw [hv, Nat.cast_sub (by omega)]
        push_cast
        field_simp [ne_of_gt hM_pos]
        ring
    rcases Nat.of_le_succ hmk with hle_prev | heq_top
    · -- Inherited band `m + 1 ≤ k + 1`: locate unique `L`-sub-block `t` by odd parity!
      set Q : ℕ := scaleL (m + 1)
      have hQ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast (scaleL_pos (m + 1))
      obtain ⟨u, hu⟩ := scaleL_odd_mul_of_le hle_prev
      have hL_odd_Q : (L : ℤ) = (2 * (u : ℤ) + 1) * (Q : ℤ) := by
        dsimp [L, Q]
        exact_mod_cast hu
      let j_center : BlockIdx (k + 1 + 1) :=
        ⟨2 * q * (Q : ℤ), by
          simp only [blockFinset, Finset.mem_Ico]
          dsimp [Q] at hq_lo hq_hi ⊢
          omega⟩
      let tj := (subBlockEquiv (k + 1)).symm j_center
      set t : Fin (gridRes (k + 1)) := tj.1
      have htj_eq : subBlockOffset (k + 1) t + tj.2.1 = 2 * q * (Q : ℤ) := by
        have h := congrArg Subtype.val ((subBlockEquiv (k + 1)).apply_symm_apply j_center)
        rw [subBlockEquiv_apply_coe] at h
        exact h
      set r_int : ℤ := ((t.1 : ℤ) - (halfGridRes (k + 1) : ℤ)) * (2 * (u : ℤ) + 1)
      have hoff_eq : subBlockOffset (k + 1) t = 2 * r_int * (Q : ℤ) := by
        unfold subBlockOffset
        dsimp [r_int]
        change 2 * ((t.1 : ℤ) - (halfGridRes (k + 1) : ℤ)) * (L : ℤ) = _
        rw [hL_odd_Q]
        ring
      set q' : ℤ := q - r_int
      have htj2_eq : tj.2.1 = 2 * q' * (Q : ℤ) := by
        dsimp [q']
        linarith
      have htj2_mem := tj.2.2
      simp only [blockFinset, Finset.mem_Ico] at htj2_mem
      have hq'_bounds : -(u : ℤ) ≤ q' ∧ q' ≤ (u : ℤ) := by
        rw [htj2_eq] at htj2_mem
        change -(L : ℤ) ≤ 2 * q' * (Q : ℤ) ∧ 2 * q' * (Q : ℤ) < (L : ℤ) at htj2_mem
        rw [hL_odd_Q] at htj2_mem
        have h1 : -(2 * (u : ℤ) + 1) ≤ 2 * q' := by nlinarith
        have h2 : 2 * q' < 2 * (u : ℤ) + 1 := by nlinarith
        omega
      have hq'_lo : -(L : ℤ) ≤ 2 * q' * (Q : ℤ) - (Q : ℤ) := by
        rw [hL_odd_Q]; nlinarith [hq'_bounds.1]
      have hq'_hi : 2 * q' * (Q : ℤ) + (Q : ℤ) ≤ (L : ℤ) := by
        rw [hL_odd_Q]; nlinarith [hq'_bounds.2]
      have hsub_pos : 0 < pair.curr.law.pmf (unrefineBlocks (k + 1) ω' t) :=
        ((candidateRefinedLaw_pmf_pos_iff (k + 1) pair.curr.law ω').mp hω'_ν) t
      obtain ⟨ω_good, Δ_prev, hgood_m, hrows_prev⟩ :=
        pair.curr.ancestral_good (unrefineBlocks (k + 1) ω' t) hsub_pos m hm1 hle_prev
          q' hq'_lo hq'_hi
      refine ⟨ω_good, Δ_prev + gridShift (gridRes (k + 1 + 1)) s, hgood_m, fun j => ?_⟩
      obtain ⟨ε_prev, z_prev, hε0, hε_le, heq_prev⟩ := hrows_prev j
      let j_sub : BlockIdx (k + 1) :=
        ⟨2 * q' * (Q : ℤ) + j.1, by
          have hj := j.2
          simp only [blockFinset, Finset.mem_Ico] at hj ⊢
          dsimp [L, Q] at hq'_lo hq'_hi ⊢
          omega⟩
      let j_full : BlockIdx (k + 1 + 1) :=
        ⟨2 * q * (Q : ℤ) + j.1, by
          have hj := j.2
          simp only [blockFinset, Finset.mem_Ico] at hj ⊢
          dsimp [Q] at hq_lo hq_hi ⊢
          omega⟩
      have hsub_idx_eq : subBlockEquiv (k + 1) (t, j_sub) = j_full := by
        ext
        simp only [subBlockEquiv_apply_coe, j_sub, j_full, hoff_eq, q']
        ring
      have hunref_eq :
          unrefineBlocks (k + 1) ω' t j_sub = coarseDigit (k + 1) (ω' j_full) := by
        rw [unrefineBlocks_apply, hsub_idx_eq]
      obtain ⟨hδ0, hδ_le⟩ := gridShift_sub_coarseDigit_bounds (k + 1) (ω' j_full)
      obtain ⟨zs, hzs⟩ := hshift_add (ω' j_full)
      set δ : ℝ :=
        gridShift (gridRes (k + 1 + 1)) (ω' j_full) -
          gridShift (gridRes (k + 1)) (coarseDigit (k + 1) (ω' j_full))
      refine ⟨ε_prev + δ, z_prev + zs, by linarith, by linarith, ?_⟩
      change gridShift (gridRes (k + 1 + 1)) (ω' j_full + s) = _
      rw [hzs]
      have hprev_rw :
          gridShift (gridRes (k + 1)) (coarseDigit (k + 1) (ω' j_full)) =
            gridShift (gridRes (m + 1)) (ω_good j) + Δ_prev + ε_prev + (z_prev : ℝ) := by
        rw [← hunref_eq]
        exact heq_prev
      dsimp [δ]
      push_cast
      linarith
    · -- Top band `m + 1 = k + 1 + 1` (`m = k + 1`): `q = 0` and `ω'` satisfies `GoodBand (k + 1)`!
      have hm_eq : m = k + 1 := by omega
      subst hm_eq
      have hP_pos_int : (0 : ℤ) < (P : ℤ) := by exact_mod_cast (scaleL_pos (k + 1 + 1))
      have hq0 : q = 0 := by
        dsimp [P] at hP_pos_int
        nlinarith
      subst hq0
      refine ⟨ω', gridShift (gridRes (k + 1 + 1)) s, hgood_ω', fun j => ?_⟩
      obtain ⟨zs, hzs⟩ := hshift_add (ω' j)
      refine ⟨0, zs, le_rfl, by simp, ?_⟩
      have hj_eq :
          (⟨2 * 0 * (scaleL (k + 1 + 1) : ℤ) + j.1, by
            have hj := j.2
            simp only [blockFinset, Finset.mem_Ico] at hj ⊢
            omega⟩ : BlockIdx (k + 1 + 1)) = j := by
        ext; simp
      rw [hj_eq, hzs]
      ring
  · -- Invariant IV: Pointwise domination of `μnext`
    unfold μnext avgShiftLaw
    dsimp
    have hM_pos : (0 : ℝ) < (gridRes (k + 1 + 1) : ℝ) := by
      exact_mod_cast (gridRes_pos (k + 1 + 1))
    have hsum_le :
        (∑ s : Fin (gridRes (k + 1 + 1)), νcond.pmf (fun j => ω j - s)) ≤
          ∑ s : Fin (gridRes (k + 1 + 1)),
            ((1 - 1 / ((P : ℝ) ^ 4))⁻¹ * ν.pmf (fun j => ω j - s)) := by
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 := ν.cond_pmf_le (GoodBand (k + 1)) hgood_pos (fun j => ω j - s)
      have hden_pos : 0 < 1 - 1 / ((P : ℝ) ^ 4) := by
        have : 1 / ((P : ℝ) ^ 4) < 1 := (div_lt_one (by positivity)).mpr hP4_props.1
        linarith
      have hinv : (ν.prob (GoodBand (k + 1)))⁻¹ ≤ (1 - 1 / ((P : ℝ) ^ 4))⁻¹ :=
        inv_anti₀ hden_pos hgood_ge
      exact le_trans h1 (mul_le_mul_of_nonneg_right hinv (ν.nonneg _))
    rw [← Finset.mul_sum] at hsum_le
    calc
      (∑ s : Fin (gridRes (k + 1 + 1)), νcond.pmf (fun j => ω j - s)) / (gridRes (k + 1 + 1) : ℝ)
          ≤ ((1 - 1 / ((P : ℝ) ^ 4))⁻¹ *
              ∑ s : Fin (gridRes (k + 1 + 1)), ν.pmf (fun j => ω j - s)) /
              (gridRes (k + 1 + 1) : ℝ) :=
            div_le_div_of_nonneg_right hsum_le (le_of_lt hM_pos)
      _ = (1 - 1 / ((P : ℝ) ^ 4))⁻¹ *
            ((∑ s : Fin (gridRes (k + 1 + 1)), ν.pmf (fun j => ω j - s)) /
              (gridRes (k + 1 + 1) : ℝ)) :=
            mul_div_assoc _ _ _

/-- Complete sequence of adjacent multiscale block packages `(μ_k, μ_{k+1})` for all `k : ℕ`. -/
noncomputable def blockPackagePair : ∀ k : ℕ, BlockPackagePair k
  | 0 => baseBlockPackagePair
  | k + 1 => stepBlockPackagePair k (blockPackagePair k)

/-- Multiscale block package `μ_k` on `Ω_k` for every scale `k : ℕ`. -/
noncomputable def blockPackage (k : ℕ) : BlockPackage k :=
  (blockPackagePair k).prev

/-- Every scale `k : ℕ` admits at least one valid configuration `ω_k : BlockConfig k` in the
support of `μ_k` (satisfying `ancestral_good` across all bands `1 ≤ m < k`). -/
theorem exists_good_blockConfig (k : ℕ) :
    ∃ ω : BlockConfig k, 0 < (blockPackage k).law.pmf ω :=
  (blockPackage k).law.exists_pmf_pos

end Erdos989
