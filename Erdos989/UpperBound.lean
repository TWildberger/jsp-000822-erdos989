module

public import Erdos989.ChordAreaApprox
public import Erdos989.MultiscaleBlocks
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Coherent Multiscale Limit & Beck's `O(√(r log r))` Upper Bound (`Erdos989.UpperBound`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Implements Step 3 of Milestone B (`JSP-000822` / Erdős Problem #989, Beck 1987 Theorem 2B):
1. `directProject` & `coherentChain`: constructs an infinite-fiber coherent tower of finite block
   configurations across all fourth-power scales `L_k` via `Finite.exists_infinite_fiber`, taking
   its monotone supremum `beckShiftRaw` / `[0, 1)`-normalized shift sequence `beckShift : ℤ → ℝ`.
2. `exists_goodBand_approx_on_translated_block`: transfers `BlockPackage.ancestral_good` from
   arbitrarily deep witnesses `rawWitness N` to `beckShiftRaw` within `2 / L_{m+1}^3` on every
   translated `2 L_{m+1}`-strip in `ℤ`.
3. `singleBlock_discrepancy_le`: sandwiches continuous disks `(x, r)` (`L_m ≤ r ≤ L_{m+1}`) between
   shrunk and expanded `(1 / P^6)`-net disks via the 2D Euclidean triangle inequality
   (`diskRowCount_le_of_ball_sandwich`), bounding single-block row count error by `150 √(r log r)`.
4. `beck_1987_upper_bound_explicit`: covers any disk of radius `r ≥ L_1` by `4` disjoint translated
   `2 L_{m+1}`-blocks and combines with `abs_sum_chordLen_sub_pi_mul_sq_le` (`O(√r)`), proving
   Beck's global infinite locally-finite planar point set `O(√(r log r))` upper bound unconditionally.
-/

@[expose] public section

open Filter Set
open scoped BigOperators

namespace Erdos989

/-! ### 1. Direct Multi-Step Central Projection & Coherent Infinite-Fiber Tower -/

lemma scaleL_mono {k n : ℕ} (h : k ≤ n) : scaleL k ≤ scaleL n := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact le_rfl
  | succ n ih =>
    rcases Nat.of_le_succ h with hle | rfl
    · exact le_trans (ih hle) (le_of_lt (scaleL_lt_succ n))
    · exact le_rfl

lemma gridRes_mono {k n : ℕ} (h : k ≤ n) : gridRes k ≤ gridRes n :=
  Nat.pow_le_pow_left (scaleL_mono h) 3

lemma blockFinset_subset {k n : ℕ} (h : k ≤ n) : blockFinset k ⊆ blockFinset n := by
  intro j hj
  simp only [blockFinset, Finset.mem_Ico] at hj ⊢
  have hle : (scaleL k : ℤ) ≤ (scaleL n : ℤ) := by exact_mod_cast (scaleL_mono h)
  omega

/-- Canonical inclusion `I_k ↪ I_n` for `k ≤ n`. -/
def embedBlockIdx {k n : ℕ} (h : k ≤ n) (j : BlockIdx k) : BlockIdx n :=
  ⟨j.1, blockFinset_subset h j.2⟩

@[simp]
lemma embedBlockIdx_coe {k n : ℕ} (h : k ≤ n) (j : BlockIdx k) :
    (embedBlockIdx h j : ℤ) = j.1 := rfl

lemma gridRes_dvd_of_le {k N : ℕ} (h : k ≤ N) : gridRes k ∣ gridRes N := by
  induction N with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact dvd_refl _
  | succ N ih =>
    rcases Nat.of_le_succ h with hle | rfl
    · exact dvd_trans (ih hle) ⟨refineFactor N, gridRes_succ_eq N⟩
    · exact dvd_refl _

/-- Direct multi-step central coarse projection `Ω_N → Ω_k` (`k ≤ N`), restricting rows to `I_k`
and dividing fine shift digits by `M_N / M_k`. -/
def directProject {k N : ℕ} (h : k ≤ N) (ω : BlockConfig N) : BlockConfig k :=
  fun j =>
    ⟨(ω (embedBlockIdx h j)).1 / (gridRes N / gridRes k), by
      have hdvd := gridRes_dvd_of_le h
      have hmul : (gridRes N / gridRes k) * gridRes k = gridRes N :=
        Nat.div_mul_cancel hdvd
      exact Nat.div_lt_of_lt_mul (by rw [hmul]; exact (ω (embedBlockIdx h j)).2)⟩

@[simp]
lemma directProject_refl (k : ℕ) (ω : BlockConfig k) :
    directProject (le_refl k) ω = ω := by
  ext j
  simp [directProject, embedBlockIdx, Nat.div_self (gridRes_pos k)]

lemma directProject_trans {k m N : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ N) (ω : BlockConfig N) :
    directProject h₁ (directProject h₂ ω) = directProject (le_trans h₁ h₂) ω := by
  ext j
  dsimp [directProject, embedBlockIdx]
  rw [Nat.div_div_eq_div_mul]
  have hquot_eq : (gridRes N / gridRes m) * (gridRes m / gridRes k) = gridRes N / gridRes k := by
    refine Nat.eq_of_mul_eq_mul_right (gridRes_pos k) ?_
    rw [mul_assoc, Nat.div_mul_cancel (gridRes_dvd_of_le h₁),
      Nat.div_mul_cancel (gridRes_dvd_of_le h₂),
      Nat.div_mul_cancel (gridRes_dvd_of_le (le_trans h₁ h₂))]
  rw [hquot_eq]

/-- Exact proximity between fine configuration digits at scale `N` and their `directProject` image
at coarse scale `k ≤ N`. -/
theorem gridShift_directProject_bounds {k N : ℕ} (h : k ≤ N) (ω : BlockConfig N) (j : BlockIdx k) :
    0 ≤ gridShift (gridRes N) (ω (embedBlockIdx h j)) -
          gridShift (gridRes k) (directProject h ω j) ∧
    gridShift (gridRes N) (ω (embedBlockIdx h j)) -
          gridShift (gridRes k) (directProject h ω j) ≤
        1 / (gridRes k : ℝ) - 1 / (gridRes N : ℝ) := by
  set M₁ : ℕ := gridRes k
  set M₂ : ℕ := gridRes N
  set Q : ℕ := M₂ / M₁
  have hM₁_pos : 0 < M₁ := gridRes_pos k
  have hM₂_pos : 0 < M₂ := gridRes_pos N
  have hmul_nat : Q * M₁ = M₂ := Nat.div_mul_cancel (gridRes_dvd_of_le h)
  have hQ_pos : 0 < Q :=
    Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hmul_nat
      omega
  have hM₁R_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_pos
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hM₂R_eq : (M₂ : ℝ) = (M₁ : ℝ) * (Q : ℝ) := by
    have : M₂ = M₁ * Q := by linarith
    exact_mod_cast this
  set x : ℕ := (ω (embedBlockIdx h j)).1
  have hdiv_mod : (x / Q) * Q + (x % Q) = x := by
    have := Nat.div_add_mod x Q
    linarith
  have hdiv_mod_real : ((x / Q : ℕ) : ℝ) * (Q : ℝ) + ((x % Q : ℕ) : ℝ) = (x : ℝ) := by
    exact_mod_cast hdiv_mod
  have hrem_le : ((x % Q : ℕ) : ℝ) ≤ (Q : ℝ) - 1 := by
    have hlt : x % Q < Q := Nat.mod_lt x hQ_pos
    have hle_nat : x % Q + 1 ≤ Q := by omega
    have hle_real : ((x % Q : ℕ) : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hle_nat
    linarith
  have hdiff :
      gridShift M₂ (ω (embedBlockIdx h j)) - gridShift M₁ (directProject h ω j) =
        ((x % Q : ℕ) : ℝ) / ((M₁ : ℝ) * (Q : ℝ)) := by
    have hdp : (directProject h ω j).1 = x / Q := rfl
    have hx_def : ((ω (embedBlockIdx h j)).1 : ℝ) = (x : ℝ) := rfl
    unfold gridShift
    rw [hdp, hx_def, hM₂R_eq, ← hdiv_mod_real]
    field_simp [ne_of_gt hM₁R_pos, ne_of_gt hQR_pos]
    ring
  change 0 ≤ gridShift M₂ (ω (embedBlockIdx h j)) - gridShift M₁ (directProject h ω j) ∧
    gridShift M₂ (ω (embedBlockIdx h j)) - gridShift M₁ (directProject h ω j) ≤
      1 / (M₁ : ℝ) - 1 / (M₂ : ℝ)
  rw [hdiff, hM₂R_eq]
  constructor
  · positivity
  · have hrhs :
        1 / (M₁ : ℝ) - 1 / ((M₁ : ℝ) * (Q : ℝ)) = ((Q : ℝ) - 1) / ((M₁ : ℝ) * (Q : ℝ)) := by
      field_simp [ne_of_gt hM₁R_pos, ne_of_gt hQR_pos]
    rw [hrhs]
    exact div_le_div_of_nonneg_right hrem_le (by positivity)

/-- Representative configuration `ω_N` in the support of `(blockPackage N).law` at each scale `N`. -/
noncomputable def rawWitness (N : ℕ) : BlockConfig N :=
  Classical.choose (exists_good_blockConfig N)

lemma rawWitness_pmf_pos (N : ℕ) :
    0 < (blockPackage N).law.pmf (rawWitness N) :=
  Classical.choose_spec (exists_good_blockConfig N)

/-- Infinite-fiber pigeonhole state at scale `k`: a fixed configuration `cfg : BlockConfig k`
attained as the central `directProject` of `rawWitness N` along an infinite set of scales `N ≥ k`. -/
structure CoherentState (k : ℕ) where
  cfg : BlockConfig k
  scales : Set ℕ
  scales_infinite : scales.Infinite
  le_of_mem : ∀ N ∈ scales, k ≤ N
  proj_eq : ∀ (N : ℕ) (hN : N ∈ scales),
    directProject (le_of_mem N hN) (rawWitness N) = cfg

/-- Base coherent state at scale `k = 0` via `Finite.exists_infinite_fiber`. -/
noncomputable def baseCoherentState : CoherentState 0 := by
  let f₀ : ℕ → BlockConfig 0 := fun N => directProject (Nat.zero_le N) (rawWitness N)
  have hex : ∃ α₀ : BlockConfig 0, Infinite (f₀ ⁻¹' {α₀}) :=
    Finite.exists_infinite_fiber f₀
  let α₀ : BlockConfig 0 := Classical.choose hex
  have hinf_coe : Infinite (f₀ ⁻¹' {α₀}) := Classical.choose_spec hex
  exact
    { cfg := α₀
      scales := f₀ ⁻¹' {α₀}
      scales_infinite := Set.infinite_coe_iff.mp hinf_coe
      le_of_mem := fun N _ => Nat.zero_le N
      proj_eq := fun N hN => hN }

/-- Inductive refinement of `CoherentState k` to `CoherentState (k + 1)` preserving central projection. -/
noncomputable def stepCoherentState (k : ℕ) (st : CoherentState k) :
    { st' : CoherentState (k + 1) // directProject (Nat.le_succ k) st'.cfg = st.cfg } := by
  let T : Set ℕ := st.scales \ ↑(Finset.range (k + 1))
  have hT_inf : T.Infinite := st.scales_infinite.sdiff (Finset.finite_toSet _)
  have : Infinite T := Set.infinite_coe_iff.mpr hT_inf
  have hT_le : ∀ x : T, k + 1 ≤ x.1 := by
    intro x
    have hnot : x.1 ∉ Finset.range (k + 1) := x.2.2
    rw [Finset.mem_range] at hnot
    omega
  let f : T → BlockConfig (k + 1) := fun x => directProject (hT_le x) (rawWitness x.1)
  have hex : ∃ α₁ : BlockConfig (k + 1), Infinite (f ⁻¹' {α₁}) :=
    Finite.exists_infinite_fiber f
  let α₁ : BlockConfig (k + 1) := Classical.choose hex
  have hfib_coe : Infinite (f ⁻¹' {α₁}) := Classical.choose_spec hex
  have hfib_inf : (f ⁻¹' {α₁}).Infinite := Set.infinite_coe_iff.mp hfib_coe
  let x₀ : T := Classical.choose hfib_inf.nonempty
  have hx₀ : x₀ ∈ f ⁻¹' {α₁} := Classical.choose_spec hfib_inf.nonempty
  have hx₀_eq : f x₀ = α₁ := hx₀
  have hproj_step : directProject (Nat.le_succ k) α₁ = st.cfg := by
    rw [← hx₀_eq]
    dsimp [f]
    rw [directProject_trans (Nat.le_succ k) (hT_le x₀) (rawWitness x₀.1)]
    exact st.proj_eq x₀.1 x₀.2.1
  let S₁ : Set ℕ := Subtype.val '' (f ⁻¹' {α₁})
  have hS₁_inf : S₁.Infinite :=
    hfib_inf.image (Subtype.val_injective.injOn)
  have hS₁_le : ∀ N ∈ S₁, k + 1 ≤ N := by
    rintro N ⟨x, _, rfl⟩
    exact hT_le x
  refine ⟨{ cfg := α₁
            scales := S₁
            scales_infinite := hS₁_inf
            le_of_mem := hS₁_le
            proj_eq := ?_ }, hproj_step⟩
  intro N hN
  have hmem : ∃ x ∈ f ⁻¹' {α₁}, x.1 = N := hN
  obtain ⟨x, hx_fib, hx_val⟩ := hmem
  subst hx_val
  exact hx_fib

/-- Coherent sequence of finite configurations across all scales `k : ℕ`. -/
noncomputable def coherentChain : ∀ k : ℕ, CoherentState k
  | 0 => baseCoherentState
  | k + 1 => (stepCoherentState k (coherentChain k)).1

lemma stepProject_coherentChain (k : ℕ) :
    directProject (Nat.le_succ k) (coherentChain (k + 1)).cfg = (coherentChain k).cfg :=
  (stepCoherentState k (coherentChain k)).2

lemma directProject_coherentChain {k K : ℕ} (hkK : k ≤ K) :
    directProject hkK (coherentChain K).cfg = (coherentChain k).cfg := by
  induction K with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact directProject_refl 0 _
  | succ K ih =>
    rcases Nat.of_le_succ hkK with hle | rfl
    · rw [← ih hle, ← stepProject_coherentChain K]
      exact (directProject_trans hle (Nat.le_succ K) (coherentChain (K + 1)).cfg).symm
    · exact directProject_refl (K + 1) _

lemma coherentChain_gridShift_bounds {k K : ℕ} (hkK : k ≤ K) (j : BlockIdx k) :
    0 ≤ gridShift (gridRes K) ((coherentChain K).cfg (embedBlockIdx hkK j)) -
          gridShift (gridRes k) ((coherentChain k).cfg j) ∧
    gridShift (gridRes K) ((coherentChain K).cfg (embedBlockIdx hkK j)) -
          gridShift (gridRes k) ((coherentChain k).cfg j) ≤
        1 / (gridRes k : ℝ) - 1 / (gridRes K : ℝ) := by
  rw [← directProject_coherentChain hkK]
  exact gridShift_directProject_bounds hkK (coherentChain K).cfg j

/-! ### 2. Global Limit Shift Sequence `beckShift : ℤ → [0, 1)` & Block Ancestral Transfer -/

lemma mem_blockFinset_of_natAbs_le {j : ℤ} {k : ℕ} (h : j.natAbs ≤ k) :
    j ∈ blockFinset k := by
  simp only [blockFinset, Finset.mem_Ico]
  have hk : 243 + k ≤ scaleL k := scaleL_ge_add k
  have hk_int : (243 : ℤ) + (k : ℤ) ≤ (scaleL k : ℤ) := by exact_mod_cast hk
  omega

/-- Monotone shift approximation sequence for row `j : ℤ` starting at scale `j.natAbs`. -/
noncomputable def coherentShiftSeq (j : ℤ) (n : ℕ) : ℝ :=
  gridShift (gridRes (j.natAbs + n))
    ((coherentChain (j.natAbs + n)).cfg
      ⟨j, mem_blockFinset_of_natAbs_le (Nat.le_add_right j.natAbs n)⟩)

lemma coherentShiftSeq_bddAbove (j : ℤ) : BddAbove (Set.range (coherentShiftSeq j)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_of_lt (gridShift_mem_unitInterval (gridRes_pos _) _).2

/-- Unwrapped supremum shift `u_raw(j) ∈ [0, 1]`. -/
noncomputable def beckShiftRaw (j : ℤ) : ℝ :=
  ⨆ n : ℕ, coherentShiftSeq j n

/-- `[0, 1)`-wrapped global row shift `u(j) ∈ [0, 1)` defining Beck's planar point set. -/
noncomputable def beckShift (j : ℤ) : ℝ :=
  if beckShiftRaw j = 1 then 0 else beckShiftRaw j

lemma beckShiftRaw_bounds (j : ℤ) : 0 ≤ beckShiftRaw j ∧ beckShiftRaw j ≤ 1 := by
  unfold beckShiftRaw
  refine ⟨?_, ciSup_le fun n => le_of_lt (gridShift_mem_unitInterval (gridRes_pos _) _).2⟩
  exact le_trans (gridShift_mem_unitInterval (gridRes_pos _) _).1
    (le_ciSup (coherentShiftSeq_bddAbove j) 0)

theorem beckShift_mem_unitInterval (j : ℤ) : 0 ≤ beckShift j ∧ beckShift j < 1 := by
  unfold beckShift
  by_cases h : beckShiftRaw j = 1
  · simp only [h, ↓reduceIte]
    norm_num
  · simp only [h, ↓reduceIte]
    obtain ⟨h0, h1⟩ := beckShiftRaw_bounds j
    exact ⟨h0, lt_of_le_of_ne h1 h⟩

/-- Wrapping `beckShiftRaw j = 1` to `0` merely shifts lattice index `i ↦ i + 1` on row `j`,
leaving the planar point set `Set.range (rowSelector _)` completely unchanged. -/
theorem range_rowSelector_beckShift_eq :
    Set.range (rowSelector beckShift) = Set.range (rowSelector beckShiftRaw) := by
  ext z
  simp only [Set.mem_range]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    unfold beckShift
    by_cases h : beckShiftRaw j = 1
    · refine ⟨(i - 1, j), ?_⟩
      simp only [rowSelector, h, ↓reduceIte]
      congr 1
      push_cast
      ring
    · refine ⟨(i, j), ?_⟩
      simp only [rowSelector, h, ↓reduceIte]
  · rintro ⟨⟨i, j⟩, rfl⟩
    by_cases h : beckShiftRaw j = 1
    · refine ⟨(i + 1, j), ?_⟩
      unfold rowSelector beckShift
      simp only [h, ↓reduceIte]
      congr 1
      push_cast
      ring
    · refine ⟨(i, j), ?_⟩
      unfold rowSelector beckShift
      simp only [h, ↓reduceIte]

/-- For every scale `K : ℕ` and every row `j ∈ I_K`, `beckShiftRaw j` lies in
`[gridShift M_K (α_K j), gridShift M_K (α_K j) + 1 / M_K]`. -/
lemma beckShiftRaw_sub_coherentChain_bounds (K : ℕ) (j : BlockIdx K) :
    0 ≤ beckShiftRaw j.1 - gridShift (gridRes K) ((coherentChain K).cfg j) ∧
    beckShiftRaw j.1 - gridShift (gridRes K) ((coherentChain K).cfg j) ≤
      1 / (gridRes K : ℝ) := by
  constructor
  · have hle : K ≤ j.1.natAbs + K := Nat.le_add_left K j.1.natAbs
    have hj_eq :
        embedBlockIdx hle j =
          ⟨j.1, mem_blockFinset_of_natAbs_le (Nat.le_add_right j.1.natAbs K)⟩ :=
      Subtype.ext rfl
    have hstep := (coherentChain_gridShift_bounds hle j).1
    rw [hj_eq] at hstep
    have hsup : coherentShiftSeq j.1 K ≤ beckShiftRaw j.1 :=
      le_ciSup (coherentShiftSeq_bddAbove j.1) K
    unfold coherentShiftSeq at hsup
    linarith
  · have hup : beckShiftRaw j.1 ≤
        gridShift (gridRes K) ((coherentChain K).cfg j) + 1 / (gridRes K : ℝ) := by
      unfold beckShiftRaw
      refine ciSup_le fun n => ?_
      unfold coherentShiftSeq
      set jn : BlockIdx (j.1.natAbs + n) :=
        ⟨j.1, mem_blockFinset_of_natAbs_le (Nat.le_add_right j.1.natAbs n)⟩
      rcases le_total K (j.1.natAbs + n) with hle | hge
      · have hj_eq : embedBlockIdx hle j = jn := Subtype.ext rfl
        have hstep := (coherentChain_gridShift_bounds hle j).2
        rw [hj_eq] at hstep
        have hpos : (0 : ℝ) ≤ 1 / (gridRes (j.1.natAbs + n) : ℝ) := by positivity
        linarith
      · have hj_eq : embedBlockIdx hge jn = j := Subtype.ext rfl
        have hstep := (coherentChain_gridShift_bounds hge jn).1
        rw [hj_eq] at hstep
        have hpos : (0 : ℝ) ≤ 1 / (gridRes K : ℝ) := by positivity
        linarith
    linarith

/-- **Global Block Ancestral Transfer:** On *every* translated `2 L_{m+1}`-strip `[2 q P - P, 2 q P + P)`
(`m ≥ 1`, `P = L_{m+1}`) anywhere in `ℤ`, `beckShiftRaw` coincides with a `GoodBand m`-certified
configuration `ω_good : BlockConfig (m + 1)` up to a constant horizontal shift `Δ`, an integer
lattice shift `z j`, and a rowwise residual `|η j| ≤ 2 / L_{m+1}^3`. -/
theorem exists_goodBand_approx_on_translated_block {m : ℕ} (hm1 : 1 ≤ m) (q : ℤ) :
    ∃ (ω_good : BlockConfig (m + 1)) (Δ : ℝ) (η : BlockIdx (m + 1) → ℝ)
      (z : BlockIdx (m + 1) → ℤ),
      GoodBand m ω_good ∧
      (∀ j : BlockIdx (m + 1), |η j| ≤ 2 / (gridRes (m + 1) : ℝ)) ∧
      (∀ j : BlockIdx (m + 1),
        beckShiftRaw (2 * q * (scaleL (m + 1) : ℤ) + j.1) =
          gridShift (gridRes (m + 1)) (ω_good j) + Δ + η j + (z j : ℝ)) := by
  let P : ℕ := scaleL (m + 1)
  let K : ℕ := max (m + 1) (2 * q.natAbs * P + P)
  have hmK : m + 1 ≤ K := le_max_left _ _
  have hboundK : 2 * q.natAbs * P + P ≤ scaleL K := by
    have h1 : 2 * q.natAbs * P + P ≤ K := le_max_right _ _
    have h2 : 243 + K ≤ scaleL K := scaleL_ge_add K
    omega
  obtain ⟨N, hN_mem⟩ := (coherentChain K).scales_infinite.nonempty
  have hKN : K ≤ N := (coherentChain K).le_of_mem N hN_mem
  have hmN : m + 1 ≤ N := le_trans hmK hKN
  have hproj_eq : directProject hKN (rawWitness N) = (coherentChain K).cfg :=
    (coherentChain K).proj_eq N hN_mem
  have hLK_le_LN : (scaleL K : ℤ) ≤ (scaleL N : ℤ) := by exact_mod_cast (scaleL_mono hKN)
  have hboundK_int : (2 : ℤ) * (q.natAbs : ℤ) * (P : ℤ) + (P : ℤ) ≤ (scaleL K : ℤ) := by
    exact_mod_cast hboundK
  have hP_nn : (0 : ℤ) ≤ (P : ℤ) := Nat.cast_nonneg P
  have hq_abs_ge : -(q.natAbs : ℤ) ≤ q ∧ q ≤ (q.natAbs : ℤ) := by omega
  have hq_lo_K : -(scaleL K : ℤ) ≤ 2 * q * (P : ℤ) - (P : ℤ) := by
    nlinarith [hq_abs_ge.1]
  have hq_hi_K : 2 * q * (P : ℤ) + (P : ℤ) ≤ (scaleL K : ℤ) := by
    nlinarith [hq_abs_ge.2]
  have hq_lo_N : -(scaleL N : ℤ) ≤ 2 * q * (scaleL (m + 1) : ℤ) - (scaleL (m + 1) : ℤ) := by
    dsimp [P] at hq_lo_K
    linarith
  have hq_hi_N : 2 * q * (scaleL (m + 1) : ℤ) + (scaleL (m + 1) : ℤ) ≤ (scaleL N : ℤ) := by
    dsimp [P] at hq_hi_K
    linarith
  obtain ⟨ω_good, Δ, hgood, hrows⟩ :=
    (blockPackage N).ancestral_good (rawWitness N) (rawWitness_pmf_pos N) m hm1 hmN q
      hq_lo_N hq_hi_N
  let jK (j : BlockIdx (m + 1)) : BlockIdx K :=
    ⟨2 * q * (scaleL (m + 1) : ℤ) + j.1, by
      have hj := j.2
      simp only [blockFinset, Finset.mem_Ico] at hj ⊢
      dsimp [P] at hq_lo_K hq_hi_K
      omega⟩
  have hraw_close : ∀ j : BlockIdx (m + 1),
      |beckShiftRaw (jK j).1 -
        gridShift (gridRes N) (rawWitness N (embedBlockIdx hKN (jK j)))| ≤
        1 / (gridRes (m + 1) : ℝ) := by
    intro j
    obtain ⟨hb0, hb1⟩ := beckShiftRaw_sub_coherentChain_bounds K (jK j)
    obtain ⟨hd0, hd1⟩ := gridShift_directProject_bounds hKN (rawWitness N) (jK j)
    rw [hproj_eq] at hd0 hd1
    have hposN : (0 : ℝ) ≤ 1 / (gridRes N : ℝ) := by positivity
    have habsK :
        |beckShiftRaw (jK j).1 -
          gridShift (gridRes N) (rawWitness N (embedBlockIdx hKN (jK j)))| ≤
          1 / (gridRes K : ℝ) := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hgrid_le : (gridRes (m + 1) : ℝ) ≤ (gridRes K : ℝ) := by
      exact_mod_cast (gridRes_mono hmK)
    have hgrid_pos : (0 : ℝ) < (gridRes (m + 1) : ℝ) := by
      exact_mod_cast (gridRes_pos (m + 1))
    exact le_trans habsK (div_le_div_of_nonneg_left (by norm_num) hgrid_pos hgrid_le)
  let εFn (j : BlockIdx (m + 1)) : ℝ := Classical.choose (hrows j)
  let zFn (j : BlockIdx (m + 1)) : ℤ := Classical.choose (Classical.choose_spec (hrows j))
  have hεz (j : BlockIdx (m + 1)) :=
    Classical.choose_spec (Classical.choose_spec (hrows j))
  let δFn (j : BlockIdx (m + 1)) : ℝ :=
    beckShiftRaw (jK j).1 - gridShift (gridRes N) (rawWitness N (embedBlockIdx hKN (jK j)))
  refine ⟨ω_good, Δ, fun j => εFn j + δFn j, zFn, hgood, ?_, ?_⟩
  · intro j
    obtain ⟨hε0, hε_le, _⟩ := hεz j
    have hposN : (0 : ℝ) ≤ 1 / (gridRes N : ℝ) := by positivity
    have hε_abs : |εFn j| ≤ 1 / (gridRes (m + 1) : ℝ) := by
      rw [abs_of_nonneg hε0]
      linarith
    have hδ_abs : |δFn j| ≤ 1 / (gridRes (m + 1) : ℝ) := hraw_close j
    calc
      |εFn j + δFn j| ≤ |εFn j| + |δFn j| := abs_add_le _ _
      _ ≤ 1 / (gridRes (m + 1) : ℝ) + 1 / (gridRes (m + 1) : ℝ) := add_le_add hε_abs hδ_abs
      _ = 2 / (gridRes (m + 1) : ℝ) := by ring
  · intro j
    obtain ⟨_, _, heq⟩ := hεz j
    dsimp [δFn, jK]
    have hidx_eq :
        (embedBlockIdx hKN (jK j)) =
          ⟨2 * q * (scaleL (m + 1) : ℤ) + j.1, by
            have hj := j.2
            simp only [blockFinset, Finset.mem_Ico] at hj ⊢
            omega⟩ :=
      Subtype.ext rfl
    rw [hidx_eq, heq]
    ring

/-! ### 3. Single `L_{m+1}`-Block Continuous-to-Net Discrepancy Bound -/

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

lemma one_le_sqrt_mul_log_of_ge_243 {r : ℝ} (hr : (243 : ℝ) ≤ r) :
    1 ≤ Real.sqrt (r * Real.log r) ∧ Real.sqrt r ≤ 2 * Real.sqrt (r * Real.log r) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log r :=
    le_trans hlog2 (Real.log_le_log (by norm_num) (by linarith))
  have hr_nn : 0 ≤ r := by linarith
  have hprod_ge1 : (1 : ℝ) ≤ r * Real.log r := by nlinarith
  have h1 : 1 ≤ Real.sqrt (r * Real.log r) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hprod_ge1
  have hr_le : r ≤ 4 * (r * Real.log r) := by nlinarith
  have h2 : Real.sqrt r ≤ 2 * Real.sqrt (r * Real.log r) := by
    calc
      Real.sqrt r ≤ Real.sqrt (4 * (r * Real.log r)) := Real.sqrt_le_sqrt hr_le
      _ = Real.sqrt 4 * Real.sqrt (r * Real.log r) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (r * Real.log r) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨h1, h2⟩

/-- Comparison between a `GoodBand m`-certified `(1 / P^6)`-net disk count and the continuous
chord-length sum `∑ j, chordLen y_rel r j.1` when `|netR - r| ≤ 5 / P^3` and `|y_rel - netY| ≤ 1 / P^6`. -/
lemma netQuery_sum_sub_chordLen_abs_le {m : ℕ} (_hm1 : 1 ≤ m)
    {ω_good : BlockConfig (m + 1)} (hgood : GoodBand m ω_good)
    (ix : Fin ((scaleL (m + 1)) ^ 6))
    (iy : Fin (6 * (scaleL (m + 1)) ^ 7 + 1))
    (ir : Fin ((scaleL (m + 1) + 3) * (scaleL (m + 1)) ^ 6))
    {y_rel r : ℝ}
    (hy_bdd : |y_rel| ≤ 3 * (scaleL (m + 1) : ℝ))
    (hr_lo : (scaleL m : ℝ) ≤ r) (hr_hi : r ≤ (scaleL (m + 1) : ℝ))
    (hy_close : |y_rel - netY (scaleL (m + 1)) iy| ≤ 1 / ((scaleL (m + 1) : ℝ) ^ 3))
    (hr_close : |netR (scaleL m) (scaleL (m + 1)) ir - r| ≤ 5 / ((scaleL (m + 1) : ℝ) ^ 3)) :
    |(∑ j : BlockIdx (m + 1),
        diskRowCount (netX (scaleL (m + 1)) ix) (netY (scaleL (m + 1)) iy)
          (netR (scaleL m) (scaleL (m + 1)) ir) j.1
          (gridShift (gridRes (m + 1)) (ω_good j))) -
      (∑ j : BlockIdx (m + 1), chordLen y_rel r j.1)| ≤
      150 * Real.sqrt (r * Real.log r) := by
  let L : ℕ := scaleL m
  let P : ℕ := scaleL (m + 1)
  have hL_ge : (243 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (scaleL_ge_243 m)
  have hP_ge : (243 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (scaleL_ge_243 (m + 1))
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hP3_ge : (243 : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hP_ge 3
  have hr_ge : (243 : ℝ) ≤ r := le_trans hL_ge hr_lo
  set x_n : ℝ := netX P ix
  set y_n : ℝ := netY P iy
  set r_n : ℝ := netR L P ir
  set S_cnt : ℝ :=
    ∑ j : BlockIdx (m + 1), diskRowCount x_n y_n r_n j.1 (gridShift (gridRes (m + 1)) (ω_good j))
  set S_mean : ℝ :=
    ∑ j : BlockIdx (m + 1),
      gridMean (fun m' : Fin (gridRes (m + 1)) =>
        diskRowCount x_n y_n r_n j.1 (gridShift (gridRes (m + 1)) m'))
  set S_net_chord : ℝ := ∑ j : BlockIdx (m + 1), chordLen y_n r_n j.1
  set S_chord : ℝ := ∑ j : BlockIdx (m + 1), chordLen y_rel r j.1
  -- Piece 1: `GoodBand m ω_good` bounds `|S_cnt - S_mean| ≤ 120 * √(r * log r)`
  have hpiece1 : |S_cnt - S_mean| ≤ 120 * Real.sqrt (r * Real.log r) := by
    have hdiff_eq : S_cnt - S_mean =
        ∑ j : BlockIdx (m + 1), bandRowCentered m ix iy ir j (ω_good j) := by
      dsimp [S_cnt, S_mean]
      rw [← Finset.sum_sub_distrib]
      rfl
    rw [hdiff_eq]
    have hgb := hgood ix iy ir
    have h5_le1 : 5 / ((P : ℝ) ^ 3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hrn_le_2r : r_n ≤ 2 * r := by
      have h1 : r_n - r ≤ 5 / ((P : ℝ) ^ 3) := (abs_le.mp hr_close).2
      linarith
    have hlogP_le : Real.log (P : ℝ) ≤ 4 * Real.log r := by
      have hPR : (P : ℝ) = (L : ℝ) ^ 4 := by
        dsimp [P, L]; rw [scaleL_succ]; push_cast; rfl
      rw [hPR, Real.log_pow]
      have hlogL : Real.log (L : ℝ) ≤ Real.log r := Real.log_le_log (by linarith) hr_lo
      norm_num
      linarith
    have hlogr_nn : 0 ≤ Real.log r := le_trans (by norm_num)
      (le_trans half_le_log_two (Real.log_le_log (by norm_num) (by linarith)))
    have hrn_nn : 0 ≤ r_n := by
      have h1 : -(5 / ((P : ℝ) ^ 3)) ≤ r_n - r := (abs_le.mp hr_close).1
      linarith
    have hprod_le : r_n * Real.log (P : ℝ) ≤ 9 * (r * Real.log r) := by
      calc
        r_n * Real.log (P : ℝ) ≤ (2 * r) * (4 * Real.log r) :=
          mul_le_mul hrn_le_2r hlogP_le (Real.log_nonneg (by linarith)) (by linarith)
        _ = 8 * (r * Real.log r) := by ring
        _ ≤ 9 * (r * Real.log r) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by linarith) hlogr_nn)
    have hsqrt_le : Real.sqrt (r_n * Real.log (P : ℝ)) ≤ 3 * Real.sqrt (r * Real.log r) := by
      calc
        Real.sqrt (r_n * Real.log (P : ℝ))
            ≤ Real.sqrt (9 * (r * Real.log r)) := Real.sqrt_le_sqrt hprod_le
        _ = Real.sqrt 9 * Real.sqrt (r * Real.log r) := Real.sqrt_mul (by norm_num) _
        _ = 3 * Real.sqrt (r * Real.log r) := by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hgb' :
        |∑ j : BlockIdx (m + 1), bandRowCentered m ix iy ir j (ω_good j)| ≤
          40 * Real.sqrt (r_n * Real.log (P : ℝ)) := hgb
    linarith
  -- Piece 2: Grid-mean bias `|S_mean - S_net_chord| ≤ 1`
  have hpiece2 : |S_mean - S_net_chord| ≤ 1 := by
    have hdiff : S_mean - S_net_chord =
        ∑ j : BlockIdx (m + 1),
          (gridMean (fun m' : Fin (gridRes (m + 1)) =>
            diskRowCount x_n y_n r_n j.1 (gridShift (gridRes (m + 1)) m')) -
            chordLen y_n r_n j.1) := by
      dsimp [S_mean, S_net_chord]
      rw [← Finset.sum_sub_distrib]
    rw [hdiff]
    have hM_eq : (gridRes (m + 1) : ℝ) = (P : ℝ) ^ 3 := by
      unfold gridRes; dsimp [P]; push_cast; rfl
    calc
      |∑ j : BlockIdx (m + 1),
          (gridMean (fun m' : Fin (gridRes (m + 1)) =>
            diskRowCount x_n y_n r_n j.1 (gridShift (gridRes (m + 1)) m')) -
            chordLen y_n r_n j.1)|
          ≤ ∑ j : BlockIdx (m + 1),
              |gridMean (fun m' : Fin (gridRes (m + 1)) =>
                diskRowCount x_n y_n r_n j.1 (gridShift (gridRes (m + 1)) m')) -
                chordLen y_n r_n j.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : BlockIdx (m + 1), (2 / (gridRes (m + 1) : ℝ)) :=
            Finset.sum_le_sum fun j _ =>
              abs_gridMean_diskRowCount_sub_chordLen_le (gridRes_pos (m + 1)) x_n y_n r_n j.1
      _ = (2 * (P : ℝ)) * (2 / ((P : ℝ) ^ 3)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_blockFinset, hM_eq]
            dsimp [P]
            ring
      _ = 4 / ((P : ℝ) ^ 2) := by
            field_simp [ne_of_gt hP_pos]
            ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by
            have hP2 : (243 : ℝ) ^ 2 ≤ (P : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hP_ge 2
            linarith)
  -- Piece 3: Hölder-`1/2` chord perturbation `|S_net_chord - S_chord| ≤ 20`
  have hpiece3 : |S_net_chord - S_chord| ≤ 20 := by
    have h5_le1 : 5 / ((P : ℝ) ^ 3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h1_le1 : 1 / ((P : ℝ) ^ 3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hrn_sum : |r_n + r| ≤ 3 * (P : ℝ) := by
      have h1 := abs_le.mp hr_close
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hyn_abs : |y_n| ≤ 4 * (P : ℝ) := by
      have h1 := abs_le.mp hy_close
      have h2 := abs_le.mp hy_bdd
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hrow_chord : ∀ j : BlockIdx (m + 1),
        |chordLen y_n r_n j.1 - chordLen y_rel r j.1| ≤ 10 / (P : ℝ) := by
      intro j
      have hj_mem := j.2
      simp only [blockFinset, Finset.mem_Ico] at hj_mem
      have hj_lo : -(P : ℝ) ≤ (j.1 : ℝ) := by
        have : -(scaleL (m + 1) : ℤ) ≤ j.1 := hj_mem.1
        exact_mod_cast this
      have hj_hi : (j.1 : ℝ) ≤ (P : ℝ) := by
        have : j.1 ≤ (scaleL (m + 1) : ℤ) := le_of_lt hj_mem.2
        exact_mod_cast this
      have hjy_sum : |2 * (j.1 : ℝ) - y_n - y_rel| ≤ 9 * (P : ℝ) := by
        have h1 := abs_le.mp hyn_abs
        have h2 := abs_le.mp hy_bdd
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hrad_diff :
          |(r_n ^ 2 - ((j.1 : ℝ) - y_n) ^ 2) - (r ^ 2 - ((j.1 : ℝ) - y_rel) ^ 2)| ≤
            (5 / (P : ℝ)) ^ 2 := by
        have hid :
            (r_n ^ 2 - ((j.1 : ℝ) - y_n) ^ 2) - (r ^ 2 - ((j.1 : ℝ) - y_rel) ^ 2) =
              (r_n - r) * (r_n + r) + (y_n - y_rel) * (2 * (j.1 : ℝ) - y_n - y_rel) := by ring
        rw [hid]
        have hy_close' : |y_n - y_rel| ≤ 1 / ((P : ℝ) ^ 3) := by
          rwa [abs_sub_comm] at hy_close
        calc
          |(r_n - r) * (r_n + r) + (y_n - y_rel) * (2 * (j.1 : ℝ) - y_n - y_rel)|
              ≤ |(r_n - r) * (r_n + r)| +
                  |(y_n - y_rel) * (2 * (j.1 : ℝ) - y_n - y_rel)| := abs_add_le _ _
          _ = |r_n - r| * |r_n + r| + |y_n - y_rel| * |2 * (j.1 : ℝ) - y_n - y_rel| := by
                rw [abs_mul, abs_mul]
          _ ≤ (5 / ((P : ℝ) ^ 3)) * (3 * (P : ℝ)) +
                (1 / ((P : ℝ) ^ 3)) * (9 * (P : ℝ)) :=
                add_le_add
                  (mul_le_mul hr_close hrn_sum (abs_nonneg _) (by positivity))
                  (mul_le_mul hy_close' hjy_sum (abs_nonneg _) (by positivity))
          _ = 24 / ((P : ℝ) ^ 2) := by
                field_simp [ne_of_gt hP_pos]
                ring
          _ ≤ (5 / (P : ℝ)) ^ 2 := by
                rw [div_pow]
                exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc
        |chordLen y_n r_n j.1 - chordLen y_rel r j.1|
            ≤ 2 * Real.sqrt
                (|(r_n ^ 2 - ((j.1 : ℝ) - y_n) ^ 2) - (r ^ 2 - ((j.1 : ℝ) - y_rel) ^ 2)|) :=
              abs_chordLen_sub_chordLen_le y_n r_n y_rel r j.1
        _ ≤ 2 * Real.sqrt ((5 / (P : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_diff) (by norm_num)
        _ = 10 / (P : ℝ) := by
              rw [Real.sqrt_sq (by positivity)]
              ring
    have hdiff : S_net_chord - S_chord =
        ∑ j : BlockIdx (m + 1), (chordLen y_n r_n j.1 - chordLen y_rel r j.1) := by
      dsimp [S_net_chord, S_chord]
      rw [← Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      |∑ j : BlockIdx (m + 1), (chordLen y_n r_n j.1 - chordLen y_rel r j.1)|
          ≤ ∑ j : BlockIdx (m + 1), |chordLen y_n r_n j.1 - chordLen y_rel r j.1| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : BlockIdx (m + 1), (10 / (P : ℝ)) :=
            Finset.sum_le_sum fun j _ => hrow_chord j
      _ = (2 * (P : ℝ)) * (10 / (P : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_blockFinset]
            dsimp [P]
            ring
      _ = 20 := by
            field_simp [ne_of_gt hP_pos]
            ring
  have h1_sqrt := (one_le_sqrt_mul_log_of_ge_243 hr_ge).1
  have htri :
      |S_cnt - S_chord| ≤ |S_cnt - S_mean| + |S_mean - S_net_chord| + |S_net_chord - S_chord| := by
    have hrew : S_cnt - S_chord =
        (S_cnt - S_mean) + (S_mean - S_net_chord) + (S_net_chord - S_chord) := by ring
    rw [hrew]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- **Single `L_{m+1}`-Block Continuous Disk Discrepancy Lemma:** For any continuous disk center
`(x_raw, y_rel)`, radius `r ∈ [L_m, L_{m+1}]` (`m ≥ 1`), `GoodBand m`-certified `ω_good`, and
perturbation `|η j| ≤ 2 / L_{m+1}^3`, the row count sum over `I_{m+1}` is within
`150 * √(r * log r)` of `∑ j ∈ I_{m+1}, chordLen y_rel r j`. -/
theorem singleBlock_discrepancy_le {m : ℕ} (hm1 : 1 ≤ m)
    {ω_good : BlockConfig (m + 1)} (hgood : GoodBand m ω_good)
    (x_raw y_rel : ℝ) {r : ℝ}
    (hr_lo : (scaleL m : ℝ) ≤ r) (hr_hi : r ≤ (scaleL (m + 1) : ℝ))
    (η : BlockIdx (m + 1) → ℝ)
    (hη : ∀ j : BlockIdx (m + 1), |η j| ≤ 2 / (gridRes (m + 1) : ℝ)) :
    |(∑ j : BlockIdx (m + 1),
        diskRowCount x_raw y_rel r j.1
          (gridShift (gridRes (m + 1)) (ω_good j) + η j)) -
      (∑ j : BlockIdx (m + 1), chordLen y_rel r j.1)| ≤
      150 * Real.sqrt (r * Real.log r) := by
  let L : ℕ := scaleL m
  let P : ℕ := scaleL (m + 1)
  have hL_ge : (243 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (scaleL_ge_243 m)
  have hP_ge : (243 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (scaleL_ge_243 (m + 1))
  have hP_pos_nat : 0 < P := scaleL_pos (m + 1)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hr_ge : (243 : ℝ) ≤ r := le_trans hL_ge hr_lo
  have hsqrt_nn : 0 ≤ 150 * Real.sqrt (r * Real.log r) := by positivity
  by_cases hy_bdd : |y_rel| ≤ 3 * (P : ℝ)
  · -- Active block `|y_rel| ≤ 3 P`: reduce `x_raw` mod `1` and snap to `(1 / P^6)`-net!
    set x₀ : ℝ := x_raw - (⌊x_raw⌋ : ℝ)
    have hx₀_nn : 0 ≤ x₀ := sub_nonneg.mpr (Int.floor_le x_raw)
    have hx₀_lt1 : x₀ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x_raw)
    have hx_per : ∀ j : BlockIdx (m + 1),
        diskRowCount x_raw y_rel r j.1 (gridShift (gridRes (m + 1)) (ω_good j) + η j) =
          diskRowCount x₀ y_rel r j.1 (gridShift (gridRes (m + 1)) (ω_good j) + η j) := by
      intro j
      have hrew : x_raw = x₀ + (⌊x_raw⌋ : ℝ) := by dsimp only [x₀]; ring
      conv_lhs => rw [hrew]
      exact diskRowCount_add_int_x _ _ _ _ _ _
    simp_rw [hx_per]
    set S : ℕ := P ^ 6
    have hS_pos_nat : 0 < S := pow_pos hP_pos_nat 6
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos_nat
    have hSR_eq : (S : ℝ) = (P : ℝ) ^ 6 := by dsimp [S]; push_cast; rfl
    have hP6_cast : ((P ^ 6 : ℕ) : ℝ) = (S : ℝ) := rfl
    -- 1. Snap `x₀ ∈ [0, 1)` to `ix : Fin (P ^ 6)`
    have hSx_nn : 0 ≤ (S : ℝ) * x₀ := mul_nonneg (le_of_lt hS_pos) hx₀_nn
    have hSx_lt : (S : ℝ) * x₀ < (S : ℝ) := by
      have := mul_lt_mul_of_pos_left hx₀_lt1 hS_pos
      simpa using this
    set nx : ℕ := ⌊(S : ℝ) * x₀⌋.toNat
    have hnx_int : (nx : ℤ) = ⌊(S : ℝ) * x₀⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hSx_nn)
    have hnx_cast : (nx : ℝ) = (⌊(S : ℝ) * x₀⌋ : ℝ) := by exact_mod_cast hnx_int
    have hnx_lt : nx < P ^ 6 := by
      have : (nx : ℝ) < ((P ^ 6 : ℕ) : ℝ) := by
        rw [hnx_cast]
        exact lt_of_le_of_lt (Int.floor_le _) hSx_lt
      exact_mod_cast this
    let ix : Fin (P ^ 6) := ⟨nx, hnx_lt⟩
    have hx_close : |x₀ - netX P ix| ≤ 1 / ((P : ℝ) ^ 6) := by
      unfold netX
      dsimp [ix]
      rw [hP6_cast, hnx_cast, ← hSR_eq, abs_le]
      have hfl1 := Int.floor_le ((S : ℝ) * x₀)
      have hfl2 := Int.lt_floor_add_one ((S : ℝ) * x₀)
      have hdiv_le : (⌊(S : ℝ) * x₀⌋ : ℝ) / (S : ℝ) ≤ x₀ :=
        (div_le_iff₀ hS_pos).mpr (by rw [mul_comm x₀ (S : ℝ)]; exact hfl1)
      have hdiv_ge : x₀ - 1 / (S : ℝ) ≤ (⌊(S : ℝ) * x₀⌋ : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ hS_pos, sub_mul, one_div_mul_cancel (ne_of_gt hS_pos), mul_comm]
        linarith
      exact ⟨by linarith, by linarith⟩
    -- 2. Snap `y_rel ∈ [-3P, 3P]` to `iy : Fin (6 * P ^ 7 + 1)`
    obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp hy_bdd
    have hSy_nn : 0 ≤ (S : ℝ) * (y_rel + 3 * (P : ℝ)) :=
      mul_nonneg (le_of_lt hS_pos) (by linarith)
    have hSy_le : (S : ℝ) * (y_rel + 3 * (P : ℝ)) ≤ ((6 * P ^ 7 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (show y_rel + 3 * (P : ℝ) ≤ 6 * (P : ℝ) by linarith)
        (le_of_lt hS_pos)
      have h6P7 : ((6 * P ^ 7 : ℕ) : ℝ) = (S : ℝ) * (6 * (P : ℝ)) := by
        push_cast; rw [hSR_eq]; ring
      rwa [h6P7]
    set ny : ℕ := ⌊(S : ℝ) * (y_rel + 3 * (P : ℝ))⌋.toNat
    have hny_int : (ny : ℤ) = ⌊(S : ℝ) * (y_rel + 3 * (P : ℝ))⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hSy_nn)
    have hny_cast : (ny : ℝ) = (⌊(S : ℝ) * (y_rel + 3 * (P : ℝ))⌋ : ℝ) := by
      exact_mod_cast hny_int
    have hny_lt : ny < 6 * P ^ 7 + 1 := by
      have hle_real : (ny : ℝ) ≤ ((6 * P ^ 7 : ℕ) : ℝ) := by
        rw [hny_cast]
        exact le_trans (Int.floor_le _) hSy_le
      have hle_nat : ny ≤ 6 * P ^ 7 := by exact_mod_cast hle_real
      omega
    let iy : Fin (6 * P ^ 7 + 1) := ⟨ny, hny_lt⟩
    have hy_close6 : |y_rel - netY P iy| ≤ 1 / ((P : ℝ) ^ 6) := by
      unfold netY
      dsimp [iy]
      rw [hP6_cast, hny_cast]
      have hfl1 := Int.floor_le ((S : ℝ) * (y_rel + 3 * (P : ℝ)))
      have hfl2 := Int.lt_floor_add_one ((S : ℝ) * (y_rel + 3 * (P : ℝ)))
      have h3P7 : (3 * (P ^ 7 : ℕ) : ℝ) = (S : ℝ) * (3 * (P : ℝ)) := by
        push_cast; rw [hSR_eq]; ring
      rw [h3P7, ← hSR_eq, abs_le]
      constructor
      · field_simp [ne_of_gt hS_pos]
        linarith
      · field_simp [ne_of_gt hS_pos]
        linarith
    have hy_close3 : |y_rel - netY P iy| ≤ 1 / ((P : ℝ) ^ 3) := by
      refine le_trans hy_close6 ?_
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hP_pos 3)
        (pow_le_pow_right₀ (by linarith) (by norm_num))
    -- 3. Snap shrunk and expanded radii `ir_lo, ir_hi : Fin ((P + 3) * P ^ 6)`
    set Δr : ℝ := 2 / ((P : ℝ) ^ 3) + 2 / ((P : ℝ) ^ 6)
    have hP3_ge_243 : (243 : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hP_ge 3
    have hP6_ge_P3 : (P : ℝ) ^ 3 ≤ (P : ℝ) ^ 6 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have hS_gt1 : (1 : ℝ) < (S : ℝ) := by rw [hSR_eq]; linarith
    have hΔr_pos : 0 < Δr := by positivity
    have hΔr_le_half : Δr ≤ 1 / 2 := by
      have h1 : 2 / ((P : ℝ) ^ 3) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (pow_pos hP_pos 3) (by norm_num)]
        linarith
      have h2 : 2 / ((P : ℝ) ^ 6) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (pow_pos hP_pos 6) (by norm_num)]
        linarith
      dsimp [Δr]; linarith
    set baseR : ℝ := ((L - 1 : ℕ) : ℝ)
    have hbaseR_eq : baseR = (L : ℝ) - 1 := by
      dsimp [baseR]
      rw [Nat.cast_sub (show 1 ≤ L by have := scaleL_ge_243 m; omega)]
      push_cast; rfl
    have hcap_eq : (((P + 3) * P ^ 6 : ℕ) : ℝ) = (S : ℝ) * ((P : ℝ) + 1) + 2 * (S : ℝ) := by
      push_cast; rw [← hSR_eq]; ring
    -- `ir_lo`: `r_lo ≤ r - Δr` and `|r_lo - r| ≤ 5 / P^3`
    have hSr_lo_nn : 0 ≤ (S : ℝ) * (r - Δr - baseR) :=
      mul_nonneg (le_of_lt hS_pos) (by linarith)
    have hSr_lo_lt : (S : ℝ) * (r - Δr - baseR) < (((P + 3) * P ^ 6 : ℕ) : ℝ) := by
      have hrd : r - Δr - baseR ≤ (P : ℝ) + 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hrd (le_of_lt hS_pos)
      rw [hcap_eq]
      linarith
    set nr_lo : ℕ := ⌊(S : ℝ) * (r - Δr - baseR)⌋.toNat
    have hnr_lo_int : (nr_lo : ℤ) = ⌊(S : ℝ) * (r - Δr - baseR)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hSr_lo_nn)
    have hnr_lo_cast : (nr_lo : ℝ) = (⌊(S : ℝ) * (r - Δr - baseR)⌋ : ℝ) := by
      exact_mod_cast hnr_lo_int
    have hnr_lo_lt : nr_lo < (P + 3) * P ^ 6 := by
      have : (nr_lo : ℝ) < (((P + 3) * P ^ 6 : ℕ) : ℝ) := by
        rw [hnr_lo_cast]
        exact lt_of_le_of_lt (Int.floor_le _) hSr_lo_lt
      exact_mod_cast this
    let ir_lo : Fin ((P + 3) * P ^ 6) := ⟨nr_lo, hnr_lo_lt⟩
    have hr_lo_div_ge :
        r - Δr - baseR - 1 / ((P : ℝ) ^ 6) ≤ (nr_lo : ℝ) / ((P ^ 6 : ℕ) : ℝ) := by
      rw [hnr_lo_cast, hP6_cast, ← hSR_eq, le_div_iff₀ hS_pos]
      have hfl2 := Int.lt_floor_add_one ((S : ℝ) * (r - Δr - baseR))
      have hexp :
          (r - Δr - baseR - 1 / (S : ℝ)) * (S : ℝ) =
            (S : ℝ) * (r - Δr - baseR) - 1 := by
        rw [sub_mul, one_div_mul_cancel (ne_of_gt hS_pos), mul_comm]
      linarith
    have hr_lo_div_le :
        (nr_lo : ℝ) / ((P ^ 6 : ℕ) : ℝ) ≤ r - Δr - baseR := by
      rw [hnr_lo_cast, hP6_cast, div_le_iff₀ hS_pos]
      have hfl1 := Int.floor_le ((S : ℝ) * (r - Δr - baseR))
      have hexp : (r - Δr - baseR) * (S : ℝ) = (S : ℝ) * (r - Δr - baseR) := mul_comm _ _
      linarith
    have hr_lo_upper : netR L P ir_lo + Δr ≤ r := by
      unfold netR
      dsimp [ir_lo]
      dsimp [baseR] at hr_lo_div_le
      linarith
    have hr_lo_close : |netR L P ir_lo - r| ≤ 5 / ((P : ℝ) ^ 3) := by
      have h1_P6_le : 1 / ((P : ℝ) ^ 6) ≤ 1 / ((P : ℝ) ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hP_pos 3) hP6_ge_P3
      have h1_P6_nn : (0 : ℝ) ≤ 1 / ((P : ℝ) ^ 6) := by positivity
      have h1_P3_nn : (0 : ℝ) ≤ 1 / ((P : ℝ) ^ 3) := by positivity
      have hnet_ge : r - Δr - 1 / ((P : ℝ) ^ 6) ≤ netR L P ir_lo := by
        unfold netR; dsimp [ir_lo]; dsimp [baseR] at hr_lo_div_ge; linarith
      have hnet_le : netR L P ir_lo ≤ r - Δr := by
        unfold netR; dsimp [ir_lo]; dsimp [baseR] at hr_lo_div_le; linarith
      dsimp [Δr] at hnet_ge hnet_le
      have h2 : 2 / ((P : ℝ) ^ 3) = 2 * (1 / ((P : ℝ) ^ 3)) := by ring
      have h2_6 : 2 / ((P : ℝ) ^ 6) = 2 * (1 / ((P : ℝ) ^ 6)) := by ring
      have h5 : 5 / ((P : ℝ) ^ 3) = 5 * (1 / ((P : ℝ) ^ 3)) := by ring
      rw [h2, h2_6] at hnet_ge hnet_le
      rw [h5, abs_le]
      exact ⟨by linarith, by linarith⟩
    -- `ir_hi`: `r + Δr ≤ r_hi` and `|r_hi - r| ≤ 5 / P^3`
    have hSr_hi_nn : 0 ≤ (S : ℝ) * (r + Δr - baseR) :=
      mul_nonneg (le_of_lt hS_pos) (by linarith)
    have hSr_hi_lt : (S : ℝ) * (r + Δr - baseR) + 1 < (((P + 3) * P ^ 6 : ℕ) : ℝ) := by
      have hrd : r + Δr - baseR ≤ (P : ℝ) + 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hrd (le_of_lt hS_pos)
      rw [hcap_eq]
      linarith
    set nr_hi : ℕ := ⌊(S : ℝ) * (r + Δr - baseR)⌋.toNat + 1
    have hnr_hi_int : (⌊(S : ℝ) * (r + Δr - baseR)⌋.toNat : ℤ) =
        ⌊(S : ℝ) * (r + Δr - baseR)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hSr_hi_nn)
    have hnr_hi_cast : (nr_hi : ℝ) = (⌊(S : ℝ) * (r + Δr - baseR)⌋ : ℝ) + 1 := by
      dsimp [nr_hi]
      push_cast
      have hc : (⌊(S : ℝ) * (r + Δr - baseR)⌋.toNat : ℝ) =
          (⌊(S : ℝ) * (r + Δr - baseR)⌋ : ℝ) := by exact_mod_cast hnr_hi_int
      rw [hc]
    have hnr_hi_lt : nr_hi < (P + 3) * P ^ 6 := by
      have : (nr_hi : ℝ) < (((P + 3) * P ^ 6 : ℕ) : ℝ) := by
        rw [hnr_hi_cast]
        exact lt_of_le_of_lt (add_le_add (Int.floor_le _) le_rfl) hSr_hi_lt
      exact_mod_cast this
    let ir_hi : Fin ((P + 3) * P ^ 6) := ⟨nr_hi, hnr_hi_lt⟩
    have hr_hi_div_ge :
        r + Δr - baseR ≤ (nr_hi : ℝ) / ((P ^ 6 : ℕ) : ℝ) := by
      rw [hnr_hi_cast, hP6_cast, le_div_iff₀ hS_pos]
      have hfl2 := Int.lt_floor_add_one ((S : ℝ) * (r + Δr - baseR))
      have hexp : (r + Δr - baseR) * (S : ℝ) = (S : ℝ) * (r + Δr - baseR) := mul_comm _ _
      linarith
    have hr_hi_div_le :
        (nr_hi : ℝ) / ((P ^ 6 : ℕ) : ℝ) ≤ r + Δr - baseR + 1 / ((P : ℝ) ^ 6) := by
      rw [hnr_hi_cast, hP6_cast, ← hSR_eq, div_le_iff₀ hS_pos]
      have hfl1 := Int.floor_le ((S : ℝ) * (r + Δr - baseR))
      have hexp :
          (r + Δr - baseR + 1 / (S : ℝ)) * (S : ℝ) =
            (S : ℝ) * (r + Δr - baseR) + 1 := by
        rw [add_mul, one_div_mul_cancel (ne_of_gt hS_pos), mul_comm]
      linarith
    have hr_hi_lower : r + Δr ≤ netR L P ir_hi := by
      unfold netR
      dsimp [ir_hi]
      dsimp [baseR] at hr_hi_div_ge
      linarith
    have hr_hi_close : |netR L P ir_hi - r| ≤ 5 / ((P : ℝ) ^ 3) := by
      have h1_P6_le : 1 / ((P : ℝ) ^ 6) ≤ 1 / ((P : ℝ) ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hP_pos 3) hP6_ge_P3
      have h1_P6_nn : (0 : ℝ) ≤ 1 / ((P : ℝ) ^ 6) := by positivity
      have h1_P3_nn : (0 : ℝ) ≤ 1 / ((P : ℝ) ^ 3) := by positivity
      have hnet_ge : r + Δr ≤ netR L P ir_hi := hr_hi_lower
      have hnet_le : netR L P ir_hi ≤ r + Δr + 1 / ((P : ℝ) ^ 6) := by
        unfold netR; dsimp [ir_hi]; dsimp [baseR] at hr_hi_div_le; linarith
      dsimp [Δr] at hnet_ge hnet_le
      have h2 : 2 / ((P : ℝ) ^ 3) = 2 * (1 / ((P : ℝ) ^ 3)) := by ring
      have h2_6 : 2 / ((P : ℝ) ^ 6) = 2 * (1 / ((P : ℝ) ^ 6)) := by ring
      have h5 : 5 / ((P : ℝ) ^ 3) = 5 * (1 / ((P : ℝ) ^ 3)) := by ring
      rw [h2, h2_6] at hnet_ge hnet_le
      rw [h5, abs_le]
      exact ⟨by linarith, by linarith⟩
    -- 4. 2D Euclidean triangle-inequality row sandwich between `ir_lo` and `ir_hi`
    have hdist_le :
        dist (planePt x₀ y_rel) (planePt (netX P ix) (netY P iy)) ≤ 2 / ((P : ℝ) ^ 6) := by
      calc
        dist (planePt x₀ y_rel) (planePt (netX P ix) (netY P iy))
            ≤ |x₀ - netX P ix| + |y_rel - netY P iy| := dist_planePt_le_add_abs _ _ _ _
        _ ≤ 1 / ((P : ℝ) ^ 6) + 1 / ((P : ℝ) ^ 6) := add_le_add hx_close hy_close6
        _ = 2 / ((P : ℝ) ^ 6) := by ring
    have hM_eq_P3 : (gridRes (m + 1) : ℝ) = (P : ℝ) ^ 3 := by
      unfold gridRes; dsimp [P]; push_cast; rfl
    have hr_lo_nn : 0 ≤ netR L P ir_lo := by
      unfold netR; positivity
    have hr_hi_nn : 0 ≤ netR L P ir_hi := by
      unfold netR; positivity
    have hrow_lo : ∀ j : BlockIdx (m + 1),
        diskRowCount (netX P ix) (netY P iy) (netR L P ir_lo) j.1
            (gridShift (gridRes (m + 1)) (ω_good j)) ≤
          diskRowCount x₀ y_rel r j.1
            (gridShift (gridRes (m + 1)) (ω_good j) + η j) := by
      intro j
      have hηj : |η j| ≤ 2 / ((P : ℝ) ^ 3) := by simpa [hM_eq_P3] using hη j
      have htri :
          |-η j| + dist (planePt (netX P ix) (netY P iy)) (planePt x₀ y_rel) +
            netR L P ir_lo ≤ r := by
        rw [abs_neg, dist_comm]
        dsimp [Δr] at hr_lo_upper
        linarith
      have hsand := diskRowCount_le_of_ball_sandwich j.1
        (gridShift (gridRes (m + 1)) (ω_good j) + η j) (-η j) hr_lo_nn (by linarith) htri
      have hadd : (gridShift (gridRes (m + 1)) (ω_good j) + η j) + (-η j) =
          gridShift (gridRes (m + 1)) (ω_good j) := by ring
      rwa [hadd] at hsand
    have hrow_hi : ∀ j : BlockIdx (m + 1),
        diskRowCount x₀ y_rel r j.1
            (gridShift (gridRes (m + 1)) (ω_good j) + η j) ≤
          diskRowCount (netX P ix) (netY P iy) (netR L P ir_hi) j.1
            (gridShift (gridRes (m + 1)) (ω_good j)) := by
      intro j
      have hηj : |η j| ≤ 2 / ((P : ℝ) ^ 3) := by simpa [hM_eq_P3] using hη j
      have htri :
          |η j| + dist (planePt x₀ y_rel) (planePt (netX P ix) (netY P iy)) + r ≤
            netR L P ir_hi := by
        dsimp [Δr] at hr_hi_lower
        linarith
      exact diskRowCount_le_of_ball_sandwich j.1
        (gridShift (gridRes (m + 1)) (ω_good j)) (η j) (by linarith) hr_hi_nn htri
    have hsum_lo := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hrow_lo j
    have hsum_hi := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hrow_hi j
    have hnet_lo := netQuery_sum_sub_chordLen_abs_le hm1 hgood ix iy ir_lo
      hy_bdd hr_lo hr_hi hy_close3 hr_lo_close
    have hnet_hi := netQuery_sum_sub_chordLen_abs_le hm1 hgood ix iy ir_hi
      hy_bdd hr_lo hr_hi hy_close3 hr_hi_close
    rw [abs_le] at hnet_lo hnet_hi ⊢
    exact ⟨by linarith, by linarith⟩
  · -- Exterior block `|y_rel| > 3 P`: both `diskRowCount` and `chordLen` vanish on `[-P, P)`!
    have hy_gt : 3 * (P : ℝ) < |y_rel| := lt_of_not_ge hy_bdd
    have hout : ∀ j : BlockIdx (m + 1), r ^ 2 < ((j.1 : ℝ) - y_rel) ^ 2 := by
      intro j
      have hj := j.2
      simp only [blockFinset, Finset.mem_Ico] at hj
      have hj_lo : -(P : ℝ) ≤ (j.1 : ℝ) := by
        have : -(scaleL (m + 1) : ℤ) ≤ j.1 := hj.1
        exact_mod_cast this
      have hj_hi : (j.1 : ℝ) ≤ (P : ℝ) := by
        have : j.1 ≤ (scaleL (m + 1) : ℤ) := le_of_lt hj.2
        exact_mod_cast this
      have hdiff_gt : (P : ℝ) < |(j.1 : ℝ) - y_rel| := by
        rcases le_or_gt 0 y_rel with hy0 | hy0
        · rw [abs_of_nonneg hy0] at hy_gt
          have : (j.1 : ℝ) - y_rel < 0 := by linarith
          rw [abs_of_neg this]
          linarith
        · rw [abs_of_neg hy0] at hy_gt
          have : 0 < (j.1 : ℝ) - y_rel := by linarith
          rw [abs_of_pos this]
          linarith
      have hr_lt : r < |(j.1 : ℝ) - y_rel| := lt_of_le_of_lt hr_hi hdiff_gt
      have hmul := mul_lt_mul' (le_of_lt hr_lt) hr_lt (by linarith) (lt_trans hP_pos hdiff_gt)
      simpa [← sq, sq_abs] using hmul
    have hcnt0 :
        (∑ j : BlockIdx (m + 1),
          diskRowCount x_raw y_rel r j.1
            (gridShift (gridRes (m + 1)) (ω_good j) + η j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold diskRowCount
      have hnot : ¬ (((j.1 : ℝ) - y_rel) ^ 2 ≤ r ^ 2) := not_le_of_gt (hout j)
      simp only [hnot, ↓reduceIte]
    have hchord0 : (∑ j : BlockIdx (m + 1), chordLen y_rel r j.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold chordLen
      rw [halfChord_eq_zero_of_outside (le_of_lt (hout j)), mul_zero]
    rw [hcnt0, hchord0, sub_self, abs_zero]
    exact hsqrt_nn

/-! ### 4. Global 4-Block Covering & `beck_1987_upper_bound_explicit` -/

/-- Scale band localization: every radius `r ≥ L_1` falls inside some fourth-power band
`[L_m, L_{m+1}]` with `m ≥ 1`. -/
lemma exists_band_of_ge_scaleL_one {r : ℝ} (hr : (scaleL 1 : ℝ) ≤ r) :
    ∃ m : ℕ, 1 ≤ m ∧ (scaleL m : ℝ) ≤ r ∧ r ≤ (scaleL (m + 1) : ℝ) := by
  have haux :
      ∀ n : ℕ, 1 ≤ n → r ≤ (scaleL n : ℝ) →
        ∃ m : ℕ, 1 ≤ m ∧ (scaleL m : ℝ) ≤ r ∧ r ≤ (scaleL (m + 1) : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hr_le
      by_cases hn0 : n = 0
      · subst hn0
        have heq : r = (scaleL 1 : ℝ) := le_antisymm hr_le hr
        refine ⟨1, le_rfl, hr, ?_⟩
        rw [heq]
        exact_mod_cast (le_of_lt (scaleL_lt_succ 1))
      · have hn1 : 1 ≤ n := by omega
        rcases le_total (scaleL n : ℝ) r with hge | hle
        · exact ⟨n, hn1, hge, hr_le⟩
        · exact ih hn1 hle
  let N_top : ℕ := ⌈r⌉₊ + 1
  have hr_top : r ≤ (scaleL N_top : ℝ) := by
    have h1 : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
    have h2 : 243 + N_top ≤ scaleL N_top := scaleL_ge_add N_top
    have h2R : (243 : ℝ) + (N_top : ℝ) ≤ (scaleL N_top : ℝ) := by exact_mod_cast h2
    have hNR : (N_top : ℝ) = (⌈r⌉₊ : ℝ) + 1 := by dsimp [N_top]; push_cast; rfl
    linarith
  exact haux N_top (by dsimp [N_top]; omega) hr_top

/-- Translated `2 L_{m+1}`-row block `[2 q P - P, 2 q P + P)`. -/
def translatedBlock (m : ℕ) (q : ℤ) : Finset ℤ :=
  Finset.Ico (2 * q * (scaleL (m + 1) : ℤ) - (scaleL (m + 1) : ℤ))
    (2 * q * (scaleL (m + 1) : ℤ) + (scaleL (m + 1) : ℤ))

lemma translatedBlock_disjoint (m : ℕ) {q₁ q₂ : ℤ} (hne : q₁ ≠ q₂) :
    Disjoint (translatedBlock m q₁) (translatedBlock m q₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  simp only [translatedBlock, Finset.mem_Ico] at hj₁ hj₂
  have hP : (0 : ℤ) < (scaleL (m + 1) : ℤ) := by exact_mod_cast (scaleL_pos (m + 1))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : q₁ + 1 ≤ q₂ := by omega
    nlinarith
  · have hle : q₂ + 1 ≤ q₁ := by omega
    nlinarith

lemma sum_translatedBlock_eq (m : ℕ) (q : ℤ) (F : ℤ → ℝ) :
    (∑ i ∈ translatedBlock m q, F i) =
      ∑ j : BlockIdx (m + 1), F (2 * q * (scaleL (m + 1) : ℤ) + j.1) := by
  rw [show (∑ j : BlockIdx (m + 1), F (2 * q * (scaleL (m + 1) : ℤ) + j.1)) =
      ∑ j ∈ (blockFinset (m + 1)).attach, F (2 * q * (scaleL (m + 1) : ℤ) + j.1) from rfl,
    Finset.sum_attach (blockFinset (m + 1)) (fun j => F (2 * q * (scaleL (m + 1) : ℤ) + j))]
  symm
  refine Finset.sum_bij (fun (j : ℤ) _ => 2 * q * (scaleL (m + 1) : ℤ) + j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [blockFinset, translatedBlock, Finset.mem_Ico] at hj ⊢
    omega
  · intro j₁ _ j₂ _ heq
    linarith
  · intro i hi
    refine ⟨i - 2 * q * (scaleL (m + 1) : ℤ), ?_, by ring⟩
    simp only [blockFinset, translatedBlock, Finset.mem_Ico] at hi ⊢
    omega
  · intro j _
    rfl

/-- Discrepancy of `beckShiftRaw` on any single translated `2 L_{m+1}`-block (`m ≥ 1`). -/
lemma translatedBlock_beckShiftRaw_discrepancy_le {m : ℕ} (hm1 : 1 ≤ m) (q : ℤ)
    (x : Plane) {r : ℝ} (hr_lo : (scaleL m : ℝ) ≤ r) (hr_hi : r ≤ (scaleL (m + 1) : ℝ)) :
    |(∑ i ∈ translatedBlock m q, diskRowCount (x 0) (x 1) r i (beckShiftRaw i)) -
      (∑ i ∈ translatedBlock m q, chordLen (x 1) r i)| ≤
      150 * Real.sqrt (r * Real.log r) := by
  rw [sum_translatedBlock_eq, sum_translatedBlock_eq]
  obtain ⟨ω_good, Δ, η, z, hgood, hη, hshift⟩ :=
    exists_goodBand_approx_on_translated_block hm1 q
  set c : ℤ := 2 * q * (scaleL (m + 1) : ℤ)
  have hcnt_eq : ∀ j : BlockIdx (m + 1),
      diskRowCount (x 0) (x 1) r (c + j.1) (beckShiftRaw (c + j.1)) =
        diskRowCount (x 0 - Δ) (x 1 - (c : ℝ)) r j.1
          (gridShift (gridRes (m + 1)) (ω_good j) + η j) := by
    intro j
    have hs := hshift j
    change beckShiftRaw (c + j.1) = _ at hs
    rw [hs, diskRowCount_shift_row, diskRowCount_add_int_theta]
    have hrew :
        gridShift (gridRes (m + 1)) (ω_good j) + Δ + η j =
          (gridShift (gridRes (m + 1)) (ω_good j) + η j) + Δ := by ring
    rw [hrew, diskRowCount_shift_theta]
  have hchord_eq : ∀ j : BlockIdx (m + 1),
      chordLen (x 1) r (c + j.1) = chordLen (x 1 - (c : ℝ)) r j.1 :=
    fun j => chordLen_shift_row (x 1) r c j.1
  simp_rw [hcnt_eq, hchord_eq]
  exact singleBlock_discrepancy_le hm1 hgood (x 0 - Δ) (x 1 - (c : ℝ)) hr_lo hr_hi η hη

/-- **Beck's Explicit Row-Selector Upper Bound (`C = 640`, `r ≥ L_1`):**
`Set.range (rowSelector beckShift)` achieves circle discrepancy `≤ 640 * √(r * log r)` uniformly
over all disk centers `x : Plane` and all radii `r ≥ L_1 = 243^4`. -/
theorem beck_1987_rowSelector_upper_bound :
    ∀ ⦃r : ℝ⦄, (scaleL 1 : ℝ) ≤ r →
      ∀ x : Plane,
        |((Set.range (rowSelector beckShift) ∩ Metric.closedBall x r).ncard : ℝ) -
            Real.pi * r ^ 2| ≤
          640 * Real.sqrt (r * Real.log r) := by
  intro r hr x
  obtain ⟨m, hm1, hr_lo, hr_hi⟩ := exists_band_of_ge_scaleL_one hr
  let P : ℕ := scaleL (m + 1)
  have hL_ge : (243 : ℝ) ≤ (scaleL m : ℝ) := by exact_mod_cast (scaleL_ge_243 m)
  have hr_ge_243 : (243 : ℝ) ≤ r := le_trans hL_ge hr_lo
  have hr_nn : 0 ≤ r := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (scaleL_pos (m + 1))
  set q₀ : ℤ := ⌊x 1 / (2 * (P : ℝ))⌋
  let Qset : Finset ℤ := Finset.Icc (q₀ - 1) (q₀ + 2)
  let J : Finset ℤ := Qset.biUnion (translatedBlock m)
  -- Verify `Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋ ⊆ J`
  have hsub : Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋ ⊆ J := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj_lo_real : x 1 - (P : ℝ) ≤ (j : ℝ) := by
      have hce := Int.le_ceil (x 1 - r)
      have hj1 : (⌈x 1 - r⌉ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      dsimp [P]; linarith
    have hj_hi_real : (j : ℝ) ≤ x 1 + (P : ℝ) := by
      have hfl := Int.floor_le (x 1 + r)
      have hj2 : (j : ℝ) ≤ (⌊x 1 + r⌋ : ℝ) := by exact_mod_cast hj.2
      dsimp [P]; linarith
    have hq₀_lo : 2 * (q₀ : ℝ) * (P : ℝ) ≤ x 1 := by
      have h := Int.floor_le (x 1 / (2 * (P : ℝ)))
      have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * (P : ℝ) by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      dsimp [q₀]; linarith
    have hq₀_hi : x 1 < 2 * ((q₀ : ℝ) + 1) * (P : ℝ) := by
      have h := Int.lt_floor_add_one (x 1 / (2 * (P : ℝ)))
      have hmul := mul_lt_mul_of_pos_right h (show 0 < 2 * (P : ℝ) by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      dsimp [q₀]; linarith
    have hj_lo_2P : 2 * ((q₀ - 1 : ℤ) : ℝ) * (P : ℝ) - (P : ℝ) ≤ (j : ℝ) := by
      push_cast; linarith
    have hj_hi_2P : (j : ℝ) < 2 * ((q₀ + 2 : ℤ) : ℝ) * (P : ℝ) + (P : ℝ) := by
      push_cast; linarith
    set q : ℤ := ⌊((j : ℝ) + (P : ℝ)) / (2 * (P : ℝ))⌋
    have hq_real_lo : 2 * (q : ℝ) * (P : ℝ) - (P : ℝ) ≤ (j : ℝ) := by
      have h := Int.floor_le (((j : ℝ) + (P : ℝ)) / (2 * (P : ℝ)))
      have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * (P : ℝ) by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      dsimp only [q]
      linarith
    have hq_real_hi : (j : ℝ) < 2 * (q : ℝ) * (P : ℝ) + (P : ℝ) := by
      have h := Int.lt_floor_add_one (((j : ℝ) + (P : ℝ)) / (2 * (P : ℝ)))
      have hmul := mul_lt_mul_of_pos_right h (show 0 < 2 * (P : ℝ) by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      dsimp only [q]
      linarith
    have hq_block : 2 * q * (P : ℤ) - (P : ℤ) ≤ j ∧ j < 2 * q * (P : ℤ) + (P : ℤ) := by
      have h1 : ((2 * q * (P : ℤ) - (P : ℤ) : ℤ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith
      have h2 : (j : ℝ) < ((2 * q * (P : ℤ) + (P : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hq_lo_idx : q₀ - 1 ≤ q := by
      have hmul_lt : 2 * ((q₀ - 1 : ℤ) : ℝ) * (P : ℝ) < 2 * ((q + 1 : ℤ) : ℝ) * (P : ℝ) := by
        push_cast; linarith
      have hlt_real : ((q₀ - 1 : ℤ) : ℝ) < ((q + 1 : ℤ) : ℝ) := by
        have := lt_of_mul_lt_mul_right hmul_lt (le_of_lt hP_pos)
        linarith
      have hlt_int : q₀ - 1 < q + 1 := by exact_mod_cast hlt_real
      omega
    have hq_hi_idx : q ≤ q₀ + 2 := by
      have hmul_lt : 2 * ((q - 1 : ℤ) : ℝ) * (P : ℝ) < 2 * ((q₀ + 2 : ℤ) : ℝ) * (P : ℝ) := by
        push_cast; linarith
      have hlt_real : ((q - 1 : ℤ) : ℝ) < ((q₀ + 2 : ℤ) : ℝ) := by
        have := lt_of_mul_lt_mul_right hmul_lt (le_of_lt hP_pos)
        linarith
      have hlt_int : q - 1 < q₀ + 2 := by exact_mod_cast hlt_real
      omega
    simp only [J, Qset, Finset.mem_biUnion, Finset.mem_Icc, translatedBlock, Finset.mem_Ico]
    exact ⟨q, ⟨hq_lo_idx, hq_hi_idx⟩, hq_block⟩
  -- Decompose disk count and chord sum across the 4 disjoint blocks `q ∈ Qset`
  rw [range_rowSelector_beckShift_eq,
    ncard_range_rowSelector_eq_sum_diskRowCount_of_subset beckShiftRaw x hr_nn hsub]
  have hchord_J :
      (∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋, chordLen (x 1) r j) =
        ∑ j ∈ J, chordLen (x 1) r j :=
    sum_chordLen_eq_of_subset (x 1) hr_nn hsub
  have hdisj : (Qset : Set ℤ).PairwiseDisjoint (translatedBlock m) :=
    fun _ _ _ _ hne => translatedBlock_disjoint m hne
  have hsum_cnt :
      (∑ j ∈ J, diskRowCount (x 0) (x 1) r j (beckShiftRaw j)) =
        ∑ q ∈ Qset, ∑ i ∈ translatedBlock m q,
          diskRowCount (x 0) (x 1) r i (beckShiftRaw i) :=
    Finset.sum_biUnion hdisj
  have hsum_ch :
      (∑ j ∈ J, chordLen (x 1) r j) =
        ∑ q ∈ Qset, ∑ i ∈ translatedBlock m q, chordLen (x 1) r i :=
    Finset.sum_biUnion hdisj
  have hQcard : Qset.card = 4 := by
    dsimp [Qset]
    rw [Int.card_Icc]
    omega
  have hdisc_chord :
      |(∑ j ∈ J, diskRowCount (x 0) (x 1) r j (beckShiftRaw j)) -
        (∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋, chordLen (x 1) r j)| ≤
        600 * Real.sqrt (r * Real.log r) := by
    rw [hchord_J, hsum_cnt, hsum_ch, ← Finset.sum_sub_distrib]
    calc
      |∑ q ∈ Qset,
          ((∑ i ∈ translatedBlock m q, diskRowCount (x 0) (x 1) r i (beckShiftRaw i)) -
            (∑ i ∈ translatedBlock m q, chordLen (x 1) r i))|
          ≤ ∑ q ∈ Qset,
              |(∑ i ∈ translatedBlock m q, diskRowCount (x 0) (x 1) r i (beckShiftRaw i)) -
                (∑ i ∈ translatedBlock m q, chordLen (x 1) r i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Qset, (150 * Real.sqrt (r * Real.log r)) :=
            Finset.sum_le_sum fun q _ =>
              translatedBlock_beckShiftRaw_discrepancy_le hm1 q x hr_lo hr_hi
      _ = 600 * Real.sqrt (r * Real.log r) := by
            rw [Finset.sum_const, hQcard, nsmul_eq_mul]
            norm_num
            ring
  have harea_approx :
      |(∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋, chordLen (x 1) r j) - Real.pi * r ^ 2| ≤
        40 * Real.sqrt (r * Real.log r) := by
    have h20 := abs_sum_chordLen_sub_pi_mul_sq_le (x 1) (show (2 : ℝ) ≤ r by linarith)
    have hsqrt_le := (one_le_sqrt_mul_log_of_ge_243 hr_ge_243).2
    linarith
  have htri :
      |(∑ j ∈ J, diskRowCount (x 0) (x 1) r j (beckShiftRaw j)) - Real.pi * r ^ 2| ≤
        |(∑ j ∈ J, diskRowCount (x 0) (x 1) r j (beckShiftRaw j)) -
          (∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋, chordLen (x 1) r j)| +
        |(∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋, chordLen (x 1) r j) - Real.pi * r ^ 2| := by
    have hrew :
        (∑ j ∈ J, diskRowCount (x 0) (x 1) r j (beckShiftRaw j)) - Real.pi * r ^ 2 =
          ((∑ j ∈ J, diskRowCount (x 0) (x 1) r j (beckShiftRaw j)) -
            (∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋, chordLen (x 1) r j)) +
          ((∑ j ∈ Finset.Icc ⌈x 1 - r⌉ ⌊x 1 + r⌋, chordLen (x 1) r j) - Real.pi * r ^ 2) := by
      ring
    rw [hrew]
    exact abs_add_le _ _
  linarith

/-- **Beck (1987, Theorem 2B) Global Point-Set `O(√(r log r))` Upper Bound (Explicit `Set.ncard` Form):**
There exists an infinite locally-finite planar point set `A ⊆ ℝ²` and `C > 0` such that
`||A ∩ B(x, r)| - π r²| ≤ C √(r log r)` uniformly over all `x ∈ ℝ²` for all sufficiently large `r`. -/
theorem beck_1987_upper_bound_explicit :
    ∃ (A : Set Plane) (C : ℝ),
      A.Infinite ∧
      (∀ (x : Plane) (r : ℝ), (A ∩ Metric.closedBall x r).Finite) ∧
      0 < C ∧
      ∀ᶠ r : ℝ in Filter.atTop,
        ∀ x : Plane,
          |((A ∩ Metric.closedBall x r).ncard : ℝ) - Real.pi * r ^ 2| ≤
            C * Real.sqrt (r * Real.log r) := by
  obtain ⟨hinf, hfin⟩ := rowSelector_isLocallyFinitePointSet beckShift_mem_unitInterval
  refine ⟨Set.range (rowSelector beckShift), 640, hinf, hfin, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨(scaleL 1 : ℝ), fun r hr x => beck_1987_rowSelector_upper_bound hr x⟩

private lemma card_latticeWindow_axis_le (t : ℝ) (N : ℕ) :
    (Finset.Icc (⌊t - (N : ℝ)⌋ - 1) (⌈t + (N : ℝ)⌉ + 1)).card ≤ 2 * N + 5 := by
  rw [Int.card_Icc]
  have hcl : (⌈t + (N : ℝ)⌉ : ℝ) < t + (N : ℝ) + 1 := Int.ceil_lt_add_one (t + (N : ℝ))
  have hfl : t - (N : ℝ) - 1 < (⌊t - (N : ℝ)⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one (t - (N : ℝ))]
  have hdiff_real :
      ((⌈t + (N : ℝ)⌉ + 1 + 1 - (⌊t - (N : ℝ)⌋ - 1) : ℤ) : ℝ) <
        ((2 * N + 5 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hdiff_int : ⌈t + (N : ℝ)⌉ + 1 + 1 - (⌊t - (N : ℝ)⌋ - 1) < ((2 * N + 5 : ℕ) : ℤ) := by
    exact_mod_cast hdiff_real
  omega

private lemma card_latticeWindow_nat_le (x : Plane) (N : ℕ) :
    (latticeWindow x (N : ℝ)).card ≤ (2 * N + 5) ^ 2 := by
  unfold latticeWindow
  have hmax : max (N : ℝ) 0 = (N : ℝ) := max_eq_left (Nat.cast_nonneg N)
  simp only [hmax, Finset.card_product, sq]
  exact Nat.mul_le_mul (card_latticeWindow_axis_le (x 0) N) (card_latticeWindow_axis_le (x 1) N)

/-- **Uniform Running-Radius Global Point-Set `O(√(r log r))` Upper Bound (Beck 1987, Theorem 2B,
Strengthening `FormalConjectures/ErdosProblems/989.lean` to True Global-Set Quantifier Scope):**
There exists a *single fixed global* infinite locally-finite planar point set `A ⊆ ℝ²` and `C > 0`
such that for all sufficiently large `r`, *every* closed disk of radius `ρ ∈ (0, r]` and center
`x ∈ ℝ²` has discrepancy strictly less than `C * √(r log r)`. -/
theorem erdos_989_variants_upper_global :
    ∃ (A : Set Plane) (C : ℝ),
      IsLocallyFinitePointSet A ∧ 0 < C ∧
        ∀ᶠ r : ℝ in Filter.atTop,
          ∀ ρ ∈ Set.Ioc (0 : ℝ) r, ∀ x : Plane,
            |((A ∩ Metric.closedBall x ρ).ncard : ℝ) - Real.pi * ρ ^ 2| <
              C * Real.sqrt (r * Real.log r) := by
  let A : Set Plane := Set.range (rowSelector beckShift)
  have hsel : IsUnitCellSelector (rowSelector beckShift) :=
    rowSelector_isUnitCellSelector beckShift_mem_unitInterval
  have hA : IsLocallyFinitePointSet A := hsel.isLocallyFinitePointSet_range
  let N₁ : ℕ := scaleL 1
  let R₁ : ℝ := (N₁ : ℝ)
  have hR₁_ge : (243 : ℝ) ≤ R₁ := by
    dsimp [R₁, N₁]
    exact_mod_cast (scaleL_ge_243 1)
  let M₀ : ℝ := (((2 * N₁ + 5) ^ 2 : ℕ) : ℝ) + Real.pi * R₁ ^ 2
  have hM₀_nonneg : 0 ≤ M₀ := by positivity
  refine ⟨A, 641, hA, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max R₁ ((2 * M₀) ^ 2), fun r hr ρ hρIoc x => ?_⟩
  have hr_R₁ : R₁ ≤ r := le_trans (le_max_left _ _) hr
  have hr_243 : (243 : ℝ) ≤ r := le_trans hR₁_ge hr_R₁
  have h1_sqrt : 1 ≤ Real.sqrt (r * Real.log r) := (one_le_sqrt_mul_log_of_ge_243 hr_243).1
  have hsqrt_le : Real.sqrt r ≤ 2 * Real.sqrt (r * Real.log r) :=
    (one_le_sqrt_mul_log_of_ge_243 hr_243).2
  by_cases hρ_ge : R₁ ≤ ρ
  · have hbd := beck_1987_rowSelector_upper_bound hρ_ge x
    have hρ_243 : (243 : ℝ) ≤ ρ := le_trans hR₁_ge hρ_ge
    have hlog_nn : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
    have hlog_le : Real.log ρ ≤ Real.log r := Real.log_le_log (by linarith) hρIoc.2
    have hprod_le : ρ * Real.log ρ ≤ r * Real.log r :=
      mul_le_mul hρIoc.2 hlog_le hlog_nn (by linarith)
    have hsq_mono : Real.sqrt (ρ * Real.log ρ) ≤ Real.sqrt (r * Real.log r) :=
      Real.sqrt_le_sqrt hprod_le
    linarith
  · have hρ_le : ρ ≤ R₁ := le_of_not_ge hρ_ge
    have hsub1 : A ∩ Metric.closedBall x ρ ⊆ A ∩ Metric.closedBall x R₁ :=
      Set.inter_subset_inter_right A (Metric.closedBall_subset_closedBall hρ_le)
    have hsub2 : A ∩ Metric.closedBall x R₁ ⊆
        ↑((latticeWindow x R₁).image (rowSelector beckShift)) :=
      hsel.range_inter_closedBall_subset x R₁
    have hncard_nat : (A ∩ Metric.closedBall x ρ).ncard ≤ (2 * N₁ + 5) ^ 2 := by
      calc
        (A ∩ Metric.closedBall x ρ).ncard
            ≤ (↑((latticeWindow x R₁).image (rowSelector beckShift)) : Set Plane).ncard :=
          Set.ncard_le_ncard (Set.Subset.trans hsub1 hsub2)
            ((latticeWindow x R₁).image _).finite_toSet
        _ = ((latticeWindow x R₁).image (rowSelector beckShift)).card := Set.ncard_coe_finset _
        _ ≤ (latticeWindow x R₁).card := Finset.card_image_le
        _ ≤ (2 * N₁ + 5) ^ 2 := card_latticeWindow_nat_le x N₁
    have hncard_real :
        ((A ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ (((2 * N₁ + 5) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hncard_nat
    have hρ_sq : ρ ^ 2 ≤ R₁ ^ 2 := by
      have hmul := mul_self_le_mul_self (le_of_lt hρIoc.1) hρ_le
      simpa [← sq] using hmul
    have harea_le : Real.pi * ρ ^ 2 ≤ Real.pi * R₁ ^ 2 :=
      mul_le_mul_of_nonneg_left hρ_sq (le_of_lt Real.pi_pos)
    have habs_le : |((A ∩ Metric.closedBall x ρ).ncard : ℝ) - Real.pi * ρ ^ 2| ≤ M₀ := by
      have hnn1 : (0 : ℝ) ≤ ((A ∩ Metric.closedBall x ρ).ncard : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ Real.pi * ρ ^ 2 := by positivity
      rw [abs_le]
      dsimp [M₀]
      exact ⟨by linarith, by linarith⟩
    have hr_M : (2 * M₀) ^ 2 ≤ r := le_trans (le_max_right _ _) hr
    have h2M_le : 2 * M₀ ≤ Real.sqrt r := by
      calc
        2 * M₀ = Real.sqrt ((2 * M₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hr_M
    have hM_le_sqrt : M₀ ≤ Real.sqrt (r * Real.log r) := by linarith
    linarith

/-- **Exact `FormalConjectures/ErdosProblems/989.lean` (`erdos_989.variants.upper`) Upper Bound:**
Immediate corollary of `erdos_989_variants_upper_global` (using our single fixed global point set
`A = Set.range (rowSelector beckShift)` across all large scales `r`). -/
theorem erdos_989_variants_upper :
    ∃ C : ℝ, ∀ᶠ r : ℝ in Filter.atTop, ∃ A : Set Plane, IsLocallyFinitePointSet A ∧
      ∀ ρ ∈ Set.Ioc (0 : ℝ) r, ∀ x : Plane,
        |((A ∩ Metric.closedBall x ρ).ncard : ℝ) - Real.pi * ρ ^ 2| <
          C * Real.sqrt (r * Real.log r) := by
  obtain ⟨A, C, hA, _, hev⟩ := erdos_989_variants_upper_global
  exact ⟨C, hev.mono fun r hr => ⟨A, hA, hr⟩⟩

end Erdos989
