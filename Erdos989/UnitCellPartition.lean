module

public import Erdos989.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval

/-!
# Unit-Cell Planar Partition & Selector Local-Finiteness Foundation (`Erdos989.UnitCellPartition`)

Authors: Tyler Wildberger and Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Proves the `sorry`-free geometric base layer for Milestone B (`BLUEPRINT_ERDOS_989_BECK_1987.md` §3):
1. `unitCell (p : ℤ × ℤ)` partitions `Plane = EuclideanSpace ℝ (Fin 2)` into pairwise-disjoint
   half-open unit squares `[p.1, p.1 + 1) × [p.2, p.2 + 1)` via `cellOf x = (⌊x 0⌋, ⌊x 1⌋)`.
2. Every unit square has Euclidean diameter at most `√2` (`dist_le_sqrt_two_of_mem_unitCell`).
3. Any unit-cell point selector `f : ℤ × ℤ → Plane` (`∀ p, f p ∈ unitCell p`) is injective, and its
   range `A = Set.range f` is unconditionally an infinite locally-finite planar point set
   (`isLocallyFinitePointSet_range`), with `A ∩ closedBall x r` contained in the image of an
   explicit finite lattice box `latticeWindow x r : Finset (ℤ × ℤ)`.
-/

@[expose] public section

namespace Erdos989

/-- Half-open axis-aligned unit square `[p.1, p.1 + 1) × [p.2, p.2 + 1)` in `ℝ²`. -/
def unitCell (p : ℤ × ℤ) : Set Plane :=
  {x : Plane | (p.1 : ℝ) ≤ x 0 ∧ x 0 < (p.1 : ℝ) + 1 ∧ (p.2 : ℝ) ≤ x 1 ∧ x 1 < (p.2 : ℝ) + 1}

/-- Unique lattice cell index `(⌊x₀⌋, ⌊x₁⌋)` containing `x ∈ ℝ²`. -/
noncomputable def cellOf (x : Plane) : ℤ × ℤ :=
  (⌊x 0⌋, ⌊x 1⌋)

lemma mem_unitCell_cellOf (x : Plane) : x ∈ unitCell (cellOf x) :=
  ⟨Int.floor_le (x 0), Int.lt_floor_add_one (x 0),
   Int.floor_le (x 1), Int.lt_floor_add_one (x 1)⟩

lemma cellOf_eq_of_mem_unitCell {x : Plane} {p : ℤ × ℤ} (hx : x ∈ unitCell p) :
    cellOf x = p := by
  rcases hx with ⟨h0l, h0u, h1l, h1u⟩
  ext
  · exact Int.floor_eq_iff.mpr ⟨h0l, h0u⟩
  · exact Int.floor_eq_iff.mpr ⟨h1l, h1u⟩

lemma unitCell_pairwiseDisjoint :
    Pairwise fun p q : ℤ × ℤ => Disjoint (unitCell p) (unitCell q) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hxp hxq
  exact hpq ((cellOf_eq_of_mem_unitCell hxp).symm.trans (cellOf_eq_of_mem_unitCell hxq))

lemma iUnion_unitCell : (⋃ p : ℤ × ℤ, unitCell p) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨cellOf x, mem_unitCell_cellOf x⟩

/-- Coordinate differences are bounded by Euclidean distance in `Plane = EuclideanSpace ℝ (Fin 2)`. -/
lemma abs_sub_apply_le_dist (x y : Plane) (i : Fin 2) :
    |x i - y i| ≤ dist x y := by
  simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) i

/-- Every half-open unit cell `[i, i+1) × [j, j+1)` has Euclidean diameter at most `√2`. -/
lemma dist_le_sqrt_two_of_mem_unitCell {x y : Plane} {p : ℤ × ℤ}
    (hx : x ∈ unitCell p) (hy : y ∈ unitCell p) :
    dist x y ≤ Real.sqrt 2 := by
  rcases hx with ⟨hx0l, hx0u, hx1l, hx1u⟩
  rcases hy with ⟨hy0l, hy0u, hy1l, hy1u⟩
  have hd0 : |x 0 - y 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd1 : |x 1 - y 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq0 : (x 0 - y 0) ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (show |x 0 - y 0| ≤ |1| by simpa using hd0)
    simpa using this
  have hsq1 : (x 1 - y 1) ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (show |x 1 - y 1| ≤ |1| by simpa using hd1)
    simpa using this
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.dist_eq, sq_abs]
  linarith

/-- A map `f : ℤ × ℤ → Plane` is a unit-cell selector if `f p ∈ unitCell p` for every `p ∈ ℤ²`. -/
def IsUnitCellSelector (f : ℤ × ℤ → Plane) : Prop :=
  ∀ p : ℤ × ℤ, f p ∈ unitCell p

lemma IsUnitCellSelector.cellOf_apply {f : ℤ × ℤ → Plane} (hf : IsUnitCellSelector f)
    (p : ℤ × ℤ) : cellOf (f p) = p :=
  cellOf_eq_of_mem_unitCell (hf p)

lemma IsUnitCellSelector.injective {f : ℤ × ℤ → Plane} (hf : IsUnitCellSelector f) :
    Function.Injective f := by
  intro p q hpq
  rw [← hf.cellOf_apply p, ← hf.cellOf_apply q, hpq]

/-- Explicit finite lattice box containing all unit cells that can meet `closedBall x r`. -/
noncomputable def latticeWindow (x : Plane) (r : ℝ) : Finset (ℤ × ℤ) :=
  let R := max r 0
  Finset.Icc (⌊x 0 - R⌋ - 1) (⌈x 0 + R⌉ + 1) ×ˢ
    Finset.Icc (⌊x 1 - R⌋ - 1) (⌈x 1 + R⌉ + 1)

lemma mem_latticeWindow_of_mem_unitCell_of_mem_closedBall {x y : Plane} {r : ℝ} {p : ℤ × ℤ}
    (hp : y ∈ unitCell p) (hb : y ∈ Metric.closedBall x r) :
    p ∈ latticeWindow x r := by
  rcases hp with ⟨h0l, h0u, h1l, h1u⟩
  rw [Metric.mem_closedBall] at hb
  set R := max r 0
  have hrR : dist y x ≤ R := le_trans hb (le_max_left r 0)
  have hc0 := abs_le.mp (le_trans (abs_sub_apply_le_dist y x 0) hrR)
  have hc1 := abs_le.mp (le_trans (abs_sub_apply_le_dist y x 1) hrR)
  have hp0_ge : ⌊x 0 - R⌋ - 1 ≤ p.1 := by
    have hlt : (⌊x 0 - R⌋ - 1 : ℝ) < (p.1 : ℝ) := by
      have hfl : (⌊x 0 - R⌋ : ℝ) ≤ x 0 - R := Int.floor_le (x 0 - R)
      linarith
    have : ⌊x 0 - R⌋ - 1 < p.1 := by exact_mod_cast hlt
    omega
  have hp0_le : p.1 ≤ ⌈x 0 + R⌉ + 1 := by
    have hlt : (p.1 : ℝ) < (⌈x 0 + R⌉ + 1 : ℝ) := by
      have hcl : x 0 + R ≤ (⌈x 0 + R⌉ : ℝ) := Int.le_ceil (x 0 + R)
      linarith
    have : p.1 < ⌈x 0 + R⌉ + 1 := by exact_mod_cast hlt
    omega
  have hp1_ge : ⌊x 1 - R⌋ - 1 ≤ p.2 := by
    have hlt : (⌊x 1 - R⌋ - 1 : ℝ) < (p.2 : ℝ) := by
      have hfl : (⌊x 1 - R⌋ : ℝ) ≤ x 1 - R := Int.floor_le (x 1 - R)
      linarith
    have : ⌊x 1 - R⌋ - 1 < p.2 := by exact_mod_cast hlt
    omega
  have hp1_le : p.2 ≤ ⌈x 1 + R⌉ + 1 := by
    have hlt : (p.2 : ℝ) < (⌈x 1 + R⌉ + 1 : ℝ) := by
      have hcl : x 1 + R ≤ (⌈x 1 + R⌉ : ℝ) := Int.le_ceil (x 1 + R)
      linarith
    have : p.2 < ⌈x 1 + R⌉ + 1 := by exact_mod_cast hlt
    omega
  simp only [latticeWindow, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨hp0_ge, hp0_le⟩, ⟨hp1_ge, hp1_le⟩⟩

lemma IsUnitCellSelector.range_inter_closedBall_subset {f : ℤ × ℤ → Plane}
    (hf : IsUnitCellSelector f) (x : Plane) (r : ℝ) :
    Set.range f ∩ Metric.closedBall x r ⊆ ↑((latticeWindow x r).image f) := by
  classical
  rintro y ⟨⟨p, rfl⟩, hb⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨p, mem_latticeWindow_of_mem_unitCell_of_mem_closedBall (hf p) hb, rfl⟩

/-- **Main Foundation Theorem:** Every unit-cell point selector `f : ℤ × ℤ → Plane` defines a
global infinite locally-finite planar point set `Set.range f ⊆ ℝ²`. -/
theorem IsUnitCellSelector.isLocallyFinitePointSet_range {f : ℤ × ℤ → Plane}
    (hf : IsUnitCellSelector f) :
    IsLocallyFinitePointSet (Set.range f) := by
  classical
  refine ⟨Set.infinite_range_of_injective hf.injective, fun x r => ?_⟩
  exact ((latticeWindow x r).image f).finite_toSet.subset (hf.range_inter_closedBall_subset x r)

end Erdos989
