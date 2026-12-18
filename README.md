# Erdős Problem 989 (`JSP-000822`): Beck's Planar Circle Discrepancy Theorem in Lean 4

**Authors:** Tyler Wildberger and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · `0` custom axioms · `0` `native_decide`

Unconditional, `sorry`-free Lean 4.36.0 formalization of [Erdős Problem #989](https://www.erdosproblems.com/989) (`JSP-000822`), resolved by József Beck (*"Irregularities of distribution. I"*, *Acta Mathematica* **159** (1987), 1–49):

$$f_A(r) = \sup_{x \in \mathbb{R}^2} \big| |A \cap \overline{B}(x, r)| - \pi r^2 \big|.$$

1. **Universal Lower Bound (`Erdos989Challenge.beck_1987_lower_bound`, `Erdos989Challenge.erdos_989_unbounded`):** There exists an absolute constant $c > 0$ such that for *every* planar subset $A \subseteq \mathbb{R}^2$ and all sufficiently large $R$, $\sup_{0 < r \le R} f_A(r) \ge c R^{1/4}$ (hence $f_A(r)$ is unbounded for every $A \subseteq \mathbb{R}^2$).
2. **Global Infinite Point-Set Upper Bound (`Erdos989Challenge.beck_1987_upper_bound`, `Erdos989Challenge.beck_1987_upper_bound_explicit`):** There exists a *single global* infinite locally-finite planar point set $A \subseteq \mathbb{R}^2$ and a constant $C > 0$ such that for all sufficiently large radii $r$, $f_A(r) \le C \sqrt{r \log r}$ uniformly over all disk centers $x \in \mathbb{R}^2$.

All five exported challenge theorems (`erdos_989_unbounded`, `beck_1987_lower_bound`, `beck_1987_upper_bound`, `beck_1987_upper_bound_explicit`, and `jsp_000822_erdos_989_two_sided`) are unconditionally proved across 12 `sorry`-free library modules (`Erdos989/Basic.lean`, `UnitCellPartition.lean`, `LowerReduction.lean`, `DiskFourierODE.lean`, `DiskFourier.lean`, `LowerBound.lean`, `RowSelector.lean`, `ChordQuadrature.lean`, `ChordAreaApprox.lean`, `FiniteRowProbability.lean`, `MultiscaleBlocks.lean`, and `UpperBound.lean`), verified to depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Acknowledgements

This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).
