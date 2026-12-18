# Erdős Problem 989 (`JSP-000822`): Beck's Planar Circle Discrepancy Theorem in Lean 4

**Authors:** Tyler Wildberger and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · `0` custom axioms · `0` `native_decide`

Unconditional, `sorry`-free Lean 4.36.0 formalization of [Erdős Problem #989](https://www.erdosproblems.com/989) (`JSP-000822`), resolved by József Beck (*"Irregularities of distribution. I"*, *Acta Mathematica* **159** (1987), 1–49):

$$f_A(r) = \sup_{x \in \mathbb{R}^2} \big| |A \cap \overline{B}(x, r)| - \pi r^2 \big|.$$

1. **Sharp Universal $\sqrt{R}$ Lower Bound (`Erdos989Challenge.erdos_989.variants.lower`, `Erdos989Challenge.erdos_989`, `Erdos989Challenge.beck_1987_lower_bound_sqrt`, `Erdos989Challenge.erdos_989_unbounded`):** There exists an absolute constant $c > 0$ such that for *every* infinite discrete planar subset $A \subseteq \mathbb{R}^2$ and *every* $r \ge 1$, $\sup_{0 < \rho \le r} f_A(\rho) > c \sqrt{r}$ (and $\ge c \sqrt{R}$ in `ℝ≥0∞` for arbitrary $A \subseteq \mathbb{R}^2$, hence $f_A(r)$ is unbounded for every $A \subseteq \mathbb{R}^2$).
2. **Global Infinite Point-Set $\sqrt{r \log r}$ Upper Bound (`Erdos989Challenge.erdos_989.variants.upper_global`, `Erdos989Challenge.erdos_989.variants.upper`, `Erdos989Challenge.beck_1987_upper_bound`, `Erdos989Challenge.beck_1987_upper_bound_explicit`):** There exists a *single global* infinite locally-finite planar point set $A \subseteq \mathbb{R}^2$ and a constant $C > 0$ such that for all sufficiently large radii $r$, $\sup_{0 < \rho \le r} f_A(\rho) < C \sqrt{r \log r}$ uniformly over all disk centers $x \in \mathbb{R}^2$.

All ten exported challenge theorems — including direct stock-Mathlib counterparts of all three theorems in Google DeepMind's [`FormalConjectures/ErdosProblems/989.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/989.lean) (`erdos_989`, `erdos_989.variants.lower`, and `erdos_989.variants.upper`) plus the strengthened global-set variant `erdos_989.variants.upper_global` and `jsp_000822_erdos_989_two_sided` — are unconditionally proved across 12 `sorry`-free library modules (`Erdos989/Basic.lean`, `UnitCellPartition.lean`, `LowerReduction.lean`, `DiskFourierODE.lean`, `DiskFourier.lean`, `LowerBound.lean`, `RowSelector.lean`, `ChordQuadrature.lean`, `ChordAreaApprox.lean`, `FiniteRowProbability.lean`, `MultiscaleBlocks.lean`, and `UpperBound.lean`), verified to depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Reproduction

```bash
lake exe cache get
lake build --wfail Erdos989 Solution
lake build Challenge Audit
lake env leanchecker --fresh Solution
./scripts/verify-comparator.sh
```

## Acknowledgements

This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).
