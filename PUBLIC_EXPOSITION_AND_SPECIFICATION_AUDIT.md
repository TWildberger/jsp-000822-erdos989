# Public Mathematical Exposition & Specification Audit: Erdős Problem #989 (`JSP-000822`, Beck's Planar Circle Discrepancy Theorem)

**Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539)) and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*, [ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998))[^funding]  
**Problem Identifiers:** [`JSP-000822`](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0801-0900.md#JSP-000822) · [Erdős Problem #989](https://www.erdosproblems.com/989) · [`FormalConjectures/ErdosProblems/989.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/989.lean)  
**Toolchain & Verification:** `leanprover/lean4:v4.36.0` · Stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`16` `.lean` files, `~9,940` LOC) · `0` `sorry`s · `0` custom axioms · `0` `native_decide` · Verified green across 6-kernel `CI` ([run `50348484508`](https://github.com/TWildberger/jsp-000822-erdos989/actions/runs/50348484508)) and Official Palomar Mechanical Preflight ([run `50348665767`](https://github.com/TWildberger/jsp-000822-erdos989/actions/runs/50348665767)) at commit `401654767b991befc35da085510a5993ca5b2ddb`.

[^funding]: This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).

---

## Attribution, Scope, and Provenance Summary (MathDB Exposition Standard)

| Component | Attribution | Status & Verification Record |
| :--- | :--- | :--- |
| Original problem formulation: unboundedness and minimum discrepancy scale of $f_A(r) = \sup_{x \in \mathbb{R}^2} \bigl\| \|A \cap \overline{B}(x, r)\| - \pi r^2 \bigr\|$ for infinite planar sets $A \subseteq \mathbb{R}^2$ | P. Erdős (*Compositio Math.* **16** (1964), 52–65, p. 59; reiterated 1975, 1978, 1981, 1982) | Classical; formalized in [`Challenge.lean`](./Challenge.lean) and [`FormalConjectures/ErdosProblems/989.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/989.lean). |
| Sharp universal running-radius lower bound $\sup_{0 < \rho \le r} f_A(\rho) \ge c \sqrt{r}$ (Theorem 2A) and global infinite discrete planar set achieving $\sup_{0 < \rho \le r} f_A(\rho) \le C \sqrt{r \log r}$ (Theorem 2B) | J. Beck (*Acta Mathematica* **159** (1987), 1–49, [DOI: `10.1007/BF02392553`](https://doi.org/10.1007/BF02392553)) | Peer-reviewed (`MR0906524`); formalized unconditionally in `Erdos989/LowerBound.lean` and `Erdos989/UpperBound.lean`. |
| Bessel-free 2D radial unit-disk Fourier ODE Lyapunov/virial energy calculus, growing-grid $M_k = L_k^3$ multiscale shifted-row block conditioning (`0` measure/Tychonoff overhead), `ℝ≥0∞` anti-vacuity lattice specification, and 6-kernel `~9,940`-line Lean 4.36.0 formalization | **T. Wildberger & A. Sood** (The Hebrew University of Jerusalem, 2026) | Verified across Lean 4.36.0, `leanchecker --fresh`, `leanchecker-paranoid`, `nanoda_bin`, `con-ron`, and Official Palomar Mechanical Preflight (`EXIT 0`). |

---

## 1. Historical & Mathematical Context: Erdős (1964) to Beck (1987)

In his 1964 *Compositio Mathematica* survey *"Problems and results on diophantine approximations"* (catalogued as [Erdős Problem #989](https://www.erdosproblems.com/989) / `JSP-000822`), Paul Erdős posed a foundational question on the geometric uniformity of infinite point sets in the Euclidean plane $\mathbb{R}^2$. Given an infinite subset $A \subseteq \mathbb{R}^2$, define its **planar circle discrepancy** at radius $r > 0$ by

$$f_A(r) := \sup_{x \in \mathbb{R}^2} \Big| |A \cap \overline{B}(x, r)| - \pi r^2 \Big|,$$

where $\overline{B}(x, r) = \{y \in \mathbb{R}^2 : \|y - x\|_2 \le r\}$ denotes the closed Euclidean disk of center $x$ and radius $r$. Erdős asked:

1. **Universal Unboundedness:** Is $f_A(r)$ unbounded as $r$ varies over $(0, \infty)$ for *every* planar point set $A \subseteq \mathbb{R}^2$?
2. **Minimum Discrepancy Scale:** How fast must $f_A(r)$ grow as $r \to \infty$?

Whereas axis-aligned rectangles in $\mathbb{R}^2$ admit $N$-point sets and infinite sequences with polylogarithmic discrepancy $O(\log N)$ (Halton–Hammersley, Roth 1954, Schmidt 1972), **curvature and continuous translation/scaling symmetry** fundamentally alter the phenomenon. Even for the standard integer lattice $A = \mathbb{Z}^2$, Hardy (1915) and Landau proved that the Gauss circle error $\bigl| |\mathbb{Z}^2 \cap \overline{B}(0, r)| - \pi r^2 \bigr|$ is $\Omega(r^{1/2})$ (indeed $\Omega(r^{1/2} (\log r)^{1/4})$), while the upper bound $O(r^{1/2 + \varepsilon})$ remains open after more than a century. Erdős asked whether designing an irregular infinite point set $A \subseteq \mathbb{R}^2$ could beat the $r^{1/2}$ barrier—or even keep $f_A(r)$ bounded altogether.

In his landmark paper *"Irregularities of distribution. I"* (*Acta Mathematica* **159** (1987), 1–49), **József Beck** completely resolved both questions, pinning down the minimum discrepancy scale up to a single $\sqrt{\log r}$ factor:

- **Sharp Universal $\sqrt{R}$ Lower Bound (Theorem 2A):** There exists an absolute constant $c > 0$ such that for *every* infinite discrete subset $A \subseteq \mathbb{R}^2$ and *every* $r \ge 1$,
  $$\sup_{0 < \rho \le r} f_A(\rho) > c \sqrt{r}$$
  (and $\sup_{0 < r \le R} f_A(r) \ge c \sqrt{R}$ in `ℝ≥0∞` for arbitrary $A \subseteq \mathbb{R}^2$).
  *(Scaling note:* In the unit-square model of $N$ points in $[0, 1]^2$, Beck's lower bound reads $\Omega(N^{1/4})$. Rescaling $[0, 1]^2$ by $\sqrt{N} \asymp R$ to unit density in $\mathbb{R}^2$ sets $N \asymp R^2$, under which $N^{1/4}$ becomes $(R^2)^{1/4} = \sqrt{R}$. Our formalization proves the sharp $c\sqrt{r}$ bound directly for all $r \ge 1$ in `Erdos989Challenge.erdos_989.variants.lower` and `beck_1987_lower_bound_sqrt`, and deduces `erdos_989`, `erdos_989_unbounded`, and `beck_1987_lower_bound` as corollaries.)*
- **Global Infinite Point-Set $\sqrt{r \log r}$ Upper Bound (Theorem 2B):** There exists a *single fixed* infinite locally-finite point set $A \subseteq \mathbb{R}^2$ and an absolute constant $C > 0$ such that for all sufficiently large radii $r$,
  $$\sup_{0 < \rho \le r} f_A(\rho) = \sup_{0 < \rho \le r} \sup_{x \in \mathbb{R}^2} \Big| |A \cap \overline{B}(x, \rho)| - \pi \rho^2 \Big| < C \sqrt{r \log r}.$$

---

## 2. How Our Lean 4.36.0 Proof Avoids Special-Function & Infinite-Volume Traps

Formalizing both halves of Beck's theorem unconditionally in Lean `4.36.0` on stock Mathlib (`~9,940` lines across 16 `.lean` files, `0` `sorry`s, `0` custom axioms, `0` `native_decide`) required resolving two deep analytical challenges from first principles:

### 2.1 Milestone A (`Erdos989/LowerReduction.lean`, `DiskFourierODE.lean`, `DiskFourier.lean`, `LowerBound.lean`): Bessel-Free Radial ODE Virial Calculus & Periodic Fejér Box Amplification

Classical proofs of Beck's lower bound invoke Plancherel's theorem on tempered distributions over $\mathbb{R}^2$ together with asymptotic expansions of the Bessel function $J_1(2\pi r |\xi|)$ (not available in stock Mathlib). We replace both by a completely self-contained harmonic-analysis pipeline:

1. **Fixed-Scale Integrality Gap for $1 \le r < R_0$ (`LowerReduction.lean`):**
   At fixed radius $\rho = 1/4 \in (0, r]$, the disk area is $\pi / 16 \in (3/16, 1/4)$, whereas $|A \cap \overline{B}(0, 1/4)| \in \mathbb{N}$ is an integer. Hence $\bigl||A \cap \overline{B}(0, 1/4)| - \pi/16\bigr| \ge \pi/16 > 1/8$ unconditionally for *every* set $A \subseteq \mathbb{R}^2$ (`natCast_sub_pi_div_sixteen_abs_ge`), immediately covering bounded scales $1 \le r < R_0$.
2. **Seam-Suppressed Periodic Torus $Q_L = [-2L, 2L)^2$ with $L = \lceil R^6 \rceil$ & 2D Fejér Kernel (`LowerBound.lean`):**
   For $R \ge R_0 = \max(64, 3000/c_* + 1)$, suppose by contradiction that $\sup_{0 < r \le R} f_A(r) \le c_1 \sqrt{R} =: B$. Truncating $P := A \cap [-2L, 2L)^2$ and summing the $9$ periodic shifts $\{-1, 0, 1\}^2$ yields a $4L$-periodic discrepancy function `perDisc L r P` matching $|A \cap \overline{B}(x, r)| - \pi r^2$ identically on the interior $[-(2L - R), 2L - R]^2$, while the boundary frame of width $R$ contributes at most $40{,}000 L^2$ after integrating over $r \in [R/2, R]$. Weighting the frequency box `modeBox (8L)` by the nonnegative 2D Fejér kernel isolates the diagonal energy $\sum_{m \in \mathrm{modeBox}(8L)} \|\phi_L(P, m)\|^2 \ge 16 L^2$.
3. **Bessel-Free Radial Disk Fourier ODE Lyapunov/Virial Lower Bound (`DiskFourierODE.lean`, `DiskFourier.lean`):**
   Orthogonal rotation reduces the 2D Fourier transform of $\mathbf{1}_{\overline{B}(0, r)}$ to $r^2 F(\|\omega\|_2 r)$, where $F(s) = \int_{-1}^1 2\sqrt{1 - u^2}\cos(s u)\,du$ satisfies the exact second-order ODE $s F''(s) + 3 F'(s) + s F(s) = 0$ (`isDiskRadialODESolution_diskRadial`). Constructing an explicit virial/Lyapunov energy identity from this ODE proves $\int_{R/2}^R r^4 F(\|\omega\|_2 r)^2\,dr \ge c_* R^2$ uniformly across all active modes $0 \le \|\omega\|_2 \le 32$, forcing $16 c_* L^2 R^2 \le 8 L^2 R B^2 + 40{,}000 L^2$ and hence $B > c_1 \sqrt{R}$.

### 2.2 Milestone B (`Erdos989/UnitCellPartition.lean`, `RowSelector.lean`, `ChordQuadrature.lean`, `ChordAreaApprox.lean`, `FiniteRowProbability.lean`, `MultiscaleBlocks.lean`, `UpperBound.lean`): Growing-Grid Multiscale Horizontally Shifted Lattice Rows

Constructing a *single* infinite set $A \subseteq \mathbb{R}^2$ working simultaneously for all large radii $r$ and *all* centers $x \in \mathbb{R}^2$ (`|x| → ∞`) confronts three classic traps:
- **I.I.D. Unit-Square Jittering Fails as $|x| \to \infty$:** Infinitely many disjoint disks of radius $r = 10$ force $f_A(10) = +\infty$ almost surely by Borel–Cantelli.
- **Periodic Tiling Fails as $r \to \infty$:** Repeating a finite tile of period $L$ reduces for $r \gg L$ to a finite union of shifted lattices, returning to the Gauss circle barrier.
- **Fixed-Resolution Discrete Grids Accumulate $O(r/M)$ Row Bias:** Quantizing row shifts to a fixed grid $G_M = \{0, 1/M, \dots, (M-1)/M\}$ incurs $O(1/M)$ expectation bias per row, which sums across $2r$ rows to $O(r/M) \gg \sqrt{r \log r}$ as $r \to \infty$.

Our construction resolves all three traps using **100% elementary finite combinatorics and 1D calculus** (`0` measure-theoretic product spaces, `0` Tychonoff topology):
1. **Unit-Cell Row Selectors & $O(\sqrt{r})$ Concave Midpoint/Secant Chord Quadrature (`UnitCellPartition.lean`, `RowSelector.lean`, `ChordQuadrature.lean`, `ChordAreaApprox.lean`):**
   Placing one horizontally shifted point $(i + u_j, j) \in [i, i+1) \times [j, j+1)$ on each integer row $j \in \mathbb{Z}$ (`u_j ∈ [0, 1)`) guarantees `IsLocallyFinitePointSet` and reduces 2D disk discrepancy to the 1D sum of horizontal row discrepancies $\sum_{|j - x_1| \le r} \bigl(\mathrm{diskRowCount}(j, u_j) - \mathrm{chordLen}(x_1, r, j)\bigr)$, because concavity of $y \mapsto 2\sqrt{r^2 - y^2}$ bounds the midpoint Riemann-sum vs. $\pi r^2$ area error by $\le 20\sqrt{r}$ (`abs_sum_chordLen_sub_pi_mul_sq_le`).
2. **Super-Exponential Odd Scales $L_0 = 243, L_{k+1} = L_k^4$ with Growing Grid Resolution $M_k = L_k^3$ (`FiniteRowProbability.lean`, `MultiscaleBlocks.lean`):**
   At scale $k$, quantizing row shifts to the growing grid $M_k = L_k^3$ caps per-row expectation bias at $3 / M_k = 3 / L_k^3$, so across an entire block of $2 L_k$ rows the cumulative bias is $\le 6 L_k / L_k^3 \le 1$! Finite Hoeffding/cosh subgaussian counting over a quantized net of disk centers and radii proves the existence of finite good shift blocks at every scale $k$.
3. **Coherent Finite-Fiber Tower Limit & Uniform $\rho \in (0, r]$ Extension (`UpperBound.lean`):**
   Passing along the finite-fiber tower produces a single deterministic global shift sequence `beckShift : ℤ → [0, 1)` such that $A = \mathrm{Set.range}(\mathrm{rowSelector}\ \mathrm{beckShift})$ satisfies $\bigl||A \cap \overline{B}(x, r)| - \pi r^2\bigr| \le 640 \sqrt{r \log r}$ for all $r \ge L_1 = 243^4$ and all $x \in \mathbb{R}^2$ (`beck_1987_rowSelector_upper_bound`). Bounding small radii $\rho \in (0, L_1]$ uniformly via `latticeWindow` (`card_latticeWindow_nat_le`, $\le (2 L_1 + 5)^2$ unit cells independent of $x \in \mathbb{R}^2$) yields the full uniform running-radius bound `< 641 √(r log r)` across *all* $\rho \in (0, r]$ (`erdos_989_variants_upper_global`).

---

## 3. Formal Specification & Zero-Vacuity Audit (`Challenge.lean` & `FormalConjectures/ErdosProblems/989.lean`)

Every definition and theorem in [`Challenge.lean`](./Challenge.lean) (matched verbatim in [`Solution.lean`](./Solution.lean) with `0` dependency on `Challenge`) was audited against Mathlib totalization traps and upstream `google-deepmind/formal-conjectures` conventions:

1. **Verbatim `FormalConjectures/ErdosProblems/989.lean` Parity + Global-Set Strengthening:**
   Exports direct stock-Mathlib counterparts of all three theorems in `FormalConjectures/ErdosProblems/989.lean` (`Erdos989Challenge.erdos_989`, `Erdos989Challenge.erdos_989.variants.lower` at sharp $c\sqrt{r}$ for all $r \ge 1$, and `Erdos989Challenge.erdos_989.variants.upper`), together with `Erdos989Challenge.erdos_989.variants.upper_global` placing `∃ (A : Set Plane) (C : ℝ)` *outside* `∀ᶠ r : ℝ in atTop, ∀ ρ ∈ Set.Ioc 0 r, ∀ x : Plane` (eliminating scale-dependent $A_r$ quantifier swaps).
2. **Eliminating `Real.sSup` and `Set.ncard` Junk-Value Collapse (`ℝ≥0∞` Complete Lattice):**
   In Mathlib, `(S : Set α).ncard = 0` when `S` is infinite and `sSup (T : Set ℝ) = 0` when `T` is unbounded above, which would collapse unbounded discrepancy to `0 : ℝ`. Evaluating `diskDiscrepancyAt` and `circleDiscrepancy` in `ℝ≥0∞` (`ENNReal`, mapping infinite disk intersections to `⊤`) ensures unbounded discrepancy evaluates truthfully to `⊤` across `erdos_989_unbounded`, `beck_1987_lower_bound_sqrt`, `beck_1987_lower_bound`, `beck_1987_upper_bound`, `beck_1987_upper_bound_explicit`, and `jsp_000822_erdos_989_two_sided`.
3. **Axiom & Six-Kernel Purity (`Audit.lean`):**
   All **10** exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, with `0` `sorryAx`, `0` custom axioms, and `0` `Lean.ofReduceBool` (`native_decide`), and passed both multi-kernel `CI` (`50348484508`) and Official Palomar Mechanical Preflight (`50348665767`) inside `bubblewrap`.
