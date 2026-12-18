# Erdős Problem #989 (`JSP-000822`) — Beck's (1987) Planar Circle Discrepancy Theorem Blueprint

**Authors:** Tyler Wildberger and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*; supported by the Israel Science Foundation MAPATZ Grant No. 399/23)  
**Target Toolchain:** `leanprover/lean4:v4.36.0` (stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `0` custom axioms, `0` `native_decide`)  
**Upstream Status (`TheJustinSunPrize/awards`):** **`0` open PRs** (`gh pr list -R TheJustinSunPrize/awards --search "JSP-000822" --state open` verified empty; all 6 prior attempts `#222`–`#5286` are closed).

---

## 1. Why Earlier Attempts Failed & How `Challenge.lean` Eliminates Every Gap

1. **The Global-Set Quantifier Scope Gap (`teorth/erdosproblems#989`):**
   - Erdős #989 asks for a **single fixed** infinite planar set $A \subset \mathbb{R}^2$ whose discrepancy function
     $$f_A(r) = \sup_{x \in \mathbb{R}^2} \big| |A \cap \overline{B}(x, r)| - \pi r^2 \big|$$
     satisfies $f_A(r) \le C \sqrt{r \log r}$ for all sufficiently large radii $r$.
   - Earlier formalization attempts swapped quantifiers (`∀ R, ∃ A_R, ...`), constructing a *different* finite or bounded-box point set $A_R$ for each scale $R$ rather than a single global infinite set $A \subset \mathbb{R}^2$ working simultaneously for all large radii $r$ and all centers $x \in \mathbb{R}^2$.
   - Both `Erdos989Challenge.beck_1987_upper_bound` and `Erdos989Challenge.beck_1987_upper_bound_explicit` place **`∃ (A : Set Plane) (C : ℝ)` at the outermost scope**, outside `∀ᶠ r : ℝ in atTop, ∀ x : Plane`.

2. **The `Real.sSup` and `Set.ncard` Junk-Value Collapse Trap:**
   - In Mathlib, `(S : Set α).ncard = 0` whenever `S` is infinite, and `sSup (T : Set ℝ) = 0` whenever `T` is not bounded above (`ConditionallyCompleteLinearOrder`).
   - Even for a locally finite infinite set such as $A = \bigcup_{k=1}^\infty \{(k^3 + j/k, 0) : 1 \le j \le k\}$, the set $\{ ||A \cap \overline{B}(x, r)| - \pi r^2| : x \in \mathbb{R}^2 \}$ is unbounded above for every $r \ge 1$, so a naive `sSup` in `ℝ` evaluates to **`0 : ℝ`** — making `erdos_989_unbounded` **false**!
   - `Challenge.lean` evaluates `diskDiscrepancyAt` and `circleDiscrepancy` in the **complete linear lattice `ℝ≥0∞` (`ENNReal`)**, mapping infinite disk intersections to `⊤` and taking `⨆ x : Plane` in `ℝ≥0∞`. Whenever `circleDiscrepancy A r ≤ ENNReal.ofReal B`, every disk intersection is automatically finite and bounded in discrepancy by `B`, while unbounded discrepancy evaluates truthfully to `⊤`.

---

## 2. Already-Proved Reductions in `Erdos989/Basic.lean` (`0` `sorry`s)

`Erdos989/Basic.lean` already reduces all **5** challenge theorems in `Challenge.lean` to just **2** core analytical theorems:

1. `Erdos989.erdos_989_unbounded_of_beck_lower`: proves `erdos_989_unbounded` unconditionally from `beck_1987_lower_bound`.
2. `Erdos989.beck_1987_upper_bound_of_explicit`: proves `beck_1987_upper_bound` unconditionally from `beck_1987_upper_bound_explicit`.
3. `jsp_000822_erdos_989_two_sided` is simply `⟨beck_1987_lower_bound, beck_1987_upper_bound_explicit⟩`.

---

## 3. Modular Lean 4.36.0 Proof Plan for the 2 Core Analytical Milestones

### Milestone A — `beck_1987_lower_bound` (Beck 1987, Theorem 2A: $\sup_{0 < r \le R} f_A(r) \ge c R^{1/4}$)

**Suggested modules:** `Erdos989/FejerWindow.lean`, `Erdos989/RadialBesselLower.lean`, `Erdos989/LowerBound.lean`.

1. **Finite-Box Reduction (`[-2R, 2R]^2`):**
   - If for some $r \in (0, R]$ and $x \in \mathbb{R}^2$ the set $A \cap \overline{B}(x, r)$ is infinite, then `circleDiscrepancy A r = ⊤`, satisfying any `ENNReal.ofReal (...)` lower bound immediately.
   - Otherwise $A_0 := A \cap \overline{B}(0, 3R)$ is finite (`Finset Plane`), and for every $x \in \overline{B}(0, 2R)$ and $r \in (0, R]$, $A \cap \overline{B}(x, r) = A_0 \cap \overline{B}(x, r)$.
2. **Gaussian-Windowed $L^2$ Parseval Identity (Avoiding Full Bessel Special-Function Imports!):**
   - Weight disk centers $x \in \mathbb{R}^2$ by a smooth integrable Gaussian envelope $w_R(x) = \exp(-\|x\|^2 / (2 R^2))$ (whose 2D Fourier transform is explicit and strictly positive in stock Mathlib!).
   - Define the signed discrepancy $D_r(x) = \sum_{a \in A_0} \mathbf{1}_{\|x - a\| \le r} - \pi r^2$.
   - Instead of requiring full asymptotic expansions of the Bessel function $J_1(2\pi r |\xi|)$ across all frequencies, integrate $\int_{R/2}^R \int_{\mathbb{R}^2} |D_r(x)|^2 w_R(x)\,dx\,dr$ via Parseval / Plancherel on $\mathbb{R}^2$ (or on a periodic torus $(\mathbb{R} / 6R\mathbb{Z})^2$ by zero-padding $A_0 \subset [-2R, 2R]^2$ and subtracting boundary mass!).
   - **Torus Periodic Trick (`(ℝ / Lℤ)^2`, $L = 8R$):**
     - Place $A_0 = A \cap [-3R, 3R]^2$ inside the square $[-4R, 4R)^2$ of side $L = 8R$. For every center $x \in [-2R, 2R]^2$ and radius $r \in (0, R]$, the Euclidean ball $\overline{B}(x, r) \subset [-3R, 3R]^2$ does not wrap around $[-4R, 4R)^2$!
     - Even better: let $\mu = \sum_{a \in A_0} \delta_a - \mathbf{1}_{[-3R, 3R]^2}(y)\,dy$ on $[-4R, 4R)^2$, or use **Cassels–Montgomery finite trigonometric polynomials** directly on $\mathbb{R}^2$:
       $$\int_{[-2R, 2R]^2} D_r(x)^2 \, dx \ge \text{discrete Fourier sum over } k \in \mathbb{Z}^2 \setminus \{0\},\ |k| \asymp R.$$
     - For radial indicator $\mathbf{1}_{|\cdot| \le r}$, its 2D Fourier transform $\widehat{\mathbf{1}_{B(0,r)}}(\xi) = \int_{-r}^r 2\sqrt{r^2 - t^2} \cos(2\pi |\xi| t)\,dt$ satisfies the elementary 1D integration-by-parts identity
       $$\int_{R/2}^R |\widehat{\mathbf{1}_{B(0,r)}}(\xi)|^2 \, dr \ge c_0 R^2 |\xi|^{-3} \quad \text{for all } |\xi| \ge \frac{2}{R}$$
       (provable in `< 250` lines of stock Mathlib 1D calculus by changing variables $t = r \cos\theta$ and averaging $\cos^2(2\pi |\xi| r - 3\pi/4)$ over $r \in [R/2, R]$ — **zero Bessel function library needed**!).
3. **Dirichlet Box / Cassels Lemma on Lattice Frequencies (`0 < \|m\|_\infty \le M`):**
   - For any finite point set $A_0$ in $[-3R, 3R]^2$, summing $|\widehat{\mu}(\xi_m)|^2$ over a grid of frequencies $|\xi_m| \asymp 1$ (spacing $1/(8R)$, ~$(8R)^2$ lattice points) uses Parseval on a small bump kernel $K_\delta$ of radius $\delta = 1/4$ (`|A_0 ∩ B(x, 1/4)| ∈ ℕ` cannot equal $\pi/16$ closely everywhere: $\int (\sum_{a} K_\delta(x-a) - 1)^2 dx \ge c_1 R^2$ because $\sum_a K_\delta(x-a)$ either misses unit areas when $|A_0|$ is small or concentrates $\ge c_2$ energy per point when $|A_0| \gg R^2$!).
   - Multiplying $c_1 R^2$ frequency energy at $|\xi| \asymp 1$ by $\int_{R/2}^R |\widehat{\mathbf{1}_{B(0,r)}}(\xi)|^2 dr \gg R^2 \cdot 1^{-3} = R^2$ and dividing by $(8R)^2 \cdot (R/2)$ yields $\sup_{r \in [R/2, R]} \sup_{x \in [-2R, 2R]^2} |D_r(x)|^2 \ge c^2 R^{1/2}$, hence $f_A(r) \ge c R^{1/4}$!

### Milestone B — `beck_1987_upper_bound_explicit` (Beck 1987, Theorem 2B: Global $A \subset \mathbb{R}^2$ with $f_A(r) \le C \sqrt{r \log r}$)

**Suggested modules:** `Erdos989/UnitCellPartition.lean`, `Erdos989/BeckPartialColoring.lean`, `Erdos989/UpperBound.lean`.

1. **Unit-Area Square Base Partition (`UnitCellPartition.lean`):**
   - Partition $\mathbb{R}^2 = \bigsqcup_{(i,j) \in \mathbb{Z}^2} Q_{i,j}$ into axis-aligned unit squares $Q_{i,j} = [i, i+1) \times [j, j+1)$ of Lebesgue area $1$ and diameter $\sqrt{2}$.
   - Any point set $A$ placing exactly one point inside each $Q_{i,j}$ is automatically infinite, locally finite (`|A ∩ B(x, r)| ≤ π (r + √2)^2`), and has **zero interior discrepancy** on every square $Q_{i,j} \subseteq \overline{B}(x, r)$ and $Q_{i,j} \cap \overline{B}(x, r) = \emptyset$. Only the $\le 18 r$ boundary squares $\mathcal{B}(x, r)$ straddling $\partial \overline{B}(x, r)$ contribute to $|A \cap \overline{B}(x, r)| - \pi r^2$.

2. **Why Naive I.I.D. Jittering Fails as $|x| \to \infty$, and How Beck (§4) Solves It Globally:**
   - Choosing independent random points $X_{i,j} \sim \mathrm{Unif}(Q_{i,j})$ across all $(i, j) \in \mathbb{Z}^2$ fails for fixed $r$ as $|x| \to \infty$: infinitely many disjoint disks of radius $r = 10$ force $\sup_{x \in \mathbb{R}^2} ||A \cap \overline{B}(x, 10)| - 100\pi| = +\infty$ almost surely by Borel–Cantelli.
   - Instead, follow **Beck (1987, §4, Lemmas 4.1–4.5)** via **multi-scale dyadic partial coloring (Spencer–Beck entropy/hyperbolic-cosine halving)** across dyadic sub-squares:
     - Start from Lebesgue measure $\mu_0$ on $\mathbb{R}^2$ (weight $4^{-m}$ on each dyadic square of side $2^{-m}$, or continuous halving from unit squares down to singletons, or upward from unit-square centroids by pairing adjacent sub-cells).
     - At each dyadic grid scale $s_k = 2^k$ ($k \in \mathbb{Z}$), decompose every disk intersection $\overline{B}(x, r) \cap Q$ into canonical dyadic boundary arc-cells; on each localized $2^{k+3} \times 2^{k+3}$ window, apply deterministic Spencer partial coloring (pigeonhole + Hoeffding entropy bound on the local test-system of $O(2^{8k})$ quantized circular arcs crossing that window) so that **every** window everywhere in $\mathbb{R}^2$ simultaneously satisfies the scale-$k$ discrepancy bound $O(2^{k/2} \sqrt{\log(r / 2^k + 2)})$ (**zero $|x|$-dependence!**).
     - Summing the telescopic geometric-logarithmic series $\sum_{2^k \le r} C_1 2^{k/2} \sqrt{\log(r / 2^k + 2)} \le C \sqrt{r \log r}$ yields a **single deterministic global infinite locally-finite point set $A \subset \mathbb{R}^2$** satisfying `||A ∩ B(x, r)| - π r^2| ≤ C √(r log r)` for all $r \ge 2$ and all $x \in \mathbb{R}^2$.

---

## 4. Verification & Completion Checklist

1. Replace the `sorry` placeholders in `Solution.lean` using `Erdos989.*` (recall `erdos_989_unbounded`, `beck_1987_upper_bound`, and `jsp_000822_erdos_989_two_sided` follow immediately from `beck_1987_lower_bound` and `beck_1987_upper_bound_explicit` via `Erdos989/Basic.lean`).
2. Update `formalization.yaml`: set `status.sorry_count: 0` and change the five `alignment.statements[*].status` fields from `stated` to `proved`.
3. Run all six verification gates:
   - `ruby scripts/validate-formalization.rb`
   - `python3 scripts/check-lean-sources.py`
   - `lake build`
   - `lake env leanchecker --fresh Solution`
   - `bash ./scripts/verify-comparator.sh`
   - `lake comparator --paranoid`
