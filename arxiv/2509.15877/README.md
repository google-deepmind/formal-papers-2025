# Unions of Randomly Digitally Shifted Korobov Polynomial Lattice Point Sets (`arXiv:2509.15877v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Title:** *The star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point sets depends polynomially on the dimension* (published in *Journal of Complexity*, DOI `10.1016/j.jco.2026.102032`, 2026)
* **Authors:** Josef Dick and Friedrich Pillichshammer
* **Source:** `arXiv:2509.15877v2` (`Lat_Star_Dis_acc.tex`)

## Formalization Notes

Four minor typographical / boundary-case discrepancies in auxiliary lemmas of `arXiv:2509.15877v2` (none affecting Theorem 1.2 or Theorem 1.3) are documented below with compiling Lean counterexamples and adjusted formulations.

All notes below refer to the compiled LaTeX source `Lat_Star_Dis_acc.tex` (`arXiv:2509.15877v2`). None of these items affects the main results of the paper (Theorem 1.2 and Theorem 1.3), which hold exactly as stated.

---

### 1. Boundary Corner $b_j = 0$ in the First Display of Lemma 2.3 (`lem_aux`)

* **Compiled source location (`arXiv:2509.15877v2`):** `Lat_Star_Dis_acc.tex`, Section 2.1, Lemma 2.3 (`lem_aux`).
* **Statement discrepancy:** For $\bm{b} = (b_1, \dots, b_s) \in \overline{\mathbb{Q}}_{2^m}^s$ (where $0 \in \mathbb{Q}_{2^m} \subseteq \overline{\mathbb{Q}}_{2^m}$ by Section 1.1), the first display states
  $$\sum_{\bm{k} \in \{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}} c_{\bm{k}}(\bm{b}) = 1 - \prod_{j=1}^s b_j.$$
  In the proof, separating the $v = 0$ summand in $\sum_{v=0}^{2^m b_j - 1} \mathrm{wal}_k(v / 2^m)$ implicitly requires $2^m b_j \ge 1$ (that is, $b_j > 0$). When $b_j = 0$ for some coordinate $j$, the defining sum $c_{k_j}(0)$ is empty and equals $0$ for every $k_j$, so the left-hand side equals $0$ whereas $1 - \prod_{j=1}^s b_j = 1$. (Equivalently, evaluating Lemma 2.1 at $\bm{x} = \bm{0}$ gives $\sum_{\bm{k}} c_{\bm{k}}(\bm{b}) = \mathbf{1}_{[\bm{0}, \bm{b})}(\bm{0})$, which equals $1$ if and only if $b_j > 0$ for all $j$.)
* **Lean counterexample:** `Papers.arxiv_2509_15877.sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_zero_corner_ne` (`Papers/arxiv-2509.15877/DyadicBoxWalsh.lean`), giving a counterexample to the identity at $m = 2$, $s = 2$, $\bm{b} = (0, 1/2) \in \overline{\mathbb{Q}}_4^2$.
* **Amended statements:** `Papers.arxiv_2509_15877.sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti` proves the identity under `∀ j, 0 < b j` (shown necessary and sufficient on $\overline{\mathbb{Q}}_{2^m}^s$ in `Papers.arxiv_2509_15877.sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_iff`), and `Papers.arxiv_2509_15877.sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_eq_ite` gives the unconditional formula `(if ∀ j, 0 < b j then 1 else 0) - ∏ j, b j`. The second display of Lemma 2.3 (`Papers.arxiv_2509_15877.sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_sq`), which is the sole part used downstream, holds unconditionally for all $\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$.

---

### 2. Equality Sign for Upper Bound in Lemma 2.4 (`lem_EDelta`)

* **Compiled source location (`arXiv:2509.15877v2`):** `Lat_Star_Dis_acc.tex`, Section 2.3, Lemma 2.4 (`lem_EDelta`).
* **Statement discrepancy:** The statement prints an equality sign `=` in
  $$\mathbb{E}_{q, \bm{\sigma}}\bigl[\Delta^2(P_p(q) \oplus \bm{\sigma}, J(\bm{b}))\bigr] = \frac{s}{2^m} \prod_{j=1}^s b_j \left(1 - \prod_{j=1}^s b_j\right) \le \frac{s}{2^m},$$
  whereas its proof establishes the chain of inequalities
  $$\mathbb{E}_{q, \bm{\sigma}}\bigl[\Delta^2(P_p(q) \oplus \bm{\sigma}, J(\bm{b}))\bigr] \le \frac{s - 1}{2^m} \sum_{\bm{k} \neq \bm{0}} |c_{\bm{k}}|^2 \le \frac{s}{2^m} \prod_{j=1}^s b_j \left(1 - \prod_{j=1}^s b_j\right).$$
  Because $(s - 1) / 2^m < s / 2^m$, strict inequality holds whenever $0 < \prod_{j=1}^s b_j < 1$.
* **Lean counterexamples:** `Papers.arxiv_2509_15877.lem_EDelta_equality_counterexample` (`Papers/arxiv-2509.15877/RandomLatticeVariance.lean`) refutes equality at $m = 2$, $s = 2$, $p(x) = x^2 + x + 1 \in \mathbb{Z}_2[x]$, and $\bm{b} = (1/2, 1/2) \in \overline{\mathbb{Q}}_4^2$; `Papers.arxiv_2509_15877.avg_sq_signedLocalDiscrepancy_korobov_lt` proves strict inequality `<` for every interior box volume $0 < \prod_{j=1}^s b_j < 1$.
* **Amended statements:** `Papers.arxiv_2509_15877.avg_sq_signedLocalDiscrepancy_korobov_le`, `Papers.arxiv_2509_15877.avg_sq_signedLocalDiscrepancy_korobov_le_sub_one`, and `Papers.arxiv_2509_15877.integral_sq_signedLocalDiscrepancy_korobov_le` (`Papers/arxiv-2509.15877/RandomLatticeVariance.lean`).

---

### 3. Frequency Range Typography `2^{m-1}` vs. `2^m - 1` in Lemma 2.5 (`lem_EDeltaP2`)

* **Compiled source location (`arXiv:2509.15877v2`):** `Lat_Star_Dis_acc.tex`, Section 2.4, Lemma 2.5 (`lem_EDeltaP2`; see also Lemma 2.6, `lem_Pgen`).
* **Statement discrepancy:** Lemma 2.5 writes $\bm{k} \in \{0, \dots, 2^{m-1}\}^s \setminus \{\bm{0}\}$ for the Walsh pair-correlation hypothesis (`assume_PB`), whereas its proof expands $\mathbb{E}[T_{2^m}^2(J(\bm{b}))]$ over the full dyadic Walsh cube $\{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}$ and applies the hypothesis to every nonzero frequency in $\{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}$. When $m \ge 2$, $\{0, \dots, 2^{m-1}\}^s$ omits frequencies with coordinates in $\{2^{m-1} + 1, \dots, 2^m - 1\}$: for $m = 2$, $s = 2$, the $4$-point set $P_r = \{(0, 0), (3/4, 0), (0, 3/4), (3/4, 3/4)\} \subset \mathbb{Q}_4^2 \subset [0, 1)^2$ ($r = 1, \dots, 4$) has vanishing Walsh pair-correlation sum for every $\bm{k} \in \{0, 1, 2\}^2 \setminus \{(0, 0)\}$ (so the coarse-frequency hypothesis holds on $\{0, \dots, 2^{m-1}\}^2 \setminus \{\bm{0}\}$ with $B = 0$), while at $\bm{b} = (1/4, 1/4) \in \overline{\mathbb{Q}}_4^2$ the second moment is $\mathbb{E}[T_4^2(J(\bm{b}))] = 3 / 64 > 0$.
* **Lean counterexample:** `Papers.arxiv_2509_15877.lem_EDeltaP2_coarse_freq_counterexample` (`Papers/arxiv-2509.15877/FullLatticeVariance.lean`).
* **Amended statements and note on Lemma 2.6:** Lemma 2.5 is formalized over $\{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}$ (`nonzeroFreqCube m s`) in `Papers.arxiv_2509_15877.integral_sq_shiftedDiscrepancySum_le` (`Papers/arxiv-2509.15877/FullLatticeVariance.lean`). Notably, although Lemma 2.6 (`lem_Pgen`) carries the same `{0, \dots, 2^{m-1}}^s \setminus \{\bm{0}\}` typography, Lemma 2.6 remains valid even under that weaker coarse-frequency assumption (proved via depth-$(m - 1)$ dyadic discretization, high-frequency box Walsh cancellation, and Bennett concentration with variance cap $B / 4$); we therefore prove both `Papers.arxiv_2509_15877.lem_Pgen_of_coarse_walsh_bound` and `Papers.arxiv_2509_15877.lem_Pgen_of_walsh_bound` in `Papers/arxiv-2509.15877/FullLatticeUnion.lean`.

---

### 4. Omitted Frequency Subscript and Domain in Display of Lemma 2.7 (`lem_Kp`)

* **Compiled source location (`arXiv:2509.15877v2`):** `Lat_Star_Dis_acc.tex`, Section 2.4, Lemma 2.7 (`lem_Kp`).
* **Statement discrepancy:** The context states that $P_p(0), \dots, P_p(2^m - 1)$ satisfy the Walsh pair-correlation hypothesis with $B = s$, and the proof evaluates $\mathrm{wal}_{\bm{k}}(\bm{x}_n(r) \oplus \bm{x}_{n'}(r))$ using that $k_1 + k_2 r + \dots + k_s r^{s-1} \equiv 0 \pmod p$ has at most $s - 1$ roots in $G_m$, which requires $\bm{k} \in \{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}$. In the displayed statement of Lemma 2.7, the subscript $\bm{k}$ on $\mathrm{wal}$ and the quantifier $\bm{k} \in \{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}$ are omitted; at $\bm{k} = \bm{0}$ or $\bm{k} = (2^m, 0, \dots, 0)$, $\mathrm{wal}_{\bm{k}} \equiv 1$ on $\mathbb{Q}_{2^m}^s$ and the sum equals $2^m$, which exceeds $s$ whenever $2^m > s$ (for example, $4 > 2$ at $m = 2$, $s = 2$, $p(x) = x^2 + x + 1$).
* **Lean counterexamples:** `Papers.arxiv_2509_15877.lem_Kp_zero_freq_counterexample` and `Papers.arxiv_2509_15877.lem_Kp_high_freq_counterexample` (`Papers/arxiv-2509.15877/FullLatticeUnion.lean`).
* **Amended statements:** `Papers.arxiv_2509_15877.lem_Kp_walshPairCorrelationSum_le` and `Papers.arxiv_2509_15877.lem_Kp_walshPairCorrelationSum_le_pred` (`Papers/arxiv-2509.15877/FullLatticeUnion.lean`).

## Source & Attribution

- **Title**: *The star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point sets depends polynomially on the dimension*
- **Author(s)**: Josef Dick, Friedrich Pillichshammer
- **Copyright**: Copyright © 2026 Josef Dick, Friedrich Pillichshammer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.15877 (`arXiv:2509.15877v2`); DOI: https://doi.org/10.1016/j.jco.2026.102032; arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Carriers

This directory provides a complete, unconditional Lean 4 formalization of `arXiv:2509.15877v2` strictly inside `namespace Papers.arxiv_2509_15877`, with zero custom axioms, zero `megatheorem` imports, and zero unproved or conditional hypotheses.

All mathematical carriers match the paper directly:
* Formal Laurent series $\mathbb{Z}_2((x^{-1}))$ and rational function expansions $g(x) / p(x) \in \mathbb{Z}_2(x)$ are modeled on `LaurentSeries (ZMod 2)` and `RatFunc (ZMod 2)` via `RatFunc.toLaurentInf (ZMod 2)`, bridged to polynomial lattice point sets over `Polynomial (ZMod 2)` (`QMC.polyLatticePoint`, `QMC.natToPoly`).
* Star discrepancy $D_N^*(P)$, normalized local discrepancy, and inverse star discrepancy $N(\varepsilon, s)$ reuse `NumberTheory.BracketingCover.starDiscrepancy`, `normLocalDiscrepancy`, and `invStarDiscrepancy`.
* Real base-$2$ Walsh functions bridge directly to `QMC.walsh 2` and `QMC.walshMulti 2`.
* Bennett and Bernstein concentration inequalities reuse `ProbabilityTheory.bennettRate` and measure-theoretic `ProbabilityTheory.iIndepFun` on genuine uniform product probability spaces (`MeasureTheory.Measure.pi` and `ProbabilityTheory.uniformOn`), with discrete measurable structure on `Polynomial (ZMod 2)` scoped strictly to `Papers.arxiv_2509_15877`.

## Section-to-Module Mapping

| Source Section (`Lat_Star_Dis_acc.tex`) | Module | Highlights |
|:--- |:--- |:--- |
| Section 1.1 (`def_Delta`) | `Papers.arxiv_2509_15877.DyadicWalsh` | Dyadic grids $\mathbb{Q}_{2^m}$ and $\overline{\mathbb{Q}}_{2^m}$, signed local discrepancy, depth-$m$ digital shifts, real base-$2$ Walsh functions bridged to `QMC.walsh 2`, frequency cubes, and grid orthogonality |
| Section 2.1 (Lemmas 2.1–2.3) | `Papers.arxiv_2509_15877.DyadicBoxWalsh` | Finite Walsh expansion of anchored box indicators (Lemma 2.1), zero-mean shift unbiasedness under `uniformOn` (Lemma 2.2), measurability/integrability, and first and second Walsh coefficient moment sums (Lemma 2.3, plus corner counterexample) |
| Section 2.2 (`P_dis2`) | `Papers.arxiv_2509_15877.DiscrepancyDiscretization` | Dyadic star-discrepancy discretization bound $s / 2^m$ and `shiftedPointSetUnion` local discrepancy decomposition |
| Section 1.1 ($G_m$, $\nu_m$) | `Papers.arxiv_2509_15877.PolyModSet` | Scoped discrete measurable structure on `Polynomial (ZMod 2)`, bounded-degree set $G_m$ (`polyModSet`), dyadic bijection with $\{0, \dots, 2^m - 1\}$, XOR linearity, and Laurent truncation $\nu_m$ via `RatFunc.toLaurentInf (ZMod 2)` |
| Section 1.1 ($P_p(q)$), Sections 2.3–2.4 (dual-hit root bound) | `Papers.arxiv_2509_15877.KorobovLattice` | Korobov generating vectors and point sets $P_p(q)$, XOR digit linearity, Walsh character orthogonality, root-count bound $\le s - 1$ over $\mathbb{Z}_2[x] / (p)$, and irreducible benchmark $X^2 + X + 1$ |
| Section 2.3 (`defH`, `Yr_var_bound2`, `bound_ave_Yr`) | `Papers.arxiv_2509_15877.ConcentrationBounds` | Monotonicity of $h(u)$ and $v \mapsto v \, h(t / v)$, variance-capped two-sided Bennett and Bernstein inequalities, quadratic root $t_0(M, B, \delta)$, and certified constant $C_{\mathrm{DP}} = \frac{1}{3}(1 + \sqrt{1 + 18 / \log 3}) \in (1.723, 1.724)$ |
| Section 2.4 (`lem_Pgen` coarse-grid analysis) | `Papers.arxiv_2509_15877.CoarseGridBennett` | Comparison $s < t_0$ and coarse-grid Bennett concentration at depth $m - 1$ with variance cap $B / 4$ |
| Section 2.3 (`defYr`, Lemma 2.4 `lem_EDelta`) | `Papers.arxiv_2509_15877.RandomLatticeVariance` | Multiset union $P$, centered discrepancy term $Y_r(J)$, exact dual-hit variance identity, sharp $(s - 1)/2^m$ and repaired $\le s / 2^m$ bounds, Lemma 2.4 equality counterexample, and range/mean/variance-sum bounds |
| Section 1.2 (Theorem 1.2 `thm1`), Section 1 (`eq:HNWW`) | `Papers.arxiv_2509_15877.RandomLatticeUnion` | Canonical product sample measure, Theorem 1.2 (`thm1_randomKorobovUnion`, `starDiscrepancy_randomKorobovUnion_prob_ge`, `thm1_randomKorobovUnion_decimal`, `thm1_intended_domain_witness`), finite-family existence, and unconditional $O((s / \varepsilon)^3)$ bound on `invStarDiscrepancy` |
| Section 2.4 (`sec:main2`, Lemma 2.5 `lem_EDeltaP2`) | `Papers.arxiv_2509_15877.FullLatticeVariance` | Aggregated shifted discrepancy $T_{2^m}(J)$, Walsh pair-correlation sum, shift product measure, exact Parseval second-moment formula, amended Lemma 2.5 bounds, and coarse-frequency 4-point counterexample |
| Section 1.2 (Theorem 1.3 `thm2`), Section 2.4 (Lemmas 2.6–2.7) | `Papers.arxiv_2509_15877.FullLatticeUnion` | Lemma 2.6 in both coarse-frequency (`{0, \dots, 2^{m-1}}^s \setminus \{0\}`) and full-frequency (`{0, \dots, 2^m - 1}^s \setminus \{0\}`) forms, full Korobov family $Q$, Lemma 2.7 bound and boundary counterexamples, and Theorem 1.3 (`thm2_fullKorobovUnion`, `starDiscrepancy_fullKorobovUnion_prob_ge`, `thm2_fullKorobovUnion_decimal`, `thm2_intended_domain_witness`) |
