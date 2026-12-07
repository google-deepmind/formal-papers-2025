# On Measure Estimates Arising from Hausdorff Distance Convergence (`arXiv:2511.23039v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Lior Tenenbaum**, *"On measure estimates arising from Hausdorff distance convergence"*, `arXiv:2511.23039v1` (`HausMeasSub1.tex`).

## Formalization Notes

Source inspected: Lior Tenenbaum, *"On measure estimates arising from Hausdorff distance convergence"*, `arXiv:2511.23039v1` (`HausMeasSub1.tex`).

### 1. Exact-Radius Fattening Inclusion Outside Compact Sets or Proper Metric Spaces

- **Source location**: Section 1, `HausMeasSub1.tex` line 114 (`arXiv:2511.23039v1`), immediately following Equation (1.3):
  > *"Moreover, if $\delta = d_H(A, B)$, then $A \subseteq B^{(\delta)}$ and $B \subseteq A^{(\delta)}$, provided $\delta > 0$ or both $A, B \subseteq X$ are closed."*
- **Mathematical observation**: Because the $\delta$-fattening $B^{(\delta)} := \bigcup_{b \in B} \overline{B}_\delta(b)$ (Equation (1.2)) requires attainment of the distance bound $d(a, b) \le \delta$ at some point $b \in B$ rather than the infimum bound $\inf_{b \in B} d(a, b) \le \delta$, neither condition ($\delta > 0$ alone, nor closedness of both $A$ and $B$ in a general metric space) suffices for $A \subseteq B^{(\delta)}$ and $B \subseteq A^{(\delta)}$ at $\delta = d_H(A, B)$:
  1. On $\mathbb{R}$, taking the closed bounded nonempty set $A = \{0, 2\}$ and the bounded nonempty set $B = (0, 1)$ gives $\delta = d_H(A, B) = 1 > 0$, yet $2 \in A$ satisfies $|2 - b| > 1$ for every $b \in (0, 1)$, so $A \nsubseteq B^{(1)}$.
  2. Even when $(X, d)$ is complete and both $A, B \subseteq X$ are closed, bounded, and nonempty with $\delta = d_H(A, B) > 0$, the inclusion can fail when $X$ is not proper: on the complete ultrametric space $X = \{x_\infty\} \cup \{x_{n,k} : n, k \in \mathbb{N}\}$ with weights $w(x_\infty) = 0$ and $w(x_{n,k}) = \frac{1}{n+1}(1 + 2^{-k})$ and distance $d(u, v) = \max(w(u), w(v))$ for $u \neq v$, the closed bounded nonempty subsets $A = \{u \in X : w(u) > 1\}$ and $B = X$ satisfy $\delta = d_H(A, B) = 1 > 0$, while $x_\infty \in B \setminus A^{(1)}$.
- **Verified counterexamples**:
  - `Papers.arxiv_2511_23039.line114_real_nonclosed_counterexample` (`Papers/arxiv_2511_23039/Errata.lean`)
  - `Papers.arxiv_2511_23039.line114_complete_closed_counterexample` (`Papers/arxiv_2511_23039/Errata.lean`)
- **Amended statements**:
  - For compact $A$ (`Papers.arxiv_2511_23039.subset_fattening_of_hausdorffDist_le`), for closed $A$ in a proper metric space (`Papers.arxiv_2511_23039.subset_fattening_of_hausdorffDist_le_of_isClosed`), for any strict radius $\eta > d_H(A, B)$ (`Papers.arxiv_2511_23039.subset_fattening_of_hausdorffDist_lt`), or for the infimum-distance closed thickening `Metric.cthickening` (`Papers.arxiv_2511_23039.hausdorffDist_le_iff_subset_cthickening_of_ne_top`) in `Papers/arxiv_2511_23039/Fattening.lean`.
  - Note that the proof of Lemma 2.1(c) (`HausMeasSub1.tex` line 184) invokes $A \subseteq A_n^{(\delta_n)}$ for closed subsets in an arbitrary metric space; however, Lemma 2.1(c) itself remains valid as stated and is proved without extra hypotheses in `Papers.arxiv_2511_23039.tendsto_hausdorffDist_fattening` via direct triangle-inequality bounds on `Metric.infDist`.

### 2. Pointwise Indicator Convergence in Lemma 2.2(b) at $\eta_n = d_H(A_n, A_\infty)$

- **Source location**: Section 2, Lemma 2.2(b) (`HausMeasSub1.tex` lines 214–220 and proof lines 226–234, `arXiv:2511.23039v1`):
  > *"Let $(X, d)$ be a metric space and let $\{A_n\}_{n=1}^\infty$ be a sequence of closed subsets such that $d_H(A_n, A_\infty) \to 0$ as $n \to \infty$, for some closed $A_\infty \subseteq X$. ... (b) Denote $\delta_n := d_H(A_n, A_\infty)$, and let $\{\eta_n\}$ be a sequence of nonnegative numbers such that $\lim_{n\to\infty} \eta_n = 0$ and $\eta_n \ge \delta_n$ for all $n \in \mathbb{N}$. Then $\lim_{n\to\infty} \mathsf{1}_{A_n^{(\eta_n)}}(x) = \mathsf{1}_{A_\infty}(x)$ for all $x \in X$."*
- **Mathematical observation**: The proof on line 227 relies on $A_\infty \subseteq A_n^{(\eta_n)}$ at $\eta_n = \delta_n$ via the exact-radius claim from line 114. In a non-proper complete metric space, this inclusion need not hold for closed non-compact sets $A_n$. On the complete ultrametric space `UltrametricCounterPt` above, the closed bounded nonempty sets $A_n = \{u \in X : w(u) > \frac{1}{n+1}\}$ and $A_\infty = X$ satisfy $\delta_n = d_H(A_n, A_\infty) = \frac{1}{n+1} \to 0$, yet at $\eta_n = \delta_n$ one has $x_\infty \notin A_n^{(\delta_n)}$ for every $n \in \mathbb{N}$, so $\mathsf{1}_{A_n^{(\delta_n)}}(x_\infty) = 0 \not\to 1 = \mathsf{1}_{A_\infty}(x_\infty)$. (Theorem 1.1 itself assumes $(X, d)$ is proper and $A_n, A_\infty \in \mathcal{K}(X)$ are compact, so Theorem 1.1 and all Section 3 applications are unaffected.)
- **Counterexample**:
  - `Papers.arxiv_2511_23039.lemma2_2b_complete_closed_counterexample` (`Papers/arxiv_2511_23039/Errata.lean`)
- **Amended statements** (`Papers/arxiv_2511_23039/Fattening.lean`):
  - `Papers.arxiv_2511_23039.tendsto_indicator_fattening_of_proper` (for closed sets in a proper metric space, with $\eta_n \ge \delta_n$),
  - `Papers.arxiv_2511_23039.tendsto_indicator_fattening_of_isCompact` (for compact $A_n$ and closed $A_\infty$ in an arbitrary metric space, with $\eta_n \ge \delta_n$),
  - `Papers.arxiv_2511_23039.tendsto_indicator_fattening_of_lt` (for closed sets in an arbitrary metric space when $\eta_n > \delta_n$),
  - `Papers.arxiv_2511_23039.tendsto_indicator_cthickening` (for closed sets in an arbitrary metric space using `Metric.cthickening` with $\eta_n \ge \delta_n$).

### 3. Minor Typographical and Standing-Assumption Notes

The following typographical slips and standing conventions in `HausMeasSub1.tex` (`arXiv:2511.23039v1`) do not affect the mathematical validity of the corresponding results and are handled directly in the formalization:

- **Section 2, line 198**: $g := \mathsf{1}_{A_\infty^{(\hat{\delta})}}$ omits the factor of $2$ written on lines 165, 196, and 253 ($A_\infty^{(2\hat{\delta})}$).
- **Section 2, Lemma 2.2 preamble (line 215)**: writes $d_H(A_n, A_\infty) = 0$ as $n \to \infty$ for $\lim_{n\to\infty} d_H(A_n, A_\infty) = 0$.
- **Section 2, Proposition 2.3 (line 238)**: the formalization makes the standing closedness assumption `IsClosed A_inf` (carried from Lemma 2.2) explicit.
- **Section 3, Equation (3.2) (line 281)**: prints $[a_j - \delta, b_j + \delta]$ in place of $[a_i - \delta, b_i + \delta]$ (and states $\delta > 0$; proved in the formalization for all $\delta \ge 0$).
- **Section 3, proof of Proposition 3.4 (line 367)**: writes $d_H(\operatorname{spec}(H_n(\theta), \operatorname{spec}(H)) \le 2(r_n + q_n)$ and $r_n + q_n \to 0$ (omitting a closing parenthesis around $H_n(\theta)$ and writing the cell volume $q_n = \prod_{j=1}^d p_j^{(n)} \to \infty$ in place of $\delta_n = d_H(\operatorname{spec}(H_n), \operatorname{spec}(H)) \to 0$). The formalization establishes the sharper bound $d_H(\operatorname{spec}(H_n(\theta)), \operatorname{spec}(H)) \le \delta_n + r_n \to 0$.
- **Section 3, Hausdorff dimension background (line 375)**: the background recall reverses $<$ and $>$ in the critical exponent property ($\mathcal{H}^\alpha(E) = \infty$ for $\alpha < \alpha_E$ and $0$ for $\alpha > \alpha_E$).
- **Section 3, Equation (3.5), Lemma 3.5(b), and proof of Lemma 3.5(a) (lines 377–379, 390, 397–410)**: lines 377–379 and 397–410 write $I_{j,n}$ for the interval indexed by $i$; line 390 writes $\max_{1 \le j \le n}(b_i^{(n)} - a_i^{(n)})$ for $\max_{1 \le i \le q_n}(b_i^{(n)} - a_i^{(n)})$; line 399 indexes the component sum to $q_n$ rather than $\tilde{q}_n$; line 410 writes $\alpha \le \frac{1}{1+\beta}$ where the exponent $1 - \alpha(1 + \beta) \le 0$ holds at $\alpha = \frac{1}{1+\beta}$ (and $\mathcal{H}^\alpha(A) < \infty$ for $\alpha \ge \frac{1}{1+\beta}$ by monotonicity).

## Source & Attribution

- **Title**: *On measure estimates arising from Hausdorff distance convergence*
- **Author(s)**: Lior Tenenbaum
- **Copyright**: Copyright © 2025 Lior Tenenbaum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23039 (`arXiv:2511.23039v1`); arXiv math.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and examples from Sections 1–3 of `arXiv:2511.23039v1` are formalized inside `namespace Papers.arxiv_2511_23039` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture or conditional hypotheses.

Textbook background on multidimensional discrete Schrödinger operators $H_V = \Delta + V$ on $\ell^2(\mathbb{Z}^d; \mathbb{C})$ and their Bloch–Floquet direct-integral and spectral band decomposition is developed paper-independently in `PaperLib/Analysis/Spectral/PeriodicSchrodinger.lean` (`namespace PeriodicSchrodinger`), bridged at $d = 1$ to `JacobiOperator.discreteSchrodinger`.

## Module Structure and Source Correspondence

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_23039/Fattening.lean` | Sections 1 & 2 | Closed $\delta$-fattening `fattening` (Equation (1.2)); Hausdorff distance infimum formula `hausdorffDist_eq_sInf_fattening` (Equation (1.3)); Example 1.1 uniform-grid approximations `exampleSimpleSet` and `exampleSimpleAlphaSet`; Lemma 2.1 `fattening_fattening_subset`, `fattening_mono_set`, `tendsto_hausdorffDist_fattening` and discrete/real remark witnesses; set limits `setLimsup` and `setLiminf` (Equation (2.1)); Lemma 2.2(a) `setLimsup_subset_of_tendsto_hausdorffDist` and amended Lemma 2.2(b) variants; Proposition 2.3 measure upper semicontinuity `measure_ge_limsup_measure_of_tendsto_hausdorffDist`; Theorem 1.1 `tendsto_measure_fattening` and `tendsto_measure_fattening_set`. |
| `Papers/arxiv_2511_23039/PeriodicApproximation.lean` | Section 1 Corollary 1.2 & Section 3 (lines 264–368) | Finite-index stabilizer equivalence `exists_isPeriodicWith_iff_finiteIndex` (Equation (3.1)); periodic band fattening `fattening_spectrum_periodicSchrodinger` (Equation (3.2)); Corollary 1.2 `tendsto_measure_periodic_band_fattening`; Corollary 3.1 connected-component Lebesgue convergence `tendsto_volume_of_connectedComponents_mul_hausdorffDist` and `volume_eq_of_tendsto_of_connectedComponents_mul_hausdorffDist`; Proposition 3.2 Krüger bandwidth bound `bandMax_sub_bandMin_le_four_pi` (Equation (3.4)); Lemma 3.3 spectral covers `periodic_band_cover_of_spectrum` and `bloch_eigenvalue_cover_of_spectrum`; strong aperiodicity `IsStronglyAperiodic` and `isStronglyAperiodic_iff_potentialStabilizer_eq_bot`; Proposition 3.4 single-fiber numerical measure estimate `tendsto_measure_bloch_eigenvalue_fattening` and `exists_tendsto_measure_bloch_eigenvalue_fattening`; 2-adic limit-periodic ruler witness `rulerPotential` / `rulerApproxPotential`. |
| `Papers/arxiv_2511_23039/DimensionBounds.lean` | Section 3 (lines 370–414) | Finite interval-cover Hausdorff dimension criterion `hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers` (Equation (3.5)); disjoint merged-interval decomposition `exists_disjoint_interval_decomp`; Lemma 3.5(a) Hölder fattening-volume bound `hausdorffMeasure_and_dimH_le_of_fattening_volume_bound`; Lemma 3.5(b) direct max-width bound `hausdorffMeasure_and_dimH_le_of_maxWidth_bound`; quarter-scale Cantor set witness `cantorQuarterSet`. |
| `Papers/arxiv_2511_23039/Errata.lean` | Sections 1 & 2 boundary counterexamples | Real-line non-closed counterexample `line114_real_nonclosed_counterexample`; complete ultrametric space `UltrametricCounterPt` and closed bounded set counterexamples `line114_complete_closed_counterexample` and `lemma2_2b_complete_closed_counterexample` (documented in `## Formalization Notes`). |
| `Papers/arxiv_2511_23039.lean` | Top-level export | Re-exports all four paper modules under `Papers.arxiv_2511_23039`. |

## Concrete Domain Witnesses

- **Uniform grids on $[0, 1]$ (`Example 1.1`)**: `exampleSimpleSet n` and `exampleSimpleAlphaSet α n` witness failure of unthickened measure convergence ($\operatorname{Leb}(A_n(\alpha)) = \alpha \neq 1$) alongside convergence of $d_H$-fattened measures ($\operatorname{Leb}(A_n^{(1/(2n))}) = 1 + \frac{1}{n} \to 1$).
- **Strongly aperiodic limit-periodic Schrödinger operator**: `rulerPotential` ($V(k) = \sum_{m=0}^\infty 2^{-(m+1)} \mathbf{1}_{2^{m+1} \mid k_0}$ on $\mathbb{Z}^1$) and its $2^{N+1}$-periodic truncations `rulerApproxPotential N` instantiate all hypotheses of Corollary 1.2 and Proposition 3.4 simultaneously.
- **Quarter-scale Cantor set**: `cantorQuarterSet` instantiates all hypotheses of Lemma 3.5(a) ($\beta = 1$) and Lemma 3.5(b) ($\alpha = 1/2$), yielding $\mathcal{H}^{1/2}(C_{1/4}) < \infty$ and $\dim_H(C_{1/4}) \le 1/2$.
- **Boundary counterexamples**: `## Formalization Notes` and `Errata.lean` record statement discrepancies in Section 1 line 114 and Lemma 2.2(b) outside compact sets and proper metric spaces.
