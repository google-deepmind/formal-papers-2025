# Formalization of "A federated Kaczmarz algorithm"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Title**: *A federated Kaczmarz algorithm*
* **Authors**: Halyun Jeong, Deanna Needell, Chi-Hao Wu
* **Reference**: `arXiv:2505.09061v1` (*BIT Numerical Mathematics*, 2026-06-22, DOI
  `10.1007/s10543-026-01142-8`)
* **Compiled Source**: `sn-article.tex` (compiled lines 96–736; `arXiv:2505.09061v1`)
* **Root Module**: [`Papers/arxiv-2505.09061.lean`](Papers/arxiv_2505_09061/)

## Formalization Notes

The notes below record compiled-source statement and proof discrepancies identified while formalizing *A federated Kaczmarz algorithm* (Halyun Jeong, Deanna Needell, Chi-Hao Wu; *BIT Numerical Mathematics*, 2026-06-22, DOI `10.1007/s10543-026-01142-8`, `arXiv:2505.09061v1`) from `sn-article.tex` (compiled lines 96–736). Each item below is accompanied by a machine-checked counterexample on genuine Euclidean/matrix carriers satisfying the paper's standing assumptions, together with the repaired Lean statement used to establish the corresponding main theorems.

---

### 1. Empty $\overset{*}{\mathcal{S}}_{[M],\varepsilon}$ for $M > n$ in the proof of Corollary 2

* **Source location**: `sn-article.tex`, lines 462–485 (proof of Corollary 2).
* **Note**: The proof begins at line 462: *"By picking $\epsilon>0$ small enough, one has that $\overset{*}{\mathcal{S}}_{S,\,\epsilon}\neq \emptyset$"* (where $S = [M]$ is the full client index set and each $C_s = a_s^\perp \subseteq \mathbb{R}^n$ is a hyperplane). However, in an overdetermined system with strictly more equations than unknowns ($M > n \ge 1$), the residual family $\{x - P_{C_s} x\}_{s \in [M]} \subseteq \mathbb{R}^n$ has ambient dimension at most $n < |S|$ at every point $x \in S^{n-1}$. Thus $B_{[M]} = S^{n-1}$ (`Papers.arxiv_2505_09061.FedKaczmarz.badSphereSet_eq_sphere_of_lt_card`), and $\overset{*}{\mathcal{S}}_{[M], \varepsilon} = \emptyset$ for all $\varepsilon > 0$ (`Papers.arxiv_2505_09061.FedKaczmarz.goodSphereSet_eq_empty_of_lt_card`). Consequently, line 477 cannot pick $x \in \overset{*}{\mathcal{S}}_{[M], \varepsilon}$ when $M > n$.
* **Lean counterexample**: `Papers.arxiv_2505_09061.FedKaczmarz.goodSphereSet_univ_empty_of_three_lines_in_plane` (`Counterexamples.lean`) constructs three hyperplanes in $\mathbb{R}^2$ ($M = 3 > 2 = n$, `Papers.arxiv_2505_09061.FedKaczmarz.threePlaneNormals`) whose intersection is $\{0\}$, proves $\overset{*}{\mathcal{S}}_{[3], \varepsilon} = \emptyset$ for every $\varepsilon > 0$, while also showing that $\overset{*}{\mathcal{S}}_{S, \varepsilon} \ne \emptyset$ holds on the linearly independent two-element subset $S = \{0, 1\}$.
* **Amended Lean statement & proof**:
  * `Papers.arxiv_2505_09061.FedKaczmarz.exists_pos_nonempty_goodSphereSet_of_linearIndependent` (`SphereGeometry.lean`) proves that $\overset{*}{\mathcal{S}}_{S, \varepsilon} \ne \emptyset$ holds whenever $\{a_s\}_{s \in S}$ is linearly independent (in particular $|S| \le n$ suffices when selecting an independent basis subset).
  * `Papers.arxiv_2505_09061.FedKaczmarz.classicalRK_converges_of_probMeasuresWithSupport` (`SphereGeometry.lean`) proves Corollary 2 directly for all overdetermined hyperplane systems ($M \ge n$ arbitrarily large) via continuity and compactness on $S^{n-1}$ without invoking `goodSphereSet`.

---

### 2. Unnormalized all-cardinality sum `g(x, y)` in Eq. (10)

* **Source location**: `sn-article.tex`, line 579 (Eq. (10)), and lines 618–626 (proof of Lemma 2).
* **Note**: Eq. (10) defines
  $$g(x, y) = \sum_{S \subseteq [M]} \frac{1}{\binom{M}{|S|}} g(S, x, y).$$
  Because every client subset size $k \in \{0, 1, \dots, M\}$ carries $\binom{M}{k}$ subsets, summing $\binom{M}{|S|}^{-1} g(S, x, y)$ over all $S \subseteq [M]$ leaves a total weight up to $M + 1$ (or up to $M$ if $S = \emptyset$ is excluded) rather than $1$. By contrast, Theorems 1–2 and Corollary 1 fix $|S^{(t)}| \equiv N \in \mathbb{N}$ (so $\binom{M}{N}^{-1}$ normalizes over fixed-cardinality subsets, matching the $\binom{M-1}{|S|-1}/\binom{M}{|S|}$ counting argument at line 626). On overdetermined systems satisfying Assumptions 1–2, `fedRKAllSubsetAvg` in Eq. (10) exceeds $1$.
* **Lean counterexamples**:
  * `Papers.arxiv_2505_09061.FedKaczmarz.fedRKAllSubsetAvg_gt_one_counterexample` (`Counterexamples.lean`) exhibits the overdetermined $2$-client system `twoAxisMatrices` in $\mathbb{R}^2$ where `fedRKAllSubsetAvg C e₀ e₀ = 3 / 2 > 1` (while `fedRKCardAvg C 1 e₀ e₀ = 1 / 2 < 1` and `fedRKCardAvg C 2 e₀ e₀ = 0 < 1`).
  * `Papers.arxiv_2505_09061.FedKaczmarz.fedRKAllSubsetAvg_nonemptySubsets_gt_one` (`Counterexamples.lean`) exhibits the overdetermined $4$-client system `fourHyperplaneMatrices` in $\mathbb{R}^3$ where even the sum over all nonempty $S \subseteq [4]$ strictly exceeds $1$.
* **Amended Lean formulation**: `Papers.arxiv_2505_09061.FedKaczmarz.fedRKCardAvg` (`Defs.lean`) normalizes over fixed-cardinality $N$-subsets ($1 \le N \le M$):
  $$g_N(x, y) = \binom{M}{N}^{-1} \sum_{|S| = N} g(S, x, y),$$
  which satisfies `fedRKCardAvg_le_norm_sq` ($g_N(x, y) \le \|y\|^2$) and powers the exact convergence proof in `Convergence.lean`.

---

### 3. Off-diagonal failure of Lemma 2 on $\bigcup_{s \in [M]} (K_{s,\varepsilon} \times K_{s,\varepsilon})$

* **Source location**: `sn-article.tex`, lines 604–629 (Lemma 2).
* **Note**: Lemma 2 defines $K_{s,\varepsilon} = \{x \in S^{n-1} : d(x, C_s \cap S^{n-1}) \ge \varepsilon\}$ and states
  $$g(x, y) \le \beta < 1, \quad \forall (x, y) \in \bigcup_{s \in [M]} (K_{s, \varepsilon} \times K_{s, \varepsilon}),$$
  invoking Corollary 3 at line 622 under the tacit claim that $(x, y) \in E_{S_x, s, \varepsilon} \subseteq D_{\{s\}, \varepsilon}$. However, when $x \ne y$, two unit vectors $x, y \in K_{s, \varepsilon}$ can satisfy $\langle x - P_{C_s} x, y\rangle = 0$ (i.e. $y \in h_{\{s\}, x}$). Then $(x, y) \notin D_{\{s\}, \varepsilon}$, orthogonal projection along $x - P_{C_s} x$ leaves $y$ unchanged, and when $x$ lies in all other client subspaces $C_{s'}$ ($s' \ne s$), $g_N(x, y) = 1$ for every subset size $N$.
* **Lean counterexample**: `Papers.arxiv_2505_09061.FedKaczmarz.fedRKCardAvg_offDiagonal_eq_one_counterexample` (`Counterexamples.lean`) constructs the overdetermined $2$-client system `twoLineInR3Matrices` in $\mathbb{R}^3$ (locally underdetermined $2 \times 3$ blocks with $C_0 = \mathrm{span}\{e_0\}$, $C_1 = \mathrm{span}\{e_1\}$, and $C_0 \cap C_1 = \{0\}$). Both $e_1, e_2 \in K_{0, \varepsilon}$ for every $0 < \varepsilon \le \sqrt{2}$, yet `fedRKCardAvg C 1 e₁ e₂ = 1` and `fedRKCardAvg C 2 e₁ e₂ = 1` (while on the diagonal, `fedRKCardAvg C 1 e₁ e₁ = 1 / 2`).
* **Amended Lean formulation**:
  * `Papers.arxiv_2505_09061.FedKaczmarz.pair_mem_decayDomain_singleton_of_mem_avoidingSubspaceSphereSet` (`Convergence.lean`) proves that for $0 < \varepsilon \le \sqrt{2}$, **diagonal** pairs satisfy $(x, x) \in D_{\{s\}, \varepsilon}$ whenever $x \in K_{s, \varepsilon}$.
  * `Papers.arxiv_2505_09061.FedKaczmarz.fedRKCardAvg_diagonal_lt_one_of_avoiding` (`Convergence.lean`) proves $g_N(x, x) \le ((M - 1) + \alpha'(\{s\}, \varepsilon)) / M < 1$ for all $1 \le N \le M$, $0 < \varepsilon \le \sqrt{2}$, and $x \in K_{s, \varepsilon}$. Because the proof of Theorem 2 (line 645) only evaluates $g_N$ on diagonal pairs $(x, x)$, this diagonal bound suffices for both Theorem 2 (`fedRK_exactProj_converges_of_isOverdeterminedZero`) and Corollary 1 (`fedRK_exactProj_underdetermined_converges_matrix`).

---

### 4. Client filtering and Strohmer–Vershynin weighting in Eq. (2), Eqs. (8)–(9)

* **Source location**: `sn-article.tex`, lines 225–227 (Eq. (2), echoed at lines 655–658 in the proof of Corollary 1) and lines 549–563 (Eq. (8), Eq. (9), and unnumbered lines 560–562 in the proof of Theorem 1).
* **Note**:
  1. Eqs. (2) (line 226) and (8) (line 550) write uniform averages over all $s \in S^{(t)}$ (or $s \in S$) — specifically $\mathbb{E}X^{(t+1)} = \sum_{s \in S^{(t)}} |S^{(t)}|^{-1} (I - \frac{(X^{(t)}-P_{C_s}X^{(t)})(X^{(t)}-P_{C_s}X^{(t)})^T}{\|X^{(t)} - P_{C_s}X^{(t)}\|^2}) X^{(t)}$ in Eq. (2) (without conditioning on $S^{(t)}, X^{(t)}$ and with a $0/0$ denominator whenever $X^{(t)} \in C_s$) and $\mathbb{E}(X^{(t+1)} \mid S, X^{(t)}) = \sum_{s \in S} |S|^{-1} X_s^{(t, T)}$ in Eq. (8) (and line 561 writes $\sum_{s \in S} |S|^{-1} \mathbb{E}\|X_s^{(t, T)}\|$). By Algorithm 1 (line 200), the server ignores rows with $\Delta_i^{(t)} = 0$, so its update samples uniformly from $S_{\mathrm{act}} = \{s \in S : \Delta_s^{(t)} \ne 0\}$ (remaining at $X^{(t)}$ when $S_{\mathrm{act}} = \emptyset$). Whenever some $s \in S$ starts in $C_s$ (and another $s' \in S$ does not), client $s$ produces $\Delta_s = 0$ and is excluded, so the true conditional expectation in both the exact-projection ($\tau = \infty$) and finite-$\tau$ regimes differs from the naive average over all $s \in S$.
  2. Eq. (9) (lines 556 and 562) writes uniform row probability $\frac{1}{m(s)} \sum_{i=1}^{m(s)}$ for one step of randomized Kaczmarz and states the bound for the unsquared norm $\mathbb{E}\|X_s^{(t, T)}\|$. Under the Strohmer–Vershynin row distribution $p_{SV}(i) = \|a_{s,i}\|^2 / \|A_s\|_F^2$ defined in Section 1 (line 161), $\mathbb{E}\|X_s^{(t, 1)}\|^2$ follows the Strohmer–Vershynin quadratic identity rather than the uniform row average, while unsquared norms do not match that quadratic formula.
* **Lean counterexamples**:
  * `Papers.arxiv_2505_09061.FedKaczmarz.fedRK_condExpectation_ne_naive_uniform_counterexample` (`Counterexamples.lean`) exhibits `twoAxisMatrices` ($M = 2, n = 2$) with $S = \{0, 1\}$ and $x = e_1 \in C_1 \setminus C_0$: client $1$ yields $\Delta_1 = 0$ and is omitted by Algorithm 1, so the true conditional expectation of $X^{(1)}$ under both exact local projections ($\tau = \infty$) and finite-$\tau$ Strohmer–Vershynin RK ($\tau = 1$), as well as $\mathbb{E}\|X^{(1)}\|$, equals $0$, whereas the naive averages over $\{0, 1\}$ equal $\frac{1}{2} e_1 \ne 0$ and $\frac{1}{2} \ne 0$.
  * `Papers.arxiv_2505_09061.FedKaczmarz.rkMarkovKernel_uniform_row_formula_counterexample` (`Counterexamples.lean`) exhibits `weightedRowClient` ($2 \times 3$ orthogonal rows $10 e_0, e_1$) at $x = e_1$, where one Strohmer–Vershynin RK step has $\mathbb{E}\|X^{(1)}\| = 100 / 101 \ne 1 / 2$.
* **Amended Lean formulation**:
  * `Papers.arxiv_2505_09061.FedKaczmarz.fedRKKernel_exactProj_one_integral` (`Algorithms.lean`) proves the exact conditional expectation for Eq. (2) ($\tau = \infty, \tau_g = 1$) summed over `activeClientSet C S x` (returning $x$ when empty).
  * `Papers.arxiv_2505_09061.FedKaczmarz.activeDelta_sq_avg_le` (`Algorithms.lean`) proves that excluding zero-delta clients cannot increase the subset average of nonexpansive squared norms, validating the inequality direction used at Eq. (8).
  * `Papers.arxiv_2505_09061.FedKaczmarz.integral_rkMarkovKernel_pow_norm_sq_sub_antitone` and `Papers.arxiv_2505_09061.FedKaczmarz.integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq` (`Algorithms.lean`) establish the multi-step squared-norm contraction $\mathbb{E}\|X_s^{(t, \tau)}\|^2 \le \|X^{(t)}\|^2 - \|A_s X^{(t)}\|^2 / \|A_s\|_F^2$ for Strohmer–Vershynin RK.
  * `Papers.arxiv_2505_09061.FedKaczmarz.integral_fedRKKernel_one_norm_sq_le` (`Algorithms.lean`) and `Papers.arxiv_2505_09061.FedKaczmarz.fedRK_strohmerVershynin_converges` (`Convergence.lean`) combine these with the uniform-subset double-counting identity (`sum_uniformCardSubsetPMF_client_avg`) to prove Theorem 1 unconditionally in mean squared error.

## Source & Attribution

- **Title**: *A federated Kaczmarz algorithm*
- **Author(s)**: Halyun Jeong, Deanna Needell, Chi-Hao Wu
- **Copyright**: Copyright © 2025 Halyun Jeong, Deanna Needell, Chi-Hao Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09061v1 (`arXiv:2505.09061v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Formalized scope (Sections 1–2)**: Every mathematical definition, assumption, algorithm, lemma, theorem, and corollary in Sections 1–2, together with machine-checked counterexamples and amended formulations for compiled-source statement discrepancies, plus explicit non-degenerate Euclidean and matrix witnesses inhabiting all main theorems.
* **Omitted material (Sections 3–4)**: **Section 3** (empirical convergence plots, synthetic sparse approximation simulations, noisy-column augmented least-squares simulations, and feature-selection comparison with Lasso on prostate-cancer data) and **Section 4** (narrative remarks) are empirical/prosaic and omitted from formalization.

## Modules

| Module | Summary |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2505_09061/Defs.lean) | Block-stacked matrices (`blockStackMatrix`), client solution sets (`clientAffineSet`, `clientSubspace`), overdetermined homogeneity (`isOverdeterminedZero`), probability schemes (`probMeasuresWithSupport`, `uniformCardSubsetPMF`, `strohmerVershyninPMF`), orthogonal hyperplane projections and decay averages (`orthHyperplaneProj`, `fedRKAvg`, `fedRKSubsetDecay`, `fedRKCardAvg`, `fedRKAllSubsetAvg`), local smooth Implicit Function Theorem (`implicitFunction_local_graph`), and classical randomized Kaczmarz Markov kernels (`rkMarkovKernel`). |
| [`SphereGeometry.lean`](Papers/arxiv_2505_09061/SphereGeometry.lean) | Spherical bad-direction locus and good sphere complement (`badSphereSet`, `badSubspaceNbhd`, `goodSphereSet`), smooth implicit-function openness of `orthHyperplaneNbhd`, compactness of `decayDomain`, Theorem 4 (`exists_decayBound_lt_one`, `decayBound_spec`), spectral convergence of classical RK (Corollary 2, `classicalRK_converges_of_probMeasuresWithSupport`), Corollary 3 (`fedRKAvg_uniform_decayDomainIntersect_lt_one`, `fedRKAvg_uniform_exceptActiveDecayDomain_lt_one`), and Lemma 1 sphere covering (`exists_pos_iInter_unitSphereSubspaceNbhd_eq_empty`). |
| [`Algorithms.lean`](Papers/arxiv_2505_09061/Algorithms.lean) | Finite product kernels (`piKernel`), multi-step local RK monotonicity (`integral_rkMarkovKernel_pow_norm_antitone`, `integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq`), Algorithm 1 Markov transition kernel and path law (`serverStepKernel`, `fedRKKernel`, `fedRKChainLaw`), finite-$\tau$ contraction bound (`integral_fedRKKernel_one_norm_sq_le`), exact-projection ($\tau = \infty$) contraction for arbitrary $\tau_g \ge 1$ (`fedRKKernel_exactProj_pow_norm_sq_le`), and translation/isometry equivariance (`fedRKKernel_exactProj_map_add_mem_iInf`, `fedRKKernel_exactProj_map_linearIsometry`). |
| [`Convergence.lean`](Papers/arxiv_2505_09061/Convergence.lean) | Hard-thresholding operator $T_s$ and Algorithm 2 kernel/chain law (`hardThreshold`, `norm_sub_hardThreshold_le_of_card_le`, `fedRKThresholdKernel`, `fedRKThresholdChainLaw`), uniform-subset double-counting identity (`sum_uniformCardSubsetPMF_client_avg`), Theorem 1 finite-$\tau$ linear convergence (`fedRK_strohmerVershynin_converges`), repaired diagonal Lemma 2 (`fedRKCardAvg_diagonal_lt_one_of_avoiding`), Theorem 2 exact-projection linear convergence (`fedRK_exactProj_converges_of_isOverdeterminedZero`), and underdetermined Corollary 1 (`fedRK_exactProj_underdetermined_converges_matrix`). |
| [`Counterexamples.lean`](Papers/arxiv_2505_09061/Counterexamples.lean) | Compiling counterexamples on genuine Euclidean/matrix carriers for all compiled-source discrepancies in `## Formalization Notes`, plus non-degenerate joint witnesses (`fedRK_overdetermined_joint_witness`, `fedRK_underdetermined_joint_witness`, `hardThreshold_joint_witness`). |

## Source-to-Lean Correspondence

| Source Reference (`sn-article.tex`) | Content | Lean Declaration(s) |
|:--- |:--- |:--- |
| Eq. (1), Assumption 1, Assumption 2 | Client affine/subspace sets $C_i$, overdetermined $x^* = 0$ assumption | `Papers.arxiv_2505_09061.FedKaczmarz.clientAffineSet`, `Papers.arxiv_2505_09061.FedKaczmarz.clientSubspace`, `Papers.arxiv_2505_09061.FedKaczmarz.isOverdeterminedZero` |
| Algorithm 1, Eq. (2) | FedRK algorithm and repaired $\tau = \infty, \tau_g = 1$ conditional expectation | `Papers.arxiv_2505_09061.FedKaczmarz.serverRKStep`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRKKernel`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRKChainLaw`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRKKernel_exactProj_one_integral` |
| Theorem 1 | Finite-$\tau$, $\tau_g = 1$, $\lvert S^{(t)} \rvert \equiv N$ linear convergence | `Papers.arxiv_2505_09061.FedKaczmarz.fedRK_strohmerVershynin_converges` |
| Theorem 2 | Exact-projection ($\tau = \infty$), arbitrary $\tau_g \ge 1$ linear convergence | `Papers.arxiv_2505_09061.FedKaczmarz.fedRK_exactProj_converges_of_iInf_eq_bot`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRK_exactProj_converges_of_isOverdeterminedZero` |
| Corollary 1 | Underdetermined convergence to $P_C X^{(0)}$ ($\tau = \infty$) | `Papers.arxiv_2505_09061.FedKaczmarz.fedRK_exactProj_underdetermined_converges`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRK_exactProj_underdetermined_converges_matrix` |
| Algorithm 2 | FedRK with hard thresholding $T_s$ | `Papers.arxiv_2505_09061.FedKaczmarz.hardThreshold`, `Papers.arxiv_2505_09061.FedKaczmarz.norm_sub_hardThreshold_le_of_card_le`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRKThresholdKernel`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRKThresholdChainLaw` |
| Eq. (3), Eq. (4) | Full-support laws $\mathcal{P}_S$ and decay objective $f(S, x, p, y)$ | `Papers.arxiv_2505_09061.FedKaczmarz.probMeasuresWithSupport`, `Papers.arxiv_2505_09061.FedKaczmarz.orthHyperplaneProj`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRKAvg` |
| Theorem 3 (Section 2.1 IFT) | Smooth Implicit Function Theorem local graph parameterization | `Papers.arxiv_2505_09061.FedKaczmarz.implicitFunction_local_graph` |
| Eq. (5), Theorem 4 | Bad sphere locus, open $C_{S,\varepsilon}$, compact $D_{S,\varepsilon}$, $\alpha(S, p, \varepsilon) < 1$ & pigeonhole bound | `Papers.arxiv_2505_09061.FedKaczmarz.badSphereSet`, `Papers.arxiv_2505_09061.FedKaczmarz.goodSphereSet`, `Papers.arxiv_2505_09061.FedKaczmarz.exists_isOpen_inter_eq_orthHyperplaneNbhd`, `Papers.arxiv_2505_09061.FedKaczmarz.decayDomain`, `Papers.arxiv_2505_09061.FedKaczmarz.exists_decayBound_lt_one`, `Papers.arxiv_2505_09061.FedKaczmarz.decayBound_spec` |
| Eq. (6), Corollary 2 | Classical RK convergence via spectral quadratic form on $S^{n-1}$ | `Papers.arxiv_2505_09061.FedKaczmarz.unitNormalRKKernel`, `Papers.arxiv_2505_09061.FedKaczmarz.classicalRK_converges_of_probMeasuresWithSupport` |
| Corollary 3 | Uniform decay bounds on $D'_{S,\varepsilon}$ and $E_{S,s,\varepsilon}$ | `Papers.arxiv_2505_09061.FedKaczmarz.fedRKAvg_uniform_decayDomainIntersect_lt_one`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRKAvg_uniform_exceptActiveDecayDomain_lt_one` |
| Eq. (8), Eq. (9) | Active-client conditional expectation and multi-step local RK decrease | `Papers.arxiv_2505_09061.FedKaczmarz.integral_fedRKKernel_one_norm_sq_le`, `Papers.arxiv_2505_09061.FedKaczmarz.integral_rkMarkovKernel_pow_norm_antitone`, `Papers.arxiv_2505_09061.FedKaczmarz.integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq` |
| Eq. (10), Lemma 1, Lemma 2 | Subset-decay average, empty neighborhood intersection on $S^{n-1}$, diagonal $g_N(x, x) < 1$ | `Papers.arxiv_2505_09061.FedKaczmarz.fedRKSubsetDecay`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRKCardAvg`, `Papers.arxiv_2505_09061.FedKaczmarz.exists_pos_iInter_unitSphereSubspaceNbhd_eq_empty`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRKCardAvg_diagonal_lt_one_of_avoiding` |

## Formalization Notes & Intended-Domain Witnesses

All four main-text headlines (Corollary 2, Theorem 1, Theorem 2, Corollary 1) hold unconditionally as formalized in `SphereGeometry.lean` and `Convergence.lean`. Four groups of proof-step / intermediate-statement discrepancies in `sn-article.tex` (empty good sphere when $M > n$ in the proof of Corollary 2, unnormalized cardinality summing in Eq. (10), off-diagonal pairs in Lemma 2, and zero-delta active-client filtering in Eq. (2) / Eq. (8) plus Strohmer–Vershynin row weights / squared norm in Eq. (9)) are detailed in `## Formalization Notes` alongside compiling counterexamples and verified repairs. Concrete overdetermined, underdetermined, and hard-thresholding systems jointly realizing Theorems 1–2, Corollary 1, and Algorithm 2 appear in `Papers.arxiv_2505_09061.FedKaczmarz.fedRK_overdetermined_joint_witness`, `Papers.arxiv_2505_09061.FedKaczmarz.fedRK_underdetermined_joint_witness`, and `Papers.arxiv_2505_09061.FedKaczmarz.hardThreshold_joint_witness`.
