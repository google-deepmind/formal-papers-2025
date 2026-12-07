# Sign and Signed Rank Tests for Paired Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark J. Meyer, *Sign and signed rank tests for paired functions* (`arXiv:2509.24170v2`, `signed_drt.tex`).

## Formalization Notes

All items below refer to the compiled LaTeX source `signed_drt.tex` of Mark J. Meyer, *Sign and signed rank tests for paired functions* (`arXiv:2509.24170v2`). Each item includes a compiling Lean 4 counterexample on genuine mathematical carriers satisfying the source paper's standing assumptions together with the sharp amended theorem in `Papers/arxiv-2509.24170/FunctionalSignTests.lean`.

### 1. Sufficiency of Scalar Weighted Categorical Sums (Section 3, Proposition 3.2)

- **Source location**: `signed_drt.tex` (`arXiv:2509.24170v2`), Section 3, Proposition 3.2, lines 147–153 (using the definition on lines 138–145).
- **Source statement and argument**: For $S$ grid evaluations $g_i(s) \in \{-1, 0, 1\}$ drawn from a categorical distribution with parameter $\mathbf{p} = (p_{-1}, p_0, p_1)'$, the paper defines the scalar statistic $t_c[g_i(\mathcal{S})] = \sum_{s=1}^S \mathbf{w}'\mathbf{g}_i(s)$ for an arbitrary real weight vector $\mathbf{w} \in \mathbb{R}^3$ and states that $t_c[g_i(\mathcal{S})]$ is sufficient for $\mathbf{p}$ because it is a linear combination of sufficient statistics.
- **Note**: A linear combination of sufficient statistics need not be sufficient because taking a scalar projection can collapse distinct values of the minimal sufficient count vector $(N_{-1}, N_0, N_1)$ whose conditional probabilities depend on $\mathbf{p}$. Specifically, for $S = 2$ i.i.d. observations and the canonical weight vector $\mathbf{w} = (-1, 0, 1)'$ of Remark 3.1 (lines 157–159), the distinct count configurations $(1, 0, 1)$ (trajectories $(-1, 1)$ and $(1, -1)$) and $(0, 2, 0)$ (trajectory $(0, 0)$) both map to $t_c = 0$. Given $t_c = 0$, the conditional probability of observing $(0, 0)$ is
  $$\mathbb{P}(g_i = (0, 0) \mid t_c = 0) = \frac{p_0^2}{2 p_{-1} p_1 + p_0^2},$$
  which equals $1/3$ at $\mathbf{p}_1 = (1/3, 1/3, 1/3)'$ and $2/3$ at $\mathbf{p}_2 = (1/4, 1/2, 1/4)'$. Because the conditional distribution given $t_c$ depends on $\mathbf{p}$ on the interior simplex, $t_c$ is not sufficient for $\mathbf{p}$.
- **Lean 4 counterexample** (`Papers/arxiv-2509.24170/FunctionalSignTests.lean`):
  - `Papers.arxiv_2509_24170.prop_suffCat_cond_prob_witness` proves that for $S = 2$ and $\mathbf{w} = (-1, 0, 1)'$, the conditional probabilities of `![0, 0]` given `weightedSignStat (S := 2) ![-1, 0, 1] g = 0` are `1 / 3` and `2 / 3` at $\mathbf{p}_1 = (1/3, 1/3, 1/3)'$ and $\mathbf{p}_2 = (1/4, 1/2, 1/4)'$.
  - `Papers.arxiv_2509_24170.prop_suffCat_counterexample` proves `¬ ProbabilityTheory.IsSufficientStatistic P_cat (weightedSignStat (S := 2) ![-1, 0, 1])` on the interior simplex.
- **Sharp amended statements** (`Papers/arxiv-2509.24170/FunctionalSignTests.lean`):
  - `Papers.arxiv_2509_24170.prop_suffCat_vector` proves that the three-category count vector `signCountVec` is sufficient for $\mathbf{p}$ over the entire standard simplex.
  - `Papers.arxiv_2509_24170.prop_suffCat_iff` proves that for any $S \in \mathbb{N}$, `weightedSignStat (S := S) w` is sufficient on the interior simplex if and only if $\mathbf{c} \mapsto \sum_{k=0}^2 w_k c_k$ is injective on the count simplex $\{\mathbf{c} \in \mathbb{N}^3 : c_0 + c_1 + c_2 = S\}$ (witnessed over the full simplex by $\mathbf{w} = (1, S + 1, (S + 1)^2)'$ in `prop_suffCat_base_weights`).

### 2. Null Distribution of $U_r^+$ for Even Grid Sizes $S$ (Section 3, Lines 163–166)

- **Source location**: `signed_drt.tex` (`arXiv:2509.24170v2`), Section 3, lines 163–166.
- **Source statement**: For $t_r[g_i(\mathcal{S})] = \sum_{s=1}^S g_i(s)$ with $g_i(s) \in \{-1, 1\}$, the paper defines $U_r^+ = \sum_{i=1}^n 1[t_r\{g_i(\mathcal{S})\} > 0]$ and states that under $H_0$, $U_r^+$ follows a $\mathrm{Bin}(n, 1/2)$ distribution.
- **Note**: Under $H_0$ ($G_i(s) \in \{-1, 1\}$ i.i.d. with $\mathbb{P}(G_i(s) = 1) = 1/2$), the sum $t_r\{g_i(\mathcal{S})\}$ is nonzero surely when $S$ is odd, yielding $\mathbb{P}(t_r\{g_i(\mathcal{S})\} > 0) = 1/2$ and $U_r^+ \sim \mathrm{Bin}(n, 1/2)$. When $S$ is even ($S \ge 2$), however, $t_r\{g_i(\mathcal{S})\} = 0$ occurs whenever $S/2$ grid points equal $+1$ and $S/2$ equal $-1$, which has positive probability $\binom{S}{S/2} 2^{-S} > 0$. By reflection symmetry, $\mathbb{P}(t_r\{g_i(\mathcal{S})\} > 0) = \frac{1}{2}\bigl(1 - \binom{S}{S/2} 2^{-S}\bigr) < \frac{1}{2}$. For $(n, S) = (1, 2)$, $\mathbb{P}(U_r^+ = 1) = 1/4 \neq 1/2$.
- **Lean 4 counterexample** (`Papers/arxiv-2509.24170/FunctionalSignTests.lean`):
  - `Papers.arxiv_2509_24170.fstSuffStat_not_binomial_half_even_counterexample` proves for $(n, S) = (1, 2)$ under i.i.d. Rademacher grid signs that `P.real {ω | fstSuffStat (G ω) = 1} = 1 / 4` and `¬ HasLaw (fun ω ↦ fstSuffStat (G ω)) Bin(1, ⟨1 / 2, by norm_num⟩) P`.
- **Sharp amended statements** (`Papers/arxiv-2509.24170/FunctionalSignTests.lean`):
  - `Papers.arxiv_2509_24170.fstSuffStat_hasLaw_binomial_of_odd` proves `HasLaw (fun ω ↦ fstSuffStat (G ω)) Bin(n, ⟨1 / 2, by norm_num⟩) P` whenever `Odd S` (covering in particular the flight study's $S = 79$ grid).
  - `Papers.arxiv_2509_24170.fstSuffStat_hasLaw_binomial_general` proves for all $S \in \mathbb{N}$ (odd or even) that `fstSuffStat (G ω)` follows $\mathrm{Bin}(n, \mathrm{evenGridPosProb}\,S)$, where $\mathrm{evenGridPosProb}\,S = \frac{1}{2}(1 - \binom{S}{S/2} 2^{-S})$.

### 3. Affine Transformation in the Proof of Proposition 3.1 (Section 3, Line 124)

- **Source location**: `signed_drt.tex` (`arXiv:2509.24170v2`), Section 3, proof of Proposition 3.1, line 124.
- **Source statement**: For $G_i(s) \in \{-1, 1\}$ following a generalized Rademacher distribution with parameter $p$, the proof sets $B_i(s) = 2G_i(s) - 1$ and states that $B_i(s)$ is Bernoulli with probability of success $p$.
- **Note**: At $G_i(s) = -1$, $2G_i(s) - 1 = -3 \notin \{0, 1\}$, so $2G_i(s) - 1$ takes values in $\{-3, 1\}$ rather than $\{0, 1\}$. The forward affine map sending generalized Rademacher $G_i(s) \in \{-1, 1\}$ to Bernoulli $B_i(s) \in \{0, 1\}$ is $B_i(s) = (G_i(s) + 1)/2$, while $G_i(s) = 2B_i(s) - 1$ is its inverse.
- **Lean 4 counterexample and repair** (`Papers/arxiv-2509.24170/FunctionalSignTests.lean`):
  - `Papers.arxiv_2509_24170.rademacher_bernoulli_affine_bijection` proves `2 * (-1 : ℝ) - 1 = -3 ∧ 2 * (-1 : ℝ) - 1 ≠ 0`, establishes that `(G ω + 1) / 2` has law `Ber((1 : ℝ), 0, p)`, and verifies the inverse identity `2 * ((G ω + 1) / 2) - 1 = G ω`.

## Source & Attribution

- **Title**: *Sign and signed rank tests for paired functions*
- **Author(s)**: Mark J. Meyer
- **Copyright**: Copyright © 2025 Mark J. Meyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.24170 (`arXiv:2509.24170v2`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All Lean 4 theorems in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, with all paper-specific declarations encapsulated inside `namespace Papers.arxiv_2509_24170`.

- **Formalized scope**: All mathematical definitions, sufficiency propositions, finite-sample null distributions, Karhunen–Loève $L^2([0, 1])$ basis and shift-alternative quadrature results, and exact two-sided $\mathrm{Bin}(34, 1/2)$ and Wilcoxon signed-rank $p$-values in Sections 2–6 of `arXiv:2509.24170v2`, together with a joint continuous-curve witness realizing all test null laws simultaneously.
- **Outside formal theorem scope**: The Monte Carlo simulation tables and power curves in Section 5 (`Tables 1–2` simulation estimates and `Figures 2–6`), functional principal components preprocessing algorithms (`FACE` and `FPCA SC`), and the underlying patient-level physiological recordings from the crossover flight study in Section 6 are numerical/empirical components rather than formal mathematical theorems.
- **Notation notes**:
  - In Section 4 (`signed_drt.tex`, lines 262–263), the signed doubly ranked statistic $W = \frac{1}{2}\sum_{i=1}^n \mathrm{sign}[t_d\{d_i(\mathcal{S})\}] R|t_d\{d_i(\mathcal{S})\}|$ is centered at $0$ (`sdrtStatNoZero`), whereas Section 6 (`Table 3` and line 492) reports the shifted positive-rank-sum convention $W^+ = W + \frac{n(n+1)}{4} \in [0, \frac{n(n+1)}{2}]$ with null expectation $\frac{n(n+1)}{4} = 297.5$ at $n = 34$ (`sdrtStatPlusNoZero`, bridged by `sdrtStatNoZero_add_quarter_eq_plus`).
  - In Section 3 (`signed_drt.tex`, line 174), the displayed formula for $U_n^+$ writes $1[t_n\{g_i(\mathcal{S})\} > 0]$ where the surrounding text (lines 168–173) defines $t_n[d_i(\mathcal{S})] = \int_{\mathcal{S}} d_i(s)\,ds$ on the difference curve $d_i$ rather than the sign curve $g_i$ (`fstIntStat_hasLaw_binomial`).

## Module Map

| Source Section (`signed_drt.tex`) | Lean 4 Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (lines 76–100) | `Papers/arxiv-2509.24170/FunctionalSignTests.lean` | Pointwise difference curves `pairedDiff`, grid evaluation `evalOnGrid` and `pairedGridDiff`, condition-swap antisymmetry `pairedGridDiff_swap`. |
| Section 3 (lines 101–177) | `Papers/arxiv-2509.24170/FunctionalSignTests.lean` | Generalized Rademacher sufficiency (`prop_suffRad`, `prop_suffRad_blackwell`), categorical count-vector sufficiency and weighted-sum criterion (`prop_suffCat_vector`, `prop_suffCat_iff`, `prop_suffCat_counterexample`), `remark_sign`, exact finite-sample null laws for $U_r^+$ (`fstSuffStat_hasLaw_binomial_of_odd`, `fstSuffStat_hasLaw_binomial_general`) and $U_n^+$ (`trapezoidalDiffStat_uniformGrid_eq`, `fstIntStat_hasLaw_binomial`, `fstIntStat_trapezoidal_hasLaw_binomial`). |
| Section 4 (lines 178–270) | `Papers/arxiv-2509.24170/SignedDoublyRanked.lean` | Pointwise uniform rank, Rademacher, categorical, and independence assumptions (`HasUniformAbsRank`, `HasRademacherSign`, `HasCategoricalSign`, `IsSignIndepAbsRank`, `actualRanks_satisfy_assumptions_of_iid_symmetric`), `remark_exr`, `remark_exc`, `remark_wts`, null expectation zero (`prop_ext`, `prop_ext_concrete`, `prop_extt`, `prop_extt_concrete`), subject-wise sign-flip invariance (`isSignFlipInvariant_sdrtSummaryNoZero`), and exact Wilcoxon signed-rank null laws (`sdrtStatNoZero_hasLaw_wilcoxonNullLaw`, `sdrtStatPlusNoZero_hasLaw_wilcoxonPlusNullLaw`). |
| Section 5 (lines 271–371) | `Papers/arxiv-2509.24170/EmpiricalStudy.lean` | Orthonormal Karhunen–Loève basis on $L^2([0, 1])$ (`klBasisFun_orthonormal`, `klExpansion_inner_klBasisFun`), $2 \times 2$ correlation matrix positive definiteness (`corrMatrix2_posDef_iff`, `corrMatrix2_posSemidef_study_rhos`), noisy paired-curve null laws (`noisyPairedCurves_null_diff_symm`, `noisyPairedCurves_null_trapezoidal_hasLaw`, `noisyPairedCurves_null_sdrt_hasLaw`), shift integrals and uniform trapezoidal quadrature (`integral_shiftLinear`, `integral_shiftQuadratic`, `trapezoidal_shiftLinear_uniform`, `trapezoidal_shiftQuadratic_uniform`), and even-grid parity (`simGridCounts_evenGridPosProb_lt_half`). |
| Section 6 (lines 467–495) | `Papers/arxiv-2509.24170/EmpiricalAndFlightStudy.lean` | Flight study design and null moments at $n = 34, S = 79$ (`flightStudy_wilcoxonPlus_null_mean`, `flightStudy_wilcoxon_null_variance`, `flightStudy_fst_null_mean`), exact rational two-sided $\mathrm{Bin}(34, 1/2)$ and Wilcoxon signed-rank $p$-values for all nine Table 3 results (`flightStudy_fst_*_pvalue`, `flightStudy_sdrt_*_pvalue`), and joint continuous-curve witness (`flightStudy_paired_curves_joint_witness`). |
