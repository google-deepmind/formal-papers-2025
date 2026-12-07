# Non-parametric multiple change-point detection (`arXiv:2504.21379v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithmic constructions, lemmas,
consistency theorems, and formalization notes counterexamples for Andreas Anastasiou and Piotr
Fryzlewicz, *"Non-parametric multiple change-point detection"* (`arXiv:2504.21379v1`).

## Formalization Notes

The notes below record two technical discrepancies identified while formalizing the compiled manuscript
`main_arxiv.tex` (`arXiv:2504.21379v1`) of Andreas Anastasiou and
Piotr Fryzlewicz, *"Non-parametric multiple change-point detection"*. Each item cites the exact
compiled source location, explains the mathematical mechanism in detail, points to a machine-checked
Lean 4 counterexample on genuine `IsPiecewiseLaw` probability models satisfying all remaining
assumptions of the paper, and references the corresponding amended theorem proved in this
formalization.

---

### Note 1: Expansion Parameter Bound `0 < λ_T < δ_T` vs `λ_T ≤ δ_T / 3` for Change-Point Isolation

- **Source location (`arXiv:2504.21379v1`)**:
  - Section 2.1, p. 5 (`main_arxiv.tex`, line 396): specifies that the expansion parameter
    $\lambda_T$ is chosen as *"an integer such that $0 < \lambda_T < \delta_T$"*, and Theorem 1
    (`main_arxiv.tex`, lines 461–468) imposes no tighter upper bound on $\lambda_T$.
  - Section 3.1, p. 10 (`main_arxiv.tex`, line 607): reiterates *"we need $\lambda_T < \delta_T$
    to achieve isolation"*.
  - Supplementary Material, Section S3, Proof of Theorem 1, Step 1.1 (`main_arxiv.tex`, line 1674):
    explicitly uses the stronger condition $\lambda_T \le \delta_T / 3$ so that each isolating
    interval $I_j^R$ and $I_j^L$ of length $\delta_{j+1}/3$ and $\delta_j/3$ contains a grid
    endpoint.
- **Note**:
  Under $0 < \lambda_T < \delta_T$ alone, the first right-expanding detection can overshoot a large
  fraction of the segment $(r_1, r_2]$, leaving too few observations of that segment after the
  recursive restart $[e^*, e]$ for $r_2$ to exceed the threshold $\zeta_T$. Concretely, let
  $N = 2$, $T = 3\delta$, $r = (0, \delta, 2\delta, 3\delta)$ (so $\delta_T = \delta$), and let
  $X_t$ follow `Dirac 0` on $[1, \delta]$, `Dirac 1` on $[\delta + 1, 2\delta]$, and `Dirac 0` on
  $[2\delta + 1, 3\delta]$, with $\lambda_T = \delta - 1 < \delta_T$.
  1. The first two candidate intervals $[1, \delta]$ and $[2\delta + 1, 3\delta]$ lie within
     constant segments, so their non-parametric CUSUM statistics vanish identically.
  2. The third candidate interval is $[1, 2\delta - 1]$, which isolates $r_1 = \delta$ with
     aggregated contrast at least $\frac{2}{3}\sqrt{\delta(\delta - 1)/(2\delta - 1)} \asymp
     \frac{\sqrt{2}}{3}\sqrt{\delta}$ for *every* Carlstein mean-dominant norm $L$. Since
     $\zeta_T = C_1 \sqrt{\log T} \ll \sqrt{\delta}$, `NPID` triggers at $b^* = \delta$ and
     recursively calls `NONPARAMETRICISOLATEDETECT` on $[2\delta - 1, 3\delta]$.
  3. On $[2\delta - 1, 3\delta]$, only the two indices $\{2\delta - 1, 2\delta\}$ carry value $1$
     while all indices in $[2\delta + 1, 3\delta]$ carry value $0$. Consequently, every subinterval
     CUSUM on $[2\delta - 1, 3\delta]$ has absolute value at most $2$, whereas
     $\zeta_T = C_1 \sqrt{\log T} > 2$ for large $T$. Thus no further detection occurs and
     $\hat{N} = 1 \neq 2$ with probability $1$.
- **Lean 4 counterexamples (`Papers/arxiv_2504_21379/ErrataIsolation.lean`)**:
  - `Papers.arxiv_2504_21379.erratum_isolation_spacing_finite`: proves for all $\delta \ge 4$,
    $2 < \zeta < \frac{2}{3}\sqrt{\delta(\delta - 1)/(2\delta - 1)}$, and every `MeanDominantNorm`
    $L$ that `npidSorted` with $\lambda = \delta - 1 < \delta_T$ outputs length $1$.
  - `Papers.arxiv_2504_21379.erratum_isolation_spacing_concrete`: instantiates $\delta = 10^8$,
    $T = 3 \times 10^8$, $N = 2$, $\lambda = \delta - 1$, $L = L_\infty$, and the paper's explicit
    constants `C₁Const`, `CUnderConst`, `C₂Const`, verifying every finite-sample hypothesis
    except $3\lambda \le \delta_T$ while $\mathbb{P}(\hat{N} = 2) = 0$.
  - `Papers.arxiv_2504_21379.erratum_isolation_spacing_asymptotic`: proves that for arbitrary
    constants $C_1 \in \mathbb{R}$, $C_2, \underline{C} > 0$, and any sequence of mean-dominant
    norms $L_n$, the sequence $\delta_n = 4^{n+2}$, $T_n = 3\delta_n$, $\lambda_n = \delta_n - 1$
    satisfies Assumption `(A1)` and $0 < \lambda_n < \delta_{T_n}$ while
    $\mathbb{P}_n(\hat{N} = 2) = 0 \to 0$.
- **Amended statements**:
  - `Papers.arxiv_2504_21379.npidSorted_correct_of_good` (`Isolation.lean`),
  - `Papers.arxiv_2504_21379.npid_finiteSample_consistency`, `consistency_theorem`, and
    `consistency_theorem_fixed_N` (`MainTheorem.lean`), which incorporate Supplement §S3 Step 1.1's
    condition `3 * lam ≤ minSpacing N r` ($\lambda_T \le \delta_T / 3$).

---

### Note 2: Growing Number of Change-Points `N(T)` vs Arbitrary Divergence Rate `d(T) → ∞` in Theorem 1

- **Source location (`arXiv:2504.21379v1`)**:
  - Section 2.2, pp. 6–7 (`main_arxiv.tex`, lines 459–468): immediately preceding Theorem 1, the
    text states *"The number of change-points, $N$, is assumed neither known nor fixed, and can
    grow with $T$. Due to the minimum distance, $\delta_T$, between two change-points, the only
    indirect assumption on the true number of change-points is that $N + 1 \le T / \delta_T$."*
    Theorem 1 then asserts that under Assumption `(A1)`, for any
    sequence $d \to \infty$,
    $$\mathbb{P}\!\left(\hat{N} = N,\; \max_{j=1,\ldots,N} |\hat{r}_j - r_j| / \gamma_{j,T}^2 \le d\right) \xrightarrow[T \to \infty]{} 1.$$
- **Note**:
  For each individual isolated change-point $r_j$ with fixed jump magnitude ($\gamma_{j,T} = 1$),
  the localization error $|\hat{r}_j - r_j|$ has exponential tails $\exp(-c d)$, so a single
  change-point (or any bounded number $N$ of change-points) satisfies $|\hat{r}_j - r_j| \le d_T$
  with probability tending to $1$ for *every* $d_T \to \infty$. However, when $N = N(T)$ grows
  polynomially with $T$ (as permitted by $N + 1 \le T / \delta_T$), the maximum localization error
  across $N(T)$ independent change-points concentrates at order $\Theta(\log N(T))$, so slowly
  diverging sequences $d_T \to \infty$ with $d_T = o(\log N(T))$ fail to bound
  $\max_{1 \le j \le N(T)} |\hat{r}_j - r_j|$ with positive asymptotic probability.
  Concretely, set $\delta_n = 4^{n+2}$, $m_n = 4^{2(n+2)}$, $N_n = 2m_n$,
  $T_n = (2m_n + 1)\delta_n$ (so $N_n + 1 = T_n / \delta_n$), $r_{n,k} = k\delta_n$,
  $\lambda_n = 1$ (satisfying $3\lambda_n \le \delta_n$), $L_n = L_\infty$, $\tilde{C}_j = 3/4$,
  $\gamma_{j,T} = 1$, and alternate segment distributions between `Dirac 0` (odd segments) and
  $\frac{1}{4}\mathrm{Dirac}(0) + \frac{3}{4}\mathrm{Dirac}(1)$ (even segments).
  1. Because $X_1 = 0$ almost surely and $|\Delta_j(0)| = 3/4$, the signal event
     $L_\infty(|\Delta_j(\mathbf{X})|) \ge 3/4$ holds with probability $1$ simultaneously for all
     $j = 1, \ldots, N_n$, and $\underline{m}_{T_n} = \frac{3}{4}\sqrt{\delta_n} \gg
     \sqrt{\log T_n}$, so Assumption `(A1)` holds for any $\underline{C} > 0$.
  2. At each odd change-point $r_{n, 2k+1}$, all observations in the preceding odd segment are $0$
     almost surely, while the first $n + 1$ observations immediately following $r_{n, 2k+1}$ take
     value $0$ simultaneously with probability $(1/4)^{n+1}$. Whenever that zero run occurs on an
     isolating interval $[s_j, e_j]$ of $r_{n, 2k+1}$, the $L_\infty$-aggregated CUSUM is strictly
     increasing across the zero run, forcing $\hat{r}_{2k+1} \ge r_{n, 2k+1} + n + 1$ and hence
     $|\hat{r}_{2k+1} - r_{n, 2k+1}| \ge n + 1 > n = d_n$.
  3. Across the $m_n = 4^{2n+4}$ independent odd change-points, the probability that *none* of them
     exhibits an $(n + 1)$-step zero run is $(1 - 4^{-(n+1)})^{4^{2n+4}} \le \exp(-4^{n+3}) \to 0$.
     Combining this with the `GoodEmpiricalEvent` isolation guarantee shows that for $d_n = n \to
     \infty$, the joint consistency probability in Equation (10) is bounded by
     $2/T_n + \exp(-4^{n+3}) \to 0$.
- **Lean 4 counterexample (`Papers/arxiv_2504_21379/Errata.lean`)**:
  - `Papers.arxiv_2504_21379.erratum_growing_N_d_not_arbitrary`: constructs the genuine product
    probability space `err2P n` and process `err2X n` on `Fin (err2T n) → Bool` and proves that for
    all $C_1 \in \mathbb{R}$ and $C_2, \underline{C} > 0$, all `IsPiecewiseLaw`, `3 * λ_n ≤ δ_n`,
    and Assumption `(A1)` conditions hold along $d_n = n \to \infty$, while the joint localization
    probability converges to $0$.
- **Amended statements (`Papers/arxiv_2504_21379/MainTheorem.lean`)**:
  - `Papers.arxiv_2504_21379.consistency_theorem`: proves asymptotic consistency for growing
    $N(T) \ge 1$ under a uniform positive lower bound $0 < c_{\min} \le \tilde{C}_{n,j}$,
    summable signal-event failure probabilities
    $\sum_{j=1}^{N(T)} \mathbb{P}(L(|\Delta_j(\mathbf{X})|) < \tilde{C}_j / \gamma_{j,T}) \to 0$,
    and the union-bound rate condition $N(T) \exp(-d_T c_{\min}^2 / 16384) \to 0$ (satisfied
    whenever $d_T \gg \log N(T)$, and in particular for $d_T \asymp \log T$ since $N(T) \le T$).
  - `Papers.arxiv_2504_21379.consistency_theorem_fixed_N`: proves Theorem 1 with *arbitrary*
    $d_T \to \infty$ whenever the number of change-points $N \ge 1$ is fixed independent of $T$.
  - `Papers.arxiv_2504_21379.consistency_theorem_no_cp`: proves consistency in the $N = 0$
    homogeneous null case with finite-sample bound $1 - 2/T$ and asymptotic probability $1$.

## Source & Attribution

- **Title**: *Non-parametric multiple change-point detection*
- **Author(s)**: Andreas Anastasiou, Piotr Fryzlewicz
- **Copyright**: Copyright © 2025 Andreas Anastasiou, Piotr Fryzlewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21379 (`arXiv:2504.21379v1`, formalized version `arXiv:2504.21379v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axiomatic basis**: All definitions, intermediate lemmas, main consistency theorems, and counterexamples are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses.
- **Formalized mathematical content**: Covers the piecewise-independent distributional change-point model (Section 1, Equation (1)), Carlstein (1988) mean-dominant norms, empirical CDFs, non-parametric and population CUSUM statistics, the `AGGREGATION` and `NONPARAMETRICISOLATEDETECT` (NPID) algorithms (Section 2.1), Assumption `(A1)` and Theorem 1 together with its full proof architecture and auxiliary Lemmas 1–3 (Section 2.2, Appendix B, and Supplement §S3), the over-detected solution path and profile log-likelihood BIC criterion (Section 2.3), the worst-case expanding-interval count `M ≤ 2K` and strict monotone transformation invariance (Sections 3.1 and 3.2), and the sparse quantile grid construction (Section 3.3).
- **Empirical sections**: Section 3.2 (simulation-tuned parameter heuristics), Section 4 (simulation benchmarks), and Section 5 (micro-array genomics, US stock-index finance, and UK COVID-19 epidemiology data illustrations) contain empirical studies and numerical tables rather than mathematical theorems. Note also that a commented-out draft theorem (`consistency_theorem2` in `main_arxiv.tex`) is inactive in the compiled manuscript and is therefore outside the compiled paper scope.
- **Clarified hypotheses in Theorem 1**: Two technical conditions implicit in or omitted from the prose statement of Theorem 1 — (i) the isolation grid bound `λ_T ≤ δ_T / 3` (`3 * λ_T ≤ δ_T`) used in Supplement §S3 Step 1.1 rather than merely `0 < λ_T < δ_T`, and (ii) the uniform positive lower bound `0 < c_min ≤ C_tilde` and union-bound coupling `N(T) exp(-d_T c_min² / 16384) → 0` (together with summable signal-event failure probabilities) when the number of change-points `N(T) ≥ 1` grows with `T` — are made explicit in `consistency_theorem`, while `consistency_theorem_fixed_N` proves the unrestricted `d_T → ∞` statement whenever `N ≥ 1` is fixed and `consistency_theorem_no_cp` handles `N = 0`. Both conditions are accompanied by compiling counterexamples in `ErrataIsolation.lean` and `Errata.lean`; see `## Formalization Notes`.

## Shared Mathematical Prerequisites

- `PaperLib/Probability/Concentration/WeightedEmpiricalSupremum.lean`: Massart-tight Dvoretzky–Kiefer–Wolfowitz concentration inequalities for general centered weighted empirical indicator sums $\sup_{u \in \mathbb{R}} |\sum_i c_i (\mathbf{1}_{X_i \le u} - F_i(u))|$ of independent real random variables, plus dyadic peeling bounds over arbitrary index sets.
- `PaperLib/Statistics/Nonparametric/EmpiricalCdf.lean`: Canonical empirical cumulative distribution function `ProbabilityTheory.empiricalCdf`.
- `Mathlib.Probability.CDF`, `Mathlib.Probability.Independence.Basic`, `Mathlib.MeasureTheory.Constructions.Pi`, and `TauCeti.Probability.Distributions.Dirac`: Cumulative distribution functions, `iIndepFun` mutual independence, product probability measures, and Dirac CDF evaluations.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2504.21379v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2504_21379`) |
|---|---|---|
| §1 Eq. (1): Piecewise-stationary independent model | `Defs.lean` | `IsChangePointPartition`, `IsPiecewiseLaw`, `timeSegment` |
| §1 Eq. (2): Carlstein (1988) mean-dominant norms | `Defs.lean` | `MeanDominantNorm`, `l1MeanDominantNorm`, `l2MeanDominantNorm`, `lInfMeanDominantNorm` |
| §2.1 Eqs. (4)–(5) & App. B Eq. (16): `AGGREGATION` | `Defs.lean` | `ecdf`, `nonparamCusum`, `popCusum`, `aggVec`, `aggregation`, `intervalArgmax` |
| §2.1 Eqs. (6)–(8) & `NONPARAMETRICISOLATEDETECT` | `Defs.lean` | `minSpacing`, `numBlocks`, `rightEndpoints`, `leftEndpoints`, `interleaveIntervals`, `firstDetection`, `npid`, `npidSorted` |
| §2.2 Eq. (9) & Assumption `(A1)` | `Defs.lean` | `segSpacing`, `segJump`, `minSignalStrength` |
| §3.2: Strict monotone transformation invariance | `ContrastGeometry.lean` | `nonparamCusum_comp_strictMono`, `aggregation_comp_strictMono`, `npid_comp_strictMono`, `npidSorted_comp_strictMono` |
| Supplement §S3, Lemma 1 (`lemma_distance_P_B`) | `Concentration.lean` | `eventAT`, `eventATStar`, `GoodEmpiricalEvent`, `lemma_distance_P_B_star`, `lemma_distance_P_B` |
| Supplement §S3, Lemma 2 (`lemma_orderB_P`) | `Concentration.lean` | `measureReal_cusumAtPoint_sub_pop_ge_le`, `lemma_orderB_P` |
| Supplement §S3, Lemma 3 (`lemma_rho_relation`) | `ContrastGeometry.lean` | `rho`, `lemma_rho_relation`, `popCusum_single_cp` |
| Supplement §S3, Step 1.2: Single-interval localization rate | `Concentration.lean`, `Localization.lean` | `measureReal_leftPeelBad_le`, `measureReal_rightPeelBad_le`, `aggregation_lt_at_rj_of_ge_m0`, `abs_intervalArgmax_sub_lt_of_singleCp` |
| Supplement §S3, Steps 1.1, 1.3 & Step 2: Isolation & termination | `Isolation.lean` | `npid_eq_nil_of_same_segment`, `npidSorted_eq_nil_of_no_cp`, `aggregation_gt_zeta_of_isolating`, `npidSorted_isolates_of_good`, `npidSorted_correct_of_good` |
| §2.2 Theorem 1 (`consistency_theorem`) & Supp. §S3 Eq. (S35) constants | `MainTheorem.lean` | `C₁Const`, `CUnderConst`, `C₂Const`, `npid_finiteSample_consistency`, `consistency_theorem`, `consistency_theorem_fixed_N`, `consistency_theorem_no_cp`, `exists_nontrivial_npid_consistency_witness` |
| §2.3 Eqs. (12)–(14): Solution path & profile-likelihood BIC | `Defs.lean`, `MainTheorem.lean` | `solutionPath`, `solutionPath_perm`, `solutionPath_length`, `bicModel`, `bicModel_subset`, `segEcdf`, `profileLogLik_nonpos`, `npidBic_nonneg` |
| §3.1: Initial expanding-interval schedule bound `M ≤ 2K` | `MainTheorem.lean` | `rightEndpoints_one_T_length_le`, `leftEndpoints_one_T_length_le`, `npid_initial_schedule_length_le` |
| §3.3 Eq. (15): Sparse empirical quantile grid | `Defs.lean`, `MainTheorem.lean` | `sparseGrid`, `sparseGrid_mono`, `sparseGrid_mem_Icc` |
| Formalization notes counterexamples (Notes 1 & 2) | `ErrataIsolation.lean`, `Errata.lean` | `erratum_isolation_spacing_finite`, `erratum_isolation_spacing_concrete`, `erratum_isolation_spacing_asymptotic`, `erratum_growing_N_d_not_arbitrary` |
