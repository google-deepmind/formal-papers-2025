# An Unconstrained Optimization Approach to Moment Fitting with Phase Type Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in `arXiv:2505.20379v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing
Eliran Sherzer, Yehezkel S. Resheff, and Miklos Telek, *"An Unconstrained Optimization Approach to
Moment Fitting with Phase Type Distributions"*, `arXiv:2505.20379v1` (submitted 2025-05-26,
https://arxiv.org/abs/2505.20379), along with the corresponding counterexamples and sharp repaired
theorems proved under standard Lean axioms.

---

### 1. Proposition 1 (Section 4.1, `arxiv.tex` lines 381–407) — Interior Image vs. Zero-Free Boundary and Right-Inverse Diagonal Offset

- **Compiled source (`arXiv:2505.20379v1`, Section 4.1, Proposition 1, lines 381–392 & proof lines 398–406)**:
  1. The first sentence of Proposition 1 states that the image of
     $\mathbb{R}^n \times (\mathbb{R} \setminus \{0\})^n \times \mathbb{R}^{n^2}$ under $\pi$ is
     the set of valid Markovian $\mathrm{PH}(n)$ representations with no zero elements, whereas the
     second sentence states that $\pi$ maps onto the interior of the Markovian $\mathrm{PH}(n)$
     representation (and lines 409–410 note qualitatively that boundary points are approximated
     arbitrarily closely rather than attained).
  2. In the converse proof (lines 400–403), given a Markovian representation $(\bm{\alpha}, \bm{T})$,
     the authors set $\bm{\gamma}_i = (-T_{i,i})^{1/2}$, $\bm{D} = \mathrm{diag}(1/\bm{\gamma}^2)\bm{T}$,
     $d_i = -\sum_{j \ne i} D_{ij}$, $\bm{E} = \bm{D} + \bm{I} + \mathrm{diag}(\bm{d})$, and
     $\bm{Z} = \log(\bm{E})$.

- **Note**:
  1. A valid Markovian $\mathrm{PH}(n)$ representation $(\bm{\alpha}, \bm{T})$ with no zero entries
     can still lie on the zero-row-sum boundary $\sum_{j=1}^n T_{ij} = 0$ for some rows while
     remaining nonsingular ($\det(\bm{T}) \ne 0$). Under Equation (5), however, row $i$ of
     $\pi_T(\bm{a}, \bm{\gamma}, \bm{Z})$ sums to $-\gamma_i^2 \cdot \mathrm{softmax}(\bm{Z})_{i,i} < 0$
     for every $\bm{\gamma} \in (\mathbb{R} \setminus \{0\})^n$, so zero-row-sum boundary
     representations are not in the image of $\pi$. (In addition, $n \ge 1$ is required so that a
     probability vector $\bm{\alpha}$ with $\sum_{i=1}^n \alpha_i = 1$ exists.)
  2. Because $T_{i,i} = -\gamma_i^2$, the scaled matrix $\bm{D} = \mathrm{diag}(1/\bm{\gamma}^2)\bm{T}$
     has diagonal entries $D_{ii} = -1$, so $(\bm{D} + \bm{I})_{ii} = 0$. Adding $\mathrm{diag}(\bm{d})$
     with $d_i = -\sum_{j \ne i} D_{ij}$ yields diagonal entry $E_{ii} = -\sum_{j \ne i} D_{ij} < 0$
     whenever $n \ge 2$ and off-diagonal entries are positive (making each row of $\bm{E}$ sum to
     $0$ rather than $1$, and leaving the real logarithm $\log(E_{ii})$ undefined). Replacing $d_i$
     by $1 - \sum_{j \ne i} D_{ij}$ (equivalently $\bm{E} = \bm{D} + 2\bm{I} + \mathrm{diag}(\bm{d}^{\mathrm{raw}})$)
     makes every row of $\bm{E}$ a strictly positive probability vector summing to $1$.

- **Lean counterexamples and amended theorems (`Papers/arxiv-2505.20379/GeneralReparam.lean`)**:
  - Zero-row-sum counterexample on $n = 2$: $\bm{\alpha} = [1/2, 1/2]^\top$ and
    $\bm{T} = \begin{bmatrix} -2 & 1 \\ 1 & -1 \end{bmatrix}$ satisfy `IsPositiveMarkovianPH`
    ($\det(\bm{T}) = 1 \ne 0$, all entries of $\bm{\alpha}$ and $\bm{T}$ nonzero, row sums $-1 \le 0$
    and $0 \le 0$; `isPositiveMarkovianPH_zeroRowSumCounterexample`) yet lie outside
    `piMap '' generalParamDomain 2` (`zeroRowSumCounterexample_notMem_image_piMap`,
    `image_piMap_ssubset_isPositiveMarkovianPH_fin_two`).
  - Unshifted right-inverse diagonal negativity on $n = 2$: for the interior subgenerator
    $\bm{T} = \begin{bmatrix} -3 & 1 \\ 1 & -3 \end{bmatrix}$, the literal matrix
    $\bm{D} + \bm{I} + \mathrm{diag}(\bm{d})$ has negative diagonal entries $-1/3 < 0$
    (`piRightInv_unshifted_diag_neg_fin_two`).
  - Sharp amended statements: `IsInteriorMarkovianPH.piMap_piRightInv` and
    `image_piMap_generalParamDomain` prove that for every $n \ge 1$, the exact image of
    `generalParamDomain n` under `piMap` is `{q | IsInteriorMarkovianPH q.1 q.2}` (strictly positive
    $\alpha_i$, strictly positive off-diagonal $T_{ij}$, and strictly negative row sums), while
    `IsMarkovianPH.mem_closure_image_piMap` and `sInf_unconstrainedGeneralMomentLoss_eq` prove that
    its closure contains every valid Markovian $\mathrm{PH}(n)$ representation and preserves the
    exact constrained moment-fitting infimum of Equation (3).

---

### 2. Proposition 2 (Section 4.2, `arxiv.tex` lines 449 & 523–531) — Open Sigmoid Range $(0, 1)$ vs. Half-Open Continuation Interval $[0, 1)$

- **Compiled source (`arXiv:2505.20379v1`, Section 4.2, line 449 & Proposition 2, lines 523–531)**:
  Line 449 specifies the Coxian parameter space by $\lambda_j > 0$ and $0 \le p_j < 1$, and
  Proposition 2 states that the image of $(\mathbb{R} \setminus \{0\})^n \times \mathbb{R}^{n-1}$
  under $\phi(\bm{\gamma}, \bm{u}) = (\bm{\gamma}^2, \sigma(\bm{u}))$ is the set of valid Coxian
  distributions in the Markovian representation (using $\bm{u} = \sigma^{-1}(\bm{p})$ in the proof
  on line 530, after noting qualitatively on line 521 that $0$ is approached rather than attained by
  the logistic sigmoid $\sigma$).

- **Note**:
  Because $\sigma(z) = (1 + e^{-z})^{-1} \in (0, 1)$ is strictly positive for all $z \in \mathbb{R}$,
  valid Coxian representations having $p_j = 0$ for one or more continuation probabilities lie on
  the boundary outside the exact image of $\phi$ (where $\sigma^{-1}(0)$ is undefined).

- **Lean counterexample and amended theorems (`Papers/arxiv-2505.20379/Coxian.lean`)**:
  - Counterexample on $n = 2$: $\bm{\lambda} = [1, 2]^\top$ and $\bm{p} = [0]$ satisfy
    `IsValidCoxianParams` and `IsMarkovianPH` (`isValidCoxianParams_coxianZeroPCounterexample`,
    `isMarkovianPH_coxianZeroPCounterexample`) yet do not belong to `phiMap '' coxianParamDomain 2`
    (`coxianZeroPCounterexample_notMem_image_phiMap`).
  - Sharp amended statements: `image_phiMap_coxianParamDomain` proves that the exact image of
    `coxianParamDomain n` under `phiMap` is `{r | IsInteriorCoxianParams r.1 r.2}` ($\lambda_j > 0$
    and $0 < p_j < 1$), and `IsExtendedCoxianParams.mem_closure_image_phiMap` together with
    `sInf_unconstrainedCoxianMomentLoss_eq_valid` proves that all valid (and extended $[0, 1]$)
    Coxian parameters lie in the closure of the image and yield the exact same moment-fitting
    infimum.

---

### 3. Proposition 3 and Hyper-Erlang-to-Coxian Inclusion (Section 4.3, `arxiv.tex` lines 577–587 & 646–667; Section 6.1.2, line 763)

- **Compiled source (`arXiv:2505.20379v1`, Section 4.3, lines 577–587, 610–616, 646–667 & Section 6.1.2, line 763)**:
  1. Equation (13) (lines 577–587) specifies the Hyper-Erlang
     parameter domain by $\lambda_j > 0$, $0 \le \omega_j < 1$ for all $j \le k$, and
     $\sum_{j=1}^k \omega_j = 1$, and Proposition 3 (lines 646–659) states that
     $\psi(\bm{\beta}, \bm{\delta}) = (\mathrm{softmax}(\bm{\beta}), \bm{\delta}^2)$ maps
     $\mathbb{R}^k \times (\mathbb{R} \setminus \{0\})^k$ onto the set of valid Hyper-Erlang
     distributions in the Markovian representation via $\bm{\beta} = \log(\bm{\omega})$.
     (Additionally, Equation (15) writes
     $-\bm{\lambda}_j^2, \bm{\lambda}_j^2$ for the transition rates depicted as $\lambda_j$ in
     Figure 2, and Equation (18) prints
     $(\psi_\lambda, \psi_p)$ for $(\psi_\omega, \psi_\lambda)$.)
  2. Section 6.1.2 (line 763) states the distribution-family inclusion
     $\text{Hyper-Erlang PH}(n) \subset \text{Coxian PH}(n) \subset \text{General}(n)$.

- **Note**:
  1. Because $\mathrm{softmax}(\bm{\beta})_j > 0$ for all $\bm{\beta} \in \mathbb{R}^k$, mixture
     representations with zero-weight branches ($\omega_j = 0$ for some $j$, $k \ge 3$) satisfy all
     inequalities of Equation (13) yet lie outside the image of $\psi$; conversely, at $k = 1$, the
     strict inequality $\omega_1 < 1$ in Equation (13) conflicts with $\sum_{j=1}^1 \omega_j = 1$,
     whereas $\mathrm{softmax}(\bm{\beta}) = [1]$ is nonempty.
  2. Cumani's CF3 canonical representation of acyclic phase-type distributions (cited in Section 4.2
     line 438 and Figure 1, and reflected in Section 6.1.1 line 751 where $p_i$ is sampled on
     $[0, 1]$) allows pure continuation transitions $p_j = 1$. If $p_j$ is restricted strictly to
     $0 \le p_j < 1$ as written in Section 4.2 line 449, then every order-$m$ Coxian density has a
     strictly positive right-hand limit at $0^+$ ($(1 - p_1)\lambda_1 > 0$ for $m \ge 2$, or
     $\lambda_1 > 0$ for $m = 1$), whereas any Hyper-Erlang distribution whose blocks all have size
     $d_j \ge 2$ has right-hand density limit $0$ at $0^+$ and therefore cannot equal in law any
     Coxian distribution with $p_j < 1$.

- **Lean counterexamples and amended theorems (`Papers/arxiv-2505.20379/HyperErlang.lean`)**:
  - Mixture-boundary counterexample ($k = 3, n = 6, d = [2, 2, 2]$):
    $\bm{\omega} = [1/2, 1/2, 0]^\top$, $\bm{\lambda} = [1, 2, 3]^\top$ satisfies Equation (13)
    (`isStrictHyperErlangParams_hyperErlangZeroOmegaCounterexample`) yet lies outside
    `psiMap '' hyperErlangParamDomain 3` (`hyperErlangZeroOmegaCounterexample_notMem_image_psiMap`);
    single-block emptiness at $k = 1$ is recorded in
    `setOf_isStrictHyperErlangParams_fin_one_eq_empty`.
  - Sharp Proposition 3 repair & loss equivalence: `image_psiMap_hyperErlangParamDomain`,
    `IsHyperErlangParams.mem_closure_image_psiMap`, `sInf_unconstrainedHyperErlangMomentLoss_eq`,
    and `setOf_hyperErlangSubgenerator_eq_sq`.
  - Strict $p < 1$ Coxian separation ($n = 4, k = 2, d = [2, 2]$):
    $\bm{\omega} = [1/2, 1/2]^\top$, $\bm{\lambda} = [1, 1]^\top$ defines an interior Hyper-Erlang
    law whose `phMeasure` differs from that of every `IsValidCoxianParams` ($0 \le p_j < 1$) Coxian
    representation of any order $m \ge 1$ (`phMeasure_coxian_ne_hyperErlangStrictCoxianSep`,
    `not_hyperErlangPHLaws_subset_validCoxianPHLaws_fin_four`).
  - Repaired Cumani CF3 inclusion ($0 \le p_j \le 1$): `IsHyperErlangParams.exists_extendedCoxianParams`,
    `hyperErlangPHLaws_subset_extendedCoxianPHLaws`, `extendedCoxianPHLaws_subset_generalPHLaws`,
    and `hyperErlangPHLaws_ssubset_extendedCoxianPHLaws_fin_two` prove the exact measure-level
    inclusion hierarchy for all $n$ when $p_j \in [0, 1]$ is permitted.

---

### 4. Queue-Length Accumulated Error Limit vs. 1-Wasserstein Distance (Section 9, `arxiv.tex` lines 1114–1119)

- **Compiled source (`arXiv:2505.20379v1`, Section 9, lines 1114–1119)**:
  For actual and estimated stationary queue-length probability mass functions $p_i$ and
  $\hat{p}_{i,l}$ on $\mathbb{N}$, Section 9 defines
  $\mathrm{Accumulated\,Error}(j, l) = \sum_{i=0}^j |p_i - \hat{p}_{i,l}|$ and states that its
  value at $\infty$ is equivalent to the Wasserstein-1 distance.

- **Note**:
  As $j \to \infty$, $\sum_{i=0}^j |p_i - \hat{p}_i|$ converges to the $\ell^1$ distance
  $\sum_{i=0}^\infty |p_i - \hat{p}_i|$ (twice the total variation distance, bounded above by $2$),
  whereas by Kantorovich–Rubinstein 1-Lipschitz duality on $(\mathbb{N}, |m - n|)$, the
  1-Wasserstein distance between probability mass functions $p, \hat{p}$ with finite first moments
  equals the cumulative-tail $L^1$ distance
  $W_1(p, \hat{p}) = \sum_{j=0}^\infty \left|\sum_{i=0}^j p_i - \sum_{i=0}^j \hat{p}_i\right|$,
  which is unbounded in general and differs strictly from the $\ell^1$ limit on genuine single-server
  stationary queue-length distributions.

- **Lean counterexample and amended theorems (`Papers/arxiv-2505.20379/ShapeAndEvaluation.lean`)**:
  - Stationary single-server queue counterexample at utilization $\rho = 0.7$ (`7 / 10`, matching
    Section 9 line 1109) vs. $\hat{\rho} = 0.5$ (`1 / 2`): for the $M/M/1$ (hence $PH/PH/1$ and
    $GI/GI/1$) geometric customer-count laws $p_i = (1 - \rho)\rho^i$ (`geomQueuePMF`),
    $\lim_{j \to \infty} \mathrm{Accumulated\,Error}(j) = 12/25 = 0.48$
    (`natL1Dist_geomQueuePMF_seven_tenths_half`,
    `tendsto_accumulatedError_geomQueuePMF_seven_tenths_half`), whereas
    $W_1(p, \hat{p}) = 4/3$ (`natWasserstein1_geomQueuePMF_seven_tenths_half`), proving
    `not_tendsto_accumulatedError_natWasserstein1_geomQueuePMF`.
  - Sharp amended statements: `IsNatPMF.tendsto_accumulatedError_natL1Dist` proves convergence of
    `accumulatedError` to `natL1Dist`, `IsNatPMF.abs_tsum_sub_le_natWasserstein1` and
    `IsNatPMF.exists_lipschitz_tsum_sub_eq_natWasserstein1` establish Kantorovich–Rubinstein
    duality for `natWasserstein1`, and `IsNatPMF.natL1Dist_le_two_mul_natWasserstein1` proves the
    general comparison bound $\sum_{i=0}^\infty |p_i - \hat{p}_i| \le 2 W_1(p, \hat{p})$.

## Source & Attribution

- **Title**: *An Unconstrained Optimization Approach to Moment Fitting with Phase Type Distributions*
- **Author(s)**: Eliran Sherzer, Yehezkel S. Resheff (Yehezkel Resheff), Miklos Telek
- **Copyright**: Copyright © 2025 Eliran Sherzer, Yehezkel Resheff, Miklos Telek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20379 (`arXiv:2505.20379v1`, submitted 2025-05-26); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific definitions, lemmas, and theorems live in `namespace Papers.arxiv_2505_20379` and are exported via [`Papers/arxiv-2505.20379.lean`](Papers/arxiv_2505_20379/).
- **Mathematical scope**: Covers all formalizable mathematical definitions, propositions, corollaries, structural inclusions, smoothness properties, optimization objective reductions, accuracy certifications, and queueing error identities across Sections 3–9 and Appendices B–C of `arXiv:2505.20379v1`, modeled on genuine matrix, calculus, and measure-theoretic carriers (`Matrix (Fin n) (Fin n) ℝ`, `NormedSpace.exp`, `MeasureTheory.Measure ℝ`, and `ProbabilityTheory.cdf`).
- **Empirical material outside formal scope**: Numerical runtime benchmarks, random test-set descriptive statistics and scatterplots, multi-start gradient-descent trajectory pruning schedules, and empirical comparisons against prior heuristic code in Sections 5–7, 9, and Appendix A are experimental studies rather than mathematical theorems and are not formalized.

## Module Overview & Section Mapping

| Module | Paper Sections (`arXiv:2505.20379v1`) | Mathematical Content |
|:--- |:--- |:--- |
| [`PhaseType.lean`](Papers/arxiv_2505_20379/PhaseType.lean) | Section 3, Eq. (1); Section 8, Eq. (22) | Markovian $\mathrm{PH}(n)$ predicates (`IsProbVec`, `IsSubgenerator`, `IsMarkovianPH`, `IsPositiveMarkovianPH`, `IsInteriorMarkovianPH`), diagonal negativity, Gershgorin diagonal dominance, Hurwitz spectral stability (`IsSubgenerator.isHurwitzStable`), genuine Lebesgue-density law `phMeasure`, `ProbabilityTheory.cdf` bridge (`IsMarkovianPH.cdf_phMeasure_eq`), and exact raw moment integration-by-parts formula $\int x^i \, d\mu = i! (-1)^i \bm{\alpha} \bm{T}^{-i} \mathds{1}_n$ (`IsMarkovianPH.integral_pow_phMeasure`). |
| [`PhaseTypeTransformations.lean`](Papers/arxiv_2505_20379/PhaseTypeTransformations.lean) | Section 4, Eqs. (2)–(3); Section 5; Section 6.1.1 | Unit-mean time-rate scaling (`unitMeanScalePH`, `IsMarkovianPH.phMatrixMoment_one_unitMeanScalePH`), phase-order embedding $\mathrm{PH}(n) \hookrightarrow \mathrm{PH}(n + 1)$ (`padAlpha`, `padSubgenerator`, `phMeasure_pad`), constrained weighted moment-fitting loss (`momentFitLoss`, `relativeSqWeights`), and exponential benchmarks. |
| [`GeneralReparam.lean`](Papers/arxiv_2505_20379/GeneralReparam.lean) | Section 4.1, Eqs. (4)–(6), Prop. 1, Cors. 1–2; Section 4.4, Eqs. (19)–(21) | General softmax/diagonal re-parametrization $\pi$ (`piAlpha`, `piT`, `piMap`), explicit right-inverse (`piRightInv`) and exact interior image (`image_piMap_generalParamDomain`), topological closure density over all `IsMarkovianPH` (`IsMarkovianPH.mem_closure_image_piMap`), $C^\infty$ smoothness and local extremum pullback (`contDiff_piMap`, `IsLocalExtrOn.comp_piMap`), equality of unconstrained and constrained moment-fitting infima (`sInf_unconstrainedGeneralMomentLoss_eq`), and general differentiable property matching (`generalPropertyLoss`, `unconstrainedGeneralPropertyLoss`). |
| [`Coxian.lean`](Papers/arxiv_2505_20379/Coxian.lean) | Section 4.2, Eqs. (7)–(12), Fig. 1, Prop. 2; Section 6.1.1 | Coxian (CF3) Markovian representation (`coxianAlpha`, `coxianSubgenerator`), Figure 1 absorption rates, exact algebraic intertwining with pure serial chains (`diagonal_coxianSurvivalProd_mul_exp_coxianSubgenerator`), sigmoid/square re-parametrization $\phi$ (`phiMap`), exact interior image (`image_phiMap_coxianParamDomain`), closure density, and unconstrained moment-loss infimum equivalence (`sInf_unconstrainedCoxianMomentLoss_eq_valid`). |
| [`HyperErlang.lean`](Papers/arxiv_2505_20379/HyperErlang.lean) | Section 4.3, Eqs. (13)–(18), Fig. 2, Prop. 3; Section 6.1.2; Appendix B | Erlang and Hyper-Erlang block representations (`erlangSubgenerator`, `hyperErlangAlpha`, `hyperErlangSubgenerator`), closed-form combinatorial moments (`phMatrixMoment_hyperErlang`), softmax/square re-parametrization $\psi$ (`psiMap`, `image_psiMap_hyperErlangParamDomain`), unconstrained moment-loss infimum equivalence (`sInf_unconstrainedHyperErlangMomentLoss_eq`), algebraic Cumani CF3 measure inclusion $\text{Hyper-Erlang}(n) \subseteq \text{Coxian}_{[0,1]}(n) \subseteq \text{General}(n)$ (`IsHyperErlangParams.exists_extendedCoxianParams`, `hyperErlangPHLaws_subset_extendedCoxianPHLaws`), and Appendix B block configurations (`hyperErlangBlocks20`, `hyperErlangBlocks50`, `hyperErlangBlocks100`). |
| [`ShapeAndEvaluation.lean`](Papers/arxiv_2505_20379/ShapeAndEvaluation.lean) | Sections 5, 6.2, 7, 8, Eq. (22); Section 9 | Joint moment and CDF quantile shape-fitting objective (`shapeFitPenalty`, `jointMomentShapeLoss`, `unconstrainedJointMomentShapeLoss`, `IsMarkovianPH.shapeFitPenalty_eq_cdf`, `sInf_unconstrainedJointMomentShapeLoss_eq`), MAPE and success-rate metrics (`momentMAPE`, `IsAccurateFit`, `successRate`) with $\epsilon = 10^{-9}$ early-stopping accuracy certification (`isAccurateFit_of_earlyStopping_momentFitLoss`), queue-length accumulated error vs. $\ell^1$ and Kantorovich–Rubinstein 1-Wasserstein distances (`accumulatedError`, `natL1Dist`, `natWasserstein1`), and a `Fin 3` intended-domain joint witness (`exists_intendedDomain_joint_witness_fin_three`). |
