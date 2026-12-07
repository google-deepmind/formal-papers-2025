# Provable Model-Parallel Distributed Principal Component Analysis with Parallel Deflation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fangshuo Liao, Wenyi Su, and Anastasios Kyrillidis,
*Provable Model-Parallel Distributed Principal Component Analysis with Parallel Deflation*,
`arXiv:2502.17615v1` (https://arxiv.org/abs/2502.17615).

All mathematical definitions, lemmas, and theorems in this formalization are proved in
`Papers/arxiv_2502_17615/` under `namespace Papers.arxiv_2502_17615` strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external
axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing
Fangshuo Liao, Wenyi Su, and Anastasios Kyrillidis,
*Provable Model-Parallel Distributed Principal Component Analysis with Parallel Deflation*,
`arXiv:2502.17615v1` (https://arxiv.org/abs/2502.17615), under standard Lean axioms.
Each item cites the compiled source location in `main.tex`,
points to a verified counterexample on genuine matrix and Euclidean carriers in
`Papers/arxiv_2502_17615/`, and identifies the amended theorem proved in Lean 4.

---

### 1. Boundary Eigengap $\lambda_K^\star > \lambda_{K+1}^\star$ for Partial-Rank Nash Uniqueness ($K < d$)

- **Source location**: Theorem 1 (`main.tex`, lines 289–292) and
  Appendix B (`main.tex`, lines 446–468), `arXiv:2502.17615v1`.
- **Note**: Theorem 1 assumes $\lambda_1^\star > \dots > \lambda_K^\star > 0$ and concludes
  that $\{\mathbf{u}_k^\star\}_{k=1}^K$ is the unique strict Nash equilibrium of the deflation
  utilities $\mathcal{V}_k$ up to sign flips. When $K < d$ and $\lambda_K^\star = \lambda_{K+1}^\star$,
  Appendix B (lines 461–466) requires $\lambda_K^\star > \lambda_j^\star$ for all $j > K$; without
  $\lambda_K^\star > \lambda_{K+1}^\star$, every unit vector in
  $\mathrm{span}\{\mathbf{u}_K^\star, \mathbf{u}_{K+1}^\star\}$ attains the same maximum utility
  $\lambda_K^\star$ for player $K$, so neither uniqueness up to sign nor strictness holds.
- **Counterexample**: `Papers.arxiv_2502_17615.not_unique_nash_deflationUtility_of_zero_gap`
  (`Papers/arxiv_2502_17615/NashEquilibrium.lean`) constructs the $3 \times 3$ empirical covariance
  matrix $\mathbf{S} = \mathbf{Y}^\top \mathbf{Y} = \mathrm{diag}(2, 1, 1)$ with $K = 2$ and
  $\lambda_1^\star = 2 > \lambda_2^\star = 1 > 0$, proving that both $(\mathbf{e}_1, \mathbf{e}_2)$
  and $(\mathbf{e}_1, \mathbf{e}_3)$ are Nash equilibria on the unit sphere and achieve identical
  player-$2$ utility.
- **Amended statements**: `Papers.arxiv_2502_17615.isNashEquilibriumOn_deflationUtility_iff`,
  `Papers.arxiv_2502_17615.deflationUtility_strict_best_response_of_pm_uStar`, and
  `Papers.arxiv_2502_17615.deflationUtilityProj_strict_nash` prove uniqueness and strictness for
  general $K \le d$ under the boundary eigengap $\lambda_k^\star > \lambda_{k+1}^\star$ (with
  $\lambda_{d+1}^\star := 0$), while
  `Papers.arxiv_2502_17615.isNashEquilibriumOn_deflationUtility_full_iff` proves the unconditional
  full-spectrum ($K = d$) theorem directly from $\lambda_1^\star > \dots > \lambda_d^\star > 0$.

---

### 2. Algebraic Leading Eigenvalue and Hemisphere Orientation in Local Top-1 Contraction

- **Source location**: Assumption 1 (`main.tex`, lines 306–312),
  Theorem 2 (lines 314–335), and Lemma 2
  (lines 506–518 and Appendix C.2, lines 649–693), `arXiv:2502.17615v1`.
- **Note**:
  1. Assumption 1 defines the target eigenpair $(\lambda^\star, \mathbf{u}^\star)$ of a real
     symmetric matrix $\hat{\bm{\Sigma}}$ via the eigenvalue of largest *absolute value*, whereas
     the top-1 variational problem (Eq. (1), lines 135–140) and the proof of Lemma 2
     (line 651, $\lambda_{\max}(\bm{\Sigma}_{k,\ell})$) use the largest *algebraic* eigenvalue.
     Under inexact unit-vector deflation, $\bm{\Sigma}_{k,\ell}$ need not remain positive
     semidefinite: a small perturbation of $\mathbf{v}_{k',\ell-1}$ toward a much larger eigenvalue
     mode can introduce a negative eigenvalue whose absolute value exceeds every positive eigenvalue
     and whose eigenvector is orthogonal to $\mathbf{u}_k^\star$, violating Eq. (17).
     (In addition, Appendix C.2 at line 684 writes $\|\mathbf{u}_{k'}^\star - \mathbf{v}_{k',\ell-1}\|_2 \le \lambda_k^\star$
     whereas Eq. (16) only gives
     $\|\mathbf{u}_{k'}^\star - \mathbf{v}_{k',\ell-1}\|_2 \le \lambda_k^\star / \lambda_{k'}^\star$;
     the bound in Eq. (17) nevertheless holds via a direct quadratic
     Rayleigh inequality without assuming $\lambda_1^\star = 1$.)
  2. Unit eigenvectors of real symmetric matrices are defined only up to sign, whereas
     Eq. (9) bounds the Euclidean norm $\|\mathbf{v}_{k,\ell} - \mathbf{u}_k^\star\|_2$;
     if the local solver contracts toward $-\mathbf{u}_k^\star$, the Euclidean error converges to $2$.
- **Counterexamples**:
  `Papers.arxiv_2502_17615.largest_abs_eigenvalue_deflation_counterexample`
  (`Papers/arxiv_2502_17615/SpectralPerturbation.lean`) exhibits a $3 \times 3$ empirical covariance
  matrix $\mathbf{S} = \mathrm{diag}(1, 51/100000, 50/100000)$ with unit deflation vectors satisfying
  Eq. (16) for $c_0 = 2$ whose deflated matrix has a dominant negative
  eigenvalue $\mu < 0$ ($|\mu| > \lambda_3^\star$) with unit eigenvector orthogonal to
  $\mathbf{u}_3^\star$. `Papers.arxiv_2502_17615.unaligned_sign_top1_counterexample` exhibits a
  $2 \times 2$ empirical covariance matrix where a contractive solver oriented toward
  $-\mathbf{u}_1^\star$ violates Eq. (9).
- **Amended statements**: `IsLeadingUnitEigenvector` and `IsHemisphereAligned`
  (`Papers/arxiv_2502_17615/Algorithms.lean`) specify contraction toward the algebraic leading unit
  eigenvector oriented in the positive hemisphere when acute-aligned, under which Lemma 2
  (`Papers.arxiv_2502_17615.norm_deflated_top_eigenvector_sub_le`,
  `Papers.arxiv_2502_17615.norm_deflated_top_eigenvector_sub_le_of_top_eq_one`, and
  `Papers.arxiv_2502_17615.norm_deflated_eigenvector_sub_le_of_unit`) and Theorem 2 hold.

---

### 3. Worker-1 Convergence-Rate Base Case and Infinite-Horizon Contraction Supremum

- **Source location**: Theorem 2 (`main.tex`, lines 316 and 324) and
  Remark 1 (`main.tex`, line 338), `arXiv:2502.17615v1`.
- **Note**:
  1. Line 324 writes $m_0 = \mathcal{F}_1$ and
     $m_k = \max\{\mathcal{F}_k, \frac{1}{k} + \frac{k-1}{k} m_{k-1}\}$ for $k \in \{1, \dots, K\}$.
     At $k = 1$, $\frac{1}{1} + \frac{0}{1} m_0 = 1$, which forces $m_k = 1$ for every $k \ge 1$
     whenever $\mathcal{F}_k < 1$ (making $\log(1 / m_k) = 0$ in Eq. (8) and
     contradicting $m_k < 1$ in Remark 1). Lemma 3 (line 550) gives the
     intended indexing $m_1 = \mathcal{F}_1$ with $m_k = \max\{\mathcal{F}_k, \frac{1}{k} + \frac{k-1}{k} m_{k-1}\}$
     for $k \ge 2$.
  2. Line 316 writes $\mathcal{F}_k = \max_{\ell \ge k} \mathcal{F}(\hat{\bm{\Sigma}}_{k,\ell})$
     over all $\ell \ge k$, and Remark 1 infers $\mathcal{F}_k < 1$ from
     $\mathcal{F}(\hat{\bm{\Sigma}}_{k,\ell}) \in (0, 1)$. Over an infinite index set, a sequence in
     $(0, 1)$ can have supremum $1$, whereas over any finite communication horizon $L$ the maximum
     remains strictly below $1$.
- **Counterexamples**: `Papers.arxiv_2502_17615.literal_convRate_eq_one` and
  `Papers.arxiv_2502_17615.sSup_strict_lt_one_eq_one`
  (`Papers/arxiv_2502_17615/LambertBounds.lean`).
- **Amended statements**: `Papers.arxiv_2502_17615.convRate` sets $m_1 = \mathcal{F}_1$ (with
  $m_k \in (0, 1)$ proved in `Papers.arxiv_2502_17615.convRate_mem_Ioo`),
  `Papers.arxiv_2502_17615.parallelDeflationVec_convergence` proves infinite-horizon convergence
  under `workerContractionSup S top1 vInit F k < 1`, and
  `Papers.arxiv_2502_17615.parallelDeflationVec_convergence_finite` proves finite-horizon
  convergence over $L$ rounds from `IsContractiveTop1Solver` alone (`Papers/arxiv_2502_17615/Convergence.lean`).

---

### 4. Positivity Requirement $\epsilon > 0$ in the Lower Lambert-$W$ Decay Bound

- **Source location**: Lemma 4 (`main.tex`, lines 592–599) and
  Appendix C.4 (`main.tex`, lines 802–817), `arXiv:2502.17615v1`.
- **Note**: Lemma 4 quantifies over arbitrary $\epsilon \in \mathbb{R}$ and states in part 2
  that whenever $\epsilon \le -\frac{1}{e m \log m}$ ($m \in (0, 1)$), every
  $x \ge \frac{1}{\log m} W_{-1}(\epsilon m \log m) - 1$ satisfies $m^x (x + 1) \le \epsilon$.
  Because $-\frac{1}{e m \log m} > 0$, any $\epsilon \le 0$ satisfies $\epsilon \le -\frac{1}{e m \log m}$,
  yet $m^x (x + 1) > 0 \ge \epsilon$ for every $x > -1$ (and $\epsilon m \log m \ge 0$ lies outside
  the real branch domain $[-e^{-1}, 0)$ of $W_{-1}$).
- **Counterexample**: `Papers.arxiv_2502_17615.not_lambert_bound_of_nonpos`
  (`Papers/arxiv_2502_17615/LambertBounds.lean`).
- **Amended statements**: `Papers.arxiv_2502_17615.lambert_bound_of_le_crit` and
  `Papers.arxiv_2502_17615.pow_mul_add_one_le_of_hatW`
  (`Papers/arxiv_2502_17615/LambertBounds.lean`) prove the bound for all $\epsilon > 0$.

## Source & Attribution

- **Title**: *Provable Model-Parallel Distributed Principal Component Analysis with Parallel Deflation*
- **Author(s)**: Fangshuo Liao, Wenyi Su, Anastasios Kyrillidis
- **Copyright**: Copyright © 2025 Fangshuo Liao, Wenyi Su, Anastasios Kyrillidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17615 (`arXiv:2502.17615v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository covers every mathematical definition, algorithm specification, lemma, theorem,
remark, and proof in `main.tex`:

- **Problem statement and classical subroutines** (Section 2): empirical covariance
  $\mathbf{Y}^\top\mathbf{Y}$, Rayleigh quotient, rank-one Hotelling deflation, ordered
  eigendecomposition, variational characterizations of top-$1$ and top-$K$ PCA (over the special
  orthogonal group), power iteration, Hebb's rule, sequential Hotelling deflation, and mini-batch
  Hebb identity.
- **Parallel deflation algorithm, baselines, and game theory** (Sections 3, 5, and Appendices
  B, E, F): deterministic and stochastic parallel deflation iterates, communication cost,
  multi-step EigenGame-$\alpha$ and EigenGame-$\mu$ baselines, evaluation metrics, game-theoretic
  utility equivalence with EigenGame at exact predecessor eigenvectors, and Theorem 1
  (characterization and strictness up to sign of Nash equilibria on the unit sphere and on real
  projective space $\mathbb{P}(\mathbb{R}^d)$, together with the $K < d$ zero-gap counterexample).
- **Convergence analysis** (Section 4 and Appendix C): Davis-Kahan $\sin\Theta$ bounds (Lemma 1),
  Courant-Fischer deflated eigenvalue lower bounds and deflated leading-eigenvector perturbation
  bounds (Lemma 2), modified lower Lambert-$W$ function $\hat{W}$, worker convergence-rate
  bounds and Chatzigeorgiou estimates (Remarks 1–2 and Lemma 4), inductive surrogate sequence
  bounds (Lemmas 3 and 5), finite-horizon, infinite-horizon, and asymptotic convergence
  guarantees for parallel deflation (Theorem 2), and joint intended-domain non-vacuity on a
  concrete 3D empirical covariance instance.

Empirical benchmark plots and runtime experiments on synthetic spectra, MNIST, and ImageNet
(Section 5 and Appendix D) are experimental evaluations outside the mathematical theorem scope,
while the evaluation metrics and baseline algorithms themselves are formalized. Several source
statement discrepancies uncovered during formalization—together with verified matrix/Euclidean
counterexamples and amended theorems—are documented in `## Formalization Notes`.

## Module Map

- [`Defs.lean`](Papers/arxiv_2502_17615/Defs.lean): empirical covariance, Rayleigh form, outer products, Hotelling
  deflation, ordered spectrum, variational top-$1$ / top-$K$ PCA, power iteration, Hebb's rule,
  and sequential deflation.
- [`Algorithms.lean`](Papers/arxiv_2502_17615/Algorithms.lean): parallel and stochastic parallel deflation, communication
  cost, EigenGame-$\alpha$/$\mu$ baselines, evaluation metrics, game utilities, local contraction
  predicates (`IsLeadingUnitEigenvector`, `IsHemisphereAligned`, `IsContractiveTop1Solver`),
  $\hat{W}$, worker convergence rates (`convRate`), and `IsValidStartSchedule`.
- [`NashEquilibrium.lean`](Papers/arxiv_2502_17615/NashEquilibrium.lean): utility dependence and coincidence with EigenGame,
  Nash equilibrium characterization and strictness up to sign for general $K \le d$ and $K = d$,
  uniqueness on real projective space, and the $K < d$ zero-gap counterexample.
- [`LambertBounds.lean`](Papers/arxiv_2502_17615/LambertBounds.lean): range and monotonicity of $\hat{W}$, worker rate
  properties (`0 < m_k < 1`, strict monotonicity, $1/2 < m_k$ for $k \ge 1$, decay to $0$),
  Lambert-$W_{-1}$ threshold inequalities, Chatzigeorgiou lower/upper bounds, delay-schedule
  existence, delay-decay inequalities, and counterexamples for literal $k = 1$ indexing,
  infinite suprema, and $\varepsilon \le 0$.
- [`SpectralPerturbation.lean`](Papers/arxiv_2502_17615/SpectralPerturbation.lean): symmetric Davis-Kahan $\sin\Theta$
  bounds, Courant-Fischer deflated eigenvalue lower bounds, deflated eigenvector perturbation
  bounds with acute-angle hemisphere alignment, and counterexamples for largest-magnitude or
  unoriented local solvers.
- [`SequenceRecurrence.lean`](Papers/arxiv_2502_17615/SequenceRecurrence.lean): geometric evolution step bound for the
  capped surrogate sequence, `auxGamma`, inductive comparison against `surrogateB` and
  `surrogateG`, and direct single-worker coupled error-propagation unrolling.
- [`Convergence.lean`](Papers/arxiv_2502_17615/Convergence.lean): active-phase schedule properties, unit-norm preservation,
  per-round coupled error recurrences, finite-horizon, infinite-horizon, and asymptotic convergence
  theorems, Chatzigeorgiou schedule-step upper bounds, and joint 3D intended-domain non-vacuity.
- `## Formalization Notes`: verified discrepancies in `arXiv:2502.17615v1`, compiling
  counterexamples, and amended statements.
