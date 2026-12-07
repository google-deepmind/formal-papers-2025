# Complete spectrum of the Robin eigenvalue problem on the ball (`arxiv-2510.26331`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guowei Dai and Yingxin Sun, *"Complete spectrum of the Robin eigenvalue
problem on the ball"* (`arXiv:2510.26331v3`, `Robin_spectral.tex`).

## Scope

This formalization covers **100%** of the compiled mathematical definitions, propositions,
theorems, intermediate lemmas, spectral identities, and post-proof asymptotic/counting remarks in
Sections 1–3 of `Robin_spectral.tex` (Proposition 2.1, Theorem 1.1, full classical spectral
completeness and eigenspace characterization on $(0, 1)$ and the unit ball $B \subset \mathbb{R}^N$
for $N \ge 2$, Section 1 eigenvalue ratio formulas, and Section 3 $N = 2$ identities), together
with formal counterexamples and sharp repairs for four minor discrepancies documented in
[Formalization Notes](#formalization-notes). Tables 1 and 2 (numerical software approximations) and the open
Payne–Schaefer / Laugesen conjectures mentioned in Section 1 carry no theorem claims to prove.

All declarations are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2510_26331` across the eight modules under
`Papers/arxiv_2510_26331/`:

- `Papers/arxiv_2510_26331/Defs.lean`: Boundary parameter conversion $\alpha = \beta / (1 - \beta)$
  and Dirichlet degeneration $\beta = 1$; classical 1D Robin eigenpairs (`IsOneDimRobinEigenpair`)
  on $(0, 1)$ and $N$-dimensional Robin eigenpairs (`IsBallRobinEigenpair`, $u \in C^2(\overline{B})$)
  on `Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1` using `InnerProductSpace.laplacian` and
  `fderivWithin` on `Metric.closedBall 0 1`; radial Sturm–Liouville BVP (`IsRadialRobinSolution`,
  with `derivWithin` on `(0, 1]` at $r = 1$);
  1D characteristic branches $\alpha_\pm$ and modes; Bessel/modified Bessel characteristic functions
  $\widetilde{h}_{\nu+l}, \widehat{h}_{\nu+l}, h_{\nu+l}$ and residuals.
- `Papers/arxiv_2510_26331/OneDimRobin.lean`: Analytic formulas, positivity/negativity,
  derivatives, strict monotonicity, boundary limits, and unique root existence for the 1D
  characteristic branches $\alpha_\pm$ on all positive and negative spectral intervals (Section 2).
- `Papers/arxiv_2510_26331/OneDimRobinSpectrum.lean`: Elementary ODE uniqueness on $[0, 1]$,
  complete 1D spectral classification, ordered enumeration `oneDimRobinEigenvalue` and modes
  `oneDimRobinMode`, Proposition 2.1(a)–(c) (`proposition_2_1_a`, `proposition_2_1_b`,
  `proposition_2_1_c`), exact negative-eigenvalue count threshold at $\alpha = -2$,
  $\alpha \to -\infty$ divergence, and Section 2 discrepancy counterexamples and repairs.
- `Papers/arxiv_2510_26331/BesselRobinRoots.lean`: Monotonicity of $\widetilde{h}_{\nu+l}$ and
  $\widehat{h}_{\nu+l}$ in $k$ and $l$ (Lorch's theorems and Freitas–Laugesen Lemma 10 proved
  directly from Bessel identities), existence and uniqueness of `robinRootPos` ($k_{\nu+l, m}$)
  and `robinRootNeg` ($\widehat{k}_{\nu+l, 1}$), interlacing inequalities and trichotomy around
  $j_{\nu+l+1, m-1}$, monotonicity in $m, l, \alpha$, limits as $m \to \infty$ and
  $\alpha \to \pm\infty$, and the Theorem 1.1(d) counterexample.
- `Papers/arxiv_2510_26331/BallRobinEigenfunctions.lean`: Reduced modified Bessel function
  `besselIOrderReduced`, radial profiles (`ballRadialPosProfile`, `ballRadialZeroProfile`,
  `ballRadialNegProfile`), smooth Cartesian modes (`ballCartesianPosMode`, `ballCartesianZeroMode`,
  `ballCartesianNegMode`) on `EuclideanSpace ℝ (Fin N)` paired with harmonic polynomials
  `MvPolynomial.harmonicSubmodule`, polar factorization, spherical harmonic completeness on
  $\mathbb{S}^{N-1}$, and radial ($l = 0$) positivity and exact $m - 1$ simple interior zeros.
- `Papers/arxiv_2510_26331/BallRobinDefs.lean`: Classical eigenvalue predicate
  `IsBallRobinEigenvalue`, unified two-parameter array `ballRobinEigenvalue` ($\mu_{l, m}$),
  unified mode generator `ballRobinMode`, and verification that every mode gives a classical
  eigenpair.
- `Papers/arxiv_2510_26331/BallRobinSpectrum.lean`: Strict monotonicity of $\mu_{l, m}$ in
  $m, l, \alpha$, divergence as $m \to \infty$ and as $l \to \infty$ (`tendsto_ballRobinEigenvalue_l_atTop`),
  finite multiplicity (`finite_ballRobinEigenvalue_eq`), Bessel recurrence separation
  $\widetilde{h}_{\nu+1}(j_{\nu, 1}) = 2\nu + 1$, first/second eigenvalues across all five
  $\alpha$-regimes, exact negative-eigenvalue set and cardinality, Section 1 ratio formulas
  $\mu_{1, 1} / \mu_{0, 1}$, $\alpha \to \pm\infty$ asymptotics, radial ground-state positivity
  and exact $m - 1$ simple zeros, and Theorem 1.1 discrepancy counterexamples.
- `Papers/arxiv_2510_26331/BallRobinCompleteness.lean`: Full classical spectral completeness
  (`isBallRobinEigenvalue_iff_exists_ballRobinEigenvalue`) via Green's second identity on the unit
  ball (`TauCeti.PDE.green_second_identity_unitBall`) and spherical harmonic completeness,
  exact classical eigenspace decomposition (`ballRobinEigenpair_eq_sum_ballRobinMode`),
  unconditional simplicity of $\mu_{0, 1}$ (`ballRobinEigenpair_zero_one_eq_smul`), exact
  $N$-dimensional eigenspace of $\mu_{1, 1}$, radial simplicity of $\mu_{0, m}$, global
  first/second eigenvalues and negative-eigenvalue count on `IsBallRobinEigenvalue`, Section 3
  ($N = 2$) Bucur–Freitas–Kennedy identities, and master `theorem_1_1`.

## Paper-to-Lean Correspondence

| Paper Reference (`Robin_spectral.tex`) | Lean Declaration (`Papers.arxiv_2510_26331.*`) |
|---|---|
| Eqs. (1.1)–(1.3) parameter conversion (lines 129–194) | `elasticallySupported_boundary_iff`, `elasticallySupported_boundary_beta_one_iff` |
| Theorem 1.1 (master synthesis, lines 224–251) | `theorem_1_1` |
| Theorem 1.1(a) exact eigenvalues (line 227) | `ballRobinEigenvalue`, `isBallRobinEigenvalue_iff_exists_ballRobinEigenvalue` |
| Theorem 1.1(b) eigen-subspaces & radial zeros (lines 229–238) | `isBallRobinEigenpair_ballRobinMode`, `ballRobinEigenpair_eq_sum_ballRobinMode`, `ballRobinEigenpair_zero_one_eq_smul`, `radial_ballRobinEigenpair_zero_eq_smul`, `ballRobinMode_zero_one_pos`, `natCard_ballRadialPosProfile_zero_robinRootPos_zeros`, `deriv_ballRadialPosProfile_zero_robinRootPos_ne_zero` |
| Theorem 1.1(c) monotonicity & divergence (line 240) | `ballRobinEigenvalue_strictMono_m`, `tendsto_ballRobinEigenvalue_m_atTop`, `ballRobinEigenvalue_strictMono_l`, `tendsto_ballRobinEigenvalue_l_atTop` |
| Theorem 1.1(d) interlacing, $\mu_1, \mu_2$, $\alpha \to +\infty$ (lines 242–246) | `robinRootPos_mem_Ioo_of_two_le`, `besselJOrderZero_add_one_lt_robinRootPos`, `isLeast_isBallRobinEigenvalue_zero_one`, `isLeast_isBallRobinEigenvalue_one_one`, `ballRobinEigenvalue_first_two_of_pos`, `ballRobinEigenvalue_strictMono_alpha`, `tendsto_ballRobinEigenvalue_alpha_atTop` |
| Theorem 1.1(e) negative & zero eigenvalues (lines 248–250) | `natCard_isBallRobinEigenvalue_neg`, `ballRobinEigenvalue_neg_and_ne_zero_of_Ioo`, `ballRobinEigenvalue_neg_and_zero_of_eq_neg_natCast`, `ballRobinEigenvalue_first_two_of_neg_one_lt_lt_zero`, `ballRobinEigenvalue_first_two_of_neg_one`, `ballRobinEigenvalue_first_two_of_lt_neg_one` |
| Section 1 eigenvalue ratios $\mu_2 / \mu_1$ (lines 257, 282, 285) | `ballRobinEigenvalue_ratio_of_pos`, `ballRobinEigenvalue_ratio_neg_one`, `ballRobinEigenvalue_ratio_of_neg_one_lt_lt_zero` |
| Proposition 2.1(a)–(c) 1D spectrum (lines 343–375) | `isOneDimRobinEigenvalue_iff_exists_eq`, `eq_oneDimRobinEigenvalue_of_strictMonoOn`, `proposition_2_1_a`, `proposition_2_1_b`, `proposition_2_1_c` |
| Section 2 $\alpha = -2$ threshold & $\alpha \to -\infty$ (lines 446–448) | `card_neg_oneDimRobinEigenvalues_of_nonneg`, `card_neg_oneDimRobinEigenvalues_of_Ico`, `card_neg_oneDimRobinEigenvalues_of_lt_neg_two`, `tendsto_oneDimRobinEigenvalue_one_alpha_atBot`, `tendsto_oneDimRobinEigenvalue_two_alpha_atBot` |
| Section 3 ($N = 2$) identities & $\alpha \to -\infty$ (lines 455–461, 659) | `bucur_freitas_kennedy_pos_iff`, `bucur_freitas_kennedy_neg_iff`, `tendsto_ballRobinEigenvalue_one_alpha_atBot` |
| Source discrepancy counterexamples & sharp repairs | See [Formalization Notes](#formalization-notes) |

## Source & Attribution

- **Title**: *Complete spectrum of the Robin eigenvalue problem on the ball*
- **Author(s)**: Guowei Dai, Yingxin Sun
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2510.26331 (`arXiv:2510.26331v3`); arXiv math.AP (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records factual discrepancies identified in the compiled LaTeX source of Guowei Dai and
Yingxin Sun, *"Complete spectrum of the Robin eigenvalue problem on the ball"* (`arXiv:2510.26331v3`,
`Robin_spectral.tex`). Each item below is accompanied by a formal
counterexample proved under standard Lean axioms and the corresponding sharp repaired statement
proved in this formalization.

### 1. Non-positive eigenvalues omitted in Theorem 1.1 and Proposition 2.1 preambles

- **Location**: `Robin_spectral.tex`, line 225 (Theorem 1.1 preamble) and line 344 (Proposition 2.1
  preamble), `arXiv:2510.26331v3`.
- **Compiled claim**: Both preambles state *"there exists a unique sequence of positive eigenvalues"*
  without restricting $\alpha > 0$, even though the subsequent parts (Theorem 1.1(a), (e) and
  Proposition 2.1(a)) explicitly construct zero and negative eigenvalues when $\alpha \le 0$.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2510_26331.not_ballRobinEigenvalue_zero_one_pos_of_nonpos` and
    `Papers.arxiv_2510_26331.exists_nonpos_ballRobinEigenvalue_of_nonpos`
    (`Papers/arxiv_2510_26331/BallRobinSpectrum.lean`): for every $N \ge 2$ and $\alpha \le 0$,
    $\mu_{0, 1}$ is a classical Robin eigenvalue with $\neg (0 < \mu_{0, 1})$ ($\mu_{0, 1} = 0$ at
    $\alpha = 0$ and $\mu_{0, 1} < 0$ for $\alpha < 0$).
  - `Papers.arxiv_2510_26331.not_oneDimRobinEigenvalue_one_pos_of_nonpos`
    (`Papers/arxiv_2510_26331/OneDimRobinSpectrum.lean`): for every $\alpha \le 0$,
    $\neg (0 < \mu_1(\alpha))$ ($\mu_1(0) = 0$ and $\mu_1(\alpha) < 0$ for $\alpha < 0$).
- **Sharp repair**: All eigenvalues are strictly positive precisely when $\alpha > 0$; for general
  $\alpha \in \mathbb{R}$, the spectrum consists of real eigenvalues (strictly increasing in $m$
  and tending to $+\infty$) with finitely many non-positive eigenvalues as characterized in
  `Papers.arxiv_2510_26331.theorem_1_1` and `Papers.arxiv_2510_26331.proposition_2_1_a`.

### 2. Accidental non-radial degeneracies of $\mu_{0, m}$ for $m \ge 2$

- **Location**: `Robin_spectral.tex`, line 237 (Theorem 1.1(b)) and lines 609–610 (proof of
  Theorem 1.1(b)), `arXiv:2510.26331v3`.
- **Compiled claim**: For any $m \ge 2$, *"$\mu_{0, m}$ is simple and the corresponding
  eigenfunction is radially symmetric"*.
- **Discrepancy**: The proof notes that the angular-degree-$0$ (radial) eigenspace is
  one-dimensional, which does not exclude accidental coincidences $\mu_{0, m}(\alpha) =
  \mu_{l, 1}(\alpha)$ for some $l \ge 1$ at specific values of $\alpha$. When such a coincidence
  occurs, the full eigenspace of $\mu_{0, m}$ has dimension at least $1 + \dim \mathcal{H}_l > 1$
  and contains non-radial eigenfunctions.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2510_26331.exists_alpha_ballRobinEigenvalue_zero_two_eq_nonradial`
    (`Papers/arxiv_2510_26331/BallRobinSpectrum.lean`): in dimension $N = 2$, there exists
    $\alpha \in \mathbb{R}$ such that $\mu_{0, 2}(\alpha) = \mu_{20, 1}(\alpha)$, witnessed by
    two linearly independent classical Robin eigenfunctions on the unit disk (one radial and one
    of angular degree $20$).
- **Sharp repair**:
  - The radial eigenspace corresponding to $\mu_{0, m}$ ($m \ge 1$) is always one-dimensional
    (`Papers.arxiv_2510_26331.radial_ballRobinEigenpair_zero_eq_smul`).
  - The full classical eigenspace of $\mu_{l, m}$ is spanned by angular degree $l$ alone whenever
    $\mu_{l, m}$ has no accidental degeneracy with any $(l', m') \neq (l, m)$
    (`Papers.arxiv_2510_26331.ballRobinEigenpair_eq_ballRobinMode_of_unique`).
  - For the ground state $\mu_{0, 1}$, unconditional simplicity holds for every $N \ge 2$ and
    $\alpha \in \mathbb{R}$ (`Papers.arxiv_2510_26331.ballRobinEigenpair_zero_one_eq_smul`).

### 3. Lower interlacing bound $j_{\nu+l+1, m-1} < k_{\nu+l, m}$ requires $\alpha > -l$

- **Location**: `Robin_spectral.tex`, lines 242–245 (Theorem 1.1(d)), `arXiv:2510.26331v3`.
- **Compiled claim**: *"when $\alpha \ge -l$ or $m \ge 2$, one has that $0 \le k_{\nu+l, 1} <
  j_{\nu+l, 1}$, $j_{\nu+l+1, m-1} < k_{\nu+l, m} < j_{\nu+l, m}$"*.
- **Discrepancy**: As the proof itself uses on lines 616–617 and 625–629, the universal
  interlacing for all $\alpha \in \mathbb{R}$ and $m \ge 2$ is
  $j_{\nu+l, m-1} < k_{\nu+l, m} < j_{\nu+l, m}$. Because $\widetilde{h}_{\nu+l}(j_{\nu+l+1, m-1})
  = -l$ and $\widetilde{h}_{\nu+l}$ is strictly increasing on $(j_{\nu+l, m-1}, j_{\nu+l, m})$,
  the refined lower bound $j_{\nu+l+1, m-1} < k_{\nu+l, m}$ holds if and only if $\alpha > -l$;
  at $\alpha = -l$ one has $k_{\nu+l, m} = j_{\nu+l+1, m-1}$, and for $\alpha < -l$ the inequality
  reverses to $k_{\nu+l, m} < j_{\nu+l+1, m-1}$.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2510_26331.not_besselJOrderZero_add_one_lt_robinRootPos_of_le` and
    `Papers.arxiv_2510_26331.not_besselJOrderZero_one_lt_robinRootPos_zero_zero_neg_one_two`
    (`Papers/arxiv_2510_26331/BesselRobinRoots.lean`): for all $\nu \ge 0$, $l \in \mathbb{N}$,
    $m \ge 2$, and $\alpha \le -l$, $\neg (j_{\nu+l+1, m-1} < k_{\nu+l, m})$ (with concrete
    witness $\nu = 0, l = 0, m = 2, \alpha = -1$).
- **Sharp repair**:
  - Universal interlacing for all $\alpha \in \mathbb{R}$ and $m \ge 2$:
    $j_{\nu+l, m-1} < k_{\nu+l, m} < j_{\nu+l, m}$
    (`Papers.arxiv_2510_26331.robinRootPos_mem_Ioo_of_two_le`).
  - Sharp trichotomy with $j_{\nu+l+1, m-1}$:
    - $\alpha > -l \implies j_{\nu+l+1, m-1} < k_{\nu+l, m} < j_{\nu+l, m}$
      (`Papers.arxiv_2510_26331.besselJOrderZero_add_one_lt_robinRootPos`),
    - $\alpha = -l \implies k_{\nu+l, m} = j_{\nu+l+1, m-1}$
      (`Papers.arxiv_2510_26331.robinRootPos_neg_natCast_of_two_le`),
    - $\alpha < -l \implies j_{\nu+l, m-1} < k_{\nu+l, m} < j_{\nu+l+1, m-1}$
      (`Papers.arxiv_2510_26331.robinRootPos_lt_besselJOrderZero_add_one`).

### 4. Missing squares in the Section 2 remark on $\mu_1$ and $\mu_2$ for $\alpha > 0$

- **Location**: `Robin_spectral.tex`, line 448 (post-proof remark in Section 2),
  `arXiv:2510.26331v3`.
- **Compiled claim**: *"For $\alpha > 0$, we have that $\mu_1 \in (0, \pi)$ and $\mu_2 \in
  (\pi, 2\pi)$."*
- **Discrepancy**: These intervals are the ranges of $k_1 = \sqrt{\mu_1}$ and $k_2 = \sqrt{\mu_2}$
  rather than $\mu_1$ and $\mu_2$. By Proposition 2.1(a) (line 346), $\mu_1 \in (0, \pi^2)$ and
  $\mu_2 \in (\pi^2, 4\pi^2)$. In fact, $\pi^2 > 2\pi$ implies $\mu_2 \notin (\pi, 2\pi)$ for
  every $\alpha > 0$, and $\mu_1 > \pi$ for sufficiently large $\alpha > 0$.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2510_26331.not_oneDimRobinEigenvalue_two_mem_Ioo_pi_two_pi`
    (`Papers/arxiv_2510_26331/OneDimRobinSpectrum.lean`): for every $\alpha > 0$,
    $\mu_2(\alpha) \notin (\pi, 2\pi)$.
  - `Papers.arxiv_2510_26331.exists_alpha_pos_oneDimRobinEigenvalue_one_gt_pi`
    (`Papers/arxiv_2510_26331/OneDimRobinSpectrum.lean`): there exists $\alpha > 0$ (witnessed by
    $k_1 = 2 \in (0, \pi)$, giving $\mu_1 = 4 > \pi$) such that $\mu_1(\alpha) \notin (0, \pi)$.
- **Sharp repair**: `Papers.arxiv_2510_26331.oneDimRobinEigenvalue_one_two_mem_Ioo_of_pos`:
  for every $\alpha > 0$, $\sqrt{\mu_1(\alpha)} \in (0, \pi)$, $\sqrt{\mu_2(\alpha)} \in
  (\pi, 2\pi)$, $\mu_1(\alpha) \in (0, \pi^2)$, and $\mu_2(\alpha) \in (\pi^2, 4\pi^2)$.
