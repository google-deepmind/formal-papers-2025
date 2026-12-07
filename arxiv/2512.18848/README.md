# Generalized Chebyshev Acceleration on the Unit Disc (`arXiv:2512.18848v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Nurgül Gökgöz,
*Generalized Chebyshev Acceleration on the unit disc* (`arXiv:2512.18848v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no imported megatheorems
or conditional conjecture hypotheses. All paper-specific declarations live inside
`namespace Papers.arxiv_2512_18848`.

## Formalization Notes

This document records statement and proof-step discrepancies identified while formalizing the
compiled LaTeX source `chebydisc.tex` of Nurgül Gökgöz,
*Generalized Chebyshev Acceleration on the unit disc* (`arXiv:2512.18848v1`), along with the
corresponding Lean 4 counterexamples and amended statements.

---

### 1. Dual $A_2$ Cosine Component on $\mathbb{C}^2$ vs. $\mathbb{R}^2$

* **Source location**: `arXiv:2512.18848v1`, Section 2.2, Equation `(2.7)` and
  following display (`chebydisc.tex`, lines 137–148).
* **Note**: For $\theta = (\theta_1, \theta_2) \in \mathbb{C}^2$, Equation `(2.7)` defines
  $\varphi_2(\theta) = \overline{\varphi_1(\theta)}$ and states that the polynomial mappings
  $\mathcal{A}_m = (f_m, g_m) : \mathbb{C}^2 \to \mathbb{C}^2$ satisfy
  $\mathcal{A}_m(\Phi(\theta)) = \Phi(m\theta)$ with $f_2(x, y) = 3x^2 - 2y$. Off $\mathbb{R}^2$,
  $\overline{\varphi_1(\theta)}$ is non-holomorphic in $\theta$ and differs from the dual Weyl
  exponential invariant
  $\varphi_1(-\theta) = \frac{1}{3}(e^{-2\pi i\theta_1} + e^{2\pi i\theta_2} + e^{-2\pi i(\theta_2 - \theta_1)})$.
  For instance, at $\theta = (-i/(2\pi), i/(2\pi)) \in \mathbb{C}^2$,
  $\varphi_1(\theta) = \frac{1}{3}(2e + e^{-2}) \in \mathbb{R}$, so
  $f_2(\varphi_1(\theta), \overline{\varphi_1(\theta)}) - \varphi_1(2\theta) = \frac{2}{3}(e - e^{-1})(e + e^{-1} - 2) > 0$.
* **Lean counterexample**: `Papers.arxiv_2512_18848.exists_a2Cosine_conj_ne_doubling`
  (`Papers/arxiv_2512_18848/GeneralizedChebyshev.lean`).
* **Formalized statement**: Setting $\varphi_2(\theta) = \varphi_1(-\theta)$ yields
  $F_m(\varphi_1(\theta), \varphi_1(-\theta)) = \varphi_1(m\theta)$ for all
  $\theta \in \mathbb{C}^2$ (`Complex.chebyshevA2Bivar_a2Cosine`), while on $\mathbb{R}^2$ (and on
  the real hyperbolic diagonal $\{(\alpha/(2\pi i), \alpha/(2\pi i)) : \alpha \in \mathbb{R}\}$)
  $\varphi_1(-\theta) = \overline{\varphi_1(\theta)}$ holds identically
  (`Complex.a2Cosine_neg_real`, `Complex.chebyshevA2_a2Cosine_real`,
  `Complex.chebyshevA2_hyperbolic`).

---

### 2. Second-Step Initialization $\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$ vs. Exact $f_2$-Weighted Error Identity

* **Source location**: `arXiv:2512.18848v1`, Section 2.2, Equations `(2.4)` and
  `(2.11)`, `chebydisc.tex`, lines 181–189.
* **Note**: Section 2.2 derives the three-step semi-iterative recurrence `(2.11)` for
  $m \ge 3$ from the operator error relation $\boldsymbol{\eta}^{(m)} = p_m(M)\boldsymbol{\varepsilon}^{(0)}$
  where $p_2(\lambda) = f_2(\lambda/\lambda_1) / f_2(1/\lambda_1) = (3(\lambda/\lambda_1)^2 - 2\bar{\lambda}/\bar{\lambda}_1) / (3/\lambda_1^2 - 2/\bar{\lambda}_1)$,
  and then sets $\mathbf{y}^{(0)} = \mathbf{x}^{(0)}$, $\mathbf{y}^{(1)} = \mathbf{x}^{(1)}$, and
  $\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$ for simplicity. Under $\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$,
  the second error vector is $M^2\boldsymbol{\varepsilon}^{(0)}$ rather than
  $p_2(M)\boldsymbol{\varepsilon}^{(0)}$: e.g., on the $2 \times 2$ normal matrix $M = \frac{1}{2} I_2$
  with $\lambda_1 = 1/2$, $\mathbf{g} = \mathbf{0}$, and $\mathbf{x}^{(0)} = (1, 0)^\top$,
  $\mathbf{x} - \mathbf{x}^{(2)} = (-1/4, 0)^\top$ whereas
  $p_2(M)(\mathbf{x} - \mathbf{x}^{(0)}) = (-1/8, 0)^\top$.
* **Lean counterexample**:
  `Papers.arxiv_2512_18848.exists_a2ChebyshevSimpleIter_two_sub_ne_a2SemiMatrixPoly`
  (`Papers/arxiv_2512_18848/GeneralizedChebyshev.lean`).
* **Formalized statement**: Using the $f_2$-weighted initialization
  `Papers.arxiv_2512_18848.a2ChebyshevInitTwo` (`Papers.arxiv_2512_18848.a2ChebyshevExactIter`)
  satisfies the exact operator error identity
  $\mathbf{x} - \mathbf{y}^{(m)} = p_m(M, \widetilde{M})(\mathbf{x} - \mathbf{x}^{(0)})$ for all
  $m \ge 0$ (`Papers.arxiv_2512_18848.sub_a2ChebyshevExactIter_eq_a2SemiMatrixPoly_mulVec`).
  Moreover, because $f_m(1/\lambda_1)\boldsymbol{\eta}^{(m)}$ satisfies the same homogeneous
  three-term recurrence for $m \ge 3$ from any initial triple, **both**
  `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter` and
  `Papers.arxiv_2512_18848.a2ChebyshevExactIter` converge to $(I - M)^{-1}\mathbf{g}$ whenever
  all scaled eigenvalues $\lambda / \lambda_1$ lie in $\Delta$
  (`Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_of_mem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevExactIter_of_mem_steinerDeltoid`).

---

### 3. Exclusion of $\lambda = \lambda_1$ in the Modulus Bound of Theorem 1

* **Source location**: `arXiv:2512.18848v1`, Section 3.1, Theorem 1 (,
  `chebydisc.tex`, lines 228–230 vs. proof line 235; see also Section 4.1, line 387).
* **Note**: Theorem 1 defines $k$ as the smallest positive integer satisfying
  $1/\sqrt[k]{3} \ge \lvert\lambda/\lambda_1\rvert$ *"for all eigenvalues $\lambda$ of $M$"*, whereas
  its proof (line 235) restricts this inequality to all eigenvalues $\lambda$ of $M$ *except* the
  unique dominant eigenvalue $\lambda_1$. Because $\lambda_1$ is itself an eigenvalue of $M$ with
  $\lambda_1 \ne 0$, evaluating the inequality at $\lambda = \lambda_1$ yields
  $3^{-1/k} \ge \lvert\lambda_1/\lambda_1\rvert = 1$, which holds for no positive integer $k \ge 1$.
* **Lean counterexamples**:
  `Papers.arxiv_2512_18848.not_exists_pos_forall_mem_spectrum_norm_div_le_rpow_three` and
  `Papers.arxiv_2512_18848.exists_unique_dominant_not_forall_spectrum_le_inv_rpow_three`
  (`Papers/arxiv_2512_18848/UnitDiscExtension.lean`).
* **Formalized statement**: Restricting the modulus condition to non-dominant eigenvalues
  $\lambda \in \sigma(M) \setminus \{\lambda_1\}$ guarantees that a smallest positive integer $k$
  always exists (`Papers.arxiv_2512_18848.exists_least_pos_forall_ne_dominant_norm_div_le`), and
  for every integer $m \ge k$, $(\lambda/\lambda_1)^m \in \Delta$ holds for **all** eigenvalues
  $\lambda$ of $M$ (including $\lambda = \lambda_1$, where $(\lambda_1/\lambda_1)^m = 1 \in \Delta$),
  ensuring full deltoid applicability and convergence
  (`Papers.arxiv_2512_18848.isDeltoidApplicable_pow_of_unique_dominant`,
  `Papers.arxiv_2512_18848.exists_least_pos_isDeltoidApplicable_and_tendsto_of_unique_dominant`).

---

### 4. Spectral Non-Applicability vs. Iterate Divergence in the Proof of Theorem 2(2)

* **Source location**: `arXiv:2512.18848v1`, Section 3.2, Proof of Theorem 2 (,
  `chebydisc.tex`, lines 351–353).
* **Note**: When $M$ has dominant eigenvalues $\lambda_1, \lambda_2 \in S$ whose ratio
  $\lambda_1/\lambda_2$ is not a root of unity, Theorem 2(2) states that generalized Chebyshev
  acceleration is never applicable to `(1.2)` (meaning the deltoid spectral inclusion fails for
  every $k \ge 1$). That statement holds
  (`Papers.arxiv_2512_18848.forall_not_isDeltoidApplicable_pow_of_exists_not_rootOfUnity`).
  However, the final sentence of the proof concludes from
  $\lvert f_m((\lambda_2/\lambda_1)^k)\rvert \to \infty$ that *"the generalized Chebyshev acceleration
  applied to `(1.2)` never converges"*. Because the semi-iterative scalar factor
  $p_m(\lambda_2^k) = f_m((\lambda_2/\lambda_1)^k) / f_m(1/\lambda_1^k)$ divides by
  $f_m(1/\lambda_1^k)$ — which also grows exponentially when $0 < \rho(M) < 1$ — convergence
  depends on the relative exponential growth bases of numerator and denominator. On the $2 \times 2$
  normal matrix $M = \mathrm{diag}\bigl(\frac{3}{10}, \frac{3}{10}\cdot\frac{3 + 4i}{5}\bigr)$
  ($\rho(M) = 3/10 < 1$, $\lvert S\rvert = 2$, $\lambda_1/\lambda_2$ not a root of unity),
  $\lvert f_m(z)\rvert \le 4^m$ on the unit circle while $\lvert f_m(1/\lambda_1^k)\rvert \ge \frac{1}{3}(7^m - 2)$,
  so generalized Chebyshev acceleration applied to `(1.2)` in fact converges to
  $(I - M)^{-1}\mathbf{g}$ for every $k \ge 1$, every dominant choice $\lambda_1 \in S$, every
  $\mathbf{g}$, and every initial vector $\mathbf{x}^{(0)}$ under both initializations.
* **Lean counterexample and divergence companion**:
  `Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_yet_a2Chebyshev_converges`
  (convergence for all $k \ge 1$ when $\rho(M) = 3/10$) and
  `Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_a2Chebyshev_diverges` (genuine
  divergence at $k = 1$ when $\rho(M) = 9/10$ on
  $M = \mathrm{diag}\bigl(\frac{9}{10}, \frac{9}{10}\cdot\frac{3 + 4i}{5}\bigr)$), in
  `Papers/arxiv_2512_18848/UnitDiscExtension.lean`.

---

### 5. Minor Notation Clarifications

* **Eigenvalue conjugation of $\widetilde{M}$** (Section 2.2, line 179; Section 3, line 197;
  Section 4.2, line 394): For $D_0 = P^{-1} M P$ diagonal and $\widetilde{M} = P \overline{D}_0 P^{-1}$
  (or $\widetilde{M} = M^*$ when $M = U^* D U$ is normal, so $M^* = U^* \overline{D} U$ rather than
  $U D U^*$), $\widetilde{M}$ shares the same eigenvectors (columns of $P$) as $M$ with
  complex-conjugated eigenvalues $\sigma(\widetilde{M}) = \overline{\sigma(M)}$
  (`Papers.arxiv_2512_18848.IsConjugateEigenPartner.spectrum_eq`,
  `Papers.arxiv_2512_18848.conjTranspose_sparseNormalMatrix`,
  `Papers.arxiv_2512_18848.exists_isStarNormal_spectrum_conjTranspose_ne`).
* **Dominant eigenvalue modulus and prose digit transposition**: Section 3 (line 212) writes
  $\lambda = \rho(M)$ for $\lvert\lambda\rvert = \rho(M)$ (as used throughout Section 3, lines 196,
  235, 341–352; formalized via `Papers.arxiv_2512_18848.dominantEigenvalues`), and Section 4.1
  (line 379) writes $\sqrt[k]{0.329}$ in prose for $\sqrt[k]{z_*}$ with $z_* \approx 0.3926$, while
  Table `(4.2)` lists the accurate values $z_*^{1/k}$
  (`Papers.arxiv_2512_18848.a2PracticalThreshold_table_bounds`).

## Source & Attribution

* **Title**: Generalized Chebyshev Acceleration on the unit disc
* **Author**: Nurgül Gökgöz (Çankaya University, Mathematics Department, Ankara, Turkey)
* **Copyright**: Copyright © 2025 Nurgül Gökgöz (retained under CC BY 4.0)
* **Source**: https://arxiv.org/abs/2512.18848 (`arXiv:2512.18848v1`, 2025-12-21)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original paper is provided
  "as-is" and "as-available", without warranties or representations of any kind (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2512_18848.lean` and
  `Papers/arxiv_2512_18848/*.lean`) and companion documentation (`README.md`) are
  an AI-generated mathematical formalization adapted from `arXiv:2512.18848v1`, translating the
  paper's definitions, theorems, examples, and proofs into machine-checked Lean 4 code (released
  under Apache-2.0). No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

All mathematical sections, theorems, lemmas, numerical tables, and examples of `arXiv:2512.18848v1`
are formalized under standard Lean axioms inside `namespace Papers.arxiv_2512_18848` (building on
the reusable $A_2$ Chebyshev / Steiner deltoid module in `PaperLib`):

1. **Generalized $A_2$ Chebyshev Polynomials and the Steiner Deltoid**
   (`PaperLib/NumericalAnalysis/Approximation/SteinerDeltoid.lean`):
   * Normalized $A_2$ cosine map $\varphi_1(\theta_1, \theta_2)$ on $\mathbb{C}^2$, bivariate
     polynomials $F_m(x, y)$ (`Complex.chebyshevA2Bivar`, `Complex.chebyshevA2MvPoly`), and
     conjugate slice $f_m(z) = F_m(z, \bar{z})$ (`Complex.chebyshevA2`).
   * Newton–Waring power-sum identity, functional equations on $\mathbb{C}^2$ and $\mathbb{R}^2$,
     hyperbolic diagonal evaluation, and semigroup law $f_m(f_k(z)) = f_{mk}(z)$.
   * Characterization of the Steiner deltoid $\Delta$ (`Complex.steinerDeltoid`) via unit-circle
     roots of $Q_z(T) = T^3 - 3z T^2 + 3\bar{z} T - 1$ (`Complex.steinerCubic`) and Steiner's
     quartic discriminant $1 - 6\lvert z\rvert^2 + 8\,\mathrm{Re}(z^3) - 3\lvert z\rvert^4 \ge 0$
     (`Complex.steinerDiscriminant`), yielding the sharp inscribed disc
     $\overline{D}(0, 1/3) \subseteq \Delta$, unit-circle cusps
     $\Delta \cap S^1 = \{z : z^3 = 1\}$, forward/backward invariance $f_m(\Delta) = \Delta$ and
     $f_m^{-1}(\Delta) = \Delta$ ($m \ge 1$), and exponential escape $\lvert f_m(z)\rvert \to \infty$
     outside $\Delta$.
2. **Stationary, Power-Stepped, and Classical Chebyshev Semi-Iterative Methods**
   (`Papers/arxiv_2512_18848/StationaryIteration.lean` — Sections 1, 2.0, 2.1, Section 3 Lemma 1,
   and Section 4.2):
   * Stationary linear iteration $\mathbf{x}^{(m)} = M\mathbf{x}^{(m-1)} + \mathbf{g}$, unique fixed
     point $(I - M)^{-1}\mathbf{g}$ (`Papers.arxiv_2512_18848.stationarySol`), spectral-radius
     convergence equivalence, and Section 3 Lemma 1
     (`Papers.arxiv_2512_18848.tendsto_stationaryIter_and_powerIter_same_limit`) establishing
     convergence of the $k$-step iteration
     $\mathbf{x}^{(m)} = M^k\mathbf{x}^{(m-1)} + (I + M + \dots + M^{k-1})\mathbf{g}$ to the same
     solution.
   * General semi-iterative error polynomials $\boldsymbol{\eta}^{(m)} = p_m(M)\boldsymbol{\varepsilon}^{(0)}$,
     Euclidean operator-norm bounds, and classical three-term Chebyshev acceleration
     (`Papers.arxiv_2512_18848.classicalChebyshevSemiPoly`,
     `Papers.arxiv_2512_18848.classicalChebyshevIter`).
   * Dominant eigenvalue sets `Papers.arxiv_2512_18848.dominantEigenvalues`, conjugate-eigenvalue
     partners `Papers.arxiv_2512_18848.IsConjugateEigenPartner` (with unitary diagonalization
     specialization to normal matrices via $M^*$), and the block-permuted sparse normal matrix
     generator `Papers.arxiv_2512_18848.sparseNormalMatrix` with support bound $\le m^2 + r$.
3. **Generalized $A_2$ Chebyshev Acceleration**
   (`Papers/arxiv_2512_18848/GeneralizedChebyshev.lean` — Section 2.2):
   * Normalized $A_2$ semi-iterative scalar and matrix operators
     (`Papers.arxiv_2512_18848.a2SemiScalar`, `Papers.arxiv_2512_18848.a2SemiMatrixPoly`),
     non-vanishing of $f_m(1/\lambda_1)$ for $0 < \lvert\lambda_1\rvert < 1$, and three-step
     recurrence `(2.11)` under both the simplified initialization
     $\mathbf{y}^{(0)} = \mathbf{x}^{(0)}, \mathbf{y}^{(1)} = \mathbf{x}^{(1)}, \mathbf{y}^{(2)} = \mathbf{x}^{(2)}$
     (`Papers.arxiv_2512_18848.a2ChebyshevSimpleIter`) and the $f_2$-weighted initialization
     (`Papers.arxiv_2512_18848.a2ChebyshevExactIter`).
   * Global convergence to $(I - M)^{-1}\mathbf{g}$
     (`Papers.arxiv_2512_18848.tendsto_a2ChebyshevIter_of_mem_steinerDeltoid`) whenever all
     scaled eigenvalues $\lambda / \lambda_1$ lie in $\Delta$.
4. **From Deltoid to Unit Disc: Theorems 1 and 2**
   (`Papers/arxiv_2512_18848/UnitDiscExtension.lean` — Section 3):
   * Spectral deltoid applicability `Papers.arxiv_2512_18848.IsDeltoidApplicable` and
     power-stepped convergence transfers.
   * Amended Theorem 1
     (`Papers.arxiv_2512_18848.exists_least_pos_forall_ne_dominant_norm_div_le`,
     `Papers.arxiv_2512_18848.isDeltoidApplicable_pow_of_unique_dominant`,
     `Papers.arxiv_2512_18848.exists_least_pos_isDeltoidApplicable_and_tendsto_of_unique_dominant`)
     and exact verification of all seven entries of Table `(3.1)`
     (`Papers.arxiv_2512_18848.inv_rpow_three_table_bounds`).
   * Theorem 2 Parts (1) and (2) formulated using Mathlib's `IsOfFinOrder`
     (`Papers.arxiv_2512_18848.exists_pos_isDeltoidApplicable_pow_of_pairwise_rootOfUnity`,
     `Papers.arxiv_2512_18848.exists_pos_isDeltoidApplicable_and_tendsto_of_pairwise_rootOfUnity`,
     `Papers.arxiv_2512_18848.exists_several_dominant_pairwise_rootOfUnity_witness`,
     `Papers.arxiv_2512_18848.not_isDeltoidApplicable_pow_of_not_rootOfUnity`,
     `Papers.arxiv_2512_18848.forall_not_isDeltoidApplicable_pow_of_exists_not_rootOfUnity`),
     characterizing multi-dominant deltoid applicability via root-of-unity ratios
     $\lambda_1 / \lambda_2$.
5. **Asymptotic Convergence Factor and Fair-Comparison Threshold**
   (`Papers/arxiv_2512_18848/AsymptoticRate.lean` — Section 3.1 Eq. `(3.2)` & Section 4.1):
   * Hyperbolic parameter $\alpha > 0$ (`Papers.arxiv_2512_18848.a2HyperbolicAlpha`), closed-form
     asymptotic factor $g(\lambda_1) = e^{-\alpha}$ (`Papers.arxiv_2512_18848.a2AsymptoticFactor`),
     and proof that for every $\lambda$ with $\lambda / \lambda_1 \in \Delta$, all roots $\mu$ of
     the asymptotic cubic `(3.2)` satisfy $\lvert\mu\rvert = g(\lambda_1)$
     (`Papers.arxiv_2512_18848.forall_isRoot_a2AsymptoticCubic_norm_eq_iff`), so the $3n \times 3n$
     asymptotic block-companion matrix (`Papers.arxiv_2512_18848.a2AsymptoticCompanion`) has
     spectral radius $g(\lambda_1)$.
   * Unique real root $z_* \in (0.392646, 0.392647)$ (`Papers.arxiv_2512_18848.a2PracticalThreshold`)
     of $z^3 + z^2 + 2z - 1 = 0$, exact practicality equivalence
     $g(\lambda_1^k) < (\lambda_1^k)^2 \iff z_*^{1/k} < \lambda_1$, and verification of all seven
     entries of Table `(4.2)` (`Papers.arxiv_2512_18848.a2PracticalThreshold_table_bounds`).
6. **Non-Normal $4 \times 4$ and Sparse Normal $1000 \times 1000$ Examples**
   (`Papers/arxiv_2512_18848/Examples.lean` — Section 3.1 Example 1 & Section 4.2 Example 2):
   * Exact algebraic and spectral analysis of the $4 \times 4$ non-normal matrix
     `Papers.arxiv_2512_18848.ex1Matrix` (failure at $k = 1$, deltoid inclusion and convergence at
     $k = 2$, minimality of $k = 10$ for the disc bound $3^{-1/k}$, and asymptotic factor
     $g(0.81) \in (0.442, 0.443) < 0.81^2$) and the $1000 \times 1000$ block-permuted sparse normal
     matrix family ($\le 10900$ nonzeros, $k = 3$ applicability, $z_*^{1/3} < 0.9$,
     $g(0.729) \in (0.363, 0.364) < 0.729^2$, and global convergence to the all-ones solution
     vector).
   * *Empirical plots and numerical-experiment tables*: The paper's Example 1 error-norm tables
     ($m = 4, \dots, 10$, for which the source does not specify the initial iterate $\mathbf{x}^{(0)}$
     or right-hand side $\mathbf{g}$) and the randomized MATLAB (R2024b) numerical plots in
     Example 2 are empirical illustrations; the formalization proves the exact algebraic, spectral,
     sparsity, asymptotic-rate, and convergence theorems for arbitrary $\mathbf{x}^{(0)}$ and
     $\mathbf{g}$ (and arbitrary valid choices of the random unitary block $U_0$, permutation $\sigma$,
     and sampled diagonal entries $d$).

See [Formalization Notes](#formalization-notes) for a concise summary of statement and proof discrepancies noted during
formalization.
