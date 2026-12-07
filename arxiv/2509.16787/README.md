# On the Ballistic Transport for limit-periodic Jacobi Matrices (`arXiv:2509.16787v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rui Han and Moises Gomez Solis, *"On the Ballistic Transport for limit-periodic Jacobi Matrices"* (`arXiv:2509.16787v1`).

## Source & Attribution

- **Title**: *On the Ballistic Transport for limit-periodic Jacobi Matrices*
- **Author(s)**: Rui Han, Moises Gomez Solis
- **Copyright**: Copyright © 2025 Rui Han, Moises Gomez Solis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16787 (`arXiv:2509.16787v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Faithful scope**: Formalizes all compiled mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries of `Ballistic_paper.tex` (`arXiv:2509.16787v1`) inside `namespace Papers.arxiv_2509_16787`, including:
  - Sections 1–2.3: $R$-bounded and $q$-periodic Jacobi classes $\mathcal{J}(R)$ and $\mathcal{J}_q(R)$, exponential approximation class $\mathrm{EC}(\eta)$ (and implication `isLimitPeriodic_of_isExponentialClass`), periodic-difference decomposition $\mathfrak{J} = \sum_k H_k$ with $H_k \in \mathcal{P}(\ell^2(\mathbb{Z}); q_k)$, Floquet matrices and discriminant factorization, analyticity/monotonicity of Floquet eigenvalues away from $\{0, 1/2\}$, non-overlapping spectral bands, whole-line periodic spectrum identity, explicit $c_1(R) = \log(6\max(R, 1)^2) + 6$, Last's eigenvalue slope lower bound, and Fillman's bad-set measure estimate.
  - Section 3: telescoping eigenvalue distance bound, folded Floquet spectrum factorization, and the improved bad-set measure bound $\mathrm{mes}(\mathcal{B}_{q_2,\varepsilon}) \le q_2 e^{c_1(R) q_1 / 2} \sqrt{\varepsilon}$.
  - Section 4 & Appendices A–B: unitary Floquet transform $\mathcal{F}_q$, direct-integral intertwining for $\mathfrak{J}_q$ and $A_q = i[\mathfrak{J}_q, X]$, gauge-derivative group-velocity identity, Estimate I and Estimate II, and Corollary 4.2.
  - Section 5 & Theorem 1.1: strong convergence $Q_{q_n} \to Q_{\mathfrak{J}}$ and $t^{-1} X_{\mathfrak{J}}(t) \to Q_{\mathfrak{J}}$ on $\mathfrak{D}(X)$, triviality of $\ker(Q_{\mathfrak{J}}) \cap \ell^1(\mathbb{Z})$, ballistic transport and transport exponents $\beta_\phi^\pm(p) = 1$ for $\eta > 7 c_1(R)$ (`isStrongBallistic_of_gt_seven_c1Last`, `exists_eta_ballistic_of_exponentialClass`), Remark 1.3 failure when $a_{n_0} = 0$ (`not_isStrongBallistic_of_periodic_zero`), and an explicit non-periodic witness in $\mathcal{J}(2) \cap \mathrm{EC}(\eta)$ (`exists_nonperiodic_exponentialClass_ballistic`).
  - Section 6: quasi-periodic Liouville local periodic approximation on exponentially large discrete boxes (`exists_periodic_approx_of_torusDist_le`).
- **Statement discrepancies & repairs**: Two compiled statements in `arXiv:2509.16787v1` (the missing $1/(2\pi)$ factor in $Q_q(\theta)$ under $[0,1)$ Floquet parameterization and the $\ell^2 \to \ell^2$ vs. $\ell^1 \to \ell^2$ norm in Theorem 4.1) are documented under [Formalization Notes](#formalization-notes) below with compiling counterexamples on genuine Jacobi-operator carriers in `ErrataCounterexamples.lean` and repaired in `GroupVelocity.lean` and `BallisticEstimate.lean`, along with the explicit $\phi \neq 0$ guard in Theorem 1.1.

## Formalization Notes

Two repairable mathematical statement discrepancies in `Ballistic_paper.tex` (`arXiv:2509.16787v1`) were identified during formalization, verified via compiling counterexamples under standard Lean axioms in `Papers/arxiv_2509_16787/ErrataCounterexamples.lean`, and sharply repaired so that all downstream results and Theorem 1.1 hold unconditionally, together with one implicit non-degeneracy guard in Theorem 1.1:

1. **Normalization factor $1/(2\pi)$ in $Q_q(\theta)$ under $[0,1)$ Floquet parameterization** (Section 4, definition of $Q_{q_n}(\theta)$ / Eq. (46); proof of Theorem 4.1, diagonal matrix-element identity and citation of `[DYL, Eq. (10)]`; Appendix B, display for $Q_{q_n}(\theta)$; and the $2\pi$ factor in the proof of Lemma 2.3, where `Ballistic_paper.tex:452` already has $-4\pi\sin(2\pi\theta)$ while `Ballistic_paper.tex:456` drops the $2\pi$ factor):
   - Parameterizing $\mathbb{T} \simeq [0, 1)$ with phase $e^{\pm 2\pi i \theta}$ introduces a factor of $2\pi$ upon differentiating $\mathfrak{J}_q(\theta)$ with respect to $\theta$, yielding $\langle v, \partial_\theta \mathfrak{J}_q(\theta) v \rangle = \frac{2\pi}{q} \langle v, A_q(\theta) v \rangle$ for eigenvectors $v$ of $\mathfrak{J}_q(\theta)$, and hence
     $$P_k(\theta) A_q(\theta) P_k(\theta) = \frac{q}{2\pi} \dot{\lambda}_{q,k}(\theta) P_k(\theta), \qquad Q_q(\theta) = \frac{q}{2\pi} \sum_{k=0}^{q-1} \dot{\lambda}_{q,k}(\theta) P_k(\theta).$$
   - **Verified counterexample (`Papers.arxiv_2509_16787.counterexample_unnormalized_groupVelocity_diagonal`)**: on the free discrete Laplacian $(a, b) = (1, 0) \in \mathcal{J}_1(1) \cap \mathrm{EC}(\eta)$ ($\eta > 0$) with $q = 1$ and $\theta = 1/4$, the unnormalized expression $1 \cdot \dot{\lambda}_{1,0}(1/4) P_0(1/4) = [-4\pi]$ differs from $P_0(1/4) A_1(1/4) P_0(1/4) = [-2]$ and from $t^{-1} \int_0^t e^{is\mathfrak{J}_1(1/4)} A_1(1/4) e^{-is\mathfrak{J}_1(1/4)}\,ds$ for all $t \neq 0$, and on $\ell^2(\mathbb{Z})$ at $\delta_0 \in \mathfrak{D}(X)$, $t^{-1} X_{\mathfrak{J}_{1,0}}(t)\delta_0 = A_1\delta_0 = Q_1\delta_0 \neq (2\pi Q_1)\delta_0$.
   - **Repaired formalization**: `Papers.arxiv_2509_16787.floquetSpectralProj_mul_momentumMatrix_mul_floquetSpectralProj` and `Papers.arxiv_2509_16787.groupVelocityMatrix` in `Papers/arxiv_2509_16787/GroupVelocity.lean` include the exact $\frac{q}{2\pi}$ factor, restoring the diagonal vanishing identity in the proof of Theorem 4.1, Theorem 4.1 itself, Corollary 4.2, and all Section 5 limits.

2. **$\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ norm vs. $\ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ operator norm in Theorem 4.1** (Section 4, Theorem 4.1 and its proof of Estimate I / Estimate II):
   - The fiberwise Hilbert–Schmidt integral $\int_0^1 \|Y(\theta)\|_{HS}^2\,d\theta$ (`Papers.arxiv_2509_16787.floquetConjugate_hs_norm_sq_le`), and more sharply the fiberwise $\mathbb{C}^q$ operator-norm integral $\int_0^1 \|Y(\theta)\|^2\,d\theta$ (`Papers.arxiv_2509_16787.floquetConjugate_opNorm_sq_le`), bound $\|T\phi\|_{\ell^2}^2 / \|\phi\|_{\ell^1}^2$ rather than the squared $\ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ operator norm $\operatorname{ess\,sup}_{\theta} \|Y(\theta)\|^2$, which can stay bounded away from $0$ uniformly in $n$ even when $\int_0^1 \|Y(\theta)\|_{HS}^2\,d\theta \to 0$ (moreover, on the bad set $\mathcal{B}_{q_n,\varepsilon}$, $\|Y(\theta)\|^2 \le 16 R^2$ uniformly in $q_n$, whereas $\|Y(\theta)\|_{HS}^2$ can grow as $16 q_n R^2$).
   - **Verified counterexample (`Papers.arxiv_2509_16787.counterexample_thm41_l2_opNorm`)**: setting $R = 2$, $\eta = 7 c_1(2) + 1$, $(a, b) = (1, 0) \in \mathcal{J}(2) \cap \mathrm{EC}(\eta)$, $q_n = 2^n \cdot 4$, $4$-periodic approximants $(1, b^{(n)}) \in \mathcal{J}_{q_n}(2)$ with $b^{(n)}_m = \frac{1}{2}(q_n^4 + 1)^{-1} e^{-4\eta q_n}$ on $4 \mid m$ and $0$ otherwise, $\varepsilon = 2\gamma_{n+1}$, and $t = 8 q_{n+1} / \varepsilon$ makes both Estimate I and Estimate II strictly less than $1/2$ for every $n \in \mathbb{N}$, whereas the $\ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ operator norm squared of $Q_{q_{n+1}} - t^{-1}\int_0^t e^{is\mathfrak{J}_{q_{n+1}}} A_{q_{n+1}} e^{-is\mathfrak{J}_{q_{n+1}}}\,ds$ exceeds $2$.
   - **Repaired formalization**: `Papers.arxiv_2509_16787.norm_groupVelocityOp_sub_avg_sq_le_estimateI` and `Papers.arxiv_2509_16787.norm_groupVelocityOp_sub_avg_sq_le_estimateII` in `Papers/arxiv_2509_16787/BallisticEstimate.lean` state the sharp $\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ estimates (guarding $t \neq 0$ and $\varepsilon > 0$ in Estimate I, where `Ballistic_paper.tex:605` writes $\varepsilon \ge 0$ while the proof at line 641 prescribes $\varepsilon > 0$ and Estimate I divides by $\varepsilon^2$)
     $$\left\|\left(Q_{q} - \frac{1}{t}\int_0^t e^{is\mathfrak{J}_{q}} A_{q} e^{-is\mathfrak{J}_{q}}\,ds\right)\phi\right\|_{\ell^2}^2 \le \|\phi\|_{\ell^1}^2 \cdot (\text{Estimate I / Estimate II}),$$
     which suffices identically for Corollary 4.2 (`norm_groupVelocityOp_sub_heisenbergPosition_le`, guarding $t > 0$), Section 5.1, and Theorem 1.1 (`isStrongBallistic_of_gt_seven_c1Last`).

3. **Nonzero initial-state guard $\phi \neq 0$ in Theorem 1.1** (Section 1, Theorem 1.1, `Ballistic_paper.tex:319`):
   - At $\phi = 0$, the position moment $|X|^p_0(t) = 0$ for all $t$, so $\log |X|^p_0(t)$ in the definition of $\beta_\phi^\pm(p)$ is undefined (and under Lean's totalization `Real.log 0 = 0`, $\beta_0^\pm(p) = 0 \neq 1$). Both `Papers.arxiv_2509_16787.isStrongBallistic_of_gt_seven_c1Last` and `Papers.arxiv_2509_16787.exists_eta_ballistic_of_exponentialClass` in `Papers/arxiv_2509_16787/MainTheorem.lean` therefore include the explicit $\phi \neq 0$ hypothesis (matching the paper's explicit $0 \neq \phi$ assumption in Section 5.3, `Ballistic_paper.tex:791`) and establish both $\beta_\phi^+(p) = 1$ and $\beta_\phi^-(p) = 1$ for all nonzero $\phi \in \mathcal{S}(\mathbb{Z})$ and $p > 0$.

## Module Map

| Module | Contents & Key Declarations |
| :--- | :--- |
| `Defs.lean` | `L2Z`, `L1Z`, `LInftyReal`, `isRBounded`, `isPeriodic`, `isPeriodicRBounded`, `IsLimitPeriodic`, `IsExponentialClass`, `schrodingerPropagator`, `inPositionDomain`, `positionOp`, `inDiscreteSchwartz`, `positionMoment`, `upperTransportExp`, `lowerTransportExp`, `IsPeriodicOp`, `telescopingJacobiTerm`, `isPeriodicOp_telescopingJacobiTerm`, `tendsto_sum_telescopingJacobiTerm`, `norm_telescopingJacobiTerm_le` |
| `Floquet.lean` | `floquetMatrix`, `momentumMatrix`, `momentumOperator`, `momentumOperator_eq_commutator_positionOp` |
| `FloquetGauge.lean` | `gaugeUnitaryMatrix`, `floquetMatrixDeriv`, `inner_floquetMatrixDeriv_eq_momentumMatrix` |
| `FloquetTransform.lean` | `FloquetSpace`, `floquetTransform`, `fiberwiseOp`, `floquetConjugate` |
| `FloquetConjugate.lean` | `norm_floquetConjugate_le`, `isSelfAdjoint_floquetConjugate`, `floquetConjugate_opNorm_sq_le` |
| `FloquetIntertwining.lean` | `jacobiOperator_eq_floquetConjugate`, `momentumOperator_eq_floquetConjugate` |
| `SpectralBands.lean` | `floquetEigenvalue`, `floquetDiscriminant`, `floquetDiscriminantPoly`, `abs_floquetEigenvalue_sub_le_jacobi_norm` |
| `DiscriminantBounds.lean` | `det_sub_floquetMatrix_eq_discriminant`, `floquetDiscriminantPoly_sub_two_cos_eq_prod`, `floquetEigenvalue_strictMono`, `deriv_floquetDiscriminantPoly_mul_prod` |
| `LastSlopeBounds.lean` | `continuous_floquetEigenvalue`, `analyticAt_floquetEigenvalue`, `hasDerivAt_floquetEigenvalue`, `floquetEigenvalue_le_of_lt`, `spectrum_jacobiOperator_eq_iUnion_floquetEigenvalue`, `c1Last`, `abs_deriv_floquetEigenvalue_ge_sharp`, `abs_deriv_floquetEigenvalue_ge_last` |
| `FoldedSpectrum.lean` | `gammaSeq`, `abs_floquetEigenvalue_sub_le_of_telescoping`, `floquetEigenvalue_folded_prod_eq`, `iUnion_floquetEigenvalue_mul_eq`, `exists_folded_branch_eq_on_Icc` |
| `BadSets.lean` | `badSet`, `badSetMeasure`, `badSetMeasure_le_last`, `badSetMeasure_le_improved`, `eventually_badSetMeasure_le_improved` |
| `QuasiPeriodicComparison.lean` | `exists_localized_eigenstate_of_periodic_zero`, `quasiPeriodicPotential`, `quasiPeriodicSchrodinger`, `boxCutoff`, `norm_quasiPeriodicSchrodinger_sub_boxCutoff_le`, `exists_periodic_approx_of_torusDist_le` |
| `HeisenbergEvolution.lean` | `heisenbergMomentumIntegral`, `heisenbergPosition`, `heisenbergPosition_eq_add_integral`, `IsStrongBallistic`, `norm_heisenbergMomentumIntegral_sub_le`, `norm_heisenbergPosition_sub_le`, `upperTransportExp_eq_one_of_isStrongBallistic`, `lowerTransportExp_eq_one_of_isStrongBallistic` |
| `GroupVelocity.lean` | `floquetEigenspace`, `floquetSpectralProj`, `floquetSpectralProj_eq_lagrange`, `floquetSpectralProj_mul_momentumMatrix_mul_floquetSpectralProj`, `groupVelocityMatrix`, `groupVelocityOp`, `norm_groupVelocityOp_ge_of_mem_l1` |
| `BallisticEstimate.lean` | `floquetPropagatorMatrix`, `avgMomentumMatrix`, `ballisticRemainderMatrix`, `norm_groupVelocityOp_sub_avg_sq_le_estimateI`, `norm_groupVelocityOp_sub_avg_sq_le_estimateII`, `norm_groupVelocityOp_sub_heisenbergPosition_le` |
| `ErrataCounterexamples.lean` | `counterexample_unnormalized_groupVelocity_diagonal`, `counterexample_thm41_l2_opNorm` |
| `MainTheorem.lean` | `isLimitPeriodic_of_isExponentialClass`, `eventually_isPeriodicRBounded_of_gt`, `norm_groupVelocityOp_sub_succ_le`, `summable_norm_groupVelocityOp_sub_succ`, `limitingGroupVelocityOp`, `tendsto_heisenbergPosition_limitingGroupVelocityOp`, `limitingGroupVelocityOp_ne_zero_of_mem_l1`, `isStrongBallistic_of_gt_seven_c1Last`, `exists_eta_ballistic_of_exponentialClass`, `not_isStrongBallistic_of_periodic_zero`, `exists_nonperiodic_exponentialClass_ballistic` |

## Shared Foundation Reuse

- `PaperLib.Analysis.Spectral.JacobiOperator.Basic` and `PaperLib.Analysis.Spectral.JacobiOperator.Transfer`: whole-line Jacobi operators on $\ell^2(\mathbb{Z}; \mathbb{C})$, bilateral shift, self-adjointness, operator-norm bounds, transfer matrices, and Dirichlet polynomials.
- `PaperLib.Analysis.Matrix.Interlacing`: Hermitian eigenvalue perturbation bounds (`abs_eigenvalues₀_sub_le_of_entry_le`).
- `PaperLib.Probability.AntiConcentration.LeastCommonDenom`: canonical integer-distance carrier `ProbabilityTheory.torusDist` and metric/periodicity API.
- `TauCeti.Analysis.Matrix.*`, `TauCeti.Analysis.Complex.Sqrt`, `TauCeti.Analysis.Normed.*`, and `Mathlib`: matrix Euclidean linear operators and $\ell^2$ operator norms, ordered Hermitian eigenvalues, operator exponential calculus, Fourier theory on `AddCircle 1`, and $\ell^p$ sequence spaces.

## Verification

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2509_16787
lake exe module-system Papers.arxiv_2509_16787
lake exe axioms --root Papers
```
