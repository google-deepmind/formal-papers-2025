# Simple Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Non-degeneracy hypothesis in Proposition 2.3 for arbitrary analytic eigenvector branches

- **Source location**: `Paper.tex` (`arXiv:2512.00278v1`), Section 2.1, Proposition 2.3.
- **Note**: Proposition 2.3 states that for any real symmetric $n \times n$ matrices $A, B$, any analytic orthonormal eigenbasis $\{\varphi_{k,t}\}_{k=1}^n$ with analytic eigenvalues $\{\lambda_{k,t}\}_{k=1}^n$ of $H_t(A, B) = A + tB$, and any $i$ and $k \neq k'$, if either $\lambda_{k,t} - \lambda_{k',t} \neq 0$ or $\varphi_{k,t}(i) \neq 0$ holds at some $t \in \mathbb{R}$, then it holds for all but finitely many $t \in \mathbb{R}$. While the eigenvalue-separation claim holds unconditionally and the good/bad pair dichotomy (`IsGoodPair A B ∨ IsBadPair A B`) holds for all real symmetric pairs, the individual eigenvector-coordinate claim can fail when $H_t(A, B)$ has degenerate spectrum for every $t \in \mathbb{R}$. Specifically, if $A = B = I_2$, then $H_t(A, B) = (1 + t)I_2$ admits the globally real-analytic orthonormal eigenbasis
  $$\varphi_{0,t} = (\cos t, \sin t), \qquad \varphi_{1,t} = (-\sin t, \cos t), \qquad \lambda_{0,t} = \lambda_{1,t} = 1 + t,$$
  for which $\varphi_{0,0}(0) = 1 \neq 0$ while $\{t \in \mathbb{R} \mid \varphi_{0,t}(0) = 0\} = \{\tfrac{\pi}{2} + m\pi \mid m \in \mathbb{Z}\}$ is infinite (because the projective reparametrization $s \mapsto \varphi_{k, s/(1-s)}(i)$ need not extend analytically across $s = 1$ when eigenspaces have dimension $\ge 2$).
- **Lean counterexample**: `Papers.arxiv_2512_00278.prop_2_3_degenerate_counterexample` in [`GeneralPerturbation.lean`](Papers/arxiv_2512_00278/GeneralPerturbation.lean) constructs $A = B = 1 : \mathrm{Matrix}\,(\mathrm{Fin}\,2)\,(\mathrm{Fin}\,2)\,\mathbb{R}$ and the analytic orthonormal eigenbasis above, proving $(\varphi_{0,0})_0 \neq 0$ together with $\{t : \mathbb{R} \mid (\varphi_{0,t})_0 = 0\}.\mathrm{Infinite}$.
- **Sharp amended statement**: Adding the hypothesis that $H_{t_1}(A, B)$ has simple eigenvalues at some $t_1 \in \mathbb{R}$ restores cofinite non-vanishing of $\varphi_{k,t}(i)$ (via analytic continuation of the rank-one eigenprojections across $t = \infty$), formalized as `Papers.arxiv_2512_00278.eventually_cofinite_eigenvector_entry_ne` in [`GeneralPerturbation.lean`](Papers/arxiv_2512_00278/GeneralPerturbation.lean). Moreover, whenever $H_t(A, B)$ fails to have simple eigenvalues at all $t \in \mathbb{R}$, $(A, B)$ is already a bad pair, so the full dichotomy `Papers.arxiv_2512_00278.isGoodPair_or_isBadPair` holds unconditionally.

## Source & Attribution

- **Title**: *Simple Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model*
- **Author(s)**: Oluyinka Lindblad, Ezra Guerrero
- **Copyright**: Copyright © 2025 Oluyinka Lindblad, Ezra Guerrero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00278 (`arXiv:2512.00278v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, corollaries, and main theorems of Oluyinka Lindblad and Ezra Guerrero, *Simple Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model* (`arXiv:2512.00278v1`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2512_00278` and are exported through [`Papers/arxiv_2512_00278.lean`](Papers/arxiv_2512_00278/).

## Formalized Results & Module Map

| Source Reference (`arXiv:2512.00278v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Definitions 1.1, 1.5, 1.6, 1.7, 2.2 | [`Defs.lean`](Papers/arxiv_2512_00278/Defs.lean) | `HasSimpleEigenvalues`, `HasNonvanishingEigenvectors`, `pencil`, `IsGoodPair`, `IsBadPair`, `IsGoodPotential`, `IsBadPotential`, `supportGraph`, `vectorSupport`, `graphBall`, `TorusVertex`, `torusGraph`, `torusGraph_three_const_one_isBadPotential` |
| Section 2.1, Lemma 2.1 (`lemma_kato-rellich`) | [`AnalyticSpectralDecomp.lean`](Papers/arxiv_2512_00278/AnalyticSpectralDecomp.lean), [`KatoIntertwiner.lean`](Papers/arxiv_2512_00278/KatoIntertwiner.lean), [`KatoRellich.lean`](Papers/arxiv_2512_00278/KatoRellich.lean) | `SpectralDecomp`, `exists_global_spectralDecomp`, `exists_global_kato_intertwiner`, `exists_analytic_orthonormal_eigenbasis_normal`, `exists_analytic_orthonormal_eigenbasis_hermitian_family`, `exists_analytic_orthonormal_eigenbasis_hermitian`, `exists_analytic_orthonormal_eigenbasis_real_family`, `exists_analytic_orthonormal_eigenbasis_real`, `exists_analytic_orthonormal_eigenbasis_subspace_family`, `exists_analytic_orthonormal_eigenbasis_subspace` |
| Section 2.1, Proposition 2.3 (`proposition_all-but-finitely`) & Remark | [`GeneralPerturbation.lean`](Papers/arxiv_2512_00278/GeneralPerturbation.lean) | `eventually_cofinite_eigenvalue_ne`, `eventually_cofinite_eigenvector_entry_ne`, `isGoodPair_or_isBadPair`, `isGoodPair_swap_iff`, `isBadPair_swap_iff`, `exists_fixed_degenerate_or_vanishing_of_isBadPair`, `prop_2_3_degenerate_counterexample` |
| Section 2.1, Lemma 2.4 (`lemma_support`) | [`GeneralPerturbation.lean`](Papers/arxiv_2512_00278/GeneralPerturbation.lean) | `pseudoInvSub`, `perturbationStepMatrix`, `exists_normalized_analytic_eigenbasis_diagonal`, `taylorVec`, `taylorVec_vectorSupport_subset_graphBall`, `taylorVec_eq_pow_perturbationStepMatrix` |
| Section 2.1, Proposition 2.5 (`proposition_community`) | [`GeneralPerturbation.lean`](Papers/arxiv_2512_00278/GeneralPerturbation.lean) | `isGoodPair_of_algebraicIndependent_diagonal` |
| Section 2.2, Lemma 2.6 (`lemma_algebraic-independence`) | [`AlgebraicIndependenceMeasure.lean`](Papers/arxiv_2512_00278/AlgebraicIndependenceMeasure.lean) | `volume_setOf_mvPolynomial_aeval_fin_eq_zero`, `volume_setOf_mvPolynomial_aeval_eq_zero`, `volume_setOf_not_algebraicIndependent` |
| Section 1 & Section 2.2, Theorem 1.2 (`theorem_continuous-prob`) | [`ContinuousDistribution.lean`](Papers/arxiv_2512_00278/ContinuousDistribution.lean) | `ae_isGoodPotential_of_ae_algebraicIndependent`, `prob_isGoodPotential_eq_one_of_ae_algebraicIndependent`, `ae_isGoodPotential_of_absolutelyContinuous`, `prob_isGoodPotential_eq_one_of_absolutelyContinuous`, `prob_torusGraph_isGoodPotential_eq_one` |
| Section 3, Lemma 3.1 (`lemma_kato-rellich vectors for symmetries`) | [`Symmetry.lean`](Papers/arxiv_2512_00278/Symmetry.lean) | `exists_analytic_simultaneous_eigenbasis_real` |
| Section 3, Lemma 3.2 (`lemma_symmetries`) | [`Symmetry.lean`](Papers/arxiv_2512_00278/Symmetry.lean) | `not_hasSimpleEigenvalues_of_commute_sq_ne_one`, `isBadPair_of_commute_sq_ne_one`, `exists_analytic_vanishing_eigenvector_of_commute_fix_basis`, `not_hasNonvanishingEigenvectors_of_commute_fix_basis`, `isBadPair_of_commute_fix_basis` |
| Section 3, Corollary 3.3 (`proposition_sufficient-for-failure`) | [`Symmetry.lean`](Papers/arxiv_2512_00278/Symmetry.lean) | `isBadPair_of_commute_perm_of_odd` |
| Section 1 & Section 4, Theorem 1.3 (`theorem_lower-bound-general`) | [`DiscreteLowerBound.lean`](Papers/arxiv_2512_00278/DiscreteLowerBound.lean) | `torusShiftPerm`, `torusShiftInvariantEvent`, `isBadPotential_of_mem_torusShiftInvariantEvent`, `torusGraph_isBadPotential_prob_lower_bound` |
| Section 4, Proposition 4.1 (`Proposition-L-prime`) | [`DiscretePrimeExact.lean`](Papers/arxiv_2512_00278/DiscretePrimeExact.lean) | `HasReflectionSymmetry`, `torusGraph_prime_const_of_forall_not_hasSimpleEigenvalues`, `torusGraph_prime_reflection_of_forall_not_hasNonvanishingEigenvectors`, `torusGraph_prime_isBadPotential_iff_reflection` |
| Section 1 & Section 4, Theorem 1.4 (`theorem_exact-probability`) | [`DiscretePrimeExact.lean`](Papers/arxiv_2512_00278/DiscretePrimeExact.lean) | `torusGraph_prime_isBadPotential_prob_eq`, `tendsto_torusGraph_prime_isGoodPotential_prob_one` |

## Scope & Remarks

- All formalizable compiled definitions, lemmas, propositions, corollaries, and main theorems from `Paper.tex` (`arXiv:2512.00278v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- For the finite periodic torus graph $G = (\mathbb{Z}/L_1\mathbb{Z}) \times \cdots \times (\mathbb{Z}/L_d\mathbb{Z})$, Theorems 1.3 and 1.4 formalize the paper's standing regime $d \ge 1$ and $L_i > 2$ (`Paper.tex`, Section 1), and Proposition 4.1 specifies the Bernoulli onsite values $v(x) \in \{1, -1\}$ (`Paper.tex`, Section 4).
- One minor hypothesis refinement in Proposition 2.3 (requiring spectral simplicity at some parameter $t_1 \in \mathbb{R}$ when deducing cofinite non-vanishing of an arbitrary analytic eigenvector coordinate) is documented with a compiling counterexample and sharp amended statement in `## Formalization Notes`.
