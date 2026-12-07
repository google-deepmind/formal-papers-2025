# Lie Algebra Rank Condition for Bilinear Control Systems on $\mathbb{R}^2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Efrain Cruz-Mullisaca and Victor H. Patty-Yujra**, *"Lie algebra rank condition for bilinear control systems on $\mathbb{R}^2$"* (`arXiv:2506.02428v1`).

## Formalization Notes

- **Title**: *Lie algebra rank condition for bilinear control systems on $\mathbb{R}^2$*
- **Author(s)**: Efrain Cruz-Mullisaca, Victor H. Patty-Yujra
- **Formalized version**: `arXiv:2506.02428v1`

None.

## Source & Attribution

- **Title**: *Lie algebra rank condition for bilinear control systems on $\mathbb{R}^2$*
- **Author(s)**: Efrain Cruz-Mullisaca, Victor H. Patty-Yujra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2506.02428 (`arXiv:2506.02428v1`); arXiv math.OC (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, theorem, proposition, lemma, observation, coordinate differential equation, and concrete example in `arXiv:2506.02428v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2506_02428`. No external axiom pillars or conditional hypotheses beyond those of the source statements are used; in particular, the planar case of Colonius–Kliemann's controllability criterion on $\mathbb{R}^2 \setminus \{0\}$ (`Corollary 12.2.6` of Colonius–Kliemann) invoked in Section 4 is proved from first principles under both $0 \in \mathrm{int}(\Sigma_{Ly})$ and $0 \in \mathrm{int}(\Sigma_{Re})$ via return-map scaling submonoids and matrix exponentials.

- **State, Lie-algebraic, and projective carriers**: planar matrices $A, B \in \mathfrak{gl}(2, \mathbb{R})$ (`Matrix (Fin 2) (Fin 2) ℝ`), nonzero state vectors $x \in \mathbb{R}^2 \setminus \{0\}$ (`Fin 2 → ℝ` with `x ≠ 0`), piecewise-constant admissible controls $u : \mathbb{R} \to \mathbb{R}$ (`admissibleControls`), the generated Lie subalgebra $\mathcal{L}_{\Sigma} = \langle A + u B \mid u \in \mathbb{R} \rangle \subseteq \mathfrak{gl}(2, \mathbb{R})$ (`systemLieAlgebra` via `LieSubalgebra.lieSpan`), and the real projective line $\mathbb{P}^1 = \mathbb{P}_{\mathbb{R}}(\mathbb{R}^2)$ (`Projectivization ℝ (Fin 2 → ℝ)`).
- **Spectral and asymptotic invariants**: eigenvalue predicates `HasComplexEigenvalue`, `HasUniqueRealEigenvalue`, and `HasTwoDistinctRealEigenvalues` defined via `Module.End.HasEigenvalue`, the `EReal`-valued forward Lyapunov exponent $\lambda(u, x) = \limsup_{t \to \infty} \frac{1}{t} \log \|\phi(t, x, u)\|_2$ (`lyapunovExponent`), the Lyapunov spectrum $\Sigma_{Ly}$ (`lyapunovSpectrum`), and the real-part eigenvalue spectrum $\Sigma_{Re}$ (`realEigenvalueSpectrum`).

## Module Guide & Source Correspondence

The umbrella module `Papers/arxiv_2506_02428.lean` re-exports five focused modules under `Papers/arxiv_2506_02428/`:

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_02428/BilinearFlow.lean` | Sections 1 & 3 (Eqs. (1), (3), (10)–(15)) | Piecewise-constant admissible controls (`IsPiecewiseConstant`, `admissibleControls`), global matrix propagator (`bilinearPropagator`) and unique continuous piecewise-$C^1$ trajectories (`bilinearTrajectory`), forward propagator submonoid (`forwardPropagatorSubmonoid`), unit-sphere angular ODE (`angularField`, `unitTrajectory`), polar and Riccati coordinate equations (`angularP`, `angularQ`, `angularR`, `polar_rhs_eq_half_trig`, `hasDerivAt_tan_polar_riccati`), projective trajectories (`projectiveTrajectory`), and controllability predicates `IsControllableOnNonzero` and `IsProjectiveControllable`. |
| `Papers/arxiv_2506_02428/LieAlgebraRank.lean` | Sections 1 & 2 (Eq. (2), Theorem 1.1, Lemma 2.1, Observation 2.1, Examples 2.1–2.3) | $2 \times 2$ eigenvalue predicates and rotation-scaling matrix exponential (`rotScaleMatrix`, `exp_smul_rotScaleMatrix`), system Lie algebra (`systemLieAlgebra`) and evaluation subspaces (`lieEvalSubspace`), Lie algebra rank condition (`SatisfiesLARC`), Lemma 2.1 (`forall_linearIndependent_mulVec_iff_adjugate_mul`), Theorem 1.1 (`satisfiesLARC_iff_exists_mem_systemLieAlgebra`, `satisfiesLARC_iff_exists_mem_systemLieAlgebra_hasComplexEigenvalue`), Observation 2.1 (`satisfiesLARC_of_adjugate_or_det_lie`), and Examples 2.1–2.3. |
| `Papers/arxiv_2506_02428/ProjectiveControllability.lean` | Section 3 & Subsection 3.1 (Eq. (16), Theorem 3.1, Observations 3.4 & 3.5, Lemma 3.1, Proposition 3.1, Examples 3.1 & 3.2) | Angular discriminant $\Delta(u) = P^2 + Q^2 - R^2 = \mathrm{tr}(A + u B)^2 - 4 \det(A + u B)$ (`angularDiscriminant`), Theorem 3.1 (`isProjectiveControllable_iff_of_satisfiesLARC` and unconditional `isProjectiveControllable_iff_exists_angularDiscriminant_lt_zero`), complex-eigenvalue equivalence (`isProjectiveControllable_iff_exists_hasComplexEigenvalue_of_satisfiesLARC`), quadratic coefficients $\alpha, \beta, \gamma$ (`quadAlpha`, `quadBeta`, `quadGamma`), Lemma 3.1 (`quadBeta_sq_sub_four_quadAlpha_quadGamma`), Proposition 3.1 (`exists_angularDiscriminant_lt_zero_iff_classification`), and Examples 3.1–3.2. |
| `Papers/arxiv_2506_02428/LyapunovSpectrum.lean` | Section 4 ($\Sigma_{Ly}$, $\Sigma_{Re}$, spectral interior & planar controllability engine) | `lyapunovExponent`, `lyapunovSpectrum`, `realEigenvalueSpectrum`, continuous eigenvalue branches (`realEigenBranchPos`, `realEigenBranchNeg`), inclusion $\Sigma_{Re} \subseteq \Sigma_{Ly}$ (`realEigenvalueSpectrum_subset_lyapunovSpectrum`), spectral interior characterizations for $\mathrm{tr}(B) \neq 0$ and $\mathrm{tr}(B) = 0$, and the planar return-map controllability theorems (`isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior_lyapunovSpectrum`, `isControllableOnNonzero_of_larc_exists_neg_disc_zero_mem_interior`). |
| `Papers/arxiv_2506_02428/ControllabilityCriteria.lean` | Section 4 (Lemmas 4.1 & 4.2, Example 4.1, Observation 4.1, Theorems 4.1 & 4.2) | Lemmas 4.1 and 4.2 (`zero_mem_interior_realEigenvalueSpectrum_of_isProjectiveControllable`, `zero_mem_interior_realEigenvalueSpectrum_iff_of_isProjectiveControllable`), Example 4.1 (`example41_realEigenvalueSpectrum`, `example41_zero_notMem_interior_realEigenvalueSpectrum`, `example41_not_isControllableOnNonzero`), Observation 4.1 (`disc_mul_eq_disc_adjugate_mul_of_trace_eq_zero`), Colonius–Kliemann criteria (`isControllableOnNonzero_of_larc_projective_zero_mem_interior_lyapunovSpectrum`, `isControllableOnNonzero_of_larc_projective_zero_mem_interior`), Theorem 4.1 (`isControllableOnNonzero_of_exists_lieAlgebra_adjugate_of_trace_ne_zero`), Theorem 4.2 (`isControllableOnNonzero_of_det_lie_pos_of_trace_eq_zero`), and concrete non-commuting witnesses (`witnessThm41A`/`B`, `witnessThm42FirstA`/`B`, `witnessThm42SecondA`/`B`). |
