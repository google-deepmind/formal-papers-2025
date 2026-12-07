# Is the Space of Reachable Particle Configurations Dense?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of János Pach and Gábor Tardos, *Is the space of reachable particle configurations dense?* (`arXiv:2507.22471`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Is the space of reachable particle configurations dense?*
- **Author(s)**: János Pach, Gábor Tardos
- **Copyright**: Copyright © 2025 János Pach, Gábor Tardos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22471 (`arXiv:2507.22471v1`, submitted 2025-07-30; staged metadata carries no `vN` version suffix); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $p_0, p_1, \dots, p_n \in \mathbb{R}^d$ be the initial positions of $n + 1$ labeled pointlike particles in $d$-dimensional Euclidean space. In a legal move, a particle currently at $p_i'$ jumps symmetrically over another particle currently at $p_j'$ and lands at $2 p_j' - p_i'$. An initial configuration is *rich* if the set of configurations reachable from it by finite sequences of legal moves is dense in $\mathbb{R}^{d(n+1)}$.

Every definition, observation, lemma, intermediate claim, theorem, and quantitative remark in `arXiv:2507.22471` (including the cited linear-algebraic characterization of reachable configurations from Pach and Tardos, *Amer. Math. Monthly* 131(3), 2024, and the Appendix proof of the dual non-density criterion) is formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2507_22471`, with zero external megatheorems and zero open-conjecture assumptions. Section 5 Remark 2 discusses a non-reversible variant ($c \neq 1$) qualitatively as an open direction and contains no theorem statement.

## Section-to-Module Mapping

| Paper section & labels | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Definitions, `obs1`, Lemma 1.4 `\label3`) & Appendix | `Papers/arxiv_2507_22471/Defs.lean` | `ParticlePoint`, `ParticleConfig`, `jumpMove`, `IsLegalMove`, `IsReachable`, `reachableConfigs`, `IsRich`, `isRich_iff_forall_lt`, `isRich_iff_forall_approx`, `isRich_iff_dense_euclideanSpace`, `isRich_iff_originShift`, `configOfMatrix`, `matrixOfConfig`, `generatedAddSubgroup`, `lt_cols_of_dense_generatedAddSubgroup`, `not_dense_generatedAddSubgroup_iff` |
| Section 4 (Elementary involutions, `def3`, Lemma 4.2 `altalanos`) | `Papers/arxiv_2507_22471/Defs.lean` | `elemMatrixFirst`, `elemMatrixSecond`, `IsElemMatrix`, `IsAdmissibleMatrix`, `admissibleSubgroup`, `isStationaryReachable_iff_exists_admissible`, `isReachable_configOfMatrix_iff` |
| Section 1 (Step/good definitions) & Section 2 (`sec3`, Lemma 2.1 `\label1`, Lemma 2.2 `gen`) | `Papers/arxiv_2507_22471/StepMatrices.lean` | `stepMatrix`, `IsStepMatrix`, `goodSubgroup`, `IsGoodMatrix`, `intVecGcd`, `IsPrimitiveIntVec`, `exists_stepMatrix_norm_lt`, `exists_goodMatrix_entries_gcd`, `isGoodMatrix_iff`, `exists_goodMatrix_below_diag_zero`, `blockLowerExtend` |
| Section 1 (`fo`) & Section 3 (`sec4`, `claim1`–`claim6`, Theorem 1.6 `fo`) | `Papers/arxiv_2507_22471/MatrixDensity.lean` | `goodMatrixOrbit`, `exists_primitive_mod4_norm_lt`, `exists_goodMatrix_mulVec_single_last`, `exists_orthogonal_mulVec_last`, `dense_generatedAddSubgroup_submatrix`, `dense_goodMatrixOrbit_submatrix`, `isGoodMatrix_mul_blockLowerExtend`, `exists_goodMatrix_approx_zero_last_col`, `dense_generatedAddSubgroup_iff_dense_goodMatrixOrbit` |
| Section 4 (`sec5`, `matrix`, Lemma 4.3 `obs2`, Theorem 1.2 `\label2`), Abstract & Section 5 (`sec6`, Remark 1) | `Papers/arxiv_2507_22471/MainTheorems.lean` | `transvection_neg_two_eq_mul_elemMatrix`, `transvection_two_eq_mul_elemMatrix`, `IsGoodMatrix.isAdmissibleMatrix`, `isAdmissibleMatrix_iff`, `relIndex_goodGLSubgroup_admissibleSubgroup`, `isRich_configOfMatrix_iff_dense`, `differenceSubgroup`, `isRich_iff_dense_differenceSubgroup`, `forall_approx_reachable_iff_dense_differenceSubgroup`, `isRich_irrationalTripleConfig`, `not_isRich_configOfMatrix_integerPairMatrix` |
| Paper umbrella | `Papers/arxiv_2507_22471.lean` | Re-exports `Defs`, `StepMatrices`, `MatrixDensity`, and `MainTheorems` |
