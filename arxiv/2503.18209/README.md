# Hyers-Ulam Stability of Homomorphisms and *-Homomorphisms on Hilbert C*-Modules

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sajjad Khan and Choonkil Park, *Hyers-Ulam stability of homomorphisms and *-homomorphisms on Hilbert C*-modules*.

## Formalization Notes

None.

All compiled definitions, theorems, and corollaries in Sections 1–3 of `main.tex` (`arXiv:2503.18209v1`) are mathematically sound as stated and are formalized without statement modifications.

### Minor Proof-Exposition Notes

The following typographical details appear solely in intermediate proof prose and do not affect any theorem or corollary statement:

- **Section 2, proof of Corollary 2.3 (`p = 0` endpoint, lines 282–298)**: Setting $\varphi(x, y, z) = \theta(\|x\|^p + \|y\|^p + \|z\|^p)$ at $p = 0$ with $0^0 = 1$ yields $\varphi(x, y, 0) = 3\theta$ rather than $2\theta$, whereas the stated inequality $\|f(x) - H(x)\| \le \frac{2\theta}{2 - 2^p}\|x\|^p = 2\theta$ still holds for $p = 0$ because taking the constant gauge $\varphi_0 \equiv 1$ gives $\|2^{-1} f(2x) - f(x)\| \le \theta$ and fixed-point bound $\frac{1}{1 - 1/2}\theta = 2\theta$. The formalization handles $p = 0$ separately in `exists_hom_rassias_lt_one` (`HomStability.lean`) so the stated theorem holds uniformly for all $p \in [0, 1)$. (The same remark applies to Corollary 3.2 in Section 3.)
- **Section 2, proof of Theorem 2.4 (`\label{theorem 2}`, line 319)**: The display reads $\|f(2x) - 2 f(x/2)\| \le \varphi(x/2, x/2, 0)$ where the first term is a typographical slip for $f(x)$ (as used immediately after to conclude $d(f, Jf) \le L / 8$).
- **Section 3, proof of Theorem 3.1 (`\label{theorem 3}`, lines 405 and 414)**: The third argument $2^z$ on line 405 is a typographical slip for $2^n z$, and the equation references `(2.15)` and `(2.17)` on lines 414 and 456 correspond to the Section 3 dyadic limit `(3.3)` and the Section 2 gauge convergence `(2.8)`, respectively.

## Source & Attribution

- **Title**: *Hyers-Ulam stability of homomorphisms and *-homomorphisms on Hilbert C*-modules*
- **Author(s)**: Sajjad Khan, Choonkil Park
- **Copyright**: Copyright © 2025 Sajjad Khan, Choonkil Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.18209 (`arXiv:2503.18209v1`); arXiv math.OA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, examples, lemmas, theorems, and corollaries of Sections 1–3 of `main.tex` (`arXiv:2503.18209v1`) inside `namespace Papers.arxiv_2503_18209`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Key mathematical components and upstream integrations:

- **Left Hilbert `C*`-modules (`Defs.lean`)**: Built on Mathlib's `CStarModule A Ξ` via `CStarAlgebra.leftInner A x y = inner A y x` from `PaperLib.Analysis.CStarAlgebra.Imprimitivity`, matching the paper's convention (complex-linear and left `A`-linear in the first slot, conjugate-symmetric, positive-definite, inducing `‖x‖ = √‖⟨x, x⟩‖`). Formalizes the unbundled and bundled morphism types (`CStarModule.IsHom`, `CStarModule.Hom`, `CStarModule.IsStarHom`, `CStarModule.StarHom`), automatic `*-preservation` on genuine Hilbert `C*`-modules (`CStarModule.isStarHom_iff_isHom`), joint continuity of `⟨x, y⟩ • z` and `⟨x, y⟩* • z`, and concrete non-commutative matrix and Hilbert-space instantiations (`CStarMatrix (Fin 2) (Fin 2) ℂ` and `E →ₗᵢ[ℂ] F`), together with the Diaz–Margolis fixed-point alternative (`ContractingWith.diaz_margolis_alternative` from `PaperLib.Topology.EMetricSpace.DiazMargolis`).
- **Stability of Hilbert `C*`-module homomorphisms (`HomStability.lean`)**: Reuses Park's algebraic circle-homogeneity criterion (`Complex.IsCircleHomogeneous.isLinearMap` in `PaperLib.Analysis.FunctionalEquation.CircleLinear`) and the weighted function-space contraction principle (`WeightedFunctionSpace.exists_scaling_fixedPoint_of_norm_sub_le_real` in `PaperLib.Topology.EMetricSpace.ScalingContraction`) to establish both half-scale (`0 ≤ L < 1`, contraction factor `2 * L` at half arguments) and double-scale (`0 ≤ L < 1`, contraction factor `L / 8` at double arguments) generalized Hyers–Ulam stability, along with Hyers–Ulam–Rassias stability for `0 ≤ p < 1` (including `p = 0`) and `3 < p`.
- **Stability of Hilbert `C*`-module `*-homomorphisms` (`StarHomStability.lean`)**: Extends the half-scale, double-scale, and Hyers–Ulam–Rassias (`0 ≤ p < 1` and `3 < p`) existence, dyadic limit, error-bound, and uniqueness theorems to `CStarModule.IsStarHom` and `CStarModule.StarHom`, verified on the explicit non-linear perturbation `perturbedInlMatrixTwo` over the non-commutative matrix `C*`-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`.

## Section-to-Module Mapping

| Source section / label | Compiled topic | Lean module | Main declarations (`Papers.arxiv_2503_18209.CStarModule`) |
|:--- |:--- |:--- |:--- |
| Section 1 | Left Hilbert `C*`-modules, norm/continuity, homomorphisms, `*-homomorphisms`, fixed-point alternative, concrete witnesses | `Papers/arxiv_2503_18209/Defs.lean` | `norm_eq_sqrt_norm_leftInner_self`, `norm_sq_eq_norm_leftInner_self`, `continuous_leftInner_smul`, `IsHom`, `Hom`, `IsStarHom`, `StarHom`, `isStarHom_iff_isHom`, `inlMatrixTwoStarHom`, `not_isHom_two_smul_id_complex` |
| Section 2 (`\label{c-linear}`, Cor. 2.3, Cor. 2.5) | Circle-homogeneity linearity criterion; half-scale & double-scale stability and Rassias corollaries (`0 ≤ p < 1`, `3 < p`) for homomorphisms | `Papers/arxiv_2503_18209/HomStability.lean` | `exists_hom_of_half_scale`, `halfScaleHom`, `existsUnique_hom_of_half_scale`, `existsUnique_hom_rassias_lt_one`, `exists_hom_of_double_scale`, `doubleScaleHom`, `existsUnique_hom_of_double_scale`, `existsUnique_hom_rassias_gt_three` |
| Section 3 (`\label{theorem 3}`, Cor. 3.2, Cor. 3.4) | Half-scale & double-scale stability and Rassias corollaries (`0 ≤ p < 1`, `3 < p`) for `*-homomorphisms`; matrix witnesses | `Papers/arxiv_2503_18209/StarHomStability.lean` | `halfScaleStarHom`, `existsUnique_starHom_of_half_scale`, `rassiasLtOneStarHom`, `existsUnique_starHom_rassias_lt_one`, `doubleScaleStarHom`, `existsUnique_starHom_of_double_scale`, `rassiasGtThreeStarHom`, `existsUnique_starHom_rassias_gt_three`, `halfScaleStarHom_perturbedInlMatrixTwo_eq` |
| Reusable dependency | Circle-homogeneous additive mappings are `ℂ`-linear (Park 2005) | `PaperLib/Analysis/FunctionalEquation/CircleLinear.lean` | `Complex.IsCircleHomogeneous`, `Complex.IsCircleHomogeneous.isLinearMap`, `LinearMap.ofAddCircle`, `LinearMap.ofCircleAdd`, `AddMonoidHom.toComplexLinearOfCircle` |
