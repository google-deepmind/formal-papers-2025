# On Exact Diagrams and Strict Morphisms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dinamérico P. Pombo Jr., *"On exact diagrams and strict morphisms"* (`arXiv:2506.16585v1`, math.FA, submitted 2025-06-19, updated 2025-06-23).

## Formalization Notes

All compiled statements in Dinamérico P. Pombo Jr., *"On exact diagrams and strict morphisms"* (`arXiv:2506.16585v1`, submitted 2025-06-19, updated 2025-06-23, `Article-Dinamerico.tex`) formalize cleanly, with one statement discrepancy in Section 3 (Example 3.5).

### 1. Statement Discrepancy in Section 3, Example 3.5 (`E' = Hom(E, 𝕜)` for `𝕜 = ℂ`)

- **Source location**: `arXiv:2506.16585v1` (submitted 2025-06-19, updated 2025-06-23), `Article-Dinamerico.tex`, Section 3, Example 3.5 (lines 601–605), together with the convention in Section 2, line 222 ("morphism will mean continuous group homomorphism" and $\mathrm{Hom}(A, B)$).
- **Note**: Example 3.5 lets $E$ be an arbitrary Hausdorff locally convex space over $\mathbb{K}$ ($\mathbb{R}$ or $\mathbb{C}$), writes $E'$ for its topological dual, and asserts that *"a straightforward argument shows that $E' = \mathrm{Hom}(E, \mathbb{K})$"*.
  - Over $\mathbb{K} = \mathbb{R}$, this holds: every continuous additive group homomorphism $E \to \mathbb{R}$ is $\mathbb{R}$-linear by density of $\mathbb{Q}$ in $\mathbb{R}$.
  - Over $\mathbb{K} = \mathbb{C}$, continuity and additivity only guarantee $\mathbb{R}$-linearity, not $\mathbb{C}$-linearity. For example, on the Hausdorff locally convex $\mathbb{C}$-vector space $E = \mathbb{C}$, complex conjugation $z \mapsto \overline{z}$ is a continuous additive group homomorphism in $\mathrm{Hom}(\mathbb{C}, \mathbb{C})$, yet fails $\mathbb{C}$-linearity since $\overline{i \cdot 1} = -i \neq i = i \cdot \overline{1}$, and therefore does not belong to $\mathbb{C}'$.
- **Compiling Lean counterexample**: `Papers.arxiv_2506_16585.complexConj_not_mem_range_strongDual` and `Papers.arxiv_2506_16585.complexConj_counterexample_witness` in [`LocallyConvexExample.lean`](Papers/arxiv_2506_16585/LocallyConvexExample.lean) (and bundled in `Papers.arxiv_2506_16585.example35_complex_prod_witness`) prove under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on `E = ℂ` (satisfying `[T2Space ℂ]`, `[IsTopologicalAddGroup ℂ]`, `[ContinuousSMul ℂ ℂ]`, `[LocallyConvexSpace ℝ ℂ]`) that `Complex.conjCLE : ℂ →ₜ+ ℂ` is not in the range of `strongDualToContinuousAddMonoidHom ℂ ℂ : StrongDual ℂ ℂ →+ (ℂ →ₜ+ ℂ)`.
- **Amended statements formalized in [`LocallyConvexExample.lean`](Papers/arxiv_2506_16585/LocallyConvexExample.lean)**:
  - Over $\mathbb{R}$: `Papers.arxiv_2506_16585.strongDualRealEquivContinuousAddMonoidHom` and `Papers.arxiv_2506_16585.surjective_toContinuousAddMonoidHom_real` establish the additive isomorphism `StrongDual ℝ E ≃+ (E →ₜ+ ℝ)`.
  - Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`): `Papers.arxiv_2506_16585.mem_range_toContinuousAddMonoidHom_iff` characterizes the image of `StrongDual 𝕜 E` inside `E →ₜ+ 𝕜` as the `𝕜`-homogeneous continuous additive homomorphisms (`∀ c x, φ (c • x) = c * φ x`).
  - All remaining conclusions of Example 3.5 — that $E/M$ is a Hausdorff locally convex space (`t2Space_quotient_of_isClosed`, `locallyConvexSpace_quotient`), $\pi$ is a strict morphism (`isStrictMap_mkQL`), the transposed dual sequence $0 \to (E/M)' \xrightarrow{\pi^t} E' \xrightarrow{i^t} M'$ is exact via Theorem 3.4 (`injective_precomp_mkQL`, `exact_precomp_mkQL_subtypeL`, since the continuous additive lift $(E/M) \to \mathbb{K}$ inherits $\mathbb{K}$-linearity from $\varphi \in E'$ and surjectivity of $\pi$), $\ker(i^t) = M^\perp$ (`ker_precomp_subtypeL_eq_strongDualOrthogonal`), and $\pi^t$ induces a weak* locally convex space isomorphism $(E/M)' \cong M^\perp$ (`weakDualQuotientEquivOrthogonal`) — hold as stated for both $\mathbb{R}$ and $\mathbb{C}$.

## Source & Attribution

- **Title**: On exact diagrams and strict morphisms
- **Author**: Dinamérico P. Pombo Jr.
- **Copyright**: Copyright © 2025 Dinamérico P. Pombo Jr. (retained under CC BY 4.0)
- **Source**: [arXiv:2506.16585v1](https://arxiv.org/abs/2506.16585v1) (`arXiv:2506.16585v1`, submitted 2025-06-19, updated 2025-06-23; source staged in `Article-Dinamerico.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 formalization modules (`Papers/arxiv_2506_16585.lean` and `Papers/arxiv_2506_16585/*.lean`), and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint (translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4, with one scalar-field scope refinement in Example 3.5 documented in [Formalization Notes](#formalization-notes)). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Foundations

- Every compiled definition, theorem, corollary, counterexample, and example in `Article-Dinamerico.tex` (lines 132–778) is formalized inside `namespace Papers.arxiv_2506_16585` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.
- Banach's 1931 open mapping theorem for separable completely metrizable topological groups (cited as `[Banach]` in Corollaries 3.2 and 3.6) is proved from first principles via the Mazurkiewicz–Sierpiński $G_\delta$ theorem, Baire category, and closedness of completely metrizable subgroups in [`PaperLib.Topology.Algebra.Group.OpenMapping`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Algebra/Group/OpenMapping.lean).
- One statement discrepancy in Section 3 (Example 3.5, lines 604–605) concerning `E' = Hom(E, 𝕜)` for `𝕜 = ℂ` is documented in [Formalization Notes](#formalization-notes), along with a compiling counterexample on `ℂ` and the amended formulation covering both `ℝ` and `ℂ`.

## Module & Source Mapping

| Paper Item | Source Location | Lean Module & Key Declarations (`Papers.arxiv_2506_16585.*`) |
|:--- |:--- |:--- |
| Exact diagrams of sets | Section 2 (lines 238–255) | [`Defs.lean`](Papers/arxiv_2506_16585/Defs.lean): `IsDiagramExact`, `isDiagramExact_iff_bijective`, `IsDiagramExact.iff_of_equiv` |
| `u*`/`u_*`, strictness characterizations, abelian Hom exactness | Section 2 (lines 206–269) | [`Preliminaries.lean`](Papers/arxiv_2506_16585/Preliminaries.lean): `AbstractMulHom.{postcomp, precomp, postcompHom, precompHom}`, `ContinuousMulHom.{postcomp, precomp, isStrictMap_iff_isHomeomorph_quotientKerEquivRange, isStrictMap_iff_exists_continuousMulEquiv_range, isStrictMap_iff_isOpenMap_rangeRestrict, isDiagramExact_postcomp_iff_mulExact, isDiagramExact_precomp_iff_mulExact}` |
| Indiscrete (`G_i`) & discrete (`G_d`) topological wrappers | Section 3 (lines 451–462, 684–695) | [`Defs.lean`](Papers/arxiv_2506_16585/Defs.lean) & [`TopologyWrappers.lean`](Papers/arxiv_2506_16585/TopologyWrappers.lean): `WithIndiscrete`, `WithDiscrete`, `homWithIndiscreteEquiv`, `withDiscreteHomEquiv`, `isStrictMap_withIndiscreteMap`, `isStrictMap_withDiscreteMap` |
| Counterexample 1 (strictness of `u` essential) | Section 3 (lines 277–303) | [`TopologyWrappers.lean`](Papers/arxiv_2506_16585/TopologyWrappers.lean): `counterexample1_strict_essential` |
| Counterexample 2 (strictness of `v` essential) | Section 3 (lines 490–507) | [`TopologyWrappers.lean`](Papers/arxiv_2506_16585/TopologyWrappers.lean): `counterexample2_strict_essential` |
| Banach's Open Mapping Theorem (1931) for topological groups | Section 3 (lines 421–423, 655–656) | [`OpenMapping.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Algebra/Group/OpenMapping.lean): `MonoidHom.isOpenMap_of_separable_of_baire`, `ContinuousMonoidHom.isStrictMap_of_surjective_of_separable`, `ContinuousMonoidHom.isStrictMap_of_isClosed_range_of_separable`, `ContinuousMonoidHom.isClosed_range_of_isStrictMap`, `ContinuousMonoidHom.isStrictMap_iff_isClosed_range` |
| Theorem 3.1 (covariant Hom left-exactness) | Section 3, Theorem 3.1 (lines 307–395) | [`LeftExact.lean`](Papers/arxiv_2506_16585/LeftExact.lean): `ContinuousMulHom.{isDiagramExact_postcomp_of_isStrictMap, isDiagramExact_postcomp_iff, isDiagramExact_postcomp_iff', isMulExact_postcompHom_iff}` (and `@[to_additive]` counterparts) |
| Corollary 3.2 (Polish closed-range left-exactness) | Section 3, Corollary 3.2 (lines 397–424) | [`LeftExact.lean`](Papers/arxiv_2506_16585/LeftExact.lean): `ContinuousMulHom.{isDiagramExact_postcomp_of_isClosed_range, isDiagramExact_postcomp_iff_isClosed_range, isDiagramExact_postcomp_iff_isClosed_range'}` |
| Corollary 3.3 (abstract group left-exactness) | Section 3, Corollary 3.3 (lines 429–488) | [`LeftExact.lean`](Papers/arxiv_2506_16585/LeftExact.lean): `AbstractMulHom.{isDiagramExact_postcomp_of_mulExact, isDiagramExact_postcomp_iff, isDiagramExact_postcomp_iff', isMulExact_postcompHom_iff}` |
| Theorem 3.4 (contravariant Hom right-exactness) | Section 3, Theorem 3.4 (lines 508–599) | [`RightExact.lean`](Papers/arxiv_2506_16585/RightExact.lean): `ContinuousMulHom.{isDiagramExact_precomp_of_isStrictMap, isDiagramExact_precomp_iff', isDiagramExact_precomp_iff, isMulExact_precompHom_iff}` (and `@[to_additive]` counterparts) |
| Example 3.5 (duals of closed-subspace quotients of locally convex spaces) | Section 3, Example 3.5 (lines 601–628) | [`LocallyConvexExample.lean`](Papers/arxiv_2506_16585/LocallyConvexExample.lean): `strongDualRealEquivContinuousAddMonoidHom`, `complexConj_not_mem_range_strongDual`, `complexConj_counterexample_witness`, `t2Space_quotient_of_isClosed`, `locallyConvexSpace_quotient`, `isStrictMap_mkQL`, `exact_precomp_mkQL_subtypeL`, `strongDualQuotientEquivOrthogonal`, `weakDualQuotientEquivOrthogonal` |
| Corollary 3.6 (Polish surjective right-exactness) | Section 3, Corollary 3.6 (lines 630–657) | [`RightExact.lean`](Papers/arxiv_2506_16585/RightExact.lean): `ContinuousMulHom.{isDiagramExact_precomp_of_separable_completelyMetrizable, isDiagramExact_precomp_iff_of_separable_completelyMetrizable', isDiagramExact_precomp_iff_of_separable_completelyMetrizable}` |
| Corollary 3.7 (abstract group right-exactness) | Section 3, Corollary 3.7 (lines 659–722) | [`RightExact.lean`](Papers/arxiv_2506_16585/RightExact.lean): `AbstractMulHom.{isDiagramExact_precomp_of_mulExact, isDiagramExact_precomp_iff', isDiagramExact_precomp_iff, isMulExact_precompHom_iff}` |
| Intended-domain non-vacuity witnesses | Section 3 | [`LeftExact.lean`](Papers/arxiv_2506_16585/LeftExact.lean) (`real_inr_fst_leftExact_witness`, `alternatingGroup_perm_sign_leftExact_witness`), [`RightExact.lean`](Papers/arxiv_2506_16585/RightExact.lean) (`rightExact_realProd_witness`, `rightExact_alternatingPerm_witness`), [`LocallyConvexExample.lean`](Papers/arxiv_2506_16585/LocallyConvexExample.lean) (`example35_real_prod_witness`, `example35_complex_prod_witness`) |

## Verification

```bash
lake build --no-ansi -q PaperLib.Topology.Algebra.Group.OpenMapping Papers.arxiv_2506_16585
lake exe runLinter --no-build PaperLib.Topology.Algebra.Group.OpenMapping Papers.arxiv_2506_16585
lake env .lake/build/bin/module-system PaperLib.Topology.Algebra.Group.OpenMapping Papers.arxiv_2506_16585
```
