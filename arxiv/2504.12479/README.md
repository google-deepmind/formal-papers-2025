# Perturbations vs. Deformations (`arXiv:2504.12479v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maksim Gritskov (Maxim Gritskov) and Andrey Losev,
*Perturbations vs. Deformations* (`arXiv:2504.12479v1`).

## Formalization Notes

This document records three minor statement discrepancies in the compiled source
`main.tex` (`arXiv:2504.12479v1`) encountered during formalization,
together with their formal counterexamples and the adjusted formulations proved in Lean 4 under
standard Lean axioms.

1. **Section 3.2, Definition 6 (`main.tex` lines 230–232) — Tangent space to an $R$-figure.**
   Definition 6 defines the tangent space to an $R$-figure $p : P(Y) \to_{\mathbb{K}} R$ on $Y$ as
   the $R$-module of morphisms $q : P(Y) \to_{\mathbb{K}} R \otimes \mathbb{K}[\delta]/(\delta^2)$
   mapping $\mathrm{Ker}(p)$ into the ideal $(\delta)$. When $R = \mathbb{K}$ (or more generally
   whenever $\mathbb{K} \to R$ is surjective; see `mem_tangentToFigure_iff_maps_ker` and
   `mem_tangentToFigure_iff_maps_ker_of_surjective` in `GammaStructure.lean`), mapping
   $\mathrm{Ker}(p)$ into $(\delta)$ is equivalent to the functor-of-points lift condition
   $\mathrm{fst} \circ q = p$. Over general $\mathbb{K}$-algebras $R$, however—including the
   projection figure $\pi: \mathrm{Pert}_{n,k+1}(\mu) \twoheadrightarrow
   \mathrm{Pert}_{n,k}(\lambda)$ studied immediately afterwards (`main.tex` line 242)—the kernel
   condition alone does not enforce $\mathrm{fst} \circ q = p$ or carry an $R$-module structure:
   for $n = 1, k = 1$ over $\mathbb{R}$, the $\mathbb{R}$-algebra homomorphism
   $q : \mathrm{Pert}_{1,2}(\mu) \to_{\mathbb{R}} \mathrm{Pert}_{1,1}(\lambda)[\delta]/(\delta^2)$
   given by $q(\mu^0) = 2\lambda^0$ maps $\mathrm{Ker}(\pi) = ((\mu^0)^2)$ to $0 \in (\delta)$ and
   even preserves the basepoint augmentation $(\mathrm{aug} \circ \mathrm{fst}) \circ q =
   \mathrm{aug}$, yet satisfies $\mathrm{fst}(q(\mu^0)) = 2\lambda^0 \ne \pi(\mu^0)$
   (`exists_maps_ker_ne_of_proj_surjective` in `GammaStructure.lean`). Formalizing
   `TangentToFigure` via the lift condition $\mathrm{fst} \circ q = p$ recovers the $R$-module
   structure and the free $\mathrm{Pert}_{n,k}(\lambda)$-basis $(f_\alpha)$ of $T_\pi$ used in
   eq. (244).

2. **Appendix A, eq. (303) (`main.tex` line 303) — Degree-$0$ summand in the grading of
   $\mathrm{Def}_{n,k}(\epsilon)$.**
   In the proof of the second statement of Appendix A (`main.tex` lines 294–339), eq. (303) writes
   $\mathrm{Def}_{n,k}(\epsilon) = \bigoplus_{m=1}^k \mathrm{Def}_{n,k}^{(m)}(\epsilon)$, indexing
   the direct sum from $m = 1$ rather than $m = 0$. Over any nontrivial commutative ring $K$ (in
   particular $\mathbb{R}$ and $\mathbb{C}$), every element of
   $\bigoplus_{m=1}^k \mathrm{Def}_{n,k}^{(m)}(\epsilon)$ has zero constant coefficient, so the
   multiplicative identity $1 \in \mathrm{Def}_{n,k}(\epsilon)$ does not belong to the sum over
   $1 \le m \le k$ (`DefRing.one_notMem_iSup_Icc_gradeSubmodule` in
   `DeformationRecurrence.lean`). In `PertDefRings.lean`, `DefRing.instGradeDecomposition` indexes
   the homogeneous submodules over $m \in \mathbb{N}$ (supported on $0 \le m \le k$), including the
   scalar summand $m = 0$.

3. **Appendix B, Theorem (`main.tex` lines 370–380; cf. `\label{exp}` at line 373), eqs. (378) and
   (390) (`main.tex` lines 378 and 390) — Summation index $\sum_{B=1}^M$ in the single-hypersurface
   tangent recurrence.**
   Throughout Appendix B (`main.tex` lines 359–397), the recurrence is stated for a single
   polynomial equation $F = 0$ with normalized gradient square
   $\langle \partial F(x_\star), \partial F(x_\star) \rangle = 1$, but eqs. (378) and (390) retain
   an outer sum $\sum_{B=1}^M$ over $M$ equations in front of the unindexed ratio
   $\frac{\partial^2 F(r)(s, t_\alpha)}{\langle \partial F(r), \partial F(r) \rangle} \partial F(r)$.
   When $M = 1$ this sum reduces to a single copy; when $M \ge 2$, repeating the unindexed term $M$
   times multiplies the normal correction by $M$ and breaks tangency. Concretely, over any
   characteristic-zero commutative ring $K$ (in particular $\mathbb{K} \in \{\mathbb{R},
   \mathbb{C}\}$), for $M = 2$ smooth equations $F_0(x_0, x_1, x_2) = x_0$ and
   $F_1(x_0, x_1, x_2) = x_1 - x_2^2$ on $K^3$ with orthonormal gradients at $x_\star = (0, 0, 0)$,
   first-order solution $p = (0, 0, \epsilon_1^0)$ solving both $F_0(p) = 0$ and $F_1(p) = 0$, and
   tangent vector $s = (0, 0, 1) \in T_{x_\star} X_{F_0} \cap T_{x_\star} X_{F_1}$, the
   single-copy formula remains tangent to both $F_0$ and $F_1$, whereas the literal $M = 2$ sum
   produces $q_{\mathrm{literal}}$ with $\langle q_{\mathrm{literal}}, \partial F_1(p) \rangle \ne 0$
   (`literal_appendixB_sum_fails_for_two_equations` in `DeformationRecurrence.lean`). In
   `DeformationRecurrence.lean`, `recurrenceTangent` uses the single-copy projection term (matching
   eqs. (378) and (390) for $M = 1$), for which both soundness
   (`recurrenceTangent_mem_tangentSubmoduleAlg`) and completeness
   (`exists_recurrenceTangent_eq_of_mem_tangentSubmoduleAlg`) hold.

## Source & Attribution

- **Title**: *Perturbations vs deformations* (*Perturbations vs. Deformations*)
- **Author(s)**: Maksim Gritskov, Andrey Losev
- **Copyright**: Copyright © 2025 Maksim Gritskov, Andrey Losev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12479 (`arXiv:2504.12479v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, construction, remark, statement, theorem, and explicit worked
calculation in the compiled preprint (`arXiv:2504.12479v1`, Sections 2–3 and Appendices A–B;
Section 1 and Section 4 are narrative motivation and discussion) is formalized in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems
and no conditional conjecture hypotheses. While the preprint states its results over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, algebraic constructions are formalized over general
universe-polymorphic commutative rings and commutative $\mathbb{Q}$-algebras (and over general
nontrivially normed fields for $t$-derivative operators in Section 3), with concrete witnesses over
$\mathbb{R}$ and $\mathbb{Q}$. Minor source-statement adjustments and their accompanying
counterexamples are documented in `## Formalization Notes`.

## Module Overview

Root umbrella: `Papers/arxiv_2504_12479.lean` (`namespace Papers.arxiv_2504_12479`).

- `Papers/arxiv_2504_12479/PertDefRings.lean`: Perturbative algebra $\mathrm{Pert}_{n,k}(\lambda)$
  and deformational algebra $\mathrm{Def}_{n,k}(\epsilon)$ as quotients of `MvPolynomial`, local
  ring structures, formal power series truncation $\mathbb{K}[[\lambda]] \twoheadrightarrow
  \mathrm{Pert}_{n,k}(\lambda)$, inductive chains and tensor-power isomorphism
  $\mathrm{Def}_{n,k}(\epsilon) \simeq \mathrm{Def}_{n,1}(\epsilon)^{\otimes k}$, homogeneous
  grading, $\mathrm{S}_k$-action, injective symmetrization embedding $\mathcal{I}_{\mathrm{S}}$,
  and invariant-subring isomorphism $\mathrm{Pert}_{n,k}(\lambda) \simeq
  \mathrm{Inv}_{\mathrm{S}_k}(\mathrm{Def}_{n,k}(\epsilon))$ (Section 2.1, Appendix A, Appendix B).
- `Papers/arxiv_2504_12479/ChartsAndTangent.lean`: Coordinate rings, pointed schemes over
  $\mathrm{Spec}(K)$ (`AlgebraicGeometry.Scheme`), perturbative and deformational charts, iterated
  $n$-fold tangent equivalences, Theorem 2.1 identifying perturbative charts with
  $\mathrm{S}_k$-invariant deformational charts (affine, general scheme via affine open
  neighborhoods, unpointed, and explicit polynomial-solution forms), and a non-vacuous smooth
  unit-circle witness over $\mathbb{R}$ (Section 2.1, Appendix A).
- `Papers/arxiv_2504_12479/BetaField.lean`: Augmentation-preserving endomorphisms of
  $\mathrm{Pert}_{n,k}(\lambda)$ and completeness of symmetric-coefficient expansions, coordinate
  differentiation at $t = 0$, the $g_0$-derivation Leibniz law, the perturbative $\beta_g$-field
  derivation, chart transfer of variety endomorphisms, and invariant-subvariety obstructions
  (Section 3.1).
- `Papers/arxiv_2504_12479/GammaStructure.lean`: Functor-of-points $R$-figures, the $R$-module
  $T_p$ of tangent vectors to an $R$-figure (lifts into `DualNumber R`) and its isomorphism with
  $p$-derivations, contravariant pullback endomorphisms $g^*$, and the $\gamma_g$-structure
  operator (Section 3.2, Definitions 5–7).
- `Papers/arxiv_2504_12479/BetaGammaRelation.lean`: Degree-$(k+1)$ endomorphisms $g_t$ of
  $\mathrm{Pert}_{n,k+1}(\mu)$ preserving the canonical projection
  $\pi : \mathrm{Pert}_{n,k+1}(\mu) \twoheadrightarrow \mathrm{Pert}_{n,k}(\lambda)$, the free
  $\mathrm{Pert}_{n,k}(\lambda)$-basis $(f_\alpha)$ of $T_\pi$, the Section 3.2 formulas for
  $\gamma_g(f_\alpha)$ and $\beta_g(\mu^\alpha)$, the universal relation
  $\gamma_g(f_\alpha) = \sum_\beta \pi(\partial_\alpha \beta_g(\mu^\beta)) f_\beta$, and a
  non-vacuous $\mathbb{R}$-witness (`exists_nontrivial_beta_gamma_witness`, Section 3.2).
- `Papers/arxiv_2504_12479/PolyTaylor.lean`: Coordinate dot product, formal polynomial gradient,
  Hessian bilinear form, third-derivative trilinear form, formal tangent submodule, and exact
  cubic Taylor expansions over nilpotent extensions (Section 2.2, Notations 2–3).
- `Papers/arxiv_2504_12479/CubicDeformationalCharts.lean`: Explicit basis decomposition of
  $\mathrm{Def}_{n,3}(\epsilon)$ and soundness and completeness of the third-order deformational
  chart ansatz $p(\epsilon_1, \epsilon_2, \epsilon_3)$ for $F = 0$ (Section 2.2).
- `Papers/arxiv_2504_12479/CubicSymmetrization.lean`: Third-order perturbative chart ansätze,
  Statement 2.1 symmetrization identities in $\mathrm{Def}_{n,3}(\epsilon)$, realization of
  symmetric deformational charts as $\mathcal{I}_{\mathrm{S}}$-images of perturbative charts, and
  soundness over $\mathrm{Pert}_{n,3}(\lambda)$ (Section 2.2).
- `Papers/arxiv_2504_12479/CubicChartClassification.lean`: $\mathrm{S}_3$-invariance classification
  of third-order deformational charts, completeness of the third-order perturbative chart ansatz,
  and a smooth $2$-sphere quadric benchmark $S^2 \subset \mathbb{Q}^3$ (Section 2.2).
- `Papers/arxiv_2504_12479/DeformationRecurrence.lean`: Solution lifting along
  $\mathrm{Def}_{n,k}(\epsilon) \hookrightarrow \mathrm{Def}_{n,k+1}(\epsilon)$ versus non-lifting
  over $\mathrm{Pert}_{n,k}(\lambda)$, stepwise and telescopic decompositions in
  $\mathrm{Def}_{n,k}(\epsilon)$, recurrence equations for $F(p) = 0$, invertibility of
  $\langle \partial F(r), \partial F(r) \rangle$, and soundness and completeness of the Appendix B
  tangent-space recurrence theorem (Appendix B).
