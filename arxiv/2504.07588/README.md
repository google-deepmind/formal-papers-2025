# Jordan Decomposition for WBV-functions in Ordered Normed Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amit Kumar, *Jordan Decomposition for WBV-functions in Ordered Normed Spaces* (`arXiv:2504.07588`).

## Formalization Notes

Source: Amit Kumar, *Jordan Decomposition for WBV-functions in Ordered Normed Spaces*, `arXiv:2504.07588` (`main.tex`).

### 1. Norm-Closedness of Extensible Cones (Section 4, Remark 4.2)

- **Compiled location**: `main.tex`, lines 378–380 (Remark 4.2).
- **Statement in source**: Remark 4.2 states that every extensible cone $\mathbb{X}^+$ in a normed space $(\mathbb{X}, \|\cdot\|)$ is norm-closed, arguing that for a sequence $\{x_n\} \subseteq \mathbb{X}^+$ converging to $y \in \mathbb{X}$, the inequality $x^*(x_n) \ge \alpha \|x_n\|$ passes to the limit to give $x^*(y) \ge \alpha \|y\|$, and concluding $y \in \mathbb{X}^+$.
- **Note**: By Theorem 4.3, a cone $\mathbb{X}^+$ is extensible if and only if it is contained in a functional-level cone $K_{x^*, \alpha} = \{x \in \mathbb{X} : x^*(x) \ge \alpha \|x\|\}$ for some $x^* \in \mathbb{X}^*$ and $\alpha > 0$. While $K_{x^*, \alpha}$ itself is norm-closed, an arbitrary subcone $\mathbb{X}^+ \subseteq K_{x^*, \alpha}$ need not be norm-closed (the limit $y$ lies in $K_{x^*, \alpha}$ and in $\overline{\mathbb{X}^+}$, not necessarily in $\mathbb{X}^+$).
- **Counterexample (`ExtensibleCones.lean`)**: In $\mathbb{X} = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), let
  $$\mathbb{X}^+ = \{0\} \cup \{(x_0, x_1) \in \mathbb{R}^2 : 2|x_1| < x_0\}$$
  (`counterexampleCone`). Taking $\mathbb{X}_+ = \{(x_0, x_1) \in \mathbb{R}^2 : |x_1| \le x_0\}$ and $\alpha = \frac{1}{8}$ gives $B(x, \alpha \|x\|) \subseteq \mathbb{X}_+$ for all $x \in \mathbb{X}^+$, so $\mathbb{X}^+$ is extensible (`isExtensibleCone_counterexampleCone`). However, the sequence $x_n = (2 + \frac{1}{n+1}, 1) \in \mathbb{X}^+$ converges in norm to $(2, 1) \notin \mathbb{X}^+$, so $\mathbb{X}^+$ is not norm-closed (`not_isClosed_counterexampleCone`).
- **Adjusted formulations (`ExtensibleCones.lean`)**:
  1. The norm-closure $\overline{\mathbb{X}^+}$ of any extensible cone $\mathbb{X}^+$ is again an extensible cone (`IsExtensibleCone.closure`).
  2. Every functional-level cone $\{x \in \mathbb{X} : \alpha \|x\| \le x^*(x)\}$ (in particular, the induced cone $\mathbb{X}_{x_0}^+$ of Proposition 4.4) is norm-closed (`isClosed_functionalCone`, `isClosed_inducedExtensibleCone`).

## Source & Attribution

- **Title**: *Jordan Decomposition for WBV-functions in Ordered Normed Spaces*
- **Author(s)**: Amit Kumar
- **Copyright**: Copyright © 2025 Amit Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07588 (`arXiv:2504.07588v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2504_07588.lean`](Papers/arxiv_2504_07588/): Root umbrella importing all four modules below.
- [`OrderedSpaces.lean`](Papers/arxiv_2504_07588/OrderedSpaces.lean): Section 2 preliminaries—cones (`PointedCone ℝ X`), proper (`Salient`) and generating cones, order intervals, order units, Archimedean cones, order unit spaces, AM-spaces, Karn's absolutely ordered spaces (`AbsolutelyOrderedSpace`), properness of the positive cone (`AbsolutelyOrderedSpace.isProperCone`, Remark 2.2), the four-way vector-lattice characterization (`AbsolutelyOrderedSpace.tfae_isLUB_aosSup`, Theorem 2.3), orthogonalities (`Orthogonal`, `InfOrthogonal`, `AbsInfOrthogonal`) and uniqueness of orthogonal decomposition (`eq_aosPosPart_and_eq_aosNegPart_of_orthogonal`, Definition 2.4), vector lattice identities and Birkhoff's inequalities (Theorem 2.5), canonical embedding of vector lattices into absolutely ordered spaces (`AbsolutelyOrderedSpace.ofVectorLattice`), and absolute order unit spaces with order projections (`AbsoluteOrderUnitSpace`, Definition 2.6).
- [`StrongRelation.lean`](Papers/arxiv_2504_07588/StrongRelation.lean): Section 3 strong relation $x \sim_{x_0} y$ (`StrongRel`, Definition 3.1), translation invariance (Remark 3.2), equivalence relation property in vector lattices (`strongRel_equivalence`, Proposition 3.3), scalar multiplication invariance (`StrongRel.smul`, `StrongRel.smul_base`, `StrongRel.smul_smul_base`, Proposition 3.4), additivity in vector lattices (`StrongRel.add`, `StrongRel.sub`, Lemma 3.5), positive/negative part and join/meet equivalences (`tfae_strongRel`, Proposition 3.6), modulus/lattice identities (Proposition 3.7(1)–(5)), self-relatedness characterization of zero (`eq_zero_iff_strongRel_self`, Corollary 3.8), and order projection characterization in absolute order unit spaces (`tfae_isOrderProjection`, Corollary 3.9).
- [`WeakRelation.lean`](Papers/arxiv_2504_07588/WeakRelation.lean): Functions of weakly bounded variation on cone order intervals (`IsWBVOnOrderInterval`) and real closed intervals (`IsWBV`, Definition 2.7), weak relation $f_1 \sim_{x^*} f_2$ (`WeakRel`, Definition 3.10), five-way characterization via self-orthogonality in $\mathbb{R}$, range, span, and closed span (`weakRel_tfae`, Proposition 3.11), Hahn–Banach properness characterization (`exists_weakRel_iff_closure_span_range_sub_ne_univ`, Corollary 3.12), dense-span non-relatedness (`not_weakRel_of_dense_span_range_sub`, Corollary 3.13), separation by all nonzero functionals (`eqOn_Icc_of_forall_weakRel`, Proposition 3.14), and equivalence relation property (`weakRel_equivalence`, Proposition 3.15).
- [`ExtensibleCones.lean`](Papers/arxiv_2504_07588/ExtensibleCones.lean): Section 4 extensible cones (`IsExtensibleCone`, Definition 4.1), counterexample and adjusted formulations for Remark 4.2 (`counterexampleCone`, `IsExtensibleCone.closure`, `isClosed_functionalCone`), dual functional characterization (`isExtensibleCone_iff`, Theorem 4.3), Hahn–Banach construction of an extensible cone containing a nonzero vector (`inducedFunctional`, `inducedExtensibleCone`, `exists_extensibleCone_mem`, Proposition 4.4), ray-cone closedness and norm monotonicity at $\alpha = \|x_0\|$ (`rayCone`, `norm_le_of_coneLe_inducedExtensibleCone`, Corollary 4.5), weak-type Jordan decomposition for WBV-functions (`jordan_decomposition_wbv`, Theorem 4.6), scalarization of cone-monotone functions (`monotoneOn_inducedFunctional_and_inducedWeakRel`, Lemma 4.7; `monotoneOn_inducedFunctional_and_inducedWeakRel_of_norm_eq_one`, Corollary 4.8), and existence of WBV-functions with weakly equivalent monotone decompositions when $\dim \mathbb{X} > 1$ (`exists_isWBV_weakRel_of_one_lt_rank`, Theorem 4.9).
- `## Formalization Notes`: Formalization notes on Remark 4.2 in `main.tex`.
