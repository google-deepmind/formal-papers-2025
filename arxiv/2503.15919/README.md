# Formalization of `arXiv:2503.15919`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Viktor Abramov, *Ternary associator, ternary commutator and ternary Lie algebra at cube roots of unity* (`arXiv:2503.15919v1`, source `abramov.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

All definitions, constructions, lemmas, propositions, and theorems from Sections 1–6 of `abramov.tex` are formalized in `namespace Papers.arxiv_2503_15919`:

- **Sections 1–2 (`Basic.lean`)**: Primitive cube roots of unity $\omega$ (`IsPrimitiveCubeRoot`, `omegaCubeRoot`, Eq. (1)), complex ternary algebras (`TernaryAlgebra`), associativity of the first and second kinds (`IsAssocFirstKind`, `Semiheap`, Eqs. (5)–(6)), ternary $\omega$-associators of the first and second kinds (`ternaryAssocFirst`, `ternaryAssocSecond`, Definition 1), ternary $\omega$-commutator (`ternaryComm`, Definition 2, Eq. (10)), cyclic $\omega$-skew-symmetry identities (Eqs. (13)–(14)), and ternary biunits (`IsAlgebraBiunit`, `ternaryComm_biunit`).
- **Section 3 (`GA15Identity.lean`)**: The 20-element general affine group $\mathrm{GA}(1, 5) = \mathbb{Z}_5 \rtimes \mathbb{Z}_5^\times$ (`ga15Subgroup`), the 20-term polynomial $\Omega(a_1, a_2, a_3, a_4, a_5)$ (`omegaPoly`, Eq. (19)), its cyclic-sum decomposition (`omegaPoly_eq_cyclicSum5`, Eq. (24)), explicit $S_5$ $\omega$-associator decompositions (`omegaPoly_eq_sum_ternaryAssocFirst`, `omegaPoly_eq_sum_ternaryAssocSecond`), and **Theorem 1** (`omegaPoly_eq_zero_of_isAssocFirstKind`, `omegaPoly_eq_zero_of_semiheap`).
- **Section 4 (`TernaryLieAlgebra.lean`)**: Ternary $\omega$-Lie algebras (`TernaryLieAlgebra`, Definition 3), ideals (`TernaryLieIdeal`, Definition 4), simplicity (`IsSimpleTernaryLie`), and structure-constant equations (`structureConstants_cyclic`, `structureConstants_ga15`, Eqs. (26)–(28)).
- **Section 5 (`MatrixRealizations.lean`)**: **Proposition 1** (`betaTernaryMul_semiheap`, `alphaTernaryMul_semiheap`, Eqs. (31)–(32)), rectangular matrix ternary $\omega$-Lie algebras (`rectTernaryLieAlgebra`), the 2-dimensional complex plane realization $\mathfrak{M}_{1,2}$ (`vecCyclicBracket_two_relations`, Eq. (35)), cubic matrix ternary algebras (`cubicBetaTernaryLie`, `cubicGammaTernaryLie`, Eqs. (36)–(37)), and the 2-dimensional traceless cubic matrix subalgebra $\mathfrak{T}_2$ with explicit isomorphism $\mathfrak{T}_2 \simeq \mathfrak{M}_{1,2}$ (`tracelessCubicEquivVecTwo`, Eq. (38)).
- **Section 6 (`TwoDimModels.lean` & `Classification2D.lean`)**: The four-parameter structure-constant model on $\mathbb{C}^2$ (`twoDimBracket`, `twoDimLieAlgebra`, Eqs. (39)–(44)), coordinate reconstruction (`exists_twoDimBracket_equiv`), the $\mathrm{GL}_2(\mathbb{C})$ basis-change representation (`gl2TransformParams_equiv`, Eq. (49)), invariant direct-sum decomposition $\mathbb{C}^4 = \mathcal{W} \oplus \mathcal{V}$ (`isCompl_subspaceW_subspaceV`), simplicity and pairwise non-isomorphism of canonical models I–IV (`modelParamsI`–`modelParamsIV`), restricted 4-type classification on $\mathcal{W} \cup \mathcal{V}$ (`classification_2d_on_W_union_V`), counterexample `modelV_zero_not_equiv_I_II_III_IV` showing that Theorem 2's 4-type table omits mixed cosets in $\mathbb{C}^4 \setminus (\mathcal{W} \cup \mathcal{V})$ (see `## Formalization Notes`), and the complete 5-family classification (`classification_2d_complete`, `modelV_equiv_iff`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2503_15919/Basic.lean` | Sections 1–2 (Defs. 1–2, Eqs. (1)–(17)) | `IsPrimitiveCubeRoot`, `omegaCubeRoot`, `TernaryAlgebra`, `ternaryAssocFirst`, `ternaryAssocSecond`, `ternaryComm`, `ternaryComm_cyclic`, `ternaryComm_biunit` |
| `Papers/arxiv_2503_15919/GA15Identity.lean` | Section 3 (Theorem 1, Eqs. (18)–(25)) | `ga15Subgroup`, `ga15Subgroup_card`, `omegaPoly`, `omegaPoly_eq_cyclicSum5`, `omegaPoly_eq_sum_ternaryAssocFirst`, `omegaPoly_eq_sum_ternaryAssocSecond`, `omegaPoly_eq_zero_of_isAssocFirstKind`, `omegaPoly_eq_zero_of_semiheap` |
| `Papers/arxiv_2503_15919/TernaryLieAlgebra.lean` | Section 4 (Defs. 3–4, Eqs. (26)–(28)) | `TernaryLieAlgebra`, `TernaryCommBracket.toTernaryLieAlgebraOfSemiheap`, `TernaryLieHom`, `TernaryLieEquiv`, `TernaryLieIdeal`, `IsSimpleTernaryLie`, `structureConstants_ga15` |
| `Papers/arxiv_2503_15919/MatrixRealizations.lean` | Section 5 (Prop. 1, Eqs. (29)–(38)) | `betaTernaryMul_semiheap`, `alphaTernaryMul_semiheap`, `rectTernaryLieAlgebra`, `vecCyclicBracket_two_relations`, `cubicBetaTernaryLie`, `cubicGammaTernaryLie`, `tracelessCubicSubmodule`, `tracelessCubicEquivVecTwo` |
| `Papers/arxiv_2503_15919/TwoDimModels.lean` | Section 6 (Eqs. (39)–(49)) | `twoDimStructConst`, `twoDimBracket`, `twoDimBracket_ga15_identity`, `twoDimLieAlgebra`, `exists_twoDimBracket_equiv`, `gl2TransformParams_equiv`, `subspaceW`, `subspaceV`, `isCompl_subspaceW_subspaceV`, `discriminantRatio_gl2TransformParams` |
| `Papers/arxiv_2503_15919/Classification2D.lean` | Section 6 (Theorem 2) | `modelParamsI`–`modelParamsV`, `modelII_isSimple`, `modelIII_not_isSimple`, `modelIV_isSimple`, `modelV_isSimple`, `model_not_equiv_I_II`–`model_not_equiv_III_IV`, `classification_2d_on_W_union_V`, `modelV_zero_not_equiv_I_II_III_IV`, `modelV_equiv_iff`, `classification_2d_complete` |
| `Papers/arxiv_2503_15919.lean` | Umbrella export | Re-exports all modules above |

## Formalization Notes

Reference source: Viktor Abramov, *Ternary associator, ternary commutator and ternary Lie algebra at cube roots of unity* (`arXiv:2503.15919v1`, `abramov.tex`).

### 1. Mixed-Coset Orbits in the Classification of 2-Dimensional Ternary $\omega$-Lie Algebras (Section 6, Theorem 2)

- **Source location**: Section 6, Theorem 2 (`abramov.tex`, lines 615–638; proof lines 757–827).
- **Note**: Under the $\mathrm{GL}_2(\mathbb{C})$ basis-change action on structure-constant vectors $c = (C^1_{121}, C^2_{121}, C^1_{212}, C^2_{212}) \in \mathbb{C}^4$ (`abramov.tex`, Eq. (49), lines 722–754), $\mathbb{C}^4$ decomposes into the direct sum of two $\mathrm{GL}_2(\mathbb{C})$-invariant subspaces $\mathbb{C}^4 = \mathcal{W} \oplus \mathcal{V}$, where $\mathcal{W} = \{c \in \mathbb{C}^4 : C^1_{121} = C^2_{212}\}$ has dimension $3$ and $\mathcal{V} = \mathbb{C}(1, 0, 0, -1)$ has dimension $1$ (`abramov.tex`, lines 759–761). The proof analyzes the $\mathrm{GL}_2(\mathbb{C})$-orbits inside $\mathcal{W}$ (yielding Types I, II, and III) and inside $\mathcal{V} \setminus \{0\}$ (yielding Type IV), and concludes that every 2-dimensional ternary $\omega$-Lie algebra is isomorphic to one of Types I–IV. Because a direct sum of invariant subspaces contains mixed sums $w + v$ with $w \in \mathcal{W} \setminus \{0\}$ and $v \in \mathcal{V} \setminus \{0\}$, the open stratum $\mathbb{C}^4 \setminus (\mathcal{W} \cup \mathcal{V})$ is omitted.
- **Counterexample**: Consider the structure-constant vector
  $$c = (1, 1, 0, -1) = (0, 1, 0, 0) + (1, 0, 0, -1) \in (\mathcal{W} \setminus \{0\}) + (\mathcal{V} \setminus \{0\}),$$
  formalized as `Papers.arxiv_2503_15919.modelParamsV 0`. For any primitive cube root of unity $\omega$, `twoDimBracket ω (modelParamsV 0)` defines a genuine 2-dimensional simple ternary $\omega$-Lie algebra (`Papers.arxiv_2503_15919.twoDimLieAlgebra`, `Papers.arxiv_2503_15919.modelV_isSimple`), yet `Papers.arxiv_2503_15919.modelV_zero_not_equiv_I_II_III_IV` proves that it is not isomorphic to any of Types I–IV:
  1. It is non-Abelian ($c \neq 0$), so it is not isomorphic to Type I (`(0, 0, 0, 0)`).
  2. It has $C^1_{121} - C^2_{212} = 2 \neq 0$, whereas $\mathcal{W}$ is $\mathrm{GL}_2(\mathbb{C})$-invariant (`gl2TransformParams_mem_W`), so it is not isomorphic to Type II (`(0, 1, 1, 0)`) or Type III (`(0, 1, 0, 0)`).
  3. Under $\mathrm{GL}_2(\mathbb{C})$, Type IV (`(1, 0, 0, -1)`) spans the 1-dimensional invariant line $\mathcal{V}$ (`gl2TransformParams_V_vec`, where $C^2_{121} = C^1_{212} = 0$ identically), whereas $C^2_{121} = 1 \neq 0$ for `modelParamsV 0`, so it is not isomorphic to Type IV.
- **Amended classification**:
  1. Restricted to $\mathcal{W} \cup \mathcal{V}$, every 2-dimensional ternary $\omega$-Lie algebra is isomorphic to one of Types I–IV (`Papers.arxiv_2503_15919.classification_2d_on_W_union_V`).
  2. Over all of $\mathbb{C}^4$, every 2-dimensional ternary $\omega$-Lie algebra is isomorphic either to one of Types I–IV (for $c \in \mathcal{W} \cup \mathcal{V}$) or to a unique member of the one-parameter mixed-coset family Type V, $c_\kappa = (1, 1, \kappa, -1)$ for $\kappa \in \mathbb{C}$ (`Papers.arxiv_2503_15919.modelParamsV`, `Papers.arxiv_2503_15919.classification_2d_complete`), classified by the absolute $\mathrm{GL}_2(\mathbb{C})$-invariant $((C^1_{121} + C^2_{212})^2 - 4 C^2_{121} C^1_{212}) / (C^1_{121} - C^2_{212})^2 = -\kappa$ (`Papers.arxiv_2503_15919.discriminantRatio_gl2TransformParams`, `Papers.arxiv_2503_15919.modelV_equiv_iff`).

## Source & Attribution

- **Title**: *Ternary associator, ternary commutator and ternary Lie algebra at cube roots of unity*
- **Author(s)**: Viktor Abramov
- **Copyright**: Copyright © 2025 Viktor Abramov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.15919 (`arXiv:2503.15919v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
