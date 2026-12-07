# Non-existence of symmetric biderivations on finite-dimensional perfect Lie algebras (`arXiv:2503.13059v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source of Ignacio Bajo, Saïd Benayadi, and Hassan Oubba, *"Non-existence of symmetric biderivations on finite-dimensional perfect Lie algebras"*, `arXiv:2503.13059v1` (17 March 2025).

### Note

#### 1. Section 5, Proposition 5.1: Non-Triviality of the $\mathfrak{sl}_2(\mathbb{K})$-Module

- **Published statement (`arXiv:2503.13059v1`, Section 5, Proposition 5.1)**: For an irreducible finite-dimensional Lie module $R(\mathfrak{g}) \neq \{0\}$ over an algebraically closed field $\mathbb{K}$ of characteristic zero with $\mathfrak{g} = \mathfrak{s} \ltimes_\phi R(\mathfrak{g})$ and $R(\mathfrak{g})$ abelian, the statement asserts without excluding $\dim_{\mathbb{K}} R(\mathfrak{g}) = 1$ (the trivial module) that every $A_{BD}$-structure on $\mathfrak{g}$ has the form $(a + r) \circ (a' + r') = \phi(a)F(a')$.
- **Discrepancy and repair**: When $R(\mathfrak{g})$ is the 1-dimensional trivial $\mathfrak{s}$-module ($m_0 = 0$ in the highest-weight parameterization), $R(\mathfrak{g})$ is nonzero and simple, yet admits nonzero bilinear products $\Delta \colon R(\mathfrak{g}) \times R(\mathfrak{g}) \to R(\mathfrak{g})$ satisfying Corollary 3.1. We therefore include the non-triviality hypothesis `¬ LieModule.IsTrivial S M` (equivalently $\dim_{\mathbb{K}} M \ge 2$ when $\mathfrak{s}$ is simple and non-abelian) in `Papers.arxiv_2503_13059.exists_levi_map_F_of_isIrreducible`. (Notice that Corollary 5.1 assumes $m \in \mathbb{N} \setminus \{0\}$ and Proposition 5.2 assumes $\mathfrak{g}$ is perfect, so both downstream results automatically avoid the trivial 1-dimensional case.)
- **Counterexample (`Papers.arxiv_2503_13059.erratum_saidHassan_counterexample`)**: Taking $\mathfrak{s} = \mathfrak{sl}_2(\mathbb{C})$ and $M = \mathbb{C}$ as the 1-dimensional trivial $\mathfrak{sl}_2(\mathbb{C})$-module (`TrivialLieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) ℂ`), $M$ is nonzero and irreducible (`LieModule.IsIrreducible`), the radical of $\mathbb{C} \rtimes \mathfrak{sl}_2(\mathbb{C})$ is abelian and nonzero, and $(z + a) \circ (z' + a') = z z'$ is a nonzero $A_{BD}$-structure that cannot be written in the form $\phi(a)F(a')$ (which is identically zero).

#### 2. Section 5, Theorem 5.2: Symmetry Hypothesis

- **Published statement (`arXiv:2503.13059v1`, Section 5, Theorem 5.2)**: The theorem states that if $\mathfrak{g}$ is a finite-dimensional perfect Lie algebra over a field of characteristic zero and $M$ is a finite-dimensional $\mathfrak{g}$-module, then *"any biderivation of $\mathfrak{g}$ with values in $M$ is trivial."*
- **Discrepancy and repair**: As indicated by the paper's title, abstract, and Theorem 2.1, the Brešar–Zhao equivalence and vanishing theorem apply specifically to **symmetric** Lie biderivations. We include `φ.IsSymm` in `Papers.arxiv_2503_13059.IsSymm.eq_zero_of_derivedSeries_one_eq_top`.
- **Counterexample (`Papers.arxiv_2503_13059.erratum_theorem52_counterexample`)**: On the finite-dimensional perfect Lie algebra $\mathfrak{sl}_2(\mathbb{Q})$ acting on its adjoint module, the Lie bracket $\varphi(x, y) = [x, y]$ (`LieBiderivation.adBracket ℚ (SpecialLinear.sl (Fin 2) ℚ)`) is a nonzero skew-symmetric Lie biderivation (`φ ≠ 0` and `¬ φ.IsSymm`).

### Formalization Notes

- **Section 4, Lemma 4.1**: With $R(\mathfrak{g}) = \mathfrak{n}_1 \oplus \mathfrak{n}_2$ where $\mathfrak{n}_1 = [\mathfrak{s}, R(\mathfrak{g})]$ and $\mathfrak{n}_2 = R(\mathfrak{g})^{\mathfrak{s}}$, Lemma 4.1 states *"If $\mathfrak{s} \circ \mathfrak{n}_1 = \{0\}$, then $\mathfrak{g} \circ \mathfrak{n}_1 = \{0\}$."* Under the paper's standing assumptions, this literal conclusion is true (indeed $\mathfrak{g} \circ \mathfrak{g} = \{0\}$ unconditionally by Theorem 5.1, and we record this literal consequence in `Papers.arxiv_2503_13059.apply_commutatorRadical_eq_zero_of_derivedSeries_one_eq_top`). However, the proof of Lemma 4.1 and its application in Proposition 4.3 actually establish $\mathfrak{s} \circ R(\mathfrak{g}) = \{0\}$ and $\mathfrak{g} \circ \mathfrak{n}_2 = \{0\}$ from $\mathfrak{s} \circ \mathfrak{n}_1 = \{0\}$. To preserve the non-circular proof chain into Proposition 4.3, `Papers.arxiv_2503_13059.apply_eq_zero_of_levi_commutator_eq_zero` formalizes the proof's conclusions $\mathfrak{s} \circ R(\mathfrak{g}) = \{0\}$ and $\mathfrak{g} \circ \mathfrak{n}_2 = \{0\}$ directly.

## Source & Attribution

- **Title**: *Non-existence of symmetric biderivations on finite-dimensional perfect Lie algebras*
- **Authors**: Ignacio Bajo, Saïd Benayadi, Hassan Oubba
- **Copyright**: Copyright © 2025 Ignacio Bajo, Saïd Benayadi, Hassan Oubba
- **Source**: <https://arxiv.org/abs/2503.13059> (`arXiv:2503.13059v1`, 17 March 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2503_13059.lean` and `Papers/arxiv_2503_13059/*.lean`) and accompanying documentation (`README.md`) constitute an AI-generated Lean 4 formalization adapted from `arXiv:2503.13059v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and remarks in `arXiv:2503.13059v1`, proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Two minor statement discrepancies in Section 5 of `arXiv:2503.13059v1` are amended in the formalized statements, with machine-checked counterexamples in `Papers/arxiv_2503_13059/Main.lean`, alongside a proof-structure note on Section 4 Lemma 4.1 (see `## Formalization Notes`).

## Module Overview

### Shared Library Modules (`PaperLib`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.Algebra.Lie.Biderivation.Basic` | Module-valued Lie biderivations `LieBiderivation R L M`, symmetry (`IsSymm`), $A_{BD}$-structures (`IsABDStructure`), commutative post-Lie algebra structures (`IsCPAStructure`), their equivalence (`isABDStructure_iff_isSymm`), base change, equivalence transport, and $\mathfrak{sl}_2(\mathbb{Q})$ / `AbelianLie ℚ` examples. |
| `PaperLib.Algebra.Lie.Biderivation.KillingVanishing` | Abelian-radical semidirect sums `AbelianLie M`, derived-series criteria, commutator projections on completely reducible modules, and vanishing of symmetric biderivations and $A_{BD}$-structures on Killing Lie algebras (`LieBiderivation.IsABDStructure.eq_zero_of_isKilling`, `LieBiderivation.IsABDStructure.apply_mem_radical`). |

### Paper Formalization (`Papers.arxiv_2503_13059`)

| Paper Item (`arXiv:2503.13059v1`) | Lean Module | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2, Definitions 2.1–2.2 | `Equivalence` | `LieBiderivation`, `LieBiderivation.IsSymm`, `LieBiderivation.IsABDStructure`, `LieBiderivation.isABDStructure_iff_isSymm` (via `Biderivation.Basic`); `biderivSpan`, `biderivSemiDirect`, `biderivSemiDirectProd` |
| Section 2, Theorem 2.1 | `Equivalence` | `derivedSeries_biderivSemiDirect_one_eq_top`, `isABDStructure_biderivSemiDirectProd_iff`, `biderivSemiDirectProd_ne_zero_iff`, `exists_ne_zero_isSymm_iff_exists_ne_zero_isABDStructure`, `eq_zero_of_forall_isABDStructure_eq_zero` |
| Section 3, Lemma 3.1 | `Equivalence` | `baseChange_algebraicClosure_tmul`, `baseChange_algebraicClosure_ne_zero`, `finiteDimensional_algebraicClosure`, `isABDStructure_algebraicClosure`, `derivedSeries_algebraicClosure_one_eq_top`, `eq_zero_of_forall_algebraicClosure_eq_zero` |
| Section 3, Lemma 3.2 & Remark 3.1 | `LeviDecomposition` | `LieBiderivation.exists_lieDerivation_ideal_iff`, `LieBiderivation.exists_lieDerivation_radical_iff`, `LieBiderivation.exists_lieDerivation_semiDirectSum_iff`, `LieBiderivation.innerCommutatorEquiv`, `LieBiderivation.innerSplitting`, `LieBiderivation.exists_eq_lie_of_leibniz`, `LieBiderivation.exists_eq_lie_radical_of_leibniz` |
| Section 3, Proposition 3.1 | `LeviDecomposition` | `LieBiderivation.semiDirectProd`, `LieBiderivation.isABDStructure_semiDirectProd_iff`, `LieBiderivation.isABDStructure_iff_exists_levi_maps`, `LieBiderivation.isABDStructure_semiDirectSum_iff` |
| Section 3, Corollary 3.1 & Remark 3.2 | `LeviDecomposition` | `LieBiderivation.isABDStructure_iff_exists_levi_maps_of_isLieAbelian`, `LieBiderivation.abelianSemiDirectProd`, `LieBiderivation.isABDStructure_abelianSemiDirect_iff`, `LieBiderivation.abelianSemiDirectProdF`, `LieBiderivation.abelianSemiDirectProdG`, `LieBiderivation.abelianSemiDirectProdDelta` |
| Section 4, Proposition 4.1 | `AbelianReduction` | `exists_abelianRadical_of_maxTrivSubmodule_eq_bot`, `exists_abelianRadical_of_no_one_dim_submodule` |
| Section 4, Proposition 4.2 | `AbelianReduction` | `exists_abelianRadical_of_levi_prod_ne_zero` |
| Section 4, Lemma 4.1 | `AbelianReduction`, `Main` | `lieSpan_commutatorRadical_eq_top`, `eq_zero_of_eq_zero_on_commutatorRadical`, `apply_eq_zero_of_levi_commutator_eq_zero` (`AbelianReduction`); `apply_commutatorRadical_eq_zero_of_derivedSeries_one_eq_top` (`Main`) *(see `## Formalization Notes`)* |
| Section 4, Proposition 4.3 | `AbelianReduction` | `exists_abelianRadical_of_levi_annihilates`, `exists_abelianRadical_isABDStructure_of_exists_isABDStructure` |
| Section 5, Proposition 5.1 | `Sl2AbelianRadical` | `exists_levi_map_F_of_isIrreducible` *(counterexample `erratum_saidHassan_counterexample` in `Main`; see `## Formalization Notes` §1)* |
| Section 5, Corollary 5.1 | `Sl2AbelianRadical` | `eq_zero_of_slFinTwo_simple` |
| Section 5, Proposition 5.2 | `Sl2AbelianRadical` | `eq_zero_of_isLieAbelian_of_slFinTwo`, `eq_zero_of_isLieAbelian_of_isSl2Triple` |
| Section 5, Proposition 5.3 | `Main` | `radical_apply_eq_zero_of_isLieAbelian` |
| Section 5, Lemma 5.1 | `Main` | `isSl2Triple_apply_eq_zero_of_isLieAbelian` |
| Section 5, Corollary 5.2 | `Main` | `cartanSubalgebra_apply_eq_zero_of_isLieAbelian` |
| Section 5, Theorem 5.1 | `Main` | `eq_zero_of_derivedSeries_one_eq_top` |
| Section 5, Theorem 5.2 (Brešar–Zhao answer) | `Main` | `IsSymm.eq_zero_of_derivedSeries_one_eq_top` *(counterexample `erratum_theorem52_counterexample` in `Main`; see `## Formalization Notes` §2)* |
| Section 5, Remark 5.2 (Burde–Moens recovery) | `Main` | `IsCPAStructure.eq_zero_of_derivedSeries_one_eq_top` |
