# Associative Ternary Algebras and Ternary Lie Algebras at Cube Roots of Unity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anti Maria Aader, Viktor Abramov, and Olga Liivapuu, *"Associative ternary algebras and ternary Lie algebras at cube roots of unity"* (`arXiv:2510.23433v1`), compiled from `preprint.tex` (lines 1–1062 up to `\end{document}`; post-`\end{document}` journal template lines 1063–1184 are uncompiled and omitted).

All results are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with all project declarations residing inside `namespace Papers.arxiv_2510_23433`.

## Formalization Notes

All references below are to the compiled LaTeX source `preprint.tex` of `arXiv:2510.23433v1` (lines 1–1062 up to `\end{document}`). Each discrepancy recorded here is a compiled claim whose stated hypotheses do not hold in full generality under the paper's standing assumptions, together with a compiling Lean 4 counterexample and a sharp amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 2 — Two-Dimensional Classification Table (`preprint.tex`, lines 523–546)

- **Source statement**: Theorem 2 (`\label{theorem classification}`, citing Abramov 2024) states that every two-dimensional ternary `ω`-Lie algebra is isomorphic to one of four algebras (Types I–IV) with structure constants $(C^1_{121}, C^2_{121}, C^1_{212}, C^2_{212})$ equal to $(0, 0, 0, 0)$, $(0, 1, 1, 0)$, $(0, 1, 0, 0)$, or $(1, 0, 0, -1)$.
- **Note**: For any 2-dimensional complex vector space with basis $b = (e_1, e_2)$ and any $a, b_1, c, d \in \mathbb{C}$, defining $[e_1, e_2, e_1] = a e_1 + b_1 e_2$ and $[e_2, e_1, e_2] = c e_1 + d e_2$ (extended by $\mathbb{C}$-linearity and $\omega$-symmetry) automatically satisfies the $GA(1, 5)$-identity (`twoDimComplexTernaryOmegaLie` in [StructureConstants.lean](Papers/arxiv_2510_23433/StructureConstants.lean), `twoDimModelOmegaLie` in [TwoDimInvariants.lean](Papers/arxiv_2510_23433/TwoDimInvariants.lean)). Under a $\mathrm{GL}(2, \mathbb{C})$ basis change $A$, the characteristic $(1, 1)$-matrix
  $$
  M = \begin{pmatrix} C^1_{121} & -C^1_{212} \\ C^2_{121} & -C^2_{212} \end{pmatrix}
  $$
  (`twoDimCharMatrix b`) transforms as $M \mapsto (\det A) \, A^{-1} M A$ (`twoDimCharMatrix_basisChangeComplex`). Both the trace-zero locus $\mathrm{tr}(M) = 0$ (which covers Types I, II, III) and the scalar locus $M \in \mathbb{C} \cdot I_2$ (which covers Types I and IV) are invariant under this action, so any 2-dimensional $\mathbb{C}$-linear algebra whose characteristic matrix is non-scalar with nonzero trace cannot be isomorphic to Types I–IV.
- **Counterexample**: In [TwoDimInvariants.lean](Papers/arxiv_2510_23433/TwoDimInvariants.lean), `twoDimCounterexample_disproves_typesI_to_IV` exhibits the 2-dimensional `ComplexTernaryOmegaLieAlgebra` `TwoDimModel ω 1 0 0 0` (for every primitive cube root of unity `ω : ℂ`, where $[e_0, e_1, e_0] = e_0$, $[e_1, e_0, e_1] = 0$, and $\mathrm{tr}(M) = 1 \neq 0$) and proves it is not `TernarEquiv` to any of `TwoDimTypeI ω`, `TwoDimTypeII ω`, `TwoDimTypeIII ω`, or `TwoDimTypeIV ω`.
- **Formalized statement**: In [TwoDimClassification.lean](Papers/arxiv_2510_23433/TwoDimClassification.lean):
  - `twoDim_equiv_typesI_to_IV_iff` establishes that a 2-dimensional `ComplexTernaryOmegaLieAlgebra` is isomorphic to one of Types I–IV if and only if `(twoDimCharMatrix b).trace = 0 ∨ ∃ μ : ℂ, twoDimCharMatrix b = μ • 1`.
  - Adding the one-parameter family `TwoDimTypeV ω κ` (`TwoDimModel ω 1 1 κ 0` for `κ : ℂ`), `twoDim_complete_classification` and `twoDimTypeV_equiv_iff` establish a complete, pairwise non-isomorphic classification of all 2-dimensional `ℂ`-linear ternary `ω`-Lie algebras (with `κ = (twoDimCharMatrix b).det / (twoDimCharMatrix b).trace ^ 2` classifying the remaining isomorphism classes).

---

### 2. Proposition 5 — All-Pair Traceless Cubic Matrices (`preprint.tex`, lines 606–610)

- **Source statement**: Proposition 5 states for cubic matrices of general order $r$ that if $\mathrm{Tr}_{1,2}(X) = \mathrm{Tr}_{1,3}(X) = \mathrm{Tr}_{2,3}(X) = 0$ for each of three cubic matrices $X, Y, Z$ of order $r$, then the ternary $\omega$-commutator $[X, Y, Z]$ also has zero trace with respect to every pair of indices, forming a subalgebra (`cubicAllTracelessSubmodule ω r`).
- **Note**: Closure under the ternary $\omega$-commutator holds for every $r \le 2$ (yielding the 2-dimensional subalgebra $\mathfrak{T}_1$ when $r = 2$), but fails for every $r \ge 3$.
- **Counterexample**: In [CubicMatrixTrace.lean](Papers/arxiv_2510_23433/CubicMatrixTrace.lean), for every $r \ge 3$ and every primitive cube root of unity `ω : ℂ`, `prop5CounterexampleX ω r hr` (with entry `1` at `(0, 1, 2)`) and `prop5CounterexampleY ω r hr` (supported at `(0, 0, 0) ↦ -1` and `(1, 1, 0), (0, 1, 1), (1, 0, 1) ↦ 1`) belong to `cubicAllTracelessSubmodule ω r` (`prop5CounterexampleX_mem`, `prop5CounterexampleY_mem`), whereas `cubicTrace23 (Ternar.br X Y X) ⟨0, _⟩ = -1 ≠ 0` (`cubicTrace23_br_prop5Counterexample`), giving `br_prop5Counterexample_not_mem` and `not_isTernarySubalgebra_cubicAllTracelessSubmodule_of_three_le`.
- **Formalized statement**: `isTernarySubalgebra_cubicAllTracelessSubmodule_of_le_two` proves closure for all $r \le 2$, and `isTernarySubalgebra_cubicAllTracelessSubmodule_iff` proves `IsTernarySubalgebra (cubicAllTracelessSubmodule ω r) ↔ r ≤ 2`.

---

### 3. Theorem 4 — Subscript Typo in `[G₄, G₂, G₄]` (`preprint.tex`, line 902)

- **Source statement**: In Theorem 4 (labeled `\label{Theorem 2}` at `preprint.tex:907`), the fourth nontrivial bracket relation on line 902 is printed as
  $$
  [G_4, G_2, G_4] = -\frac{3}{4\sqrt{2}}\,G_4.
  $$
- **Note**: Evaluating the ternary $\omega$-commutator on `CubicOmegaLie ω 2` shows that $[G_4, G_2, G_4]$ is proportional to $G_3$, not $G_4$; specifically, $[G_4, G_2, G_4] = -\frac{3}{4\sqrt{2}} G_3$. (All seven remaining relations listed in Theorem 4 hold verbatim.)
- **Counterexample**: In [CubicMatrixDecomposition.lean](Papers/arxiv_2510_23433/CubicMatrixDecomposition.lean), `br_G4_G2_G4_ne_printed` proves `Ternar.br (cubicG ω 3) (cubicG ω 1) (cubicG ω 3) ≠ -(3 / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 3` for every primitive cube root of unity `ω : ℂ`.
- **Formalized statement**: `br_G4_G2_G4_eq` establishes `Ternar.br (cubicG ω 3) (cubicG ω 1) (cubicG ω 3) = -(3 / (4 * (Real.sqrt 2 : ℂ))) • cubicG ω 2`, and `isTernarySubalgebra_cubicGSpan_G234` proves closure of $\langle G_2, G_3, G_4 \rangle$ using this corrected relation.

## Source & Attribution

- **Title**: *Associative ternary algebras and ternary Lie algebras at cube roots of unity*
- **Author(s)**: Anti Maria Aader, Viktor Abramov, Olga Liivapuu
- **Copyright**: Copyright © 2025 Anti Maria Aader, Viktor Abramov, Olga Liivapuu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23433 (`arXiv:2510.23433v1`, formalized from `arXiv:2510.23433v1`, 2025-10-27); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axioms and Scope**: Every definition, construction, proposition, and theorem in Sections 2–5 of `arXiv:2510.23433v1` is formalized and verified under standard Lean axioms, with zero additional axioms or external theorem postulates.
- **Verified Statement Repairs (`## Formalization Notes`)**: Three compiled claims in the preprint require side conditions, an additional isomorphism family, or a subscript correction under the paper's standing hypotheses. Each is accompanied by a compiling genuine-carrier counterexample and a sharp verified repair:
  1. **Theorem 2 (`preprint.tex:523–546`)**: The 4-type table (Types I–IV) classifies 2-dimensional `ℂ`-linear ternary `ω`-Lie algebras iff their characteristic `(1, 1)`-matrix lies in $\mathfrak{sl}_2(\mathbb{C}) \cup \mathbb{C} \cdot I_2$ (`twoDim_equiv_typesI_to_IV_iff`); the full classification includes the one-parameter family `TwoDimTypeV ω κ` (`twoDim_complete_classification`).
  2. **Proposition 5 (`preprint.tex:606–610`)**: Cubic matrices of order `r` with vanishing `(1, 2)`, `(1, 3)`, and `(2, 3)` partial traces form a ternary `ω`-Lie subalgebra iff `r ≤ 2` (`isTernarySubalgebra_cubicAllTracelessSubmodule_iff`), with explicit counterexamples for all `r ≥ 3`.
  3. **Theorem 4 (`preprint.tex:902`)**: The fourth nontrivial bracket relation on `⟨G₂, G₃, G₄⟩` evaluates to `[G₄, G₂, G₄] = -(3 / (4√2)) • G₃` (`br_G4_G2_G4_eq`), rather than `-(3 / (4√2)) G₄` (`br_G4_G2_G4_ne_printed`).
- **Direct Sum Notation (`⊕`) in Theorem 4 and the Four-Block Decomposition**: In `preprint.tex:897` (`𝔗₀ = ⟨G₂, G₃, G₄⟩ ⊕ ⟨G₁, G₅, G₆⟩`) and `preprint.tex:911` (`𝔐ᶜ₂ = ⟨G₁, G₂⟩ ⊕ ⟨G₃, G₄⟩ ⊕ ⟨G₅, G₆⟩ ⊕ ⟨G₇, G₈⟩`), `⊕` denotes an internal direct sum of underlying `ℂ`-linear subspaces whose summands are ternary subalgebras (not an algebra direct product of ideals, since cross-brackets such as `[G₃, G₅, G₃] = G₅ ≠ 0` are nonzero). This is formalized via `IsCompl` / `LinearEquiv` (`isCompl_cubicT0_G234_G156`, `cubicT0LinearEquivProd`) and `DirectSum.IsInternal` (`isInternal_cubicFourBlocks`), alongside ternary subalgebra proofs and isomorphism identifications for every summand.
- **Canonical Upstream Carriers Reused**: `Ternar`, `Semiheap`, `TernarHom`, `TernarEquiv`, `Subsemiheap`, and `SetRel.semiheap` from `PaperLib.Algebra.Semiheap.{Defs,Basic}`; `TauCeti.AffineGroup` from `TauCeti.GroupTheory.SpecificGroups.Affine.Basic`; and `IsPrimitiveRoot`, `alternatingGroup`, `Equiv.Perm`, `Matrix`, `Matrix.GeneralLinearGroup`, `Module.Basis`, `Submodule`, `DirectSum.IsInternal`, and `LinearMap.BilinForm` from `Mathlib`.

## Module Map

| Module | Source Section | Main Content |
|:--- |:--- |:--- |
| [../arxiv-2510.23433.lean](Papers/arxiv_2510_23433/) | Umbrella | Imports and re-exports all 11 modules |
| [Defs.lean](Papers/arxiv_2510_23433/Defs.lean) | Sections 2–3 | Cube roots of unity, `𝒜₃`, `GA(1, 5)`, ternary `ω`-Lie algebras, ideals, simplicity, associativity kinds, `ω`-commutators |
| [OmegaCommutator.lean](Papers/arxiv_2510_23433/OmegaCommutator.lean) | Section 3 | `ω`-associators (Prop 1), commutativity classes, truncated commutator, Theorem 1 (`GA(1, 5)`-identity) |
| [SemiheapConstructions.lean](Papers/arxiv_2510_23433/SemiheapConstructions.lean) | Section 4 | Operator semiheaps (Prop 2), `SetRel` semiheap, module ternary algebras, rectangular & cubic matrix algebras |
| [StructureConstants.lean](Papers/arxiv_2510_23433/StructureConstants.lean) | Section 2, 5A | Structure constants `Cᵐᵢⱼₖ`, `GA(1, 5)`-system, `GL(n)` representations, `TwoDimModel`, Types I–V |
| [TwoDimInvariants.lean](Papers/arxiv_2510_23433/TwoDimInvariants.lean) | Section 5A | Characteristic `(1, 1)`-matrix `GL(2, ℂ)` invariants, Type I–IV distinctness, counterexample to unqualified Thm 2 |
| [TwoDimClassification.lean](Papers/arxiv_2510_23433/TwoDimClassification.lean) | Section 5A | Sharp `sl₂(ℂ) ∪ ℂ · I₂` iff characterization and complete 2D classification with `TwoDimTypeV ω κ` |
| [VectorTernaryAlgebras.lean](Papers/arxiv_2510_23433/VectorTernaryAlgebras.lean) | Section 5A | Vector ternary algebras `(ℂⁿ, α)` and `(ℂⁿ, h)`, nondegenerate bilinear form uniqueness, Proposition 3 |
| [CubicMatrixTrace.lean](Papers/arxiv_2510_23433/CubicMatrixTrace.lean) | Section 5B | `CubicOmegaLie ω r`, partial traces, Prop 4, sharp `r ≤ 2` Prop 5, cube figures `F₁, F₂, G₁…G₈`, chain `𝔗₁ ⊂ 𝔗₀ ⊂ 𝔐ᶜ₂` |
| [CubicMatrixPairBases.lean](Papers/arxiv_2510_23433/CubicMatrixPairBases.lean) | Section 5B | Coordinate spans `cubicGSpan` / `cubicGPairSpan`, swap automorphism `cubicSwapAut`, shared pair-subalgebra bridges |
| [CubicMatrixSubalgebras.lean](Papers/arxiv_2510_23433/CubicMatrixSubalgebras.lean) | Section 5B | Theorem 3: classification of all 28 coordinate pairs `⟨Gᵢ, Gⱼ⟩` (`7` Type I, `9` Type II, `12` non-closed) |
| [CubicMatrixDecomposition.lean](Papers/arxiv_2510_23433/CubicMatrixDecomposition.lean) | Section 5B | Theorem 4 (`𝔗₀ = ⟨G₂, G₃, G₄⟩ ⊕ ⟨G₁, G₅, G₆⟩`, repaired `[G₄, G₂, G₄]`) and 4-block decomposition of `𝔐ᶜ₂` |

## Source-to-Lean Correspondence

| Source Item (`preprint.tex`) | Lean Declaration(s) |
|:--- |:--- |
| `GA(1, 5)` action and cycle structure (lines 122–157) | `card_ga15`, `ga15Sigma`, `ga15Tau`, `ga15ToPerm`, `ga15Sum`, `ga15Sum_eq_finsum_affineGroup` |
| Definition 1: Ternary `ω`-Lie algebra (lines 158–175) | `TernaryOmegaLieAlgebra`, `ComplexTernaryOmegaLieAlgebra`, `conjBracket`, `br_cyclic_sum_eq_zero`, `br_self_self_eq_zero` |
| Definition 2: Ideal and simple ternary `ω`-Lie algebra (lines 206–208) | `TernaryOmegaLieIdeal`, `IsSimpleTernaryOmegaLie` |
| Structure constants, `GA(1, 5)`-system & `GL(n)` action (lines 209–236) | `Tensor13`, `structureConstants`, `OmegaSymmTensor13`, `IsGA15StructureTensor`, `complexTernaryOmegaLieOfStructureTensor`, `glTensor13Rep`, `glOmegaSymmTensor13Rep` |
| Proposition 1: `ω`- and `ω̄`-associators (lines 283–308) | `firstKindOmegaAssoc`, `secondKindOmegaAssoc`, `isFirstKindAssoc_iff_omegaAssoc_eq_zero`, `isSecondKindAssoc_iff_omegaAssoc_eq_zero` |
| Conjugate-linear commutator & commutativity classes (lines 309–335) | `not_complexHomogeneous_omegaCommutator_complexConjMul`, `IsLeftTernaryCommutative`, `IsCyclicTernaryCommutative`, `IsTernaryCommutative`, `omegaCommutator_eq_neg_truncatedOmegaCommutator` |
| Theorem 1: `ω`-commutator satisfies `GA(1, 5)` (lines 337–343) | `ga15Sum_omegaCommutator_eq_zero_of_isFirstKindAssoc`, `ga15Sum_omegaCommutator_eq_zero_of_isSecondKindAssoc`, `complexTernaryOmegaLieOfFirstKindAssoc`, `complexTernaryOmegaLieOfSecondKindAssoc` |
| Proposition 2: Operator conditions for semiheaps/associativity (lines 349–393) | `operatorTernar`, `operatorSemiheap`, `operatorFirstKindAssoc`, `operatorTernar_isFirstKindAssoc_iff`, `operatorTernar_isSecondKindAssoc_iff` |
| Binary relations, left/right modules, rectangular & cubic matrices (lines 395–520) | `relSemiheap`, `leftModuleSemiheap`, `rightModuleSemiheap`, `rectMatrixMul`, `rectMatrixConjMul`, `CubicMatrix`, `cubicMul`, `cubicMatrixForm`, `cubicMulSemiheap` |
| Theorem 2: Classification of 2D ternary `ω`-Lie algebras (lines 523–546; see `## Formalization Notes`) | `twoDimCounterexample_disproves_typesI_to_IV`, `twoDimTypesI_to_IV_pairwise_non_equiv`, `twoDim_equiv_typesI_to_IV_iff`, `twoDimTypeV_equiv_iff`, `twoDim_complete_classification` |
| Vector ternary algebras `(ℂⁿ, α)`, `(ℂⁿ, h)` & Proposition 3 (lines 548–586) | `VecTernaryAlgebra`, `VecConjTernaryAlgebra`, `VecOmegaLie`, `BilinVecOmegaLie`, `bilinVecOmegaLieEquiv`, `vecPairSubalgebraEquivTypeII`, `vecSubseqSubalgebraEquiv` |
| Proposition 4: Vanishing `(1, 2)`-trace subalgebra (lines 598–605) | `cubicTrace12`, `cubicTrace12_br_eq_zero`, `cubicTraceless12Subalgebra` |
| Proposition 5: All-pair traceless matrices (lines 606–611; see `## Formalization Notes`) | `prop5CounterexampleX`, `prop5CounterexampleY`, `not_isTernarySubalgebra_cubicAllTracelessSubmodule_of_three_le`, `isTernarySubalgebra_cubicAllTracelessSubmodule_iff` |
| TikZ cubes `F₁, F₂, G₃…G₈` & chain `𝔗₁ ⊂ 𝔗₀ ⊂ 𝔐ᶜ₂` (lines 613–877) | `mkCube2`, `cubicF1`, `cubicF2`, `cubicG`, `cubicGBasis`, `cubicT0`, `cubicT1`, `finrank_cubicT0`, `finrank_cubicT1`, `cubicT1_lt_cubicT0_lt_top` |
| Theorem 3: All 2-dimensional coordinate subalgebras of `𝔐ᶜ₂` (lines 880–893) | `cubicAbelianPairs`, `cubicTypeIIPairs`, `cubicAbelianPairSubalgEquivTypeI`, `cubicTypeIIPairSubalgEquivTypeII`, `isTernarySubalgebra_cubicGPairSpan_iff` |
| Theorem 4: Direct sum `𝔗₀ = ⟨G₂, G₃, G₄⟩ ⊕ ⟨G₁, G₅, G₆⟩` (lines 894–908; see `## Formalization Notes`) | `br_G2_G3_G2_eq`..`br_G4_G3_G2_eq`, `br_G4_G2_G4_ne_printed`, `br_G1_G5_G1_eq`..`br_G6_G5_G1_eq`, `cubicSubalgG234EquivG156`, `isCompl_cubicT0_G234_G156`, `cubicT0LinearEquivProd` |
| Four-block decomposition of `𝔐ᶜ₂` (lines 909–913) | `cubicFourBlocks`, `isInternal_cubicFourBlocks`, `isTernarySubalgebra_cubicFourBlocks`, `cubicFourBlocks_classification` |
