# Complete and cocomplete Lie algebras with injective and projective properties (`arXiv:2511.12531v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source `ArXiv_Version.tex` (`arXiv:2511.12531v1`) together with compiling Lean 4 counterexamples (`Papers/arxiv_2511_12531/ErrataCounterexamples.lean`) and amended formulations.

### 1. Theorem 1(2) and Case 2 of its proof (`ArXiv_Version.tex:114-115`, `ArXiv_Version.tex:346-354`)

- **Source claim**: Theorem 1(2) asserts that every nontrivial finite-dimensional Lie algebra `A` admits a Lie algebra extension `0 → A → B → C → 0` that fails to split trivially (`B ≇ A ⊕ C`). In Case 2 of the proof (`A` non-abelian), the paper takes `C = A`, forms `B = A ⊕_ad A`, and concludes `B ≇ A ⊕ A` from `ad ≠ 0`.
- **Note**:
  1. Every extension `0 → A → B → C → 0` whose kernel `A` is complete splits trivially (`splitsTrivially_of_isComplete` in `Extensions.lean`), so no non-trivially splitting extension exists when `A` is complete (for example `A = aff(K)` or `sl₂(K)`).
  2. For every Lie algebra `A`, `(a, c) ↦ (a + c, c)` is a Lie algebra isomorphism `A ⋊_ad A ≃ A × A`, so `B = A ⊕_ad A` always splits trivially.
- **Counterexample and formalization**:
  - Counterexamples: `erratum1_aff_extension_splitsTrivially`, `semidirectAdEquivProd`, and `erratum1_aff_semidirect_ad_equiv_prod` in `ErrataCounterexamples.lean`.
  - Adjusted formulation: `thm1_part2_repaired_iff` (`Theorem1.lean`) proves that a finite-dimensional Lie algebra `A` admits a non-trivially splitting extension if and only if `A` is **not** complete, constructing a non-trivially splitting cocentral extension via `CentralTwistSpace` when `Z(A) ≠ 0` and via an outer derivation when `Der(A) ≠ ad(A)`.

### 2. Proof of Theorem 2, Step 2, Part 2 (`ArXiv_Version.tex:496-519`)

- **Source claim**: Having proved `Der(A) = ad(A)` in Part 1, Part 2 assumes `Z(A) ≠ 0` with `z₀ ∈ Z(A) \ {0}`, picks `ρ ∈ A^* \ {0}` vanishing on `[A, A]`, defines the derivation `D(x) = ρ(x) z₀`, and asserts `A ⊕_D K ≇ A ⊕ K`.
- **Note**: Because Part 1 has already established `Der(A) = ad(A)`, `D` is inner (`D = ad a` for some `a ∈ A`), and the semidirect product `A ⋊_{ad a} K` always splits trivially via the commuting section `t ↦ (-t • a, t)` (`splitsTrivially_semiDirectSum_ad` in `CompleteLie.lean`). Even without assuming `Der(A) = ad(A)`, on the 3-dimensional Heisenberg Lie algebra `heisenberg K`, the rank-one derivation `D(x) = ρ₀(x) z₀` is inner and yields a trivially splitting extension.
- **Counterexample and formalization**:
  - Counterexamples: `erratum2_heisenberg_deriv_is_inner` and `erratum2_heisenberg_extension_splitsTrivially` in `ErrataCounterexamples.lean`, together with `splitsTrivially_semiDirectSum_ad` in `CompleteLie.lean`.
  - Repair: `exists_cocentral_nonTrivial_of_not_isComplete` (`Theorem1.lean`) and `thm2_general_iff` (`CompleteLie.lean`) use the 2-dimensional central-twist cocentral extension `0 → A → CentralTwistSpace A z₀ → K² → 0`, where `dim Z(B) = dim Z(A) < dim Z(A) + 2`.

### 3. Equation (3.7) (`ArXiv_Version.tex:558-560`) and Table 1 (`ArXiv_Version.tex:632-633`)

- **Source claims**:
  1. Equation (3.7) states that `Z(A) = 0` is equivalent to `det (∑_{k=1}^n c_{ij}^k)_{1 ≤ i,j ≤ n} ≠ 0` (used in Algorithm 1, `ArXiv_Version.tex:570-582`).
  2. Table 1 (`ArXiv_Version.tex:632-633`) lists `sl₂(K) ⊕ K` and `so₃(ℝ) ⊕ ℝ` as complete Lie algebras of dimension `≤ 4`.
- **Discrepancies**:
  1. Nonvanishing of `det (∑_k c_{ij}^k)` is sufficient for `Z(A) = 0` (`center_eq_bot_of_det_sum_structureConstants_ne_zero` in `CompleteLie.lean`), but not necessary: by skew-symmetry `c_{ji}^k = -c_{ij}^k`, the matrix `(∑_k c_{ij}^k)` is skew-symmetric and therefore singular whenever `dim A` is odd (over `char K ≠ 2`), including for the complete Lie algebra `sl₂(ℝ)`.
  2. Any product `L × C` with a nontrivial abelian factor `C` has nonzero center `{0} × C`, so neither `sl₂(K) ⊕ K` nor `so₃(ℝ) ⊕ ℝ` is complete.
- **Counterexample and formalization**:
  - Counterexamples: `erratum3_odd_dim_det_sum_structureConstants_eq_zero`, `erratum3_slFinTwo_complete_yet_det_zero`, `erratum3_not_isComplete_slFinTwo_prod_field`, and `erratum3_not_isComplete_so3_prod_real` in `ErrataCounterexamples.lean` (plus `det_sum_structureConstants_slFinTwo_eq_zero` and `not_isComplete_prod_of_isLieAbelian` in `CompleteLie.lean`).
  - Repair for Algorithm 1: `center_eq_bot_iff_ker_bracketMatrixMap_eq_bot` and `isComplete_iff_bracketMatrix_and_finrank_der` (`CompleteLie.lean`) characterize `Z(A) = 0` by `ker (bracketMatrixMap b) = ⊥` (equivalently rank `n`).

### 4. Remark 4.8 (`ArXiv_Version.tex:770-772`) and Table 2 (`ArXiv_Version.tex:843-855`)

- **Source claims**:
  1. Remark 4.8 states unconditionally for every nilpotent Lie algebra `C` that `C` is not cocomplete because `b₂(C) ≥ 2`.
  2. Table 2 lists the parametrized solvable Lie algebras `s_{3,1}`, `s_{3,3}`, `s_{4,3}`, `s_{4,4}`, `s_{4,5}`, `s_{4,8}`, and `s_{4,9}` as cocomplete without stating the parameter exclusions required for cocompleteness.
- **Discrepancies**:
  1. Over any field `K`, the 1-dimensional abelian Lie algebra `AbelianLie K` is nilpotent and cocomplete (`b₂ = 0`), and the 2-dimensional abelian nilpotent Lie algebra `AbelianLie (Fin 2 → K)` has `b₂ = 1 < 2`. Dixmier's bound `b₂(C) ≥ 2` applies for `dim C ≥ 3`, while non-cocompleteness applies for `dim C ≥ 2`.
  2. Each listed Table 2 family fails to be cocomplete at the degenerate parameter values where `0` is an eigenvalue or two eigenvalues sum to `0` (such as `S3_1 0`, `S3_1 (-1)`, `S3_3 0`, `S4_3 1 (-1)`, `S4_4 (-1)`, `S4_5 0 1`, `S4_5 1 0`, `S4_8 (-1/2)`, `S4_8 (-2)`, `S4_9 0`).
- **Counterexample and formalization**:
  - Counterexamples: `erratum4_isCocomplete_abelian_one`, `erratum4_bettiNumber_abelian_two`, and `erratum4_table2_excluded_parameters` in `ErrataCounterexamples.lean`.
  - Repairs: `not_isCocomplete_of_isNilpotent` (hypothesis `2 ≤ finrank K C`) and `two_le_bettiNumber_two_of_isNilpotent` (hypothesis `3 ≤ finrank K C`) in `CocompleteExamples.lean`; exact parameter iff theorems `isCocomplete_s3_1_iff_*` through `isCocomplete_s4_9_iff` in `AlmostAbelianExamples.lean`.

### 5. Remark 4.11(1) (`ArXiv_Version.tex:878`) and proof of Theorem 3 (`ArXiv_Version.tex:953-956`)

- **Source claims**:
  1. Remark 4.11(1) states that any codimension-1 abelian subalgebra of an almost abelian Lie algebra `C` must itself be an ideal of `C`.
  2. The proof of Theorem 3 takes eigenvectors `v₀, w₀` of `D` (or `D_ℂ`) with eigenvalues `λ + μ = 0` and concludes that `v₀^* ∧ w₀^*` (with respect to a dual basis) belongs to `Λ²_D((Cⁿ)^*)`.
- **Discrepancies**:
  1. Burde–Ceballos (`[BC12, Prop. 3.1]`) guarantees the *existence* of a codimension-1 abelian ideal, not that every codimension-1 abelian subalgebra is an ideal: in `aff(ℝ) ⊕ ℝ`, the subalgebra spanned by `(dilation, 0)` and `(0, 1)` is abelian of codimension 1 yet is not an ideal.
  2. When `D` is non-diagonalizable, the dual-basis wedge `v₀^* ∧ w₀^*` formed from eigenvectors of `D` need not be cancelled by `D`; cancellation holds for eigenvectors of the transpose `Dᵀ` (`D.dualMap`). For `D = diag(J₂(1), -1)`, `v₀ = e₀` and `w₀ = e₂` are eigenvectors for `1` and `-1`, yet `e₀^* ∧ e₂^* ∉ dualCancelSubmodule D`.
- **Counterexample and formalization**:
  - Counterexamples: `erratum5_codimOne_abelian_nonIdeal` and `erratum5_eigendual_wedge_not_mem_dualCancelSubmodule` in `ErrataCounterexamples.lean`.
  - Repairs: `exists_codimOne_abelian_ideal_of_isAlmostAbelian` and `isCocomplete_almostAbelianLie_iff_algClosed` (`AlmostAbelian.lean`), using eigenvectors of `D.dualMap` in the forward direction and generalized eigenspaces (`D.maxGenEigenspace`) in the backward direction.

### 6. Remark 4.15 (`ArXiv_Version.tex:986`), Algorithm 3 (`ArXiv_Version.tex:1029`), and Table 3 (`ArXiv_Version.tex:1113-1116`)

- **Source claims**:
  1. Table 3 (`ArXiv_Version.tex:1113-1114`) writes the fifth orbit element for `C_{4.1}^{λμ}` as `(1/μ, μ/λ)`.
  2. Table 3 (`ArXiv_Version.tex:1116`) omits any parameter equivalence `≡` for `R_{4.3}^{λμ}`, while the accompanying text (`ArXiv_Version.tex:1096`) states that omitting `≡` means distinct parameters give non-isomorphic Lie algebras.
  3. Remark 4.15 (`ArXiv_Version.tex:986`) states that `M ~_p N` via `α` gives matching Jordan canonical forms for `α M` and `N`. Algorithm 3's caption (`ArXiv_Version.tex:1029`) also writes "complete" in place of "cocomplete".
- **Discrepancies**:
  1. For `C41 a b`, scaling by `b` and permuting `(e₁, e₂, e₃)` yields `C41 b⁻¹ (a / b)` (`(1/μ, λ/μ)`), not `(1/μ, μ/λ)`. For instance, `C41 2 3 ≃ C41 (1/3) (2/3)` whereas `C41 2 3 ≇ C41 (1/3) (3/2)`.
  2. Rescaling `r43Op a b` by `-1` and conjugating by `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)` gives `R43 a b ≃ R43 (-a) (-b)`, so `(λ, μ) ≡ (-λ, -μ)`.
  3. Under Definition 4.14 (`α N = P⁻¹ M P`, `ArXiv_Version.tex:981`), `M ~_p N` via `α` implies similarity of `M` and `α N` (not `α M` and `N`), as seen on `M = 2 I`, `N = I`, `α = 2`.
- **Counterexample and formalization**:
  - Counterexamples: `erratum6_not_equiv_c41_table3_fifth`, `erratum6_equiv_r43_neg`, and `erratum6_rmk4_15_jordan_scaling` in `ErrataCounterexamples.lean`, plus `not_equiv_c41_paper_typo_witness` in `AlmostAbelianExamples.lean`.
  - Repairs: `c41_equiv_iff_orbit`, `equiv_r43_iff` (`AlmostAbelianExamples.lean`), and `propSimilar_eigenvalue_scaling` (`AlmostAbelianClassification.lean`).

## Source & Attribution

- **Title**: *Complete and cocomplete Lie algebras with injective and projective properties*
- **Author(s)**: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen
- **Copyright**: Copyright © 2025 Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12531 (`arXiv:2511.12531v1`, `math.RA`, 2025-11-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Verification

All definitions, constructions, lemmas, propositions, theorems, corollaries, examples, and classifications in Sections 1–4 of `arXiv:2511.12531v1` (compiled `ArXiv_Version.tex`) are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

Where statements or proof constructions in `arXiv:2511.12531v1` require additional side conditions or sign/parameter adjustments (detailed in [Formalization Notes](#formalization-notes)), both the amended statements and compiling counterexamples to the original formulations are included.

## Module Inventory

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_12531.lean` | Umbrella export | Public re-export of all 13 paper submodules |
| `Papers/arxiv_2511_12531/Extensions.lean` | §2 (Defs 2.1–2.6, Rmk 2.4 & 2.7, Props 2.5 & 2.8) | `trivialExtension`, `ExtensionEquiv`, `SplitsSemiTrivially`, `SplitsTrivially`, `exists_section_of_isSemisimple`, `splitsTrivially_of_isComplete` |
| `Papers/arxiv_2511_12531/Theorem1.lean` | §§1–2 (Thm 1, central-twist extension) | `thm1_part1`, `thm1_part2_abelian`, `CentralTwistSpace`, `centralTwistExtension`, `thm1_part2_repaired_iff` |
| `Papers/arxiv_2511_12531/CompleteLie.lean` | §3 (Defs 3.1–3.4, Prop 3.6, Thm 2, Rmk 3.7, Cor 3.8, Alg 1, Ex 3.9, Table 1) | `IsCentralExtension`, `IsCocentralExtension`, `isComplete_prod`, `thm2_general_iff`, `thm2`, `isComplete_iff_subsingleton_cohomology`, `bracketMatrixMap`, `S4_12`, `isComplete_s4_12`, `isComplete_affineLine`, `isComplete_slFinTwo`, `isComplete_so3` |
| `Papers/arxiv_2511_12531/CocompleteCohomology.lean` | §4.1 core (Def 4.1, Props 4.2–4.3 & 4.5, Lem 4.4, Cor 4.7) | `IsCocomplete`, `isCocomplete_of_isSemisimple`, `isCocomplete_fst_of_prod`, `cohomologyTensorEquiv`, `secondCohomologyTensorEquiv`, `isCocomplete_iff_subsingleton_secondCohomology`, `bettiNumber`, `isCocomplete_iff_bettiNumber_two_eq_zero` |
| `Papers/arxiv_2511_12531/CocompleteExamples.lean` | §4.1 apps (Rmk 4.6 & 4.8, Alg 2, Ex 4.9, Table 2) | `firstCohomologyEquivDualAbelianization`, `secondCohomologyProdEquiv`, `isCocomplete_prod_iff`, `not_isCocomplete_of_isNilpotent`, `two_le_bettiNumber_two_of_isNilpotent`, `closedTwoForms`, `exactTwoForms`, `Ex4_9`, `isCocomplete_slFinTwo_prod_field` |
| `Papers/arxiv_2511_12531/AlmostAbelian.lean` | §4.2 & Thm 3 (Def 4.10, Rmk 4.11, Lem 4.12, Thm 3) | `IsAlmostAbelian`, `exists_codimOne_abelian_ideal_of_isAlmostAbelian`, `derivedSeries_two_eq_bot_of_isAlmostAbelian`, `almostAbelianLie`, `dualCancelSubmodule`, `secondCohomology_almostAbelianLie_equiv`, `isCocomplete_almostAbelianLie_iff_complex`, `isCocomplete_almostAbelianLie_iff_real` |
| `Papers/arxiv_2511_12531/AlmostAbelianClassification.lean` | §4.3 theory (Props 4.13, 4.16, 4.17, Def 4.14, Rmk 4.15, Alg 3) | `PropSimilar`, `propSimilar_equivalence`, `lieEquiv_almostAbelianLie_iff_propSimilar`, `GL0`, `mem_GL0_iff_isCocomplete`, `AlmostAbelianCocompleteLie`, `almostAbelianCocompleteQuotientEquiv`, `almostAbelianCocompleteQuotientEquiv_complex`, `almostAbelianCocompleteQuotientEquiv_real` |
| `Papers/arxiv_2511_12531/AlmostAbelianExamples.lean` | §4.3 families & Table 2 solvable entries (Ex 4.18, Table 3) | `C31`, `C32`, `R33`, `C41`, `C42`, `R43`, `C44`, `S3_1`–`S4_10`, `c41_equiv_iff_orbit`, `equiv_r43_iff`, `isEmpty_c31_lieEquiv_c32` |
| `Papers/arxiv_2511_12531/AlmostAbelianExhaustiveness.lean` | §4.3 (Ex. 4.18 & Table 3, dims 2–3 exhaustiveness) | `almostAbelianLie_one_equiv_affineLine`, `lieEquiv_affineLine_of_isAlmostAbelian`, `lieEquiv_affineLine_of_finrank_two`, `exists_propSimilar_dim2_complex`, `exists_lieEquiv_dim3_complex`, `exists_propSimilar_dim2_real`, `exists_lieEquiv_dim3_real` |
| `Papers/arxiv_2511_12531/AlmostAbelianDim4Distinctness.lean` | §4.3 (Table 3, dim-4 cross-family distinctness) | `isEmpty_c41_lieEquiv_c42`, `isEmpty_c41_lieEquiv_c44`, `isEmpty_c42_lieEquiv_c44`, `isEmpty_r43_lieEquiv_c41`, `isEmpty_r43_lieEquiv_c42`, `isEmpty_r43_lieEquiv_c44` |
| `Papers/arxiv_2511_12531/AlmostAbelianDim4Split.lean` | §4.3 (Table 3, split-cubic & complex dim-4 exhaustiveness) | `exists_propSimilar_dim3_of_split_cubic`, `exists_propSimilar_dim3_complex`, `exists_lieEquiv_dim4_complex` |
| `Papers/arxiv_2511_12531/AlmostAbelianDim4Exhaustiveness.lean` | §4.3 (Table 3, real dim-4 exhaustiveness) | `exists_propSimilar_dim3_real`, `exists_lieEquiv_dim4_real` |
| `Papers/arxiv_2511_12531/ErrataCounterexamples.lean` | Compiling counterexamples for `## Formalization Notes` | `erratum1_*`, `erratum2_*`, `erratum3_*`, `erratum4_*`, `erratum5_*`, `erratum6_*` |
