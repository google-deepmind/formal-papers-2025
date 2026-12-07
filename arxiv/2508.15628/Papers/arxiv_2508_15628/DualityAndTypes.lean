module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Guimarães,
   "Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra:
   a survey", arXiv:2508.15628, https://arxiv.org/abs/2508.15628. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15628.Preliminaries

/-!
# Duality Between $\mathbb{Z}_2$-Gradings and Automorphisms, Canonical Type, and Types 1–4

This module formalizes Section 2.2 and the opening framework of Section 3 of Alan Guimarães,
*Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra: a survey*
(`arXiv:2508.15628`):

1. **Duality between $\mathbb{Z}_2$-gradings and automorphisms of order $\le 2$ (Section 2.2)**:
   for any associative `F`-algebra `A` over a field `F` with `ringChar F ≠ 2`, the
   $\pm 1$-eigenspace decomposition `inducedZ2Grading φ` ($A_\varphi = A_{0,\varphi} \oplus
   A_{1,\varphi}$) of an involutive automorphism `φ : A ≃ₐ[F] A` forms an internal `GradedAlgebra`
   mutually inverse to `Superalgebra.parityInvolutionAlgEquiv`, lifts equivariant `F`-algebra
   equivalences to `GradedAlgEquiv`s (`gradedAlgEquivOfConj`, `conj_of_gradedAlgEquiv`), and
   matches homogeneous $\mathbb{Z}_2$-gradings on `ExteriorAlgebra F L` with automorphisms
   satisfying $\varphi(e_i) = \pm e_i$.
2. **Generator decomposition $a_i = (e_i + \varphi(e_i))/2$ and canonical type (Section 2.2)**:
   for `generatorEvenPart φ b i`, the identities $e_i = a_i + (e_i - a_i)$,
   $\varphi(e_i) = -e_i + 2 a_i$, $\varphi(a_i) = a_i \in E_{0,\varphi}$, and
   $\varphi(e_i - a_i) = -(e_i - a_i) \in E_{1,\varphi}$; a counterexample on
   `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` for the unparenthesized formula $e_i + \varphi(e_i)/2$; and the
   equivalence between `IsCanonicalType` ($\varphi(v) \in E_{(1)}$) and $a_i \in E_{(1)}$ for all
   $i$.
3. **Eigenspace intersections on $L$, adapted bases, and Types 1–4 (Section 2.2)**:
   the subspaces `posEigenspaceL φ` ($L(1)$), `negEigenspaceL φ` ($L(-1)$), and `eigenspaceL φ`
   ($L(1) \oplus L(-1)$), existence of adapted `ℕ+`-indexed bases (`exists_adaptedBasis`), the
   eigenvector index set `eigenvectorIndexSet φ b` ($I_\beta$), the four automorphism classes
   `IsType1`, `IsType2`, `IsType3`, and `IsType4`, invariance across all adapted bases, pairwise
   disjointness and exhaustiveness, and the characterization of Type 4 via vanishing of
   $\pm 1$-eigenvectors in $L$ (`lemma_v_eq_zero`).
4. **Sorted linear extension and anticommutation criterion (Section 3)**:
   `linearExtendOnGrassmann b f` extending a map on generators multiplicatively along sorted
   monomials in $B_E$, the characterization `lemma_linear_trans_for_end` of algebra endomorphisms
   via pairwise anticommutation $f(i) f(j) + f(j) f(i) = 0$, the bundled order-$\le 2$ automorphism
   constructor `automorphismOfAntiCommInvolutive`, and concrete non-vacuity verification on
   `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)`.

## Main declarations

- `Papers.arxiv_2508_15628.inducedZ2Grading`,
  `Papers.arxiv_2508_15628.gradedAlgebraInducedZ2Grading`,
  `Papers.arxiv_2508_15628.duality_involution_to_grading`,
  `Papers.arxiv_2508_15628.duality_grading_to_involution`,
  `Papers.arxiv_2508_15628.gradedAlgEquivOfConj`,
  `Papers.arxiv_2508_15628.conj_of_gradedAlgEquiv`: duality between $\mathbb{Z}_2$-gradings and
  involutive automorphisms over a field of characteristic different from `2`.
- `Papers.arxiv_2508_15628.forall_grassmannGen_mem_inducedZ2Grading_iff`,
  `Papers.arxiv_2508_15628.involutive_of_map_grassmannGen_eq_self_or_neg`,
  `Papers.arxiv_2508_15628.homogeneous_grading_to_automorphism_pm`: correspondence between
  homogeneous $\mathbb{Z}_2$-gradings on `ExteriorAlgebra F L` and automorphisms satisfying
  $\varphi(e_i) = \pm e_i$.
- `Papers.arxiv_2508_15628.generatorEvenPart`,
  `Papers.arxiv_2508_15628.generatorEvenPart_add_sub`,
  `Papers.arxiv_2508_15628.map_grassmannGen_eq_neg_add_two_smul`,
  `Papers.arxiv_2508_15628.map_generatorEvenPart`,
  `Papers.arxiv_2508_15628.generatorEvenPart_mem_inducedZ2Grading_zero`,
  `Papers.arxiv_2508_15628.map_sub_generatorEvenPart`,
  `Papers.arxiv_2508_15628.sub_generatorEvenPart_mem_inducedZ2Grading_one`,
  `Papers.arxiv_2508_15628.erratum_unparenthesized_generatorEvenPart`: generator even-odd
  splitting and source-discrepancy witness over `ℚ`.
- `Papers.arxiv_2508_15628.IsCanonicalType`,
  `Papers.arxiv_2508_15628.isCanonicalType_iff_forall_basis`,
  `Papers.arxiv_2508_15628.isCanonicalType_iff_generatorEvenPart_mem`: canonical-type
  automorphisms and characterization via $a_i \in E_{(1)}$.
- `Papers.arxiv_2508_15628.posEigenspaceL`, `Papers.arxiv_2508_15628.negEigenspaceL`,
  `Papers.arxiv_2508_15628.eigenspaceL`,
  `Papers.arxiv_2508_15628.disjoint_posEigenspaceL_negEigenspaceL`,
  `Papers.arxiv_2508_15628.eigenvectorIndexSet`, `Papers.arxiv_2508_15628.IsAdaptedBasis`,
  `Papers.arxiv_2508_15628.exists_adaptedBasis`,
  `Papers.arxiv_2508_15628.IsAdaptedBasis.eigenvectorIndexSet_span`: $\pm 1$-eigenspaces on $L$,
  $I_\beta$, and existence of adapted bases.
- `Papers.arxiv_2508_15628.IsType1`, `Papers.arxiv_2508_15628.IsType2`,
  `Papers.arxiv_2508_15628.IsType3`, `Papers.arxiv_2508_15628.IsType4`,
  `Papers.arxiv_2508_15628.isType1_iff_exists_basis`,
  `Papers.arxiv_2508_15628.isType1_iff_of_adapted`,
  `Papers.arxiv_2508_15628.isType2_iff_of_adapted`,
  `Papers.arxiv_2508_15628.isType3_iff_of_adapted`,
  `Papers.arxiv_2508_15628.isType4_iff_of_adapted`,
  `Papers.arxiv_2508_15628.isType_exhaustive`,
  `Papers.arxiv_2508_15628.isType4_iff_forall_basis`,
  `Papers.arxiv_2508_15628.lemma_v_eq_zero`: classification into Types 1–4, basis-independence
  across adapted bases, exhaustive mutually exclusive partition, and eigenvector-vanishing
  criterion for Type 4.
- `Papers.arxiv_2508_15628.linearExtendOnGrassmann`,
  `Papers.arxiv_2508_15628.lemma_linear_trans_for_end`,
  `Papers.arxiv_2508_15628.endomorphismOfAntiComm`,
  `Papers.arxiv_2508_15628.automorphismOfAntiCommInvolutive`,
  `Papers.arxiv_2508_15628.exists_orderLeTwo_algEquiv_iff_antiComm_involutive`: sorted linear
  extension on $B_E$, anticommutation criterion for algebra endomorphisms, and order-$\le 2$
  automorphism construction.

## Source correspondence

Cites `Automorphism_and_gradings_-_a_survey.tex`
(`arXiv:2508.15628`):

- Section 2.2 (lines 267–278): duality between $\mathbb{Z}_2$-gradings and automorphisms of order
  $\le 2$, and correspondence between homogeneous $\mathbb{Z}_2$-gradings on $E$ and
  $\varphi(e_i) = \pm e_i$ — `inducedZ2Grading`, `gradedAlgebraInducedZ2Grading`,
  `duality_involution_to_grading`, `duality_grading_to_involution`, `gradedAlgEquivOfConj`,
  `conj_of_gradedAlgEquiv`, `forall_grassmannGen_mem_inducedZ2Grading_iff`,
  `homogeneous_grading_to_automorphism_pm`.
- Section 2.2 (lines 280–289): generator decomposition $e_i = a_i + (e_i - a_i)$ with
  $a_i = (e_i + \varphi(e_i))/2$ — `generatorEvenPart`, `generatorEvenPart_add_sub`,
  `map_grassmannGen_eq_neg_add_two_smul`, `map_generatorEvenPart`,
  `generatorEvenPart_mem_inducedZ2Grading_zero`, `map_sub_generatorEvenPart`,
  `sub_generatorEvenPart_mem_inducedZ2Grading_one`, `erratum_unparenthesized_generatorEvenPart`.
- Section 2.2, Definition (lines 291–297): automorphisms of canonical type and equivalence with
  $a_i \in E_{(1)}$ for all $i$ — `IsCanonicalType`, `isCanonicalType_iff_forall_basis`,
  `isCanonicalType_iff_generatorEvenPart_mem`.
- Section 2.2 (lines 299–324) and Lemma 6 (lines 328–336): eigenspace intersections
  $L(t) = L \cap E(t)$, adapted bases, eigenvector index set $I_\beta$, classification into Types
  1–4, and characterization of Type 4 via vanishing of $\pm 1$-eigenvectors in $L$ —
  `posEigenspaceL`, `negEigenspaceL`, `eigenspaceL`, `disjoint_posEigenspaceL_negEigenspaceL`,
  `eigenvectorIndexSet`, `IsAdaptedBasis`, `exists_adaptedBasis`,
  `IsAdaptedBasis.eigenvectorIndexSet_span`, `IsType1`, `IsType2`, `IsType3`, `IsType4`,
  `isType1_iff_exists_basis`, `isType1_iff_of_adapted`, `isType2_iff_of_adapted`,
  `isType3_iff_of_adapted`, `isType4_iff_of_adapted`, `isType_exhaustive`,
  `isType4_iff_forall_basis`, `lemma_v_eq_zero`.
- Section 3, Lemma 7
  (lines 343–410): sorted linear extension along $B_E$, anticommutation criterion for algebra
  endomorphisms, and involutive anticommuting construction of order-$\le 2$ automorphisms —
  `linearExtendOnGrassmann`, `lemma_linear_trans_for_end`, `endomorphismOfAntiComm`,
  `automorphismOfAntiCommInvolutive`, `exists_orderLeTwo_algEquiv_iff_antiComm_involutive`.

## Formalization Notes

- Section 2.2, line 284 (`arXiv:2508.15628`): the text writes
  `Setting $a_i = e_i + \varphi(e_i)/2$` without parentheses around $e_i + \varphi(e_i)$, whereas
  the preceding decomposition on line 282, all three bulleted identities on lines 286–288
  ($\varphi(e_i) = -e_i + 2 a_i$, $\varphi(a_i) = a_i$, and $\varphi(e_i - a_i) = -(e_i - a_i)$),
  and the canonical-type equivalence on line 296 require the parenthesized even projection
  $a_i = (e_i + \varphi(e_i))/2$, formalized as `generatorEvenPart`. The theorem
  `erratum_unparenthesized_generatorEvenPart` exhibits on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` with its
  canonical parity involution that the literal unparenthesized expression
  $a_{\mathrm{lit}} = e_1 + \varphi(e_1)/2$ fails both $-e_1 + 2 a_{\mathrm{lit}} = \varphi(e_1)$
  and $\varphi(a_{\mathrm{lit}}) = a_{\mathrm{lit}}$.
-/

public section

open scoped GradedAlgebra

namespace Papers.arxiv_2508_15628

/-! ### 1. Duality between $\mathbb{Z}_2$-gradings and automorphisms of order $\le 2$ -/

section AlgebraDuality

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The $\mathbb{Z}_2$-grading $A_\varphi = A_{0,\varphi} \oplus A_{1,\varphi}$ on an `F`-algebra
`A` associated to an `F`-algebra automorphism `φ : A ≃ₐ[F] A`, whose degree-`0` and degree-`1`
subspaces are the `+1`- and `-1`-eigenspaces of `φ`. -/
@[expose] def inducedZ2Grading (φ : A ≃ₐ[F] A) : ZMod 2 → Submodule F A :=
  Superalgebra.involutionGrading φ.toLinearMap

/-- Definitional unfolding of `inducedZ2Grading`. -/
theorem inducedZ2Grading_def (φ : A ≃ₐ[F] A) :
    inducedZ2Grading φ = Superalgebra.involutionGrading φ.toLinearMap := rfl

@[simp, grind =]
theorem mem_inducedZ2Grading_zero_iff {φ : A ≃ₐ[F] A} {x : A} :
    x ∈ inducedZ2Grading φ 0 ↔ φ x = x := by
  rw [inducedZ2Grading_def, Superalgebra.mem_involutionGrading_zero_iff,
    AlgEquiv.toLinearMap_apply]

@[simp, grind =]
theorem mem_inducedZ2Grading_one_iff {φ : A ≃ₐ[F] A} {x : A} :
    x ∈ inducedZ2Grading φ 1 ↔ φ x = -x := by
  rw [inducedZ2Grading_def, Superalgebra.mem_involutionGrading_one_iff,
    AlgEquiv.toLinearMap_apply]

/-- An element `x : A` belongs to some homogeneous component `inducedZ2Grading φ d` if and only if
`φ x = x` or `φ x = -x`. -/
theorem exists_mem_inducedZ2Grading_iff {φ : A ≃ₐ[F] A} {x : A} :
    (∃ d : ZMod 2, x ∈ inducedZ2Grading φ d) ↔ φ x = x ∨ φ x = -x := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
    · exact Or.inl (mem_inducedZ2Grading_zero_iff.mp hd)
    · exact Or.inr (mem_inducedZ2Grading_one_iff.mp hd)
  · rcases h with h0 | h1
    · exact ⟨0, mem_inducedZ2Grading_zero_iff.mpr h0⟩
    · exact ⟨1, mem_inducedZ2Grading_one_iff.mpr h1⟩

/-- Over a field `F` with `ringChar F ≠ 2`, any involutive `F`-algebra automorphism `φ : A ≃ₐ[F] A`
(`∀ x, φ (φ x) = x`) equips `A` with an internal `GradedAlgebra (inducedZ2Grading φ)` structure. -/
@[expose, instance_reducible]
def gradedAlgebraInducedZ2Grading (hchar : ringChar F ≠ 2) {φ : A ≃ₐ[F] A}
    (hφ : ∀ x, φ (φ x) = x) : GradedAlgebra (inducedZ2Grading φ) :=
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  Superalgebra.gradedAlgebraInvolutionGrading hφ

/-- Over a field `F` with `ringChar F ≠ 2`, taking the parity involution automorphism of
`inducedZ2Grading φ` recovers the involutive `F`-algebra automorphism `φ`. -/
theorem duality_involution_to_grading (hchar : ringChar F ≠ 2) {φ : A ≃ₐ[F] A}
    (hφ : ∀ x, φ (φ x) = x) :
    let _ := gradedAlgebraInducedZ2Grading hchar hφ
    Superalgebra.parityInvolutionAlgEquiv (inducedZ2Grading φ) = φ := by
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  exact Superalgebra.parityInvolution_involutionGrading_algEquiv hφ

/-- Over a field `F` with `ringChar F ≠ 2`, taking the $\pm 1$-eigenspace grading
`inducedZ2Grading` of `Superalgebra.parityInvolutionAlgEquiv 𝒜` recovers the original
$\mathbb{Z}_2$-grading `𝒜`. -/
theorem duality_grading_to_involution (hchar : ringChar F ≠ 2)
    (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜] :
    inducedZ2Grading (Superalgebra.parityInvolutionAlgEquiv 𝒜) = 𝒜 := by
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  rw [inducedZ2Grading_def]
  exact Superalgebra.involutionGrading_parityInvolution 𝒜

/-- The parity involution automorphism `Superalgebra.parityInvolutionAlgEquiv 𝒜` of any
`ZMod 2`-graded `F`-algebra has order at most `2`. -/
@[grind =]
theorem parityInvolutionAlgEquiv_involutive (𝒜 : ZMod 2 → Submodule F A) [GradedAlgebra 𝒜]
    (x : A) :
    Superalgebra.parityInvolutionAlgEquiv 𝒜 (Superalgebra.parityInvolutionAlgEquiv 𝒜 x) = x := by
  rw [Superalgebra.parityInvolutionAlgEquiv_apply, Superalgebra.parityInvolutionAlgEquiv_apply,
    Superalgebra.parityInvolution_involutive]

end AlgebraDuality

section GradedEquivConj

variable {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]

/-- Over a field `F` with `ringChar F ≠ 2`, an `F`-algebra equivalence `e : A ≃ₐ[F] B` intertwining
two involutive `F`-algebra automorphisms `φA` and `φB` lifts to a graded `F`-algebra equivalence
between `inducedZ2Grading φA` and `inducedZ2Grading φB`. -/
@[expose] def gradedAlgEquivOfConj (hchar : ringChar F ≠ 2)
    {φA : A ≃ₐ[F] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[F] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[F] B) (hconj : ∀ x, φB (e x) = e (φA x)) :
    let _ := gradedAlgebraInducedZ2Grading hchar hφA
    let _ := gradedAlgebraInducedZ2Grading hchar hφB
    inducedZ2Grading φA ≃ₐᵍ[F] inducedZ2Grading φB :=
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  Superalgebra.gradedAlgEquivOfConj hφA hφB e hconj

/-- Definitional unfolding of `gradedAlgEquivOfConj`. -/
theorem gradedAlgEquivOfConj_def (hchar : ringChar F ≠ 2)
    {φA : A ≃ₐ[F] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[F] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[F] B) (hconj : ∀ x, φB (e x) = e (φA x)) :
    let _ := gradedAlgebraInducedZ2Grading hchar hφA
    let _ := gradedAlgebraInducedZ2Grading hchar hφB
    gradedAlgEquivOfConj hchar hφA hφB e hconj =
      (let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
       Superalgebra.gradedAlgEquivOfConj hφA hφB e hconj) := rfl

@[simp, grind =]
theorem gradedAlgEquivOfConj_apply (hchar : ringChar F ≠ 2)
    {φA : A ≃ₐ[F] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[F] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[F] B) (hconj : ∀ x, φB (e x) = e (φA x)) (x : A) :
    gradedAlgEquivOfConj hchar hφA hφB e hconj x = e x := by
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  exact Superalgebra.gradedAlgEquivOfConj_apply hφA hφB e hconj x

theorem gradedAlgEquivOfConj_symm_apply (hchar : ringChar F ≠ 2)
    {φA : A ≃ₐ[F] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[F] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[F] B) (hconj : ∀ x, φB (e x) = e (φA x)) (y : B) :
    let _ := gradedAlgebraInducedZ2Grading hchar hφA
    let _ := gradedAlgebraInducedZ2Grading hchar hφB
    GradedAlgEquiv.symm (gradedAlgEquivOfConj hchar hφA hφB e hconj) y = e.symm y := by
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  exact Superalgebra.gradedAlgEquivOfConj_symm_apply hφA hφB e hconj y

theorem gradedAlgEquivOfConj_toAlgEquiv (hchar : ringChar F ≠ 2)
    {φA : A ≃ₐ[F] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[F] B} (hφB : ∀ y, φB (φB y) = y)
    (e : A ≃ₐ[F] B) (hconj : ∀ x, φB (e x) = e (φA x)) :
    let _ := gradedAlgebraInducedZ2Grading hchar hφA
    let _ := gradedAlgebraInducedZ2Grading hchar hφB
    (gradedAlgEquivOfConj hchar hφA hφB e hconj).toAlgEquiv = e := by
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  exact Superalgebra.gradedAlgEquivOfConj_toAlgEquiv hφA hφB e hconj

/-- Over a field `F` with `ringChar F ≠ 2`, every graded `F`-algebra equivalence between
`inducedZ2Grading φA` and `inducedZ2Grading φB` intertwines the involutive automorphisms `φA` and
`φB`. -/
theorem conj_of_gradedAlgEquiv (hchar : ringChar F ≠ 2)
    {φA : A ≃ₐ[F] A} (hφA : ∀ x, φA (φA x) = x)
    {φB : B ≃ₐ[F] B} (hφB : ∀ y, φB (φB y) = y) :
    let _ := gradedAlgebraInducedZ2Grading hchar hφA
    let _ := gradedAlgebraInducedZ2Grading hchar hφB
    ∀ (e : inducedZ2Grading φA ≃ₐᵍ[F] inducedZ2Grading φB) (x : A),
      φB (e x) = e (φA x) := by
  intro instA instB e x
  have hinter := @Superalgebra.conj_of_gradedAlgEquiv F A B _ _ _ _ _
    (inducedZ2Grading φA) (inducedZ2Grading φB) instA instB e x
  have hA := duality_involution_to_grading hchar hφA
  have hB := duality_involution_to_grading hchar hφB
  dsimp only at hA hB
  rw [hB, hA] at hinter
  exact hinter

end GradedEquivConj

section HomogeneousGrassmannDuality

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- Every Grassmann generator `grassmannGen b i` belongs to a homogeneous component of
`inducedZ2Grading φ` if and only if `φ (grassmannGen b i) = grassmannGen b i` or
`φ (grassmannGen b i) = -grassmannGen b i` for every `i : ℕ+`. -/
theorem forall_grassmannGen_mem_inducedZ2Grading_iff (b : Module.Basis ℕ+ F L)
    (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    (∀ i : ℕ+, ∃ d : ZMod 2, grassmannGen b i ∈ inducedZ2Grading φ d) ↔
      ∀ i : ℕ+, φ (grassmannGen b i) = grassmannGen b i ∨
        φ (grassmannGen b i) = -grassmannGen b i :=
  forall_congr' fun _ ↦ exists_mem_inducedZ2Grading_iff

/-- Any `F`-algebra automorphism `φ` of `ExteriorAlgebra F L` sending each generator
`grassmannGen b i` to `± grassmannGen b i` has order at most `2`. -/
theorem involutive_of_map_grassmannGen_eq_self_or_neg (b : Module.Basis ℕ+ F L)
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (hgen : ∀ i : ℕ+, φ (grassmannGen b i) = grassmannGen b i ∨
      φ (grassmannGen b i) = -grassmannGen b i) :
    ∀ x, φ (φ x) = x := by
  have hcomp : φ.toAlgHom.comp φ.toAlgHom = AlgHom.id F (ExteriorAlgebra F L) := by
    refine ExteriorAlgebra.hom_ext_basis b fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
      ← grassmannGen_def]
    rcases hgen i with hpos | hneg
    · rw [hpos, hpos]
    · rw [hneg, map_neg, hneg, neg_neg]
  intro x
  exact AlgHom.congr_fun hcomp x

/-- Over a field `F` with `ringChar F ≠ 2`, any $\mathbb{Z}_2$-grading `𝒜` on
`ExteriorAlgebra F L` in which every generator `grassmannGen b i` is homogeneous corresponds under
`Superalgebra.parityInvolutionAlgEquiv` to an involutive automorphism `φ` recovering
`inducedZ2Grading φ = 𝒜` and satisfying `φ (grassmannGen b i) = ± grassmannGen b i` for all `i`. -/
theorem homogeneous_grading_to_automorphism_pm (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L)
    (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)) [GradedAlgebra 𝒜]
    (h𝒜 : ∀ i : ℕ+, ∃ d : ZMod 2, grassmannGen b i ∈ 𝒜 d) :
    let φ := Superalgebra.parityInvolutionAlgEquiv 𝒜
    (∀ x, φ (φ x) = x) ∧
      inducedZ2Grading φ = 𝒜 ∧
      ∀ i : ℕ+, φ (grassmannGen b i) = grassmannGen b i ∨
        φ (grassmannGen b i) = -grassmannGen b i := by
  refine ⟨parityInvolutionAlgEquiv_involutive 𝒜, duality_grading_to_involution hchar 𝒜, fun i ↦ ?_⟩
  obtain ⟨d, hd⟩ := h𝒜 i
  rw [Superalgebra.parityInvolutionAlgEquiv_apply]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  · exact Or.inl (Superalgebra.parityInvolution_of_mem_zero 𝒜 hd)
  · exact Or.inr (Superalgebra.parityInvolution_of_mem_one 𝒜 hd)

end HomogeneousGrassmannDuality

/-! ### 2. Generator decomposition $a_i = (e_i + \varphi(e_i))/2$ and source discrepancy -/

section GeneratorEvenPart

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- The even projection $a_i = \frac{1}{2}(e_i + \varphi(e_i))$ of the `i`-th Grassmann generator
`grassmannGen b i` under an `F`-algebra endomorphism `φ` of `ExteriorAlgebra F L`. -/
@[expose] noncomputable def generatorEvenPart
    (φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) (i : ℕ+) : ExteriorAlgebra F L :=
  (2 : F)⁻¹ • (grassmannGen b i + φ (grassmannGen b i))

/-- Definitional unfolding of `generatorEvenPart`. -/
theorem generatorEvenPart_def
    (φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    generatorEvenPart φ b i = (2 : F)⁻¹ • (grassmannGen b i + φ (grassmannGen b i)) := rfl

/-- Over a field `F` with `ringChar F ≠ 2`, the complementary difference
`grassmannGen b i - generatorEvenPart φ b i` equals $\frac{1}{2}(e_i - \varphi(e_i))$. -/
theorem sub_generatorEvenPart (hchar : ringChar F ≠ 2)
    (φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    grassmannGen b i - generatorEvenPart φ b i =
      (2 : F)⁻¹ • (grassmannGen b i - φ (grassmannGen b i)) := by
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  have he : grassmannGen b i = (2 : F)⁻¹ • (grassmannGen b i + grassmannGen b i) := by
    rw [← two_smul F (grassmannGen b i), smul_smul, inv_mul_cancel₀ htwo, one_smul]
  conv_lhs => rw [he, generatorEvenPart_def]
  rw [← smul_sub, add_sub_add_left_eq_sub]

/-- Over a field `F` with `ringChar F ≠ 2`, every generator `grassmannGen b i` decomposes as
$e_i = a_i + (e_i - a_i)$ where $e_i - a_i = \frac{1}{2}(e_i - \varphi(e_i))$. -/
theorem generatorEvenPart_add_sub (hchar : ringChar F ≠ 2)
    (φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    generatorEvenPart φ b i + (grassmannGen b i - generatorEvenPart φ b i) = grassmannGen b i ∧
      grassmannGen b i - generatorEvenPart φ b i =
        (2 : F)⁻¹ • (grassmannGen b i - φ (grassmannGen b i)) :=
  ⟨add_sub_cancel _ _, sub_generatorEvenPart hchar φ b i⟩

/-- Over a field `F` with `ringChar F ≠ 2`, $\varphi(e_i) = -e_i + 2 a_i$ for every `i : ℕ+`. -/
theorem map_grassmannGen_eq_neg_add_two_smul (hchar : ringChar F ≠ 2)
    (φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    φ (grassmannGen b i) = -grassmannGen b i + (2 : F) • generatorEvenPart φ b i := by
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  rw [generatorEvenPart_def, smul_smul, mul_inv_cancel₀ htwo, one_smul, neg_add_cancel_left]

/-- For an involutive automorphism `φ` (`∀ x, φ (φ x) = x`), `φ` fixes `generatorEvenPart`. -/
theorem map_generatorEvenPart {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (hφ : ∀ x, φ (φ x) = x) (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    φ (generatorEvenPart φ.toAlgHom b i) = generatorEvenPart φ.toAlgHom b i := by
  rw [generatorEvenPart_def, map_smul, map_add, AlgEquiv.toAlgHom_apply, hφ, add_comm]

/-- For an involutive automorphism `φ`, `generatorEvenPart φ.toAlgHom b i` has degree `0` in
`inducedZ2Grading φ`. -/
theorem generatorEvenPart_mem_inducedZ2Grading_zero
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (hφ : ∀ x, φ (φ x) = x) (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    generatorEvenPart φ.toAlgHom b i ∈ inducedZ2Grading φ 0 :=
  mem_inducedZ2Grading_zero_iff.mpr (map_generatorEvenPart hφ b i)

/-- Over a field `F` with `ringChar F ≠ 2`, an involutive automorphism `φ` negates
`grassmannGen b i - generatorEvenPart φ.toAlgHom b i`. -/
theorem map_sub_generatorEvenPart (hchar : ringChar F ≠ 2)
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (hφ : ∀ x, φ (φ x) = x) (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    φ (grassmannGen b i - generatorEvenPart φ.toAlgHom b i) =
      -(grassmannGen b i - generatorEvenPart φ.toAlgHom b i) := by
  rw [sub_generatorEvenPart hchar φ.toAlgHom b i, map_smul, map_sub, AlgEquiv.toAlgHom_apply,
    hφ, ← smul_neg, neg_sub]

/-- Over a field `F` with `ringChar F ≠ 2`, `grassmannGen b i - generatorEvenPart φ.toAlgHom b i`
has degree `1` in `inducedZ2Grading φ` for any involutive automorphism `φ`. -/
theorem sub_generatorEvenPart_mem_inducedZ2Grading_one (hchar : ringChar F ≠ 2)
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (hφ : ∀ x, φ (φ x) = x) (b : Module.Basis ℕ+ F L) (i : ℕ+) :
    grassmannGen b i - generatorEvenPart φ.toAlgHom b i ∈ inducedZ2Grading φ 1 :=
  mem_inducedZ2Grading_one_iff.mpr (map_sub_generatorEvenPart hchar hφ b i)

end GeneratorEvenPart

section ErratumCounterexample

/-- On the countable-dimensional rational Grassmann algebra `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` with
standard basis `b = Finsupp.basisSingleOne` and canonical order-`2` parity involution `φ`, the
literal unparenthesized expression $a_{\mathrm{lit}} = e_1 + \frac{1}{2} \varphi(e_1)$ satisfies
neither $-e_1 + 2 a_{\mathrm{lit}} = \varphi(e_1)$ nor $\varphi(a_{\mathrm{lit}}) =
a_{\mathrm{lit}}$. -/
theorem erratum_unparenthesized_generatorEvenPart :
    let b : Module.Basis ℕ+ ℚ (ℕ+ →₀ ℚ) := Finsupp.basisSingleOne
    let φ : ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) ≃ₐ[ℚ] ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) :=
      Superalgebra.parityInvolutionAlgEquiv (canonicalGrassmannGrading ℚ (ℕ+ →₀ ℚ))
    let aLit : ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) :=
      grassmannGen b 1 + (2 : ℚ)⁻¹ • φ (grassmannGen b 1)
    (∀ x, φ (φ x) = x) ∧
      φ ≠ AlgEquiv.refl ∧
      -grassmannGen b 1 + (2 : ℚ) • aLit ≠ φ (grassmannGen b 1) ∧
      φ aLit ≠ aLit := by
  intro b φ aLit
  have he_ne : grassmannGen b 1 ≠ 0 := grassmannGen_ne_zero b 1
  have hφe : φ (grassmannGen b 1) = -grassmannGen b 1 := by
    rw [Superalgebra.parityInvolutionAlgEquiv_apply]
    exact Superalgebra.parityInvolution_of_mem_one (canonicalGrassmannGrading ℚ (ℕ+ →₀ ℚ))
      (grassmannGen_mem_canonical_one b 1)
  have haLit : aLit = (2 : ℚ)⁻¹ • grassmannGen b 1 := by
    change grassmannGen b 1 + (2 : ℚ)⁻¹ • φ (grassmannGen b 1) = (2 : ℚ)⁻¹ • grassmannGen b 1
    rw [hφe, smul_neg]
    calc grassmannGen b 1 + -((2 : ℚ)⁻¹ • grassmannGen b 1)
        = ((1 : ℚ) - (2 : ℚ)⁻¹) • grassmannGen b 1 := by
          rw [sub_smul, one_smul, sub_eq_add_neg]
      _ = (2 : ℚ)⁻¹ • grassmannGen b 1 := by norm_num
  refine ⟨parityInvolutionAlgEquiv_involutive _, ?_, ?_, ?_⟩
  · intro hrefl
    have hfix : φ (grassmannGen b 1) = grassmannGen b 1 := by
      rw [hrefl]
      rfl
    rw [hφe] at hfix
    have h2 : (2 : ℚ) • grassmannGen b 1 = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hfix.symm
    exact he_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  · rw [haLit, smul_smul]
    norm_num
    rw [hφe]
    exact fun h ↦ he_ne (neg_eq_zero.mp h.symm)
  · rw [haLit, map_smul, hφe, smul_neg]
    intro heq
    have h2 : (2 : ℚ) • ((2 : ℚ)⁻¹ • grassmannGen b 1) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp heq.symm
    rw [smul_smul] at h2
    norm_num at h2
    exact he_ne h2

end ErratumCounterexample

/-! ### 3. Automorphisms of canonical type -/

section CanonicalType

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- An `F`-algebra endomorphism `φ` of `ExteriorAlgebra F L` is of **canonical type** if it maps
every linear generator `ExteriorAlgebra.ι F v` ($v \in L$) into the odd canonical component
`canonicalGrassmannGrading F L 1` ($E_{(1)}$). -/
@[expose] def IsCanonicalType (φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L) : Prop :=
  ∀ v : L, φ (ExteriorAlgebra.ι F v) ∈ canonicalGrassmannGrading F L 1

/-- Definitional unfolding of `IsCanonicalType`. -/
theorem isCanonicalType_def (φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L) :
    IsCanonicalType φ = ∀ v : L, φ (ExteriorAlgebra.ι F v) ∈ canonicalGrassmannGrading F L 1 := rfl

@[grind =]
theorem isCanonicalType_iff {φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L} :
    IsCanonicalType φ ↔ ∀ v : L, φ (ExteriorAlgebra.ι F v) ∈ canonicalGrassmannGrading F L 1 :=
  Iff.rfl

/-- Relative to any `F`-basis `b : Module.Basis ι F L`, `IsCanonicalType φ` holds if and only if
`φ (ExteriorAlgebra.ι F (b i)) ∈ canonicalGrassmannGrading F L 1` for every `i : ι`. -/
theorem isCanonicalType_iff_forall_basis_ι {ι : Type*} (b : Module.Basis ι F L)
    {φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L} :
    IsCanonicalType φ ↔
      ∀ i : ι, φ (ExteriorAlgebra.ι F (b i)) ∈ canonicalGrassmannGrading F L 1 := by
  refine ⟨fun h i ↦ h (b i), fun h v ↦ ?_⟩
  have hv : v = ∑ i ∈ (b.repr v).support, (b.repr v i) • b i := by
    have hlin := b.linearCombination_repr v
    rw [Finsupp.linearCombination_apply] at hlin
    exact hlin.symm
  rw [hv, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul, map_smul]
  exact Submodule.smul_mem _ _ (h i)

/-- Relative to a `ℕ+`-indexed basis `b : Module.Basis ℕ+ F L`, `IsCanonicalType φ` holds if and
only if `φ (grassmannGen b i) ∈ canonicalGrassmannGrading F L 1` for every `i : ℕ+`. -/
theorem isCanonicalType_iff_forall_basis (b : Module.Basis ℕ+ F L)
    {φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L} :
    IsCanonicalType φ ↔
      ∀ i : ℕ+, φ (grassmannGen b i) ∈ canonicalGrassmannGrading F L 1 := by
  rw [isCanonicalType_iff_forall_basis_ι b]
  exact forall_congr' fun i ↦ by rw [grassmannGen_def]

/-- Over a field `F` with `ringChar F ≠ 2`, an `F`-algebra endomorphism `φ` of
`ExteriorAlgebra F L` is of canonical type if and only if `generatorEvenPart φ b i` lies in
`canonicalGrassmannGrading F L 1` for every `i : ℕ+`. -/
theorem isCanonicalType_iff_generatorEvenPart_mem (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {φ : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L} :
    IsCanonicalType φ ↔
      ∀ i : ℕ+, generatorEvenPart φ b i ∈ canonicalGrassmannGrading F L 1 := by
  rw [isCanonicalType_iff_forall_basis b]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · rw [generatorEvenPart_def]
    exact Submodule.smul_mem _ _ (add_mem (grassmannGen_mem_canonical_one b i) (h i))
  · rw [map_grassmannGen_eq_neg_add_two_smul hchar φ b i]
    exact add_mem (neg_mem (grassmannGen_mem_canonical_one b i)) (Submodule.smul_mem _ _ (h i))

end CanonicalType

/-! ### 4. Eigenspaces on $L$, adapted bases, Types 1–4, and eigenvector criterion -/

section EigenspacesAndTypes

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- The `+1`-eigenspace intersection $L(1) = \{v \in L \mid \varphi(\iota(v)) = \iota(v)\}$ of an
automorphism `φ` of `ExteriorAlgebra F L` with `L`. -/
@[expose] def posEigenspaceL (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) : Submodule F L :=
  (inducedZ2Grading φ 0).comap (ExteriorAlgebra.ι F)

/-- Definitional unfolding of `posEigenspaceL`. -/
theorem posEigenspaceL_def (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    posEigenspaceL φ = (inducedZ2Grading φ 0).comap (ExteriorAlgebra.ι F) := rfl

@[simp, grind =]
theorem mem_posEigenspaceL_iff {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} {v : L} :
    v ∈ posEigenspaceL φ ↔ φ (ExteriorAlgebra.ι F v) = ExteriorAlgebra.ι F v := by
  rw [posEigenspaceL_def, Submodule.mem_comap, mem_inducedZ2Grading_zero_iff]

/-- The `-1`-eigenspace intersection $L(-1) = \{v \in L \mid \varphi(\iota(v)) = -\iota(v)\}$ of an
automorphism `φ` of `ExteriorAlgebra F L` with `L`. -/
@[expose] def negEigenspaceL (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) : Submodule F L :=
  (inducedZ2Grading φ 1).comap (ExteriorAlgebra.ι F)

/-- Definitional unfolding of `negEigenspaceL`. -/
theorem negEigenspaceL_def (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    negEigenspaceL φ = (inducedZ2Grading φ 1).comap (ExteriorAlgebra.ι F) := rfl

@[simp, grind =]
theorem mem_negEigenspaceL_iff {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} {v : L} :
    v ∈ negEigenspaceL φ ↔ φ (ExteriorAlgebra.ι F v) = -ExteriorAlgebra.ι F v := by
  rw [negEigenspaceL_def, Submodule.mem_comap, mem_inducedZ2Grading_one_iff]

/-- The sum $L(1) + L(-1)$ of the `+1`- and `-1`-eigenspace intersections of `φ` on `L`. -/
@[expose] def eigenspaceL (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) : Submodule F L :=
  posEigenspaceL φ ⊔ negEigenspaceL φ

/-- Definitional unfolding of `eigenspaceL`. -/
theorem eigenspaceL_def (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    eigenspaceL φ = posEigenspaceL φ ⊔ negEigenspaceL φ := rfl

/-- Over a field `F` with `ringChar F ≠ 2`, the eigenspace intersections `posEigenspaceL φ` and
`negEigenspaceL φ` are disjoint ($L(1) \cap L(-1) = \{0\}$). -/
theorem disjoint_posEigenspaceL_negEigenspaceL (hchar : ringChar F ≠ 2)
    (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    Disjoint (posEigenspaceL φ) (negEigenspaceL φ) := by
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  refine Submodule.disjoint_def.mpr fun v hv0 hv1 ↦ ?_
  rw [mem_posEigenspaceL_iff] at hv0
  rw [mem_negEigenspaceL_iff] at hv1
  have hadd : ExteriorAlgebra.ι F ((2 : F) • v) = 0 := by
    rw [two_smul, map_add]
    exact eq_neg_iff_add_eq_zero.mp (hv0.symm.trans hv1)
  rw [ExteriorAlgebra.ι_eq_zero_iff, smul_eq_zero] at hadd
  exact hadd.resolve_left htwo

/-- The index set $I_\beta = \{n \in \mathbb{N}_+ \mid \varphi(e_n) = \pm e_n\}$ of basis vectors in
`b : Module.Basis ℕ+ F L` that are $\pm 1$-eigenvectors of `φ`. -/
@[expose] def eigenvectorIndexSet (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) : Set ℕ+ :=
  {n : ℕ+ | φ (grassmannGen b n) = grassmannGen b n ∨ φ (grassmannGen b n) = -grassmannGen b n}

/-- Definitional unfolding of `eigenvectorIndexSet`. -/
theorem eigenvectorIndexSet_def (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) :
    eigenvectorIndexSet φ b =
      {n : ℕ+ | φ (grassmannGen b n) = grassmannGen b n ∨
        φ (grassmannGen b n) = -grassmannGen b n} := rfl

@[simp, grind =]
theorem mem_eigenvectorIndexSet_iff {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    {b : Module.Basis ℕ+ F L} {n : ℕ+} :
    n ∈ eigenvectorIndexSet φ b ↔
      φ (grassmannGen b n) = grassmannGen b n ∨ φ (grassmannGen b n) = -grassmannGen b n :=
  Iff.rfl

/-- An index `n : ℕ+` belongs to `eigenvectorIndexSet φ b` if and only if `b n` lies in
`posEigenspaceL φ` or `negEigenspaceL φ`. -/
theorem mem_eigenvectorIndexSet_iff_mem_eigenspace
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} {b : Module.Basis ℕ+ F L} {n : ℕ+} :
    n ∈ eigenvectorIndexSet φ b ↔ b n ∈ posEigenspaceL φ ∨ b n ∈ negEigenspaceL φ := by
  rw [mem_eigenvectorIndexSet_iff, grassmannGen_def, mem_posEigenspaceL_iff,
    mem_negEigenspaceL_iff]

/-- Decomposition of `eigenvectorIndexSet φ b` into its `+1`- and `-1`-eigenvector index sets. -/
theorem eigenvectorIndexSet_eq_union (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) :
    eigenvectorIndexSet φ b =
      {n : ℕ+ | b n ∈ posEigenspaceL φ} ∪ {n : ℕ+ | b n ∈ negEigenspaceL φ} := by
  ext n
  exact mem_eigenvectorIndexSet_iff_mem_eigenspace

/-- Every basis vector indexed by `eigenvectorIndexSet φ b` belongs to `eigenspaceL φ`. -/
theorem basis_mem_eigenspaceL_of_mem_eigenvectorIndexSet
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} {b : Module.Basis ℕ+ F L} {n : ℕ+}
    (hn : n ∈ eigenvectorIndexSet φ b) : b n ∈ eigenspaceL φ := by
  rw [eigenspaceL_def]
  rcases mem_eigenvectorIndexSet_iff_mem_eigenspace.mp hn with hp | hm
  · exact Submodule.mem_sup_left hp
  · exact Submodule.mem_sup_right hm

/-- A basis `b : Module.Basis ℕ+ F L` is **adapted** to `φ` if `b ∩ L(1)` spans `L(1)` and
`b ∩ L(-1)` spans `L(-1)`. -/
@[expose] def IsAdaptedBasis (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) : Prop :=
  Submodule.span F (b '' {n : ℕ+ | b n ∈ posEigenspaceL φ}) = posEigenspaceL φ ∧
    Submodule.span F (b '' {n : ℕ+ | b n ∈ negEigenspaceL φ}) = negEigenspaceL φ

/-- Definitional unfolding of `IsAdaptedBasis`. -/
theorem isAdaptedBasis_def (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L)
    (b : Module.Basis ℕ+ F L) :
    IsAdaptedBasis φ b =
      (Submodule.span F (b '' {n : ℕ+ | b n ∈ posEigenspaceL φ}) = posEigenspaceL φ ∧
        Submodule.span F (b '' {n : ℕ+ | b n ∈ negEigenspaceL φ}) = negEigenspaceL φ) := rfl

private lemma span_basis_image_eq_of_emb (b : Module.Basis ℕ+ F L) (S : Submodule F L)
    {ιS : Type*} (bS : Module.Basis ιS F S) (emb : ιS → ℕ+)
    (hemb : ∀ i, b (emb i) = (bS i : L)) :
    Submodule.span F (b '' {n : ℕ+ | b n ∈ S}) = S := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
  · rintro _ ⟨n, hn, rfl⟩; exact hn
  · have hspanS : (⟨v, hv⟩ : S) ∈ Submodule.span F (Set.range bS) := by
      rw [bS.span_eq]; trivial
    have hmapS := Submodule.mem_map_of_mem (f := S.subtype) hspanS
    rw [Submodule.map_span] at hmapS
    refine Submodule.span_mono ?_ hmapS
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨emb i, by rw [Set.mem_ofPred_eq, hemb i]; exact (bS i).2, hemb i⟩

/-- Over a field `F` with `ringChar F ≠ 2`, every `F`-vector space `L` admitting a `ℕ+`-indexed
basis admits a `ℕ+`-indexed basis adapted to `φ`. -/
theorem exists_adaptedBasis (hchar : ringChar F ≠ 2) (hb₀ : Nonempty (Module.Basis ℕ+ F L))
    (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    ∃ b : Module.Basis ℕ+ F L, IsAdaptedBasis φ b := by
  obtain ⟨b₀⟩ := hb₀
  let P := posEigenspaceL φ
  let N := negEigenspaceL φ
  let E := eigenspaceL φ
  have hdisj : Disjoint P N := disjoint_posEigenspaceL_negEigenspaceL hchar φ
  obtain ⟨W, hEW⟩ := Submodule.exists_isCompl E
  let bP := Module.Basis.ofVectorSpace F P
  let bN := Module.Basis.ofVectorSpace F N
  let bW := Module.Basis.ofVectorSpace F W
  let sumMap : ((P × N) × W) →ₗ[F] L :=
    (P.subtype.coprod N.subtype).coprod W.subtype
  have hbij : Function.Bijective sumMap := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨⟨x, y⟩, z⟩ hker
      rw [LinearMap.mem_ker] at hker
      change (x : L) + (y : L) + (z : L) = 0 at hker
      have hew : (x : L) + (y : L) ∈ E ⊓ W := by
        refine ⟨Submodule.add_mem_sup x.2 y.2, ?_⟩
        rw [eq_neg_of_add_eq_zero_left hker]
        exact neg_mem z.2
      rw [hEW.inf_eq_bot, Submodule.mem_bot] at hew
      have hz0 : (z : L) = 0 := by rwa [hew, zero_add] at hker
      have hpn : (x : L) = 0 := Submodule.disjoint_def.mp hdisj (x : L) x.2
        (by rw [eq_neg_of_add_eq_zero_left hew]; exact neg_mem y.2)
      have hy0 : (y : L) = 0 := by rwa [hpn, zero_add] at hew
      exact Prod.ext (Prod.ext (Subtype.ext hpn) (Subtype.ext hy0)) (Subtype.ext hz0)
    · intro v
      have hv_top : v ∈ E ⊔ W := by rw [hEW.sup_eq_top]; trivial
      obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hv_top
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hu
      exact ⟨⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨z, hz⟩⟩, rfl⟩
  let equivL : ((P × N) × W) ≃ₗ[F] L := LinearEquiv.ofBijective sumMap hbij
  let bPNW := ((bP.prod bN).prod bW).map equivL
  let e := bPNW.indexEquiv b₀
  let b : Module.Basis ℕ+ F L := bPNW.reindex e
  exact ⟨b,
    span_basis_image_eq_of_emb b P bP (fun i ↦ e (Sum.inl (Sum.inl i)))
      (fun i ↦ by simp [b, bPNW, equivL, sumMap]),
    span_basis_image_eq_of_emb b N bN (fun j ↦ e (Sum.inl (Sum.inr j)))
      (fun j ↦ by simp [b, bPNW, equivL, sumMap])⟩

/-- For an adapted basis `b`, the eigenvector subset `b '' eigenvectorIndexSet φ b` spans
`eigenspaceL φ` ($L(1) \oplus L(-1)$). -/
theorem IsAdaptedBasis.eigenvectorIndexSet_span
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} {b : Module.Basis ℕ+ F L}
    (hb : IsAdaptedBasis φ b) :
    Submodule.span F (b '' eigenvectorIndexSet φ b) = eigenspaceL φ := by
  rw [eigenvectorIndexSet_eq_union, Set.image_union, Submodule.span_union, hb.1, hb.2,
    eigenspaceL_def]

/-- For an adapted basis `b`, restricting `b` to `eigenvectorIndexSet φ b` yields an `F`-basis of
`eigenspaceL φ`. -/
noncomputable def IsAdaptedBasis.eigenspaceBasis
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} {b : Module.Basis ℕ+ F L}
    (hb : IsAdaptedBasis φ b) :
    Module.Basis ↥(eigenvectorIndexSet φ b) F ↥(eigenspaceL φ) :=
  let v : ↥(eigenvectorIndexSet φ b) → ↥(eigenspaceL φ) := fun i ↦
    ⟨b i.1, basis_mem_eigenspaceL_of_mem_eigenvectorIndexSet i.2⟩
  have hli : LinearIndependent F v := by
    apply LinearIndependent.of_comp (eigenspaceL φ).subtype
    exact b.linearIndependent.comp (Subtype.val : ↥(eigenvectorIndexSet φ b) → ℕ+)
      Subtype.val_injective
  Module.Basis.mk (v := v) hli fun x _ ↦ by
    have hx : (x : L) ∈ Submodule.span F (b '' eigenvectorIndexSet φ b) := by
      rw [hb.eigenvectorIndexSet_span]
      exact x.2
    have himg : b '' eigenvectorIndexSet φ b = (eigenspaceL φ).subtype '' Set.range v := by
      ext y
      refine ⟨fun ⟨n, hn, hny⟩ ↦ ⟨v ⟨n, hn⟩, ⟨⟨n, hn⟩, rfl⟩, hny⟩, ?_⟩
      rintro ⟨_, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
      exact ⟨n, hn, rfl⟩
    rw [himg, ← Submodule.map_span] at hx
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp hx
    exact Subtype.ext hzx ▸ hz

/-- Any two adapted bases `b` and `b'` of `L` have equinumerous eigenvector index sets
`eigenvectorIndexSet φ b` and `eigenvectorIndexSet φ b'`. -/
noncomputable def IsAdaptedBasis.eigenvectorIndexSetEquiv
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    {b b' : Module.Basis ℕ+ F L}
    (hb : IsAdaptedBasis φ b) (hb' : IsAdaptedBasis φ b') :
    ↥(eigenvectorIndexSet φ b) ≃ ↥(eigenvectorIndexSet φ b') :=
  hb.eigenspaceBasis.indexEquiv hb'.eigenspaceBasis

private lemma mem_of_basis_mem_span_image (b : Module.Basis ℕ+ F L) {s : Set ℕ+} {n : ℕ+}
    (h : b n ∈ Submodule.span F (b '' s)) : n ∈ s := by
  have hind : ∀ v ∈ Submodule.span F (b '' s), b.repr v n ≠ 0 → n ∈ s := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      intro hne
      rw [b.repr_self, Finsupp.single_apply] at hne
      by_contra hns
      have hmn : m ≠ n := fun heq ↦ hns (heq ▸ hm)
      exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hmn)
    | zero =>
      intro hne
      rw [map_zero, Finsupp.zero_apply] at hne
      exact absurd rfl hne
    | add x y _ _ ihx ihy =>
      intro hne
      rw [map_add, Finsupp.add_apply] at hne
      by_cases hxn : b.repr x n = 0
      · exact ihy fun hyn ↦ hne (by rw [hxn, hyn, add_zero])
      · exact ihx hxn
    | smul r x _ ihx =>
      intro hne
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hne
      exact ihx (right_ne_zero_of_mul hne)
  apply hind (b n) h
  rw [b.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero

/-- For any adapted basis `b`, `eigenvectorIndexSet φ b = Set.univ` if and only if
`eigenspaceL φ = ⊤`. -/
theorem IsAdaptedBasis.eigenvectorIndexSet_eq_univ_iff
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} {b : Module.Basis ℕ+ F L}
    (hb : IsAdaptedBasis φ b) :
    eigenvectorIndexSet φ b = Set.univ ↔ eigenspaceL φ = ⊤ := by
  refine ⟨fun huniv ↦ ?_, fun htop ↦ Set.eq_univ_iff_forall.mpr fun n ↦ ?_⟩
  · rw [← hb.eigenvectorIndexSet_span, huniv, Set.image_univ, b.span_eq]
  · apply mem_of_basis_mem_span_image b
    rw [hb.eigenvectorIndexSet_span, htop]
    trivial

/-- For any adapted basis `b`, `eigenvectorIndexSet φ b = ∅` if and only if `eigenspaceL φ = ⊥`. -/
theorem IsAdaptedBasis.eigenvectorIndexSet_eq_empty_iff
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} {b : Module.Basis ℕ+ F L}
    (hb : IsAdaptedBasis φ b) :
    eigenvectorIndexSet φ b = ∅ ↔ eigenspaceL φ = ⊥ := by
  refine ⟨fun hemp ↦ ?_, fun hbot ↦ Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ ?_⟩
  · rw [← hb.eigenvectorIndexSet_span, hemp, Set.image_empty, Submodule.span_empty]
  · have hmem := basis_mem_eigenspaceL_of_mem_eigenvectorIndexSet hn
    rw [hbot, Submodule.mem_bot] at hmem
    exact b.ne_zero n hmem

private lemma span_basis_image_eq_of_disjoint {P Q : Submodule F L} (hdisj : Disjoint P Q)
    (b : Module.Basis ℕ+ F L) (hcov : ∀ n : ℕ+, b n ∈ P ∨ b n ∈ Q) :
    Submodule.span F (b '' {n : ℕ+ | b n ∈ P}) = P := by
  have hle : Submodule.span F (b '' {n : ℕ+ | b n ∈ P}) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact hn
  refine le_antisymm hle fun v hv ↦ ?_
  classical
  let supp := (b.repr v).support
  have hv_sum : v = ∑ n ∈ supp, (b.repr v n) • b n := by
    have hlin := b.linearCombination_repr v
    rw [Finsupp.linearCombination_apply] at hlin
    exact hlin.symm
  let vP := ∑ n ∈ supp with b n ∈ P, (b.repr v n) • b n
  let vQ := ∑ n ∈ supp with b n ∉ P, (b.repr v n) • b n
  have hsplit : v = vP + vQ := by
    rw [hv_sum, ← Finset.sum_filter_add_sum_filter_not supp (fun n ↦ b n ∈ P)]
  have hvP_span : vP ∈ Submodule.span F (b '' {n : ℕ+ | b n ∈ P}) :=
    Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨n, (Finset.mem_filter.mp hn).2, rfl⟩)
  have hvQ_mem : vQ ∈ Q :=
    Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _
      ((hcov n).resolve_left (Finset.mem_filter.mp hn).2)
  have hvQ_zero : vQ = 0 := Submodule.disjoint_def.mp hdisj vQ
    (by
      rw [eq_sub_of_add_eq' hsplit.symm]
      exact sub_mem hv (hle hvP_span))
    hvQ_mem
  rw [hsplit, hvQ_zero, add_zero]
  exact hvP_span

/-- Every `ℕ+`-indexed basis `b` satisfying `eigenvectorIndexSet φ b = Set.univ` is automatically
adapted to `φ`. -/
theorem isAdaptedBasis_of_eigenvectorIndexSet_eq_univ
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} {b : Module.Basis ℕ+ F L}
    (huniv : eigenvectorIndexSet φ b = Set.univ) :
    IsAdaptedBasis φ b := by
  by_cases hchar : ringChar F = 2
  · have htwo : (2 : F) = 0 :=
      not_not.mp (ringChar_ne_two_iff_two_ne_zero.not.mp (not_not.mpr hchar))
    have hneg_eq : ∀ x : ExteriorAlgebra F L, -x = x := fun x ↦ by
      have h2x : x + x = 0 := by rw [← two_smul F x, htwo, zero_smul]
      exact (eq_neg_of_add_eq_zero_left h2x).symm
    have hpos_all : ∀ n : ℕ+, b n ∈ posEigenspaceL φ := fun n ↦ by
      have hn : n ∈ eigenvectorIndexSet φ b := by rw [huniv]; trivial
      rcases mem_eigenvectorIndexSet_iff.mp hn with hp | hm
      · rw [grassmannGen_def] at hp; exact mem_posEigenspaceL_iff.mpr hp
      · rw [grassmannGen_def, hneg_eq] at hm; exact mem_posEigenspaceL_iff.mpr hm
    have hpos_top : posEigenspaceL φ = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact hpos_all n
    have hneg_eq_pos : negEigenspaceL φ = posEigenspaceL φ := by
      ext v
      rw [mem_negEigenspaceL_iff, mem_posEigenspaceL_iff, hneg_eq]
    have hset_pos : {n : ℕ+ | b n ∈ posEigenspaceL φ} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hpos_all
    refine ⟨?_, ?_⟩
    · rw [hset_pos, Set.image_univ, b.span_eq, hpos_top]
    · rw [hneg_eq_pos, hset_pos, Set.image_univ, b.span_eq, hpos_top]
  · have hdisj : Disjoint (posEigenspaceL φ) (negEigenspaceL φ) :=
      disjoint_posEigenspaceL_negEigenspaceL hchar φ
    have hcov : ∀ n : ℕ+, b n ∈ posEigenspaceL φ ∨ b n ∈ negEigenspaceL φ := fun n ↦
      mem_eigenvectorIndexSet_iff_mem_eigenspace.mp (by rw [huniv]; trivial)
    exact ⟨span_basis_image_eq_of_disjoint hdisj b hcov,
      span_basis_image_eq_of_disjoint hdisj.symm b fun n ↦ (hcov n).symm⟩

/-- An automorphism `φ` of `ExteriorAlgebra F L` is of **type 1** if $I_\beta = \mathbb{N}_+$ for
some adapted `ℕ+`-indexed basis `b` of `L`. -/
@[expose] def IsType1 (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) : Prop :=
  ∃ b : Module.Basis ℕ+ F L, IsAdaptedBasis φ b ∧ eigenvectorIndexSet φ b = Set.univ

/-- Definitional unfolding of `IsType1`. -/
theorem isType1_def (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    IsType1 φ =
      ∃ b : Module.Basis ℕ+ F L, IsAdaptedBasis φ b ∧ eigenvectorIndexSet φ b = Set.univ := rfl

/-- An automorphism `φ` is of type 1 if and only if `eigenvectorIndexSet φ b = Set.univ` for some
`ℕ+`-indexed basis `b` of `L`. -/
theorem isType1_iff_exists_basis {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} :
    IsType1 φ ↔ ∃ b : Module.Basis ℕ+ F L, eigenvectorIndexSet φ b = Set.univ :=
  ⟨fun ⟨b, _, h⟩ ↦ ⟨b, h⟩,
    fun ⟨b, h⟩ ↦ ⟨b, isAdaptedBasis_of_eigenvectorIndexSet_eq_univ h, h⟩⟩

/-- An automorphism `φ` of `ExteriorAlgebra F L` is of **type 2** if $I_\beta \neq \mathbb{N}_+$ is
infinite for some adapted `ℕ+`-indexed basis `b` of `L`. -/
@[expose] def IsType2 (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) : Prop :=
  ∃ b : Module.Basis ℕ+ F L,
    IsAdaptedBasis φ b ∧ eigenvectorIndexSet φ b ≠ Set.univ ∧ (eigenvectorIndexSet φ b).Infinite

/-- Definitional unfolding of `IsType2`. -/
theorem isType2_def (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    IsType2 φ =
      ∃ b : Module.Basis ℕ+ F L, IsAdaptedBasis φ b ∧
        eigenvectorIndexSet φ b ≠ Set.univ ∧ (eigenvectorIndexSet φ b).Infinite := rfl

/-- An automorphism `φ` of `ExteriorAlgebra F L` is of **type 3** if $I_\beta$ is finite and
nonempty for some adapted `ℕ+`-indexed basis `b` of `L`. -/
@[expose] def IsType3 (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) : Prop :=
  ∃ b : Module.Basis ℕ+ F L,
    IsAdaptedBasis φ b ∧ (eigenvectorIndexSet φ b).Finite ∧ (eigenvectorIndexSet φ b).Nonempty

/-- Definitional unfolding of `IsType3`. -/
theorem isType3_def (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    IsType3 φ =
      ∃ b : Module.Basis ℕ+ F L, IsAdaptedBasis φ b ∧
        (eigenvectorIndexSet φ b).Finite ∧ (eigenvectorIndexSet φ b).Nonempty := rfl

/-- An automorphism `φ` of `ExteriorAlgebra F L` is of **type 4** if $I_\gamma = \emptyset$ for
every `ℕ+`-indexed linear basis `γ` of `L`. -/
@[expose] def IsType4 (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) : Prop :=
  ∀ γ : Module.Basis ℕ+ F L, eigenvectorIndexSet φ γ = ∅

/-- Definitional unfolding of `IsType4`. -/
theorem isType4_def (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    IsType4 φ = ∀ γ : Module.Basis ℕ+ F L, eigenvectorIndexSet φ γ = ∅ := rfl

/-- Basis-independence of `IsType1` across all adapted bases: for any adapted basis `b`, `IsType1 φ`
holds if and only if `eigenvectorIndexSet φ b = Set.univ`. -/
theorem isType1_iff_of_adapted {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    {b : Module.Basis ℕ+ F L} (hb : IsAdaptedBasis φ b) :
    IsType1 φ ↔ eigenvectorIndexSet φ b = Set.univ := by
  refine ⟨fun ⟨b', hb', huniv⟩ ↦ ?_, fun huniv ↦ ⟨b, hb, huniv⟩⟩
  exact hb.eigenvectorIndexSet_eq_univ_iff.mpr (hb'.eigenvectorIndexSet_eq_univ_iff.mp huniv)

/-- Basis-independence of `IsType2` across all adapted bases: for any adapted basis `b`, `IsType2 φ`
holds if and only if `eigenvectorIndexSet φ b ≠ Set.univ` and `(eigenvectorIndexSet φ b).Infinite`.
-/
theorem isType2_iff_of_adapted {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    {b : Module.Basis ℕ+ F L} (hb : IsAdaptedBasis φ b) :
    IsType2 φ ↔ eigenvectorIndexSet φ b ≠ Set.univ ∧ (eigenvectorIndexSet φ b).Infinite := by
  refine ⟨fun ⟨b', hb', hne, hinf⟩ ↦ ⟨?_, ?_⟩, fun ⟨hne, hinf⟩ ↦ ⟨b, hb, hne, hinf⟩⟩
  · exact fun hu ↦ hne (hb'.eigenvectorIndexSet_eq_univ_iff.mpr
      (hb.eigenvectorIndexSet_eq_univ_iff.mp hu))
  · rw [← Set.infinite_coe_iff] at hinf ⊢
    exact Infinite.of_injective (hb'.eigenvectorIndexSetEquiv hb)
      (hb'.eigenvectorIndexSetEquiv hb).injective

/-- Basis-independence of `IsType3` across all adapted bases: for any adapted basis `b`, `IsType3 φ`
holds if and only if `(eigenvectorIndexSet φ b).Finite` and `(eigenvectorIndexSet φ b).Nonempty`. -/
theorem isType3_iff_of_adapted {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    {b : Module.Basis ℕ+ F L} (hb : IsAdaptedBasis φ b) :
    IsType3 φ ↔ (eigenvectorIndexSet φ b).Finite ∧ (eigenvectorIndexSet φ b).Nonempty := by
  refine ⟨fun ⟨b', hb', hfin, hne⟩ ↦ ⟨?_, ?_⟩, fun ⟨hfin, hne⟩ ↦ ⟨b, hb, hfin, hne⟩⟩
  · rw [← Set.finite_coe_iff] at hfin ⊢
    exact Finite.of_equiv _ (hb'.eigenvectorIndexSetEquiv hb)
  · rw [← Set.nonempty_coe_sort] at hne ⊢
    exact Nonempty.map (hb'.eigenvectorIndexSetEquiv hb) hne

/-- Basis-independence of `IsType4` across all adapted bases: for any adapted basis `b`, `IsType4 φ`
holds if and only if `eigenvectorIndexSet φ b = ∅`. -/
theorem isType4_iff_of_adapted {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    {b : Module.Basis ℕ+ F L} (hb : IsAdaptedBasis φ b) :
    IsType4 φ ↔ eigenvectorIndexSet φ b = ∅ := by
  refine ⟨fun h4 ↦ h4 b, fun hemp γ ↦ ?_⟩
  have hbot : eigenspaceL φ = ⊥ := hb.eigenvectorIndexSet_eq_empty_iff.mp hemp
  refine Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ ?_
  have hmem := basis_mem_eigenspaceL_of_mem_eigenvectorIndexSet hn
  rw [hbot, Submodule.mem_bot] at hmem
  exact γ.ne_zero n hmem

/-- Types 1 and 2 are mutually exclusive. -/
theorem not_isType2_of_isType1 {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (h1 : IsType1 φ) : ¬ IsType2 φ := by
  obtain ⟨b, hb, huniv⟩ := h1
  rw [isType2_iff_of_adapted hb]
  exact fun ⟨hne, _⟩ ↦ hne huniv

/-- Types 1 and 3 are mutually exclusive. -/
theorem not_isType3_of_isType1 {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (h1 : IsType1 φ) : ¬ IsType3 φ := by
  obtain ⟨b, hb, huniv⟩ := h1
  rw [isType3_iff_of_adapted hb, huniv]
  exact fun ⟨hfin, _⟩ ↦ Set.infinite_univ hfin

/-- Types 1 and 4 are mutually exclusive. -/
theorem not_isType4_of_isType1 {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (h1 : IsType1 φ) : ¬ IsType4 φ := by
  obtain ⟨b, _, huniv⟩ := h1
  intro h4
  have hemp := h4 b
  rw [huniv] at hemp
  exact Set.notMem_empty (1 : ℕ+) (hemp ▸ Set.mem_univ 1)

/-- Types 2 and 3 are mutually exclusive. -/
theorem not_isType3_of_isType2 {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (h2 : IsType2 φ) : ¬ IsType3 φ := by
  obtain ⟨b, hb, _, hinf⟩ := h2
  rw [isType3_iff_of_adapted hb]
  exact fun ⟨hfin, _⟩ ↦ hinf hfin

/-- Types 2 and 4 are mutually exclusive. -/
theorem not_isType4_of_isType2 {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (h2 : IsType2 φ) : ¬ IsType4 φ := by
  obtain ⟨b, _, _, hinf⟩ := h2
  intro h4
  rw [h4 b] at hinf
  exact hinf Set.finite_empty

/-- Types 3 and 4 are mutually exclusive. -/
theorem not_isType4_of_isType3 {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (h3 : IsType3 φ) : ¬ IsType4 φ := by
  obtain ⟨b, _, _, hne⟩ := h3
  intro h4
  rw [h4 b] at hne
  exact Set.not_nonempty_empty hne

/-- Over a field `F` with `ringChar F ≠ 2` and a space `L` admitting a `ℕ+`-indexed basis, every
automorphism `φ` of `ExteriorAlgebra F L` belongs to at least one (and by pairwise disjointness
exactly one) of `IsType1`, `IsType2`, `IsType3`, or `IsType4`. -/
theorem isType_exhaustive (hchar : ringChar F ≠ 2) (hb₀ : Nonempty (Module.Basis ℕ+ F L))
    (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    IsType1 φ ∨ IsType2 φ ∨ IsType3 φ ∨ IsType4 φ := by
  obtain ⟨b, hb⟩ := exists_adaptedBasis hchar hb₀ φ
  by_cases huniv : eigenvectorIndexSet φ b = Set.univ
  · exact Or.inl ⟨b, hb, huniv⟩
  · by_cases hinf : (eigenvectorIndexSet φ b).Infinite
    · exact Or.inr (Or.inl ⟨b, hb, huniv, hinf⟩)
    · have hfin : (eigenvectorIndexSet φ b).Finite := Set.not_infinite.mp hinf
      by_cases hne : (eigenvectorIndexSet φ b).Nonempty
      · exact Or.inr (Or.inr (Or.inl ⟨b, hb, hfin, hne⟩))
      · have hemp : eigenvectorIndexSet φ b = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        exact Or.inr (Or.inr (Or.inr ((isType4_iff_of_adapted hb).mpr hemp)))

/-- When `L` admits a `ℕ+`-indexed basis, `IsType4 φ` is equivalent to the absence of
$\pm 1$-eigenvectors in every linear basis `γ : Module.Basis ι F L` over an arbitrary index type
`ι`. -/
theorem isType4_iff_forall_basis (hb₀ : Nonempty (Module.Basis ℕ+ F L))
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} :
    IsType4 φ ↔
      ∀ (ι : Type*) (γ : Module.Basis ι F L) (i : ι),
        ¬ (φ (ExteriorAlgebra.ι F (γ i)) = ExteriorAlgebra.ι F (γ i) ∨
          φ (ExteriorAlgebra.ι F (γ i)) = -ExteriorAlgebra.ι F (γ i)) := by
  refine ⟨fun h4 ι γ i hpm ↦ ?_, fun hall γ ↦ ?_⟩
  · obtain ⟨b₀⟩ := hb₀
    let e := γ.indexEquiv b₀
    let γ' : Module.Basis ℕ+ F L := γ.reindex e
    have hmem : e i ∈ eigenvectorIndexSet φ γ' := by
      rw [mem_eigenvectorIndexSet_iff, grassmannGen_def, Module.Basis.reindex_apply,
        Equiv.symm_apply_apply]
      exact hpm
    rw [h4 γ'] at hmem
    exact Set.notMem_empty _ hmem
  · refine Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ ?_
    rw [mem_eigenvectorIndexSet_iff, grassmannGen_def] at hn
    have hup : (γ.reindex Equiv.ulift.symm) (ULift.up n) = γ n := by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm]
      rfl
    rw [← hup] at hn
    exact hall (ULift ℕ+) (γ.reindex Equiv.ulift.symm) (ULift.up n) hn

/-- When `L` admits a `ℕ+`-indexed basis, an automorphism `φ` of `ExteriorAlgebra F L` is of type 4
if and only if every vector `v : L` satisfying $\varphi(\iota(v)) = \pm \iota(v)$ vanishes
(`v = 0`). -/
theorem lemma_v_eq_zero (hb₀ : Nonempty (Module.Basis ℕ+ F L))
    {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L} :
    IsType4 φ ↔
      ∀ v : L,
        (φ (ExteriorAlgebra.ι F v) = ExteriorAlgebra.ι F v ∨
          φ (ExteriorAlgebra.ι F v) = -ExteriorAlgebra.ι F v) → v = 0 := by
  refine ⟨fun h4 v hpm ↦ ?_, fun hv γ ↦ ?_⟩
  · by_contra hv0
    have hs : LinearIndepOn F id ({v} : Set L) := LinearIndepOn.singleton hv0
    let b' := Module.Basis.extend hs
    obtain ⟨b₀⟩ := hb₀
    let e := b'.indexEquiv b₀
    let γ : Module.Basis ℕ+ F L := b'.reindex e
    have hv_mem : v ∈ hs.extend (Set.subset_univ _) :=
      Module.Basis.subset_extend hs (Set.mem_singleton v)
    have hγ : γ (e ⟨v, hv_mem⟩) = v := by
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.coe_extend]
    have hin : e ⟨v, hv_mem⟩ ∈ eigenvectorIndexSet φ γ := by
      rw [mem_eigenvectorIndexSet_iff, grassmannGen_def, hγ]
      exact hpm
    rw [h4 γ] at hin
    exact Set.notMem_empty _ hin
  · refine Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ ?_
    rw [mem_eigenvectorIndexSet_iff, grassmannGen_def] at hn
    exact γ.ne_zero n (hv (γ n) hn)

end EigenspacesAndTypes

/-! ### 5. Sorted linear extension and anticommutation criterion for order-$\le 2$ automorphisms -/

section LinearExtendAndAntiComm

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- The `F`-linear endomorphism $\varphi : E \to E$ extending a generator map
`f : ℕ+ → ExteriorAlgebra F L` along the sorted monomial basis $B_E$ by
$\varphi(e_{i_1} \cdots e_{i_n}) = f(i_1) \cdots f(i_n)$ for $i_1 < \cdots < i_n$ and
$\varphi(1) = 1$, realized via `ExteriorAlgebra.linearExtendOfBasis`. -/
@[expose]
noncomputable def linearExtendOnGrassmann (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) :
    ExteriorAlgebra F L →ₗ[F] ExteriorAlgebra F L :=
  ExteriorAlgebra.linearExtendOfBasis b f

/-- Definitional unfolding of `linearExtendOnGrassmann`. -/
theorem linearExtendOnGrassmann_def (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) :
    linearExtendOnGrassmann b f = ExteriorAlgebra.linearExtendOfBasis b f := rfl

@[simp, grind =]
theorem linearExtendOnGrassmann_monomialBasis (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) (s : Finset ℕ+) :
    linearExtendOnGrassmann b f (monomialBasis b s) = ((s.sort (· ≤ ·)).map f).prod := by
  rw [linearExtendOnGrassmann_def, monomialBasis_def, ExteriorAlgebra.linearExtendOfBasis_basis]

@[simp, grind =]
theorem linearExtendOnGrassmann_one (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) :
    linearExtendOnGrassmann b f 1 = 1 := by
  rw [linearExtendOnGrassmann_def, ExteriorAlgebra.linearExtendOfBasis_one]

@[simp, grind =]
theorem linearExtendOnGrassmann_grassmannGen (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) (i : ℕ+) :
    linearExtendOnGrassmann b f (grassmannGen b i) = f i := by
  rw [linearExtendOnGrassmann_def, grassmannGen_def, ExteriorAlgebra.linearExtendOfBasis_ι]

/-- Over a field `F` with `ringChar F ≠ 2`, the sorted linear extension
`linearExtendOnGrassmann b f` is the underlying linear map of an `F`-algebra endomorphism of
`ExteriorAlgebra F L` if and only if $f(i) f(j) + f(j) f(i) = 0$ for all `i, j : ℕ+`. -/
theorem lemma_linear_trans_for_end (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) :
    (∃ g : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L,
      g.toLinearMap = linearExtendOnGrassmann b f) ↔
      ∀ i j : ℕ+, f i * f j + f j * f i = 0 := by
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  rw [linearExtendOnGrassmann_def]
  exact ExteriorAlgebra.isAlgHom_linearExtendOfBasis_iff b f

/-- Over a field `F` with `ringChar F ≠ 2`, `linearExtendOnGrassmann b f` preserves multiplication
on all pairs of elements of `ExteriorAlgebra F L` if and only if $f(i) f(j) + f(j) f(i) = 0$ for
all `i, j : ℕ+`. -/
theorem mul_linearExtendOnGrassmann_iff (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) :
    (∀ x y, linearExtendOnGrassmann b f (x * y) =
        linearExtendOnGrassmann b f x * linearExtendOnGrassmann b f y) ↔
      ∀ i j : ℕ+, f i * f j + f j * f i = 0 := by
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  rw [linearExtendOnGrassmann_def]
  exact ExteriorAlgebra.mul_linearExtendOfBasis_iff b f

/-- Over a field `F` with `ringChar F ≠ 2`, any pairwise anticommuting family
`f : ℕ+ → ExteriorAlgebra F L` (`∀ i j, f i * f j + f j * f i = 0`) lifts uniquely to an
`F`-algebra endomorphism `ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L` sending `grassmannGen b i`
to `f i`. -/
@[expose]
noncomputable def endomorphismOfAntiComm (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) (hanti : ∀ i j, f i * f j + f j * f i = 0) :
    ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L :=
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  ExteriorAlgebra.liftOfAntiComm b f hanti

/-- Definitional unfolding of `endomorphismOfAntiComm`. -/
theorem endomorphismOfAntiComm_def (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) (hanti : ∀ i j, f i * f j + f j * f i = 0) :
    endomorphismOfAntiComm hchar b f hanti =
      (let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
       ExteriorAlgebra.liftOfAntiComm b f hanti) := rfl

@[simp, grind =]
theorem endomorphismOfAntiComm_ι (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) (hanti : ∀ i j, f i * f j + f j * f i = 0) (i : ℕ+) :
    endomorphismOfAntiComm hchar b f hanti (ExteriorAlgebra.ι F (b i)) = f i := by
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  exact ExteriorAlgebra.liftOfAntiComm_ι b f hanti i

@[simp, grind =]
theorem endomorphismOfAntiComm_grassmannGen (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) (hanti : ∀ i j, f i * f j + f j * f i = 0) (i : ℕ+) :
    endomorphismOfAntiComm hchar b f hanti (grassmannGen b i) = f i := by
  rw [grassmannGen_def, endomorphismOfAntiComm_ι]

/-- The underlying linear map of `endomorphismOfAntiComm hchar b f hanti` coincides with
`linearExtendOnGrassmann b f`. -/
theorem endomorphismOfAntiComm_toLinearMap (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (f : ℕ+ → ExteriorAlgebra F L) (hanti : ∀ i j, f i * f j + f j * f i = 0) :
    (endomorphismOfAntiComm hchar b f hanti).toLinearMap = linearExtendOnGrassmann b f := by
  refine b.ExteriorAlgebra.ext fun s ↦ ?_
  rw [AlgHom.toLinearMap_apply, ← monomialBasis_def, linearExtendOnGrassmann_monomialBasis,
    monomialBasis_eq_prod_sort, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ endomorphismOfAntiComm_grassmannGen hchar b f hanti i

/-- Over a field `F` with `ringChar F ≠ 2`, any pairwise anticommuting family
`f : ℕ+ → ExteriorAlgebra F L` whose induced endomorphism maps `f i` back to `grassmannGen b i`
for every `i : ℕ+` defines an `F`-algebra automorphism of `ExteriorAlgebra F L` of order at most
`2`. -/
@[expose]
noncomputable def automorphismOfAntiCommInvolutive (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (f : ℕ+ → ExteriorAlgebra F L)
    (hanti : ∀ i j, f i * f j + f j * f i = 0)
    (hinv : ∀ i, endomorphismOfAntiComm hchar b f hanti (f i) = grassmannGen b i) :
    ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  let g := endomorphismOfAntiComm hchar b f hanti
  have hg : g.comp g = AlgHom.id F (ExteriorAlgebra F L) :=
    ExteriorAlgebra.hom_ext_basis b fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def,
        endomorphismOfAntiComm_grassmannGen, hinv]
  AlgEquiv.ofAlgHom g g hg hg

/-- Definitional unfolding of `automorphismOfAntiCommInvolutive`. -/
theorem automorphismOfAntiCommInvolutive_def (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (f : ℕ+ → ExteriorAlgebra F L)
    (hanti : ∀ i j, f i * f j + f j * f i = 0)
    (hinv : ∀ i, endomorphismOfAntiComm hchar b f hanti (f i) = grassmannGen b i) :
    automorphismOfAntiCommInvolutive hchar b f hanti hinv =
      AlgEquiv.ofAlgHom (endomorphismOfAntiComm hchar b f hanti)
        (endomorphismOfAntiComm hchar b f hanti)
        (ExteriorAlgebra.hom_ext_basis b fun i ↦ by
          rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def,
            endomorphismOfAntiComm_grassmannGen, hinv])
        (ExteriorAlgebra.hom_ext_basis b fun i ↦ by
          rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def,
            endomorphismOfAntiComm_grassmannGen, hinv]) := rfl

/-- Pointwise evaluation of `automorphismOfAntiCommInvolutive` agrees with
`endomorphismOfAntiComm`. -/
theorem automorphismOfAntiCommInvolutive_apply (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (f : ℕ+ → ExteriorAlgebra F L)
    (hanti : ∀ i j, f i * f j + f j * f i = 0)
    (hinv : ∀ i, endomorphismOfAntiComm hchar b f hanti (f i) = grassmannGen b i)
    (x : ExteriorAlgebra F L) :
    automorphismOfAntiCommInvolutive hchar b f hanti hinv x =
      endomorphismOfAntiComm hchar b f hanti x := rfl

@[simp, grind =]
theorem automorphismOfAntiCommInvolutive_ι (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (f : ℕ+ → ExteriorAlgebra F L)
    (hanti : ∀ i j, f i * f j + f j * f i = 0)
    (hinv : ∀ i, endomorphismOfAntiComm hchar b f hanti (f i) = grassmannGen b i) (i : ℕ+) :
    automorphismOfAntiCommInvolutive hchar b f hanti hinv (ExteriorAlgebra.ι F (b i)) = f i :=
  endomorphismOfAntiComm_ι hchar b f hanti i

@[simp, grind =]
theorem automorphismOfAntiCommInvolutive_grassmannGen (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (f : ℕ+ → ExteriorAlgebra F L)
    (hanti : ∀ i j, f i * f j + f j * f i = 0)
    (hinv : ∀ i, endomorphismOfAntiComm hchar b f hanti (f i) = grassmannGen b i) (i : ℕ+) :
    automorphismOfAntiCommInvolutive hchar b f hanti hinv (grassmannGen b i) = f i :=
  endomorphismOfAntiComm_grassmannGen hchar b f hanti i

/-- `automorphismOfAntiCommInvolutive` has order at most `2` on `ExteriorAlgebra F L`. -/
@[simp, grind =]
theorem automorphismOfAntiCommInvolutive_involutive (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (f : ℕ+ → ExteriorAlgebra F L)
    (hanti : ∀ i j, f i * f j + f j * f i = 0)
    (hinv : ∀ i, endomorphismOfAntiComm hchar b f hanti (f i) = grassmannGen b i)
    (x : ExteriorAlgebra F L) :
    automorphismOfAntiCommInvolutive hchar b f hanti hinv
      (automorphismOfAntiCommInvolutive hchar b f hanti hinv x) = x := by
  have hg : (endomorphismOfAntiComm hchar b f hanti).comp
      (endomorphismOfAntiComm hchar b f hanti) = AlgHom.id F (ExteriorAlgebra F L) :=
    ExteriorAlgebra.hom_ext_basis b fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def,
        endomorphismOfAntiComm_grassmannGen, hinv]
  exact AlgHom.congr_fun hg x

@[simp, grind =]
theorem automorphismOfAntiCommInvolutive_symm (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (f : ℕ+ → ExteriorAlgebra F L)
    (hanti : ∀ i j, f i * f j + f j * f i = 0)
    (hinv : ∀ i, endomorphismOfAntiComm hchar b f hanti (f i) = grassmannGen b i) :
    (automorphismOfAntiCommInvolutive hchar b f hanti hinv).symm =
      automorphismOfAntiCommInvolutive hchar b f hanti hinv := rfl

/-- Over a field `F` with `ringChar F ≠ 2`, a generator assignment `f : ℕ+ → ExteriorAlgebra F L`
extends to an involutive `F`-algebra automorphism `φ` of `ExteriorAlgebra F L` satisfying
`φ (grassmannGen b i) = f i` if and only if `f` pairwise anticommutes and its induced endomorphism
sends each `f i` back to `grassmannGen b i`. -/
theorem exists_orderLeTwo_algEquiv_iff_antiComm_involutive (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (f : ℕ+ → ExteriorAlgebra F L) :
    (∃ φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L,
      (∀ x, φ (φ x) = x) ∧ ∀ i, φ (grassmannGen b i) = f i) ↔
      ∃ hanti : ∀ i j, f i * f j + f j * f i = 0,
        ∀ i, endomorphismOfAntiComm hchar b f hanti (f i) = grassmannGen b i := by
  refine ⟨fun ⟨φ, hφ, hf⟩ ↦ ?_, fun ⟨hanti, hinv⟩ ↦
    ⟨automorphismOfAntiCommInvolutive hchar b f hanti hinv,
      automorphismOfAntiCommInvolutive_involutive hchar b f hanti hinv,
      automorphismOfAntiCommInvolutive_grassmannGen hchar b f hanti hinv⟩⟩
  have hanti : ∀ i j, f i * f j + f j * f i = 0 := fun i j ↦ by
    rw [← hf i, ← hf j, ← map_mul, ← map_mul, ← map_add, grassmannGen_mul_add, map_zero]
  refine ⟨hanti, fun i ↦ ?_⟩
  have heq : endomorphismOfAntiComm hchar b f hanti = φ.toAlgHom :=
    ExteriorAlgebra.hom_ext_basis b fun j ↦ by
      rw [endomorphismOfAntiComm_ι, AlgEquiv.toAlgHom_apply, ← grassmannGen_def, hf]
  rw [heq, AlgEquiv.toAlgHom_apply, ← hf i, hφ]

end LinearExtendAndAntiComm

/-! ### 6. Concrete non-vacuity sanity check on `ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` -/

section ConcreteRatSanityCheck

/-- Joint non-vacuity verification on the countable-dimensional rational Grassmann algebra
`ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` with standard basis `Finsupp.basisSingleOne`: the parity involution
of `canonicalGrassmannGrading ℚ (ℕ+ →₀ ℚ)` is an involutive automorphism of canonical type and
type 1 whose induced $\mathbb{Z}_2$-grading recovers `canonicalGrassmannGrading ℚ (ℕ+ →₀ ℚ)`. -/
theorem canonicalParityInvolution_rat_sanity :
    let b : Module.Basis ℕ+ ℚ (ℕ+ →₀ ℚ) := Finsupp.basisSingleOne
    let φ : ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) ≃ₐ[ℚ] ExteriorAlgebra ℚ (ℕ+ →₀ ℚ) :=
      Superalgebra.parityInvolutionAlgEquiv (canonicalGrassmannGrading ℚ (ℕ+ →₀ ℚ))
    ringChar ℚ ≠ 2 ∧
      (∀ x, φ (φ x) = x) ∧
      inducedZ2Grading φ = canonicalGrassmannGrading ℚ (ℕ+ →₀ ℚ) ∧
      IsCanonicalType φ.toAlgHom ∧
      IsAdaptedBasis φ b ∧
      IsType1 φ := by
  intro b φ
  have hchar : ringChar ℚ ≠ 2 := ringChar_ne_two_iff_two_ne_zero.mpr (by norm_num)
  have hφ_gen : ∀ i : ℕ+, φ (grassmannGen b i) = -grassmannGen b i := fun i ↦ by
    rw [Superalgebra.parityInvolutionAlgEquiv_apply]
    exact Superalgebra.parityInvolution_of_mem_one (canonicalGrassmannGrading ℚ (ℕ+ →₀ ℚ))
      (grassmannGen_mem_canonical_one b i)
  have huniv : eigenvectorIndexSet φ b = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun i ↦ mem_eigenvectorIndexSet_iff.mpr (Or.inr (hφ_gen i))
  have hadapt : IsAdaptedBasis φ b := isAdaptedBasis_of_eigenvectorIndexSet_eq_univ huniv
  refine ⟨hchar, parityInvolutionAlgEquiv_involutive _,
    duality_grading_to_involution hchar _, ?_, hadapt, ⟨b, hadapt, huniv⟩⟩
  rw [isCanonicalType_iff_forall_basis b]
  intro i
  rw [AlgEquiv.toAlgHom_apply, hφ_gen i]
  exact neg_mem (grassmannGen_mem_canonical_one b i)

end ConcreteRatSanityCheck

end Papers.arxiv_2508_15628
