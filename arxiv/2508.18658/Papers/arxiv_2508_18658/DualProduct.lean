module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18658.CombinatorialCoproduct
public import Papers.arxiv_2508_18658.ForestMatrixSubforests

import Mathlib.Tactic.Abel

/-!
# Graded Dual Pairing and Dual Products on the Moerdijk Bialgebra

This module formalizes in Lean with standard axioms the symmetric graded dual pairing
$\langle -, - \rangle$ on $\mathcal{H}_{\mathrm{RT}}(X, \Omega)$, the induced undeformed dual
product $\star$ (`dualMul`) at $\mu = 0$ via split subsets $N(F, G; H)$ and via $(k, l)$-shuffle
matrices (Theorem 1.1 / Theorem 2.22), and the deformed dual product
$\star_\mu$ (`deformedDualMul`) via $(k, l)$-quasi-shuffle matrices (Remark 2.24).

## Main declarations

- `Papers.«arxiv-2508.18658».forestPairing`, `forestPairing_symm`,
  `forestPairing_left_nondegenerate`, `forestTensorPairing`: symmetric graded dual pairing
  $\langle F, G \rangle = \delta_{F, G}$ and its tensor-square extension.
- `Papers.«arxiv-2508.18658».splitSets`, `deformedSplitPairs`, `candidateSplitForests`,
  `dualMul`, `dualMul_basisForest_eq_sum_shuffles`, `coeffForest_dualMul_basisForest`,
  `dualMul_basisForest_eq_sum_candidateSplit`,
  `forestTensorPairing_comul_eq_forestPairing_dualMul`, `dualMul_unique_of_adjoint`:
  undeformed dual product $\star$, its shuffle-matrix presentation, split-subset expansion,
  duality with $\Delta_0$, and uniqueness.
- `Papers.«arxiv-2508.18658».deformedSplitPairsEquivQuasiShuffleMatch`, `deformedDualMul`,
  `deformedDualMul_basisForest_eq_sum_quasiShuffles`, `coeffForest_deformedDualMul_basisForest`,
  `forestTensorPairing_comul_eq_forestPairing_deformedDualMul`, `deformedDualMul_zero_eq_dualMul`:
  quasi-shuffle bijection bridge, deformed dual product $\star_\mu$, duality with $\Delta_\mu$,
  and specialization $\star_0 = \star$.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 1 & Section 2.5 (lines 579–584, 1195–1209, 1668–1708, Theorem 1.1 / Theorem 2.22):
    `forestPairing`, `forestTensorPairing`, `splitSets`,
    `candidateSplitForests`, `dualMul`, `dualMul_basisForest_eq_sum_shuffles`,
    `coeffForest_dualMul_basisForest`, `dualMul_basisForest_eq_sum_candidateSplit`,
    `forestTensorPairing_comul_eq_forestPairing_dualMul`, `dualMul_unique_of_adjoint`.
  - Section 2.5 (lines 1742–1759, Remark 2.24): `deformedSplitPairs`,
    `deformedSplitPairsEquivQuasiShuffleMatch`, `deformedDualMul`,
    `deformedDualMul_basisForest_eq_sum_quasiShuffles`, `coeffForest_deformedDualMul_basisForest`,
    `forestTensorPairing_comul_eq_forestPairing_deformedDualMul`,
    `deformedDualMul_zero_eq_dualMul`.
-/

public section
open scoped TensorProduct

namespace Papers.arxiv_2508_18658

private noncomputable def bilinearExtend (R : Type*) (μ : R) [CommSemiring R] {X Ω M : Type*}
    [AddCommMonoid M] [Module R M]
    (f : DecoratedForest X Ω → DecoratedForest X Ω → M) :
    MoerdijkBialg R μ X Ω →ₗ[R] MoerdijkBialg R μ X Ω →ₗ[R] M :=
  (Finsupp.linearCombination R fun F ↦
    (Finsupp.linearCombination R (f F)).comp
      (MoerdijkBialg.basis R μ X Ω).repr.toLinearMap).comp
    (MoerdijkBialg.basis R μ X Ω).repr.toLinearMap

private theorem bilinearExtend_basisForest (R : Type*) (μ : R) [CommSemiring R] {X Ω M : Type*}
    [AddCommMonoid M] [Module R M]
    (f : DecoratedForest X Ω → DecoratedForest X Ω → M) (F G : DecoratedForest X Ω) :
    bilinearExtend R μ f (basisForest R μ F) (basisForest R μ G) = f F G := by
  simp [bilinearExtend, ← MoerdijkBialg.basis_apply]

/-! ### 1. Graded Dual Pairing on `MoerdijkBialg` -/

section DualPairing

/-- Symmetric graded dual pairing $\langle -, - \rangle$ on `MoerdijkBialg R μ X Ω` satisfying
$\langle F, G \rangle = \delta_{F, G}$ on forest basis elements. -/
noncomputable def forestPairing (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*} :
    MoerdijkBialg R μ X Ω →ₗ[R] MoerdijkBialg R μ X Ω →ₗ[R] R :=
  (Finsupp.linearCombination R (fun F : DecoratedForest X Ω ↦ coeffForest R μ F)).comp
    (MoerdijkBialg.basis R μ X Ω).repr.toLinearMap

/-- Definitional expansion of `forestPairing` as a finite coordinate sum. -/
theorem forestPairing_apply (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    (x y : MoerdijkBialg R μ X Ω) :
    forestPairing R μ x y =
      Finsupp.sum x.toMonoidAlgebra.coeff (fun F r ↦ r * coeffForest R μ F y) := by
  change ((Finsupp.linearCombination R fun F : DecoratedForest X Ω ↦ coeffForest R μ F)
    ((MoerdijkBialg.basis R μ X Ω).repr x)) y = _
  rw [Finsupp.linearCombination_apply]
  change (x.toMonoidAlgebra.coeff.sum fun F r ↦ r • coeffForest R μ F) y = _
  rw [Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply]
  rfl

/-- Pairing a basis forest on the left extracts the corresponding coordinate coefficient. -/
@[simp, grind =]
theorem forestPairing_basisForest_left (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    (F : DecoratedForest X Ω) (y : MoerdijkBialg R μ X Ω) :
    forestPairing R μ (basisForest R μ F) y = coeffForest R μ F y := by
  rw [forestPairing_apply R μ (basisForest R μ F) y, toMonoidAlgebra_basisForest]
  simp

/-- Symmetry of the graded dual pairing `forestPairing`. -/
theorem forestPairing_symm (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    (x y : MoerdijkBialg R μ X Ω) :
    forestPairing R μ x y = forestPairing R μ y x := by
  suffices h : forestPairing R μ = (forestPairing R μ).flip from
    DFunLike.congr_fun (DFunLike.congr_fun h x) y
  refine MoerdijkBialg.linearMap_ext fun F ↦ MoerdijkBialg.linearMap_ext fun G ↦ ?_
  classical
  by_cases hFG : F = G
  · subst hFG; simp
  · simp [hFG, Ne.symm hFG]

/-- Pairing a basis forest on the right extracts the corresponding coordinate coefficient. -/
@[simp, grind =]
theorem forestPairing_basisForest_right (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    (x : MoerdijkBialg R μ X Ω) (G : DecoratedForest X Ω) :
    forestPairing R μ x (basisForest R μ G) = coeffForest R μ G x := by
  rw [forestPairing_symm R μ x, forestPairing_basisForest_left]

/-- Pairing a basis forest with itself equals `1`. -/
@[grind =]
theorem forestPairing_basisForest_self (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    (F : DecoratedForest X Ω) :
    forestPairing R μ (basisForest R μ F) (basisForest R μ F) = 1 := by
  simp

/-- Pairing distinct basis forests equals `0`. -/
theorem forestPairing_basisForest_of_ne (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    {F G : DecoratedForest X Ω} (h : F ≠ G) :
    forestPairing R μ (basisForest R μ F) (basisForest R μ G) = 0 := by
  simp [h]

/-- Kronecker-delta evaluation of `forestPairing` on two basis forests. -/
@[grind =]
theorem forestPairing_basisForest_basisForest (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    (F G : DecoratedForest X Ω) [Decidable (F = G)] :
    forestPairing R μ (basisForest R μ F) (basisForest R μ G) = if F = G then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · simp [h]

/-- Left nondegeneracy of `forestPairing` against forest basis elements. -/
theorem forestPairing_left_nondegenerate (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    {x y : MoerdijkBialg R μ X Ω}
    (h : ∀ F : DecoratedForest X Ω,
      forestPairing R μ (basisForest R μ F) x = forestPairing R μ (basisForest R μ F) y) :
    x = y := by
  refine MoerdijkBialg.ext_coeffForest fun F ↦ ?_
  simpa using h F

/-- Right nondegeneracy of `forestPairing` against forest basis elements. -/
theorem forestPairing_right_nondegenerate (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    {x y : MoerdijkBialg R μ X Ω}
    (h : ∀ G : DecoratedForest X Ω,
      forestPairing R μ x (basisForest R μ G) = forestPairing R μ y (basisForest R μ G)) :
    x = y := by
  refine forestPairing_left_nondegenerate R μ fun G ↦ ?_
  simpa [forestPairing_symm] using h G

/-- Tensor-square extension of `forestPairing` on
`MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω` sending `(a ⊗ₜ b, c ⊗ₜ d)` to
`forestPairing R μ a c * forestPairing R μ b d`. -/
noncomputable def forestTensorPairing (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*} :
    (MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω) →ₗ[R]
      (MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω) →ₗ[R] R :=
  TensorProduct.lift
    { toFun (a : MoerdijkBialg R μ X Ω) :=
        { toFun (b : MoerdijkBialg R μ X Ω) :=
            LinearMap.mul' R R ∘ₗ TensorProduct.map (forestPairing R μ a) (forestPairing R μ b)
          map_add' b₁ b₂ := TensorProduct.ext' fun c d ↦ by simp [mul_add]
          map_smul' r b := TensorProduct.ext' fun c d ↦ by
            simp [smul_eq_mul, mul_left_comm] }
      map_add' a₁ a₂ := LinearMap.ext fun b ↦ TensorProduct.ext' fun c d ↦ by
        simp [add_mul]
      map_smul' r a := LinearMap.ext fun b ↦ TensorProduct.ext' fun c d ↦ by
        simp [smul_eq_mul, mul_assoc] }

/-- Evaluation of `forestTensorPairing` on pure tensors. -/
@[simp, grind =]
theorem forestTensorPairing_tmul (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    (a b c d : MoerdijkBialg R μ X Ω) :
    forestTensorPairing R μ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) =
      forestPairing R μ a c * forestPairing R μ b d := by
  simp [forestTensorPairing]

end DualPairing

/-! ### 2. Split Subsets and Undeformed Dual Product `dualMul` -/

section UndeformedDualProduct

/-- Finite set $N(F, G; H)$ of vertex subsets `I ⊆ Fin H.weight` splitting `H` into
`inducedSubforest H I = F` and `inducedSubforest H Iᶜ = G`. -/
noncomputable def splitSets {X Ω : Type*} (F G H : DecoratedForest X Ω) :
    Finset (Finset (Fin H.weight)) := by
  classical
  exact Finset.univ.filter fun I ↦ inducedSubforest H I = F ∧ inducedSubforest H Iᶜ = G

/-- Membership characterization for `splitSets`. -/
@[simp, grind =]
theorem mem_splitSets_iff {X Ω : Type*} {F G H : DecoratedForest X Ω}
    {I : Finset (Fin H.weight)} :
    I ∈ splitSets F G H ↔ inducedSubforest H I = F ∧ inducedSubforest H Iᶜ = G := by
  classical
  simp [splitSets]

/-- Finite set of valid covering pairs `(I, J)` of vertices of `H` overlapping only on
`xVertices H` such that `inducedSubforest H I = F` and `inducedSubforest H J = G`. -/
noncomputable def deformedSplitPairs {X Ω : Type*} (F G H : DecoratedForest X Ω) :
    Finset (Finset (Fin H.weight) × Finset (Fin H.weight)) := by
  classical
  exact Finset.univ.filter fun IJ ↦
    IJ.1 ∪ IJ.2 = Finset.univ ∧ IJ.1 ∩ IJ.2 ⊆ xVertices H ∧
      inducedSubforest H IJ.1 = F ∧ inducedSubforest H IJ.2 = G

/-- Membership characterization for `deformedSplitPairs`. -/
@[simp, grind =]
theorem mem_deformedSplitPairs_iff {X Ω : Type*} {F G H : DecoratedForest X Ω}
    {IJ : Finset (Fin H.weight) × Finset (Fin H.weight)} :
    IJ ∈ deformedSplitPairs F G H ↔
      IJ.1 ∪ IJ.2 = Finset.univ ∧ IJ.1 ∩ IJ.2 ⊆ xVertices H ∧
        inducedSubforest H IJ.1 = F ∧ inducedSubforest H IJ.2 = G := by
  classical
  simp [deformedSplitPairs]

/-- Finite candidate support of forests `H` arising as shuffle-matrix assemblies of `F` and `G`.
-/
noncomputable def candidateSplitForests {X Ω : Type*} (F G : DecoratedForest X Ω) :
    Finset (DecoratedForest X Ω) := by
  classical
  exact (shuffles F.weight G.weight).biUnion fun σ ↦
    (shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G)).image ofForestMatrixN

private theorem toForestMatrixN_castWeight_ofForestMatrixN_eq {X Ω : Type*} {n : ℕ}
    {C : ForestRepMatrixN X Ω n} {H : DecoratedForest X Ω} (hw : H.weight = n)
    (hC : ofForestMatrixN C = H) :
    C = (toForestMatrixN H).castWeight hw := by
  subst hC
  exact (toForestMatrixN_ofForestMatrixN C).symm

private theorem ofForestMatrixN_eq_iff_eq_castWeight {X Ω : Type*} {n : ℕ}
    {C : ForestRepMatrixN X Ω n} {H : DecoratedForest X Ω} (hw : H.weight = n) :
    ofForestMatrixN C = H ↔ C = (toForestMatrixN H).castWeight hw := by
  constructor
  · exact toForestMatrixN_castWeight_ofForestMatrixN_eq hw
  · rintro rfl
    rw [ofForestMatrixN_castWeight, ofForestMatrixN_toForestMatrixN]

/-- A forest `H` belongs to `candidateSplitForests F G` if and only if `splitSets F G H` is
nonempty. -/
@[simp, grind =]
theorem mem_candidateSplitForests_iff {X Ω : Type*} {F G H : DecoratedForest X Ω} :
    H ∈ candidateSplitForests F G ↔ (splitSets F G H).Nonempty := by
  classical
  simp only [candidateSplitForests, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨σ, hσ, C, hC, rfl⟩
    have hw : (ofForestMatrixN C).weight = F.weight + G.weight := weight_ofForestMatrixN C
    have hmatch :
        (toForestMatrixN (ofForestMatrixN C)).castWeight hw ∈
          shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) := by
      rwa [toForestMatrixN_ofForestMatrixN]
    let I := (splitSubsetEquivShuffleMatch F G (ofForestMatrixN C) hw).symm ⟨σ, hσ, hmatch⟩
    exact ⟨I.1, mem_splitSets_iff.mpr I.2⟩
  · rintro ⟨I, hI⟩
    obtain ⟨hF, hG⟩ := mem_splitSets_iff.mp hI
    have hw : H.weight = F.weight + G.weight := weight_eq_add_of_inducedSubforest hF hG
    let σ := splitSubsetEquivShuffleMatch F G H hw ⟨I, hF, hG⟩
    exact ⟨σ.1, σ.2.1, (toForestMatrixN H).castWeight hw, σ.2.2,
      (ofForestMatrixN_eq_iff_eq_castWeight hw).mpr rfl⟩

/-- Undeformed dual product $\star$ on `MoerdijkBialg R (0 : R) X Ω`, defined by bilinear
extension of the shuffle-matrix formula over basis forests. -/
noncomputable def dualMul (R : Type*) [CommSemiring R] {X Ω : Type*} :
    MoerdijkBialg R (0 : R) X Ω →ₗ[R]
      MoerdijkBialg R (0 : R) X Ω →ₗ[R] MoerdijkBialg R (0 : R) X Ω :=
  bilinearExtend R (0 : R) fun F G ↦
    ∑ σ ∈ shuffles F.weight G.weight,
      ∑ C ∈ shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G),
        basisForest R (0 : R) (ofForestMatrixN C)

/-- Shuffle-matrix expansion of the undeformed dual product $F \star G$ on basis forests. -/
theorem dualMul_basisForest_eq_sum_shuffles (R : Type*) [CommSemiring R] {X Ω : Type*}
    (F G : DecoratedForest X Ω) :
    dualMul R (basisForest R (0 : R) F) (basisForest R (0 : R) G) =
      ∑ σ ∈ shuffles F.weight G.weight,
        ∑ C ∈ shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G),
          basisForest R (0 : R) (ofForestMatrixN C) :=
  bilinearExtend_basisForest R (0 : R) _ F G

/-- Coordinate coefficient of `H` in the undeformed dual product `F ⋆ G` equals
`(splitSets F G H).card`. -/
theorem coeffForest_dualMul_basisForest (R : Type*) [CommSemiring R] {X Ω : Type*}
    (F G H : DecoratedForest X Ω) :
    coeffForest R (0 : R) H (dualMul R (basisForest R (0 : R) F) (basisForest R (0 : R) G)) =
      ((splitSets F G H).card : R) := by
  classical
  rw [dualMul_basisForest_eq_sum_shuffles, map_sum]
  simp_rw [map_sum]
  by_cases hw : H.weight = F.weight + G.weight
  · have hinner (σ : Equiv.Perm (Fin (F.weight + G.weight))) :
        (∑ C ∈ shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G),
            coeffForest R (0 : R) H (basisForest R (0 : R) (ofForestMatrixN C))) =
          if (toForestMatrixN H).castWeight hw ∈
              shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) then
            (1 : R)
          else 0 := by
      have hterm : ∀ C : ForestRepMatrixN X Ω (F.weight + G.weight),
          coeffForest R (0 : R) H (basisForest R (0 : R) (ofForestMatrixN C)) =
            if C = (toForestMatrixN H).castWeight hw then (1 : R) else 0 := by
        intro C
        by_cases hC : C = (toForestMatrixN H).castWeight hw
        · simp [hC]
        · have hCH : ofForestMatrixN C ≠ H := fun h ↦
            hC ((ofForestMatrixN_eq_iff_eq_castWeight hw).mp h)
          simp [hC, hCH]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hcard_sh :
        ((shuffles F.weight G.weight).filter fun σ ↦
            (toForestMatrixN H).castWeight hw ∈
              shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G)).card =
          Fintype.card
            { σ : Equiv.Perm (Fin (F.weight + G.weight)) //
              σ ∈ shuffles F.weight G.weight ∧
                (toForestMatrixN H).castWeight hw ∈
                  shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) } := by
      rw [Fintype.card_subtype]
      congr 1
      ext σ
      simp
    have hcard_sp :
        (splitSets F G H).card =
          Fintype.card
            { I : Finset (Fin H.weight) //
              inducedSubforest H I = F ∧ inducedSubforest H Iᶜ = G } := by
      rw [Fintype.card_subtype]
      congr 1
    rw [hcard_sh, hcard_sp]
    exact (Fintype.card_congr (splitSubsetEquivShuffleMatch F G H hw)).symm
  · have hempty : splitSets F G H = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro I hI
      obtain ⟨hF, hG⟩ := mem_splitSets_iff.mp hI
      exact hw (weight_eq_add_of_inducedSubforest hF hG)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun C _ ↦ ?_
    have hne : ofForestMatrixN C ≠ H := fun h ↦ by
      have hw' : (ofForestMatrixN C).weight = F.weight + G.weight := weight_ofForestMatrixN C
      rw [h] at hw'
      exact hw hw'
    exact coeffForest_basisForest_of_ne' R (0 : R) hne

/-- Split-subset expansion $F \star G = \sum_{H} |N(F, G; H)| H$ over `candidateSplitForests F G`.
-/
theorem dualMul_basisForest_eq_sum_candidateSplit (R : Type*) [CommSemiring R] {X Ω : Type*}
    (F G : DecoratedForest X Ω) :
    dualMul R (basisForest R (0 : R) F) (basisForest R (0 : R) G) =
      ∑ H ∈ candidateSplitForests F G, (splitSets F G H).card • basisForest R (0 : R) H := by
  classical
  refine MoerdijkBialg.ext_coeffForest fun H ↦ ?_
  rw [coeffForest_dualMul_basisForest, map_sum]
  simp_rw [map_nsmul]
  have hterm : ∀ H' : DecoratedForest X Ω,
      (splitSets F G H').card • coeffForest R (0 : R) H (basisForest R (0 : R) H') =
        if H' = H then ((splitSets F G H).card : R) else 0 := by
    intro H'
    split_ifs with h
    · subst h; simp
    · simp [coeffForest_basisForest_of_ne' R (0 : R) h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have hzero : splitSets F G H = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro I hI
      exact hmem (mem_candidateSplitForests_iff.mpr ⟨I, hI⟩)
    rw [hzero, Finset.card_empty, Nat.cast_zero]

/-- Adjoint duality $\langle x \otimes y, \Delta_0(z) \rangle = \langle x \star y, z \rangle$. -/
theorem forestTensorPairing_comul_eq_forestPairing_dualMul (R : Type*) [CommSemiring R]
    {X Ω : Type*} (x y z : MoerdijkBialg R (0 : R) X Ω) :
    forestTensorPairing R (0 : R) (x ⊗ₜ[R] y) (Coalgebra.comul (R := R) z) =
      forestPairing R (0 : R) (dualMul R x y) z := by
  classical
  induction x using MoerdijkBialg.induction_on with
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ih₁, ih₂]
  | smul r x ih =>
    simp only [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply, ih]
  | basis F =>
    induction y using MoerdijkBialg.induction_on with
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
    | smul r y ih =>
      simp only [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, ih]
    | basis G =>
      induction z using MoerdijkBialg.induction_on with
      | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
      | smul r z ih =>
        simp only [map_smul, ih]
      | basis H =>
        rw [forestPairing_basisForest_right, coeffForest_dualMul_basisForest,
          comul_zero_basisForest_eq_sum, map_sum]
        have hterm (I : Finset (Fin H.weight)) :
            forestTensorPairing R (0 : R) (basisForest R (0 : R) F ⊗ₜ[R] basisForest R (0 : R) G)
                (basisForest R (0 : R) (inducedSubforest H I) ⊗ₜ[R]
                  basisForest R (0 : R) (inducedSubforest H Iᶜ)) =
              if inducedSubforest H I = F ∧ inducedSubforest H Iᶜ = G then (1 : R) else 0 := by
          rw [forestTensorPairing_tmul, forestPairing_basisForest_basisForest,
            forestPairing_basisForest_basisForest]
          split_ifs <;> simp_all
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2

/-- Uniqueness of the undeformed dual product `dualMul R` characterized by the adjoint identity
with $\Delta_0$. -/
theorem dualMul_unique_of_adjoint (R : Type*) [CommSemiring R] {X Ω : Type*}
    (m : MoerdijkBialg R (0 : R) X Ω →ₗ[R]
      MoerdijkBialg R (0 : R) X Ω →ₗ[R] MoerdijkBialg R (0 : R) X Ω)
    (hm : ∀ x y z : MoerdijkBialg R (0 : R) X Ω,
      forestTensorPairing R (0 : R) (x ⊗ₜ[R] y) (Coalgebra.comul (R := R) z) =
        forestPairing R (0 : R) (m x y) z) :
    m = dualMul R := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  refine forestPairing_right_nondegenerate R (0 : R) fun G ↦ ?_
  rw [← hm x y (basisForest R (0 : R) G),
    forestTensorPairing_comul_eq_forestPairing_dualMul R x y (basisForest R (0 : R) G)]

end UndeformedDualProduct

/-! ### 3. Quasi-Shuffle Matrix Bridge and Deformed Dual Product `deformedDualMul` -/

section DeformedDualProduct

/-- Vertex subset of `Fin m` traced by the left block `Fin.castAdd l` of a quasi-shuffle `σ` along
`hσ : σ.1 = m`. -/
def quasiShuffleLeftSubset {k l m : ℕ} {σ : QuasiShuffle k l} (hσ : σ.1 = m) :
    Finset (Fin m) :=
  Finset.univ.image fun i : Fin k ↦ (σ.2.1 (Fin.castAdd l i)).cast hσ

/-- Vertex subset of `Fin m` traced by the right block `Fin.natAdd k` of a quasi-shuffle `σ` along
`hσ : σ.1 = m`. -/
def quasiShuffleRightSubset {k l m : ℕ} {σ : QuasiShuffle k l} (hσ : σ.1 = m) :
    Finset (Fin m) :=
  Finset.univ.image fun j : Fin l ↦ (σ.2.1 (Fin.natAdd k j)).cast hσ

@[simp, grind =]
theorem mem_quasiShuffleLeftSubset_iff {k l m : ℕ} {σ : QuasiShuffle k l} (hσ : σ.1 = m)
    {v : Fin m} :
    v ∈ quasiShuffleLeftSubset hσ ↔ ∃ i : Fin k, (σ.2.1 (Fin.castAdd l i)).cast hσ = v := by
  simp [quasiShuffleLeftSubset]

@[simp, grind =]
theorem mem_quasiShuffleRightSubset_iff {k l m : ℕ} {σ : QuasiShuffle k l} (hσ : σ.1 = m)
    {v : Fin m} :
    v ∈ quasiShuffleRightSubset hσ ↔ ∃ j : Fin l, (σ.2.1 (Fin.natAdd k j)).cast hσ = v := by
  simp [quasiShuffleRightSubset]

@[simp, grind =]
theorem card_quasiShuffleLeftSubset {k l m : ℕ} {σ : QuasiShuffle k l} (hσ : σ.1 = m) :
    (quasiShuffleLeftSubset hσ).card = k := by
  rw [quasiShuffleLeftSubset, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact σ.2.2.2.1.injective (Fin.cast_injective hσ hab)

@[simp, grind =]
theorem card_quasiShuffleRightSubset {k l m : ℕ} {σ : QuasiShuffle k l} (hσ : σ.1 = m) :
    (quasiShuffleRightSubset hσ).card = l := by
  rw [quasiShuffleRightSubset, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact σ.2.2.2.2.injective (Fin.cast_injective hσ hab)

private theorem quasiShuffle_union_univ {k l m : ℕ} {σ : QuasiShuffle k l} (hσ : σ.1 = m) :
    quasiShuffleLeftSubset hσ ∪ quasiShuffleRightSubset hσ = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_quasiShuffleLeftSubset_iff, mem_quasiShuffleRightSubset_iff,
    Finset.mem_univ, iff_true]
  obtain ⟨u, hu⟩ := σ.2.2.1 (v.cast hσ.symm)
  by_cases huk : u.1 < k
  · refine Or.inl ⟨⟨u.1, huk⟩, Fin.ext ?_⟩
    have hu_eq : u = Fin.castAdd l ⟨u.1, huk⟩ := Fin.ext rfl
    rw [← hu_eq, hu]
    rfl
  · refine Or.inr ⟨⟨u.1 - k, by omega⟩, Fin.ext ?_⟩
    have hu_eq : u = Fin.natAdd k ⟨u.1 - k, by omega⟩ := Fin.ext (by simp; omega)
    rw [← hu_eq, hu]
    rfl

private theorem subforestVertexEmb_quasiShuffleLeft {X Ω : Type*} (H : DecoratedForest X Ω)
    {k l : ℕ} {σ : QuasiShuffle k l} (hσ : σ.1 = H.weight) (i : Fin k) :
    subforestVertexEmb H (quasiShuffleLeftSubset hσ)
        (i.cast (by rw [weight_inducedSubforest, card_quasiShuffleLeftSubset])) =
      (σ.2.1 (Fin.castAdd l i)).cast hσ := by
  have hcard : (inducedSubforest H (quasiShuffleLeftSubset hσ)).weight = k := by
    rw [weight_inducedSubforest, card_quasiShuffleLeftSubset]
  let f : Fin (inducedSubforest H (quasiShuffleLeftSubset hσ)).weight → Fin H.weight :=
    fun u ↦ (σ.2.1 (Fin.castAdd l (u.cast hcard))).cast hσ
  have hf_mem : ∀ u, f u ∈ quasiShuffleLeftSubset hσ := fun u ↦
    (mem_quasiShuffleLeftSubset_iff hσ).mpr ⟨u.cast hcard, rfl⟩
  have hf_mono : StrictMono f := fun a b hab ↦ σ.2.2.2.1 hab
  have heq : f = subforestVertexEmb H (quasiShuffleLeftSubset hσ) := by
    rw [subforestVertexEmb_def]
    exact Finset.orderEmbOfFin_unique
      (weight_inducedSubforest H (quasiShuffleLeftSubset hσ)).symm hf_mem hf_mono
  exact (congrFun heq (i.cast hcard.symm)).symm

private theorem subforestVertexEmb_quasiShuffleRight {X Ω : Type*} (H : DecoratedForest X Ω)
    {k l : ℕ} {σ : QuasiShuffle k l} (hσ : σ.1 = H.weight) (j : Fin l) :
    subforestVertexEmb H (quasiShuffleRightSubset hσ)
        (j.cast (by rw [weight_inducedSubforest, card_quasiShuffleRightSubset])) =
      (σ.2.1 (Fin.natAdd k j)).cast hσ := by
  have hcard : (inducedSubforest H (quasiShuffleRightSubset hσ)).weight = l := by
    rw [weight_inducedSubforest, card_quasiShuffleRightSubset]
  let f : Fin (inducedSubforest H (quasiShuffleRightSubset hσ)).weight → Fin H.weight :=
    fun u ↦ (σ.2.1 (Fin.natAdd k (u.cast hcard))).cast hσ
  have hf_mem : ∀ u, f u ∈ quasiShuffleRightSubset hσ := fun u ↦
    (mem_quasiShuffleRightSubset_iff hσ).mpr ⟨u.cast hcard, rfl⟩
  have hf_mono : StrictMono f := fun a b hab ↦ σ.2.2.2.2 hab
  have heq : f = subforestVertexEmb H (quasiShuffleRightSubset hσ) := by
    rw [subforestVertexEmb_def]
    exact Finset.orderEmbOfFin_unique
      (weight_inducedSubforest H (quasiShuffleRightSubset hσ)).symm hf_mem hf_mono
  exact (congrFun heq (j.cast hcard.symm)).symm

private theorem submatrixForest_castWeight_eq_toForestMatrixN' {X Ω : Type*}
    (H F : DecoratedForest X Ω) {m : ℕ} (hw : H.weight = m)
    (ι : Fin F.weight → Fin m) (hι : StrictMono ι)
    (I : Finset (Fin H.weight)) (hcard : (inducedSubforest H I).weight = F.weight)
    (hι_eq : ∀ i : Fin F.weight,
      (ι i).cast hw.symm = subforestVertexEmb H I (i.cast hcard.symm)) :
    submatrixForest ((toForestMatrixN H).castWeight hw) ι hι =
      (toForestMatrixN (inducedSubforest H I)).castWeight hcard := by
  rw [← submatrixForest_toForestMatrixN_subforestVertexEmb H I]
  refine ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ ?_) (fun i j ↦ ?_)
  · simp [hι_eq i]
  · simp [hι_eq i, hι_eq j]

private theorem toForestMatrixN_castWeight_eq_iff' {X Ω : Type*}
    {F₁ F₂ : DecoratedForest X Ω} (hw : F₁.weight = F₂.weight) :
    (toForestMatrixN F₁).castWeight hw = toForestMatrixN F₂ ↔ F₁ = F₂ := by
  constructor
  · intro h
    simpa using congrArg ofForestMatrixN h
  · rintro rfl
    simp

private theorem isQuasiShuffleMatrixMatch_iff_submatrixForest {X Ω : Type*} {k l : ℕ}
    (σ : QuasiShuffle k l) (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l)
    (C : ForestRepMatrixN X Ω σ.1) :
    IsQuasiShuffleMatrixMatch σ A B C ↔
      submatrixForest C (fun i ↦ σ.2.1 (Fin.castAdd l i)) σ.2.2.2.1 = A ∧
        submatrixForest C (fun j ↦ σ.2.1 (Fin.natAdd k j)) σ.2.2.2.2 = B ∧
        ∀ (i : Fin k) (j : Fin l),
          σ.2.1 (Fin.castAdd l i) = σ.2.1 (Fin.natAdd k j) →
            ∃ x : X, A.1 i 0 = Sum.inl (Sum.inl x) ∧ B.1 j 0 = Sum.inl (Sum.inl x) := by
  constructor
  · rintro ⟨hA₀, hB₀, hA₁, hB₁, hX⟩
    refine ⟨ForestRepMatrixN.ext_decorAt_relAt
        (fun i ↦ by rw [decorAt_submatrixForest, decorAt_eq_iff, hA₀, inl_decorAt])
        (fun i j ↦ by rw [relAt_submatrixForest, relAt_eq_iff, hA₁, inr_relAt]),
      ForestRepMatrixN.ext_decorAt_relAt
        (fun i ↦ by rw [decorAt_submatrixForest, decorAt_eq_iff, hB₀, inl_decorAt])
        (fun i j ↦ by rw [relAt_submatrixForest, relAt_eq_iff, hB₁, inr_relAt]), hX⟩
  · rintro ⟨hA, hB, hX⟩
    subst hA hB
    exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, hX⟩

private theorem forestVertexDecor_inducedSubforest' {X Ω : Type*} (F : DecoratedForest X Ω)
    (I : Finset (Fin F.weight)) (u : Fin (inducedSubforest F I).weight) :
    forestVertexDecor (inducedSubforest F I) u =
      forestVertexDecor F (subforestVertexEmb F I u) := by
  rw [← decorAt_toForestMatrixN_eq_forestVertexDecor,
    ← submatrixForest_toForestMatrixN_subforestVertexEmb F I, decorAt_submatrixForest,
    decorAt_toForestMatrixN_eq_forestVertexDecor]

private theorem forestVertexDecor_eq_of_eq {X Ω : Type*} {A B : DecoratedForest X Ω}
    (h : A = B) (i : Fin B.weight) :
    forestVertexDecor B i =
      forestVertexDecor A (i.cast (congrArg DecoratedForest.weight h.symm)) := by
  subst h; rfl

/-- Characterization of `(toForestMatrixN H).castWeight hσ.symm ∈ quasiShuffleMatrices σ
(toForestMatrixN F) (toForestMatrixN G)` in terms of induced subforests on
`quasiShuffleLeftSubset hσ` and `quasiShuffleRightSubset hσ`. -/
theorem mem_quasiShuffleMatrices_iff_inducedSubforest {X Ω : Type*}
    (F G H : DecoratedForest X Ω) {σ : QuasiShuffle F.weight G.weight}
    (hσ : σ.1 = H.weight) :
    (toForestMatrixN H).castWeight hσ.symm ∈
        quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) ↔
      quasiShuffleLeftSubset hσ ∩ quasiShuffleRightSubset hσ ⊆ xVertices H ∧
        inducedSubforest H (quasiShuffleLeftSubset hσ) = F ∧
        inducedSubforest H (quasiShuffleRightSubset hσ) = G := by
  rw [mem_quasiShuffleMatrices_iff, isQuasiShuffleMatrixMatch_iff_submatrixForest]
  have hwL : (inducedSubforest H (quasiShuffleLeftSubset hσ)).weight = F.weight := by
    rw [weight_inducedSubforest, card_quasiShuffleLeftSubset]
  have hwR : (inducedSubforest H (quasiShuffleRightSubset hσ)).weight = G.weight := by
    rw [weight_inducedSubforest, card_quasiShuffleRightSubset]
  rw [submatrixForest_castWeight_eq_toForestMatrixN' H F hσ.symm
      (fun i ↦ σ.2.1 (Fin.castAdd G.weight i)) σ.2.2.2.1 (quasiShuffleLeftSubset hσ) hwL
      (fun i ↦ (subforestVertexEmb_quasiShuffleLeft H hσ i).symm),
    submatrixForest_castWeight_eq_toForestMatrixN' H G hσ.symm
      (fun j ↦ σ.2.1 (Fin.natAdd F.weight j)) σ.2.2.2.2 (quasiShuffleRightSubset hσ) hwR
      (fun j ↦ (subforestVertexEmb_quasiShuffleRight H hσ j).symm),
    toForestMatrixN_castWeight_eq_iff' hwL, toForestMatrixN_castWeight_eq_iff' hwR]
  constructor
  · rintro ⟨hF, hG, hX⟩
    refine ⟨fun v hv ↦ ?_, hF, hG⟩
    obtain ⟨hvL, hvR⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, rfl⟩ := (mem_quasiShuffleLeftSubset_iff hσ).mp hvL
    obtain ⟨j, hj⟩ := (mem_quasiShuffleRightSubset_iff hσ).mp hvR
    have hij : σ.2.1 (Fin.castAdd G.weight i) = σ.2.1 (Fin.natAdd F.weight j) :=
      Fin.cast_injective hσ hj.symm
    obtain ⟨x, hxF, _⟩ := hX i j hij
    have hdecF : forestVertexDecor F i = Sum.inl x := by
      rw [← decorAt_toForestMatrixN_eq_forestVertexDecor, decorAt_eq_iff]
      exact hxF
    rw [forestVertexDecor_eq_of_eq hF i, forestVertexDecor_inducedSubforest',
      subforestVertexEmb_quasiShuffleLeft] at hdecF
    rw [mem_xVertices_iff, hdecF]
    rfl
  · rintro ⟨hsub, hF, hG⟩
    refine ⟨hF, hG, fun i j hij ↦ ?_⟩
    let v : Fin H.weight := (σ.2.1 (Fin.castAdd G.weight i)).cast hσ
    have hv : v ∈ quasiShuffleLeftSubset hσ ∩ quasiShuffleRightSubset hσ :=
      Finset.mem_inter.mpr ⟨(mem_quasiShuffleLeftSubset_iff hσ).mpr ⟨i, rfl⟩,
        (mem_quasiShuffleRightSubset_iff hσ).mpr ⟨j, congrArg (fun u ↦ u.cast hσ) hij.symm⟩⟩
    have hvx := mem_xVertices_iff.mp (hsub hv)
    rcases hdec : forestVertexDecor H v with x | ω
    · refine ⟨x, ?_, ?_⟩
      · have hFdec : forestVertexDecor F i = Sum.inl x := by
          rw [forestVertexDecor_eq_of_eq hF i, forestVertexDecor_inducedSubforest',
            subforestVertexEmb_quasiShuffleLeft]
          exact hdec
        rw [← decorAt_toForestMatrixN_eq_forestVertexDecor, decorAt_eq_iff] at hFdec
        exact hFdec
      · have hGdec : forestVertexDecor G j = Sum.inl x := by
          rw [forestVertexDecor_eq_of_eq hG j, forestVertexDecor_inducedSubforest',
            subforestVertexEmb_quasiShuffleRight, ← hij]
          exact hdec
        rw [← decorAt_toForestMatrixN_eq_forestVertexDecor, decorAt_eq_iff] at hGdec
        exact hGdec
    · simp [hdec] at hvx

private theorem sigma_subtype_ext {α : Type*} {P : α → Prop} {Q : ∀ a, P a → Prop}
    {x₁ x₂ : Σ a : α, { h : P a // Q a h }} (ha : x₁.1 = x₂.1) : x₁ = x₂ := by
  rcases x₁ with ⟨a₁, ⟨h₁, q₁⟩⟩
  rcases x₂ with ⟨a₂, ⟨h₂, q₂⟩⟩
  dsimp only at ha
  subst ha
  rfl

/-- Canonical bijection between deformed splitting pairs `deformedSplitPairs F G H` and pairs
consisting of a `(F.weight, G.weight)`-quasi-shuffle `σ` with `σ.1 = H.weight` and a
quasi-shuffle matrix match `(toForestMatrixN H).castWeight hσ.symm ∈ quasiShuffleMatrices σ
(toForestMatrixN F) (toForestMatrixN G)`. -/
noncomputable def deformedSplitPairsEquivQuasiShuffleMatch {X Ω : Type*}
    (F G H : DecoratedForest X Ω) :
    { IJ : Finset (Fin H.weight) × Finset (Fin H.weight) // IJ ∈ deformedSplitPairs F G H } ≃
      Σ σ : QuasiShuffle F.weight G.weight,
        { hσ : σ.1 = H.weight //
          (toForestMatrixN H).castWeight hσ.symm ∈
            quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) } where
  toFun p :=
    let I := p.1.1
    let J := p.1.2
    have hp := mem_deformedSplitPairs_iff.mp p.2
    have hI : I.card = F.weight := by rw [← weight_inducedSubforest H I, hp.2.2.1]
    have hJ : J.card = G.weight := by rw [← weight_inducedSubforest H J, hp.2.2.2]
    let f : Fin (F.weight + G.weight) → Fin H.weight :=
      Fin.addCases (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)
    have hf₁ : StrictMono fun i : Fin F.weight ↦ f (Fin.castAdd G.weight i) := fun a b hab ↦ by
      simpa [f] using (I.orderEmbOfFin hI).strictMono hab
    have hf₂ : StrictMono fun j : Fin G.weight ↦ f (Fin.natAdd F.weight j) := fun a b hab ↦ by
      simpa [f] using (J.orderEmbOfFin hJ).strictMono hab
    have hf_surj : Function.Surjective f := fun v ↦ by
      have huniv : v ∈ I ∪ J := hp.1 ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp huniv with hvI | hvJ
      · rw [← Finset.image_orderEmbOfFin_univ I hI, Finset.mem_image] at hvI
        obtain ⟨i, _, hi⟩ := hvI
        exact ⟨Fin.castAdd G.weight i, by simp [f, hi]⟩
      · rw [← Finset.image_orderEmbOfFin_univ J hJ, Finset.mem_image] at hvJ
        obtain ⟨j, _, hj⟩ := hvJ
        exact ⟨Fin.natAdd F.weight j, by simp [f, hj]⟩
    let σ : QuasiShuffle F.weight G.weight := ⟨H.weight, ⟨f, hf_surj, hf₁, hf₂⟩⟩
    have hσL : quasiShuffleLeftSubset (σ := σ) rfl = I := by
      change Finset.univ.image (fun i : Fin F.weight ↦ f (Fin.castAdd G.weight i)) = I
      simp [f, Finset.image_orderEmbOfFin_univ]
    have hσR : quasiShuffleRightSubset (σ := σ) rfl = J := by
      change Finset.univ.image (fun j : Fin G.weight ↦ f (Fin.natAdd F.weight j)) = J
      simp [f, Finset.image_orderEmbOfFin_univ]
    have hmatch : (toForestMatrixN H).castWeight (rfl : H.weight = σ.1) ∈
        quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) := by
      rw [mem_quasiShuffleMatrices_iff_inducedSubforest F G H rfl, hσL, hσR]
      exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
    ⟨σ, ⟨rfl, hmatch⟩⟩
  invFun q :=
    ⟨(quasiShuffleLeftSubset q.2.1, quasiShuffleRightSubset q.2.1),
      mem_deformedSplitPairs_iff.mpr <| by
        have hm :=
          (mem_quasiShuffleMatrices_iff_inducedSubforest F G H q.2.1).mp q.2.2
        exact ⟨quasiShuffle_union_univ q.2.1, hm.1, hm.2.1, hm.2.2⟩⟩
  left_inv p := by
    obtain ⟨⟨I, J⟩, hIJ⟩ := p
    obtain ⟨_, _, hF, hG⟩ := mem_deformedSplitPairs_iff.mp hIJ
    have hI : I.card = F.weight := by rw [← weight_inducedSubforest H I, hF]
    have hJ : J.card = G.weight := by rw [← weight_inducedSubforest H J, hG]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change Finset.univ.image
          (fun i : Fin F.weight ↦ Fin.addCases (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)
            (Fin.castAdd G.weight i)) = I
      simp [Finset.image_orderEmbOfFin_univ]
    · change Finset.univ.image
          (fun j : Fin G.weight ↦ Fin.addCases (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)
            (Fin.natAdd F.weight j)) = J
      simp [Finset.image_orderEmbOfFin_univ]
  right_inv q := by
    rcases q with ⟨⟨n, f, hf_surj, hf₁, hf₂⟩, ⟨hσ, hmatch⟩⟩
    dsimp only at hσ
    subst hσ
    have hm :=
      (mem_quasiShuffleMatrices_iff_inducedSubforest F G H (rfl : H.weight = H.weight)).mp hmatch
    let I := quasiShuffleLeftSubset (σ := ⟨H.weight, ⟨f, hf_surj, hf₁, hf₂⟩⟩) rfl
    let J := quasiShuffleRightSubset (σ := ⟨H.weight, ⟨f, hf_surj, hf₁, hf₂⟩⟩) rfl
    have hI : I.card = F.weight := by rw [← weight_inducedSubforest H I, hm.2.1]
    have hJ : J.card = G.weight := by rw [← weight_inducedSubforest H J, hm.2.2]
    have hleft : (fun i : Fin F.weight ↦ f (Fin.castAdd G.weight i)) = I.orderEmbOfFin hI :=
      Finset.orderEmbOfFin_unique hI (fun i ↦ by simp [I]) hf₁
    have hright : (fun j : Fin G.weight ↦ f (Fin.natAdd F.weight j)) = J.orderEmbOfFin hJ :=
      Finset.orderEmbOfFin_unique hJ (fun j ↦ by simp [J]) hf₂
    have hfun : Fin.addCases (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) = f := by
      ext u
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · rw [Fin.addCases_left]; exact congrArg Fin.val (congrFun hleft.symm i)
      · rw [Fin.addCases_right]; exact congrArg Fin.val (congrFun hright.symm j)
    refine sigma_subtype_ext (Sigma.ext rfl (heq_of_eq (Subtype.ext hfun)))

/-- Underlying pair of vertex subsets under
`(deformedSplitPairsEquivQuasiShuffleMatch F G H).symm`. -/
@[simp, grind =]
theorem coe_deformedSplitPairsEquivQuasiShuffleMatch_symm {X Ω : Type*}
    (F G H : DecoratedForest X Ω)
    (q : Σ σ : QuasiShuffle F.weight G.weight,
      { hσ : σ.1 = H.weight //
        (toForestMatrixN H).castWeight hσ.symm ∈
          quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) }) :
    ((deformedSplitPairsEquivQuasiShuffleMatch F G H).symm q).1 =
      (quasiShuffleLeftSubset q.2.1, quasiShuffleRightSubset q.2.1) := by rfl

/-- Deformed dual product $\star_\mu$ on `MoerdijkBialg R μ X Ω`, defined by bilinear extension
of the quasi-shuffle matrix formula over basis forests. -/
noncomputable def deformedDualMul (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*} :
    MoerdijkBialg R μ X Ω →ₗ[R]
      MoerdijkBialg R μ X Ω →ₗ[R] MoerdijkBialg R μ X Ω :=
  bilinearExtend R μ fun F G ↦
    ∑ σ : QuasiShuffle F.weight G.weight,
      ∑ C ∈ quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G),
        μ ^ (F.weight + G.weight - σ.1) • basisForest R μ (ofForestMatrixN C)

/-- Quasi-shuffle matrix expansion of the deformed dual product $F \star_\mu G$ on basis
forests. -/
theorem deformedDualMul_basisForest_eq_sum_quasiShuffles (R : Type*) (μ : R) [CommSemiring R]
    {X Ω : Type*} (F G : DecoratedForest X Ω) :
    deformedDualMul R μ (basisForest R μ F) (basisForest R μ G) =
      ∑ σ : QuasiShuffle F.weight G.weight,
        ∑ C ∈ quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G),
          μ ^ (F.weight + G.weight - σ.1) • basisForest R μ (ofForestMatrixN C) :=
  bilinearExtend_basisForest R μ _ F G

/-- Coordinate coefficient of `H` in `F ⋆_μ G` equals
`∑ IJ ∈ deformedSplitPairs F G H, μ ^ (IJ.1 ∩ IJ.2).card`. -/
theorem coeffForest_deformedDualMul_basisForest (R : Type*) (μ : R) [CommSemiring R]
    {X Ω : Type*} (F G H : DecoratedForest X Ω) :
    coeffForest R μ H (deformedDualMul R μ (basisForest R μ F) (basisForest R μ G)) =
      ∑ IJ ∈ deformedSplitPairs F G H, μ ^ (IJ.1 ∩ IJ.2).card := by
  classical
  rw [deformedDualMul_basisForest_eq_sum_quasiShuffles, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  have hinner (σ : QuasiShuffle F.weight G.weight) :
      (∑ C ∈ quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G),
          μ ^ (F.weight + G.weight - σ.1) *
            coeffForest R μ H (basisForest R μ (ofForestMatrixN C))) =
        if ∃ hσ : σ.1 = H.weight,
            (toForestMatrixN H).castWeight hσ.symm ∈
              quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) then
          μ ^ (F.weight + G.weight - H.weight)
        else 0 := by
    by_cases hσ : σ.1 = H.weight
    · have hterm (C : ForestRepMatrixN X Ω σ.1) :
          μ ^ (F.weight + G.weight - σ.1) *
              coeffForest R μ H (basisForest R μ (ofForestMatrixN C)) =
            if C = (toForestMatrixN H).castWeight hσ.symm then
              μ ^ (F.weight + G.weight - H.weight)
            else 0 := by
        by_cases hC : C = (toForestMatrixN H).castWeight hσ.symm
        · simp [hC, hσ]
        · have hCH : ofForestMatrixN C ≠ H := fun h ↦
            hC ((ofForestMatrixN_eq_iff_eq_castWeight hσ.symm).mp h)
          simp [hC, hCH]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with hm hm' hm'
      · rfl
      · exact False.elim (hm' ⟨hσ, hm⟩)
      · obtain ⟨hσ', hm'⟩ := hm'
        exact False.elim (hm hm')
      · rfl
    · have hzero :
          (∑ C ∈ quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G),
              μ ^ (F.weight + G.weight - σ.1) *
                coeffForest R μ H (basisForest R μ (ofForestMatrixN C))) = 0 := by
        refine Finset.sum_eq_zero fun C _ ↦ ?_
        have hne : ofForestMatrixN C ≠ H := fun h ↦ by
          have hw : (ofForestMatrixN C).weight = σ.1 := weight_ofForestMatrixN C
          rw [h] at hw
          exact hσ hw.symm
        simp [coeffForest_basisForest_of_ne' R μ hne]
      rw [hzero, ite_eq_right]
      rintro ⟨hσ', _⟩
      exact False.elim (hσ hσ')
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_rhs :
      (∑ IJ ∈ deformedSplitPairs F G H, μ ^ (IJ.1 ∩ IJ.2).card) =
        (deformedSplitPairs F G H).card • μ ^ (F.weight + G.weight - H.weight) := by
    have hpow : ∀ IJ ∈ deformedSplitPairs F G H,
        (IJ.1 ∩ IJ.2).card = F.weight + G.weight - H.weight := by
      intro IJ hIJ
      obtain ⟨huniv, _, hF, hG⟩ := mem_deformedSplitPairs_iff.mp hIJ
      have hc1 : IJ.1.card = F.weight := by rw [← weight_inducedSubforest H IJ.1, hF]
      have hc2 : IJ.2.card = G.weight := by rw [← weight_inducedSubforest H IJ.2, hG]
      have hc := Finset.card_union_add_card_inter IJ.1 IJ.2
      rw [huniv, Finset.card_univ, Fintype.card_fin, hc1, hc2] at hc
      omega
    rw [Finset.sum_congr rfl fun IJ hIJ ↦ by rw [hpow IJ hIJ]]
    rw [Finset.sum_const]
  rw [hcard_rhs, nsmul_eq_mul]
  congr 1
  have hcard1 :
      (deformedSplitPairs F G H).card =
        Fintype.card
          { IJ : Finset (Fin H.weight) × Finset (Fin H.weight) //
            IJ ∈ deformedSplitPairs F G H } := by
    rw [Fintype.card_coe]
  have hcard2 :
      (Finset.univ.filter fun σ : QuasiShuffle F.weight G.weight ↦
          ∃ hσ : σ.1 = H.weight,
            (toForestMatrixN H).castWeight hσ.symm ∈
              quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G)).card =
        Fintype.card
          { σ : QuasiShuffle F.weight G.weight //
            ∃ hσ : σ.1 = H.weight,
              (toForestMatrixN H).castWeight hσ.symm ∈
                quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) } := by
    rw [Fintype.card_subtype]
  let eSub :
      (Σ σ : QuasiShuffle F.weight G.weight,
        { hσ : σ.1 = H.weight //
          (toForestMatrixN H).castWeight hσ.symm ∈
            quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) }) ≃
      { σ : QuasiShuffle F.weight G.weight //
        ∃ hσ : σ.1 = H.weight,
          (toForestMatrixN H).castWeight hσ.symm ∈
            quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) } :=
    { toFun p := ⟨p.1, ⟨p.2.1, p.2.2⟩⟩
      invFun p := ⟨p.1, ⟨p.2.elim (fun h _ ↦ h), p.2.elim (fun _ hm ↦ hm)⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hcard_eq :
      Fintype.card
          { IJ : Finset (Fin H.weight) × Finset (Fin H.weight) //
            IJ ∈ deformedSplitPairs F G H } =
        Fintype.card
          { σ : QuasiShuffle F.weight G.weight //
            ∃ hσ : σ.1 = H.weight,
              (toForestMatrixN H).castWeight hσ.symm ∈
                quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) } := by
    have : Fintype
        (Σ σ : QuasiShuffle F.weight G.weight,
          { hσ : σ.1 = H.weight //
            (toForestMatrixN H).castWeight hσ.symm ∈
              quasiShuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) }) :=
      Fintype.ofEquiv _ eSub.symm
    exact Fintype.card_congr ((deformedSplitPairsEquivQuasiShuffleMatch F G H).trans eSub)
  rw [hcard1, hcard2]
  exact congrArg Nat.cast hcard_eq.symm

/-- Adjoint duality $\langle x \otimes y, \Delta_\mu(z) \rangle =
\langle x \star_\mu y, z \rangle$ for arbitrary deformation parameter `μ : R`. -/
theorem forestTensorPairing_comul_eq_forestPairing_deformedDualMul (R : Type*) (μ : R)
    [CommSemiring R] {X Ω : Type*} (x y z : MoerdijkBialg R μ X Ω) :
    forestTensorPairing R μ (x ⊗ₜ[R] y) (Coalgebra.comul (R := R) z) =
      forestPairing R μ (deformedDualMul R μ x y) z := by
  classical
  induction x using MoerdijkBialg.induction_on with
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ih₁, ih₂]
  | smul r x ih =>
    simp only [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply, ih]
  | basis F =>
    induction y using MoerdijkBialg.induction_on with
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
    | smul r y ih =>
      simp only [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, ih]
    | basis G =>
      induction z using MoerdijkBialg.induction_on with
      | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
      | smul r z ih =>
        simp only [map_smul, ih]
      | basis H =>
        rw [forestPairing_basisForest_right, coeffForest_deformedDualMul_basisForest,
          comul_basisForest_eq_sum, map_sum]
        have hterm (IJ : Finset (Fin H.weight) × Finset (Fin H.weight)) :
            forestTensorPairing R μ (basisForest R μ F ⊗ₜ[R] basisForest R μ G)
                (μ ^ (IJ.1 ∩ IJ.2).card •
                  (basisForest R μ (inducedSubforest H IJ.1) ⊗ₜ[R]
                    basisForest R μ (inducedSubforest H IJ.2))) =
              if inducedSubforest H IJ.1 = F ∧ inducedSubforest H IJ.2 = G then
                μ ^ (IJ.1 ∩ IJ.2).card
              else 0 := by
          rw [map_smul, forestTensorPairing_tmul, forestPairing_basisForest_basisForest,
            forestPairing_basisForest_basisForest, smul_eq_mul]
          split_ifs <;> simp_all
        simp_rw [hterm, ← Finset.sum_filter]
        congr 1
        ext IJ
        simp [and_assoc]

/-- Specialization of the deformed dual product at $\mu = 0$ coincides with `dualMul R`. -/
theorem deformedDualMul_zero_eq_dualMul (R : Type*) [CommSemiring R] {X Ω : Type*} :
    deformedDualMul R (0 : R) (X := X) (Ω := Ω) = dualMul R :=
  dualMul_unique_of_adjoint R (deformedDualMul R (0 : R))
    (forestTensorPairing_comul_eq_forestPairing_deformedDualMul R (0 : R))

/-- Uniqueness of the deformed dual product `deformedDualMul R μ` characterized by the adjoint
identity with $\Delta_\mu$. -/
theorem deformedDualMul_unique_of_adjoint (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    (m : MoerdijkBialg R μ X Ω →ₗ[R]
      MoerdijkBialg R μ X Ω →ₗ[R] MoerdijkBialg R μ X Ω)
    (hm : ∀ x y z : MoerdijkBialg R μ X Ω,
      forestTensorPairing R μ (x ⊗ₜ[R] y) (Coalgebra.comul (R := R) z) =
        forestPairing R μ (m x y) z) :
    m = deformedDualMul R μ := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  refine forestPairing_right_nondegenerate R μ fun G ↦ ?_
  rw [← hm x y (basisForest R μ G),
    forestTensorPairing_comul_eq_forestPairing_deformedDualMul R μ x y (basisForest R μ G)]

end DeformedDualProduct

end Papers.arxiv_2508_18658
