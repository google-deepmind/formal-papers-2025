/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "Nearly tight
   weighted 2-designs in complex projective spaces of every dimension", arXiv:2501.14938v1,
   https://arxiv.org/abs/2501.14938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.TensorProduct.Symmetric

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sym
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Core Definitions for Weighted Complex Projective `2`-Designs (`arXiv:2501.14938v1`)

Weighted complex projective `2`-designs, the Pandey--Iverson--King--Mixon symmetric quantum
channel and its entanglement breaking rank, the Bodmann--Haas vector family, and Sidon sets.

## Main declarations

* `symmetricProj`, `IsWeightedTwoDesignOn`, `IsWeightedTwoDesign`, `minWeightedTwoDesignSize`
* `pandeyChannel`, `IsCompletelyPositive`, `IsTracePreserving`, `IsCPTP`, `isCPTP_pandeyChannel`,
  `IsEntanglementBreakingWithRank`, `entanglementBreakingRank`
* `bodmannHaasCharVec`, `bodmannHaasBasisVec`, `bodmannHaasVectors`
* `isAddSidon_iff_sym2_injective`, `isAddSidon_toAdd_iff_isMulSidon`, `minSidonGroupSize`

## Source correspondence

* `main.tex` (`arXiv:2501.14938v1`):
  * Definition 2 (weighted `2`-design, `main.tex:66-72`): `IsWeightedTwoDesignOn`,
    `IsWeightedTwoDesign`, `minWeightedTwoDesignSize`.
  * Symmetric quantum channel `Φ_d` and entanglement breaking rank `n(d)` (`main.tex:54, 64`):
    `pandeyChannel`, `isCPTP_pandeyChannel`, `IsEntanglementBreakingWithRank`,
    `entanglementBreakingRank`.
  * Definition 5 (Bodmann--Haas construction, `main.tex:116-133`): `bodmannHaasCharVec`,
    `bodmannHaasBasisVec`, `bodmannHaasVectors`.
  * Definition 6 (Sidon set) and `m(d)` (`main.tex:138-140, 225`): `isAddSidon_iff_sym2_injective`,
    `minSidonGroupSize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14938

open scoped BigOperators ComplexOrder Kronecker MatrixOrder TensorProduct

/-! ### 1. Orthogonal Projection onto Symmetric Tensors and Weighted `2`-Designs -/

noncomputable section WeightedTwoDesign

/-- The symmetric tensor subspace of `EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι` has an
orthogonal projection for every finite index type `ι`. -/
theorem symmetricTensors_hasOrthogonalProjection (ι : Type*) [Fintype ι] :
    (TauCeti.symmetricTensors ℂ (EuclideanSpace ℂ ι)).HasOrthogonalProjection := by
  have : FiniteDimensional ℂ (EuclideanSpace ℂ ι) := inferInstance
  have : FiniteDimensional ℂ (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι) := inferInstance
  have : ProperSpace (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι) :=
    FiniteDimensional.proper_rclike ℂ _
  rw [Submodule.hasOrthogonalProjection_iff_isClosed]
  exact Submodule.isClosed_of_finiteDimensional _

/-- The orthogonal projection `P_sym` onto the subspace of symmetric tensors
`TauCeti.symmetricTensors ℂ (EuclideanSpace ℂ ι)` in
`(EuclideanSpace ℂ ι) ⊗[ℂ] (EuclideanSpace ℂ ι)`. -/
def symmetricProj (ι : Type*) [Fintype ι] :
    (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι) →L[ℂ]
      (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι) :=
  have := symmetricTensors_hasOrthogonalProjection ι
  (TauCeti.symmetricTensors ℂ (EuclideanSpace ℂ ι)).starProjection

/-- Definitional unfolding of `symmetricProj`. -/
theorem symmetricProj_def (ι : Type*) [Fintype ι] :
    symmetricProj ι =
      have := symmetricTensors_hasOrthogonalProjection ι
      (TauCeti.symmetricTensors ℂ (EuclideanSpace ℂ ι)).starProjection := by
  rfl

private lemma inner_comm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E ⊗[ℂ] E) :
    inner ℂ (TensorProduct.comm ℂ E E u) v = inner ℂ u (TensorProduct.comm ℂ E E v) := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | tmul c d => simp [mul_comm]
    | add x y hx hy => simp only [inner_add_right, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, inner_add_left, hx, hy]

/-- On an elementary tensor `x ⊗ₜ y`, `symmetricProj ι (x ⊗ₜ y) = (1 / 2) • (x ⊗ₜ y + y ⊗ₜ x)`. -/
@[simp]
theorem symmetricProj_tmul {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    symmetricProj ι (x ⊗ₜ[ℂ] y) = (1 / 2 : ℂ) • (x ⊗ₜ[ℂ] y + y ⊗ₜ[ℂ] x) := by
  have := symmetricTensors_hasOrthogonalProjection ι
  let U := TauCeti.symmetricTensors ℂ (EuclideanSpace ℂ ι)
  let s : EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι :=
    (1 / 2 : ℂ) • (x ⊗ₜ[ℂ] y + y ⊗ₜ[ℂ] x)
  let a : EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι :=
    (1 / 2 : ℂ) • (x ⊗ₜ[ℂ] y - y ⊗ₜ[ℂ] x)
  have hs : s ∈ U := Submodule.smul_mem U _ (TauCeti.add_comm_mem_symmetricTensors _)
  have ha : a ∈ Uᗮ := by
    intro u hu
    rw [TauCeti.mem_symmetricTensors] at hu
    have hcomm : inner ℂ u (x ⊗ₜ[ℂ] y) = inner ℂ u (y ⊗ₜ[ℂ] x) := by
      have h0 := inner_comm_eq u (x ⊗ₜ[ℂ] y)
      rwa [hu, TensorProduct.comm_tmul] at h0
    dsimp only [a]
    rw [inner_smul_right, inner_sub_right, hcomm, sub_self, mul_zero]
  have hsplit : x ⊗ₜ[ℂ] y = s + a := by
    simp only [s, a, ← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
    norm_num
  have hpa : U.starProjection a = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal' U.zero_mem ha (zero_add a).symm
  conv_lhs => rw [symmetricProj_def, hsplit]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hs, hpa, add_zero]

/-- Entry of `symmetricProj ι` in the orthonormal basis `{e_s ⊗ e_{s'}}`. -/
theorem inner_basis_symmetricProj {ι : Type*} [Fintype ι] [DecidableEq ι] (s s' t t' : ι) :
    let e := EuclideanSpace.basisFun ι ℂ
    inner ℂ (e s ⊗ₜ[ℂ] e s') (symmetricProj ι (e t ⊗ₜ[ℂ] e t')) =
      (1 / 2 : ℂ) *
        ((if s = t ∧ s' = t' then (1 : ℂ) else 0) +
          (if s = t' ∧ s' = t then (1 : ℂ) else 0)) := by
  intro e
  rw [symmetricProj_tmul, inner_smul_right, inner_add_right, TensorProduct.inner_tmul,
    TensorProduct.inner_tmul]
  have horth : ∀ i j : ι, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 := fun i j ↦
    OrthonormalBasis.inner_eq_ite e i j
  simp only [horth]
  by_cases hst : s = t <;> by_cases hs't' : s' = t' <;> by_cases hst' : s = t' <;>
    by_cases hs't : s' = t <;> simp [hst, hs't', hst', hs't, eq_comm]

private lemma euclideanSpace_eq_sum_basis {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℂ ι) :
    x = ∑ s : ι, x s • EuclideanSpace.basisFun ι ℂ s := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℂ).sum_repr' x]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [EuclideanSpace.basisFun_inner]

/-- Two continuous linear operators on `E ⊗ E` (`E = EuclideanSpace ℂ ι`) agree iff their matrix
entries relative to `{e_s ⊗ e_{s'}}` agree. -/
theorem tensor_op_ext_basis {ι : Type*} [Fintype ι]
    {A B : (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι) →L[ℂ]
      (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι)}
    (h : ∀ s s' t t' : ι,
      inner ℂ (EuclideanSpace.basisFun ι ℂ s ⊗ₜ[ℂ] EuclideanSpace.basisFun ι ℂ s')
        (A (EuclideanSpace.basisFun ι ℂ t ⊗ₜ[ℂ] EuclideanSpace.basisFun ι ℂ t')) =
      inner ℂ (EuclideanSpace.basisFun ι ℂ s ⊗ₜ[ℂ] EuclideanSpace.basisFun ι ℂ s')
        (B (EuclideanSpace.basisFun ι ℂ t ⊗ₜ[ℂ] EuclideanSpace.basisFun ι ℂ t'))) :
    A = B := by
  set e := EuclideanSpace.basisFun ι ℂ
  have hexpand : ∀ (T : (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι) →L[ℂ]
      (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι)) (a b c d : EuclideanSpace ℂ ι),
      inner ℂ (a ⊗ₜ[ℂ] b) (T (c ⊗ₜ[ℂ] d)) =
        ∑ s : ι, ∑ s' : ι, ∑ t : ι, ∑ t' : ι,
          star (a s) * star (b s') * (c t * d t') *
            inner ℂ (e s ⊗ₜ[ℂ] e s') (T (e t ⊗ₜ[ℂ] e t')) := by
    intro T a b c d
    have hpair : ∀ u v : EuclideanSpace ℂ ι,
        u ⊗ₜ[ℂ] v = ∑ i : ι, ∑ j : ι, (u i * v j) • (e i ⊗ₜ[ℂ] e j) := fun u v ↦ by
      calc u ⊗ₜ[ℂ] v
          = (∑ i : ι, u i • e i) ⊗ₜ[ℂ] (∑ j : ι, v j • e j) := by
              rw [← euclideanSpace_eq_sum_basis u, ← euclideanSpace_eq_sum_basis v]
        _ = ∑ i : ι, (u i • e i) ⊗ₜ[ℂ] (∑ j : ι, v j • e j) := TensorProduct.sum_tmul _ _ _
        _ = ∑ i : ι, ∑ j : ι, (u i * v j) • (e i ⊗ₜ[ℂ] e j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
    rw [hpair a b, hpair c d, sum_inner]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    rw [map_smul, inner_smul_right, starRingEnd_apply, star_mul']
    ring
  ext w
  rw [TensorProduct.ext_iff_inner_left]
  intro a b
  induction w using TensorProduct.inductionOn with
  | tmul c d =>
    rw [hexpand A a b c d, hexpand B a b c d]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦
      Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
    rw [h s s' t t']
  | add w₁ w₂ hw₁ hw₂ => simp only [map_add, inner_add_right, hw₁, hw₂]

/-- Matrix entry of `∑ k, (w k : ℂ) • rankOne ℂ (x k ⊗ₜ x k) (x k ⊗ₜ x k)` in the basis
`{e_s ⊗ e_{s'}}`. -/
theorem inner_basis_sum_rankOne {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : κ → EuclideanSpace ℂ ι) (w : κ → ℝ) (s s' t t' : ι) :
    let e := EuclideanSpace.basisFun ι ℂ
    inner ℂ (e s ⊗ₜ[ℂ] e s')
        ((∑ k : κ, (w k : ℂ) • InnerProductSpace.rankOne ℂ (x k ⊗ₜ[ℂ] x k) (x k ⊗ₜ[ℂ] x k))
          (e t ⊗ₜ[ℂ] e t')) =
      ∑ k : κ, (w k : ℂ) * (x k s * x k s') * star (x k t * x k t') := by
  intro e
  rw [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, inner_smul_right, InnerProductSpace.rankOne_apply, inner_smul_right,
    TensorProduct.inner_tmul, TensorProduct.inner_tmul]
  have h1 : inner ℂ (x k) (e t) = star (x k t) := by
    rw [← inner_conj_symm, EuclideanSpace.basisFun_inner, starRingEnd_apply]
  have h2 : inner ℂ (x k) (e t') = star (x k t') := by
    rw [← inner_conj_symm, EuclideanSpace.basisFun_inner, starRingEnd_apply]
  have h3 : inner ℂ (e s) (x k) = x k s := EuclideanSpace.basisFun_inner ι ℂ (x k) s
  have h4 : inner ℂ (e s') (x k) = x k s' := EuclideanSpace.basisFun_inner ι ℂ (x k) s'
  rw [h1, h2, h3, h4, star_mul']
  ring

/-- A finite family of unit vectors `x : κ → EuclideanSpace ℂ ι` forms a **weighted `2`-design**
for `ℙ ℂ (EuclideanSpace ℂ ι)` with weights `w : κ → ℝ` when `‖x k‖ = 1`, `0 ≤ w k`, and
`∑ k, w_k (x_k^{\otimes 2})(x_k^{\otimes 2})^* = symmetricProj ι`. -/
def IsWeightedTwoDesignOn (ι κ : Type*) [Fintype ι] [Fintype κ]
    (x : κ → EuclideanSpace ℂ ι) (w : κ → ℝ) : Prop :=
  (∀ k, ‖x k‖ = 1) ∧ (∀ k, 0 ≤ w k) ∧
    (∑ k : κ, (w k : ℂ) • InnerProductSpace.rankOne ℂ (x k ⊗ₜ[ℂ] x k) (x k ⊗ₜ[ℂ] x k)) =
      symmetricProj ι

/-- Definitional unfolding of `IsWeightedTwoDesignOn`. -/
theorem isWeightedTwoDesignOn_def (ι κ : Type*) [Fintype ι] [Fintype κ]
    (x : κ → EuclideanSpace ℂ ι) (w : κ → ℝ) :
    IsWeightedTwoDesignOn ι κ x w =
      ((∀ k, ‖x k‖ = 1) ∧ (∀ k, 0 ≤ w k) ∧
        (∑ k : κ, (w k : ℂ) • InnerProductSpace.rankOne ℂ (x k ⊗ₜ[ℂ] x k) (x k ⊗ₜ[ℂ] x k)) =
          symmetricProj ι) := by
  rfl

/-- Characterization of `IsWeightedTwoDesignOn`. -/
@[simp]
theorem isWeightedTwoDesignOn_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : κ → EuclideanSpace ℂ ι} {w : κ → ℝ} :
    IsWeightedTwoDesignOn ι κ x w ↔
      (∀ k, ‖x k‖ = 1) ∧ (∀ k, 0 ≤ w k) ∧
        (∑ k : κ, (w k : ℂ) • InnerProductSpace.rankOne ℂ (x k ⊗ₜ[ℂ] x k) (x k ⊗ₜ[ℂ] x k)) =
          symmetricProj ι := by
  exact Iff.rfl

/-- Matrix-entry characterization of `IsWeightedTwoDesignOn` relative to `{e_s ⊗ e_{s'}}`. -/
theorem isWeightedTwoDesignOn_iff_matrix_entries {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {x : κ → EuclideanSpace ℂ ι} {w : κ → ℝ} :
    IsWeightedTwoDesignOn ι κ x w ↔
      (∀ k, ‖x k‖ = 1) ∧ (∀ k, 0 ≤ w k) ∧
        ∀ s s' t t' : ι,
          (∑ k : κ, (w k : ℂ) * (x k s * x k s') * star (x k t * x k t')) =
            (1 / 2 : ℂ) *
              ((if s = t ∧ s' = t' then (1 : ℂ) else 0) +
                (if s = t' ∧ s' = t then (1 : ℂ) else 0)) := by
  rw [isWeightedTwoDesignOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h s s' t t' ↦ ?_, fun h ↦ ?_⟩
  · have hinner := congrArg (fun T ↦ inner ℂ (EuclideanSpace.basisFun ι ℂ s ⊗ₜ[ℂ]
        EuclideanSpace.basisFun ι ℂ s')
      (T (EuclideanSpace.basisFun ι ℂ t ⊗ₜ[ℂ] EuclideanSpace.basisFun ι ℂ t'))) h
    simpa only [inner_basis_sum_rankOne, inner_basis_symmetricProj] using hinner
  · apply tensor_op_ext_basis
    intro s s' t t'
    rw [inner_basis_sum_rankOne, inner_basis_symmetricProj]
    exact h s s' t t'

/-- Transport of `IsWeightedTwoDesignOn` along coordinate and index equivalences. -/
theorem IsWeightedTwoDesignOn.congr {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
    {x : κ → EuclideanSpace ℂ ι} {w : κ → ℝ} (hxw : IsWeightedTwoDesignOn ι κ x w)
    (eι : ι' ≃ ι) (eκ : κ' ≃ κ) :
    IsWeightedTwoDesignOn ι' κ'
      (fun k' ↦ WithLp.toLp 2 (fun i' ↦ x (eκ k') (eι i')))
      (fun k' ↦ w (eκ k')) := by
  classical
  rw [isWeightedTwoDesignOn_iff_matrix_entries] at hxw ⊢
  refine ⟨fun k' ↦ ?_, fun k' ↦ hxw.2.1 (eκ k'), fun s s' t t' ↦ ?_⟩
  · have hn : ‖WithLp.toLp 2 (fun i' ↦ x (eκ k') (eι i'))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ i' : ι', ‖x (eκ k') (eι i')‖ ^ 2 = 1
      rw [eι.sum_comp (fun i ↦ ‖x (eκ k') i‖ ^ 2), ← EuclideanSpace.norm_sq_eq,
        hxw.1 (eκ k'), one_pow]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i' ↦ x (eκ k') (eι i')))]
  · simpa only [eι.apply_eq_iff_eq] using
      (eκ.sum_comp (fun k ↦ (w k : ℂ) * (x k (eι s) * x k (eι s')) *
        star (x k (eι t) * x k (eι t')))).trans (hxw.2.2 (eι s) (eι s') (eι t) (eι t'))

/-- Canonical `n`-vector weighted `2`-design for `ℂℙ^{d-1}`
(`IsWeightedTwoDesignOn (Fin d) (Fin n)`). -/
def IsWeightedTwoDesign (d n : ℕ) (x : Fin n → EuclideanSpace ℂ (Fin d)) (w : Fin n → ℝ) :
    Prop :=
  IsWeightedTwoDesignOn (Fin d) (Fin n) x w

/-- Definitional unfolding of `IsWeightedTwoDesign`. -/
theorem isWeightedTwoDesign_def (d n : ℕ) (x : Fin n → EuclideanSpace ℂ (Fin d)) (w : Fin n → ℝ) :
    IsWeightedTwoDesign d n x w = IsWeightedTwoDesignOn (Fin d) (Fin n) x w := by
  rfl

/-- Characterization of `IsWeightedTwoDesign`. -/
@[simp]
theorem isWeightedTwoDesign_iff {d n : ℕ} {x : Fin n → EuclideanSpace ℂ (Fin d)} {w : Fin n → ℝ} :
    IsWeightedTwoDesign d n x w ↔ IsWeightedTwoDesignOn (Fin d) (Fin n) x w := by
  exact Iff.rfl

/-- `n(d)`: the size of the smallest weighted `2`-design for `ℂℙ^{d-1}`. -/
def minWeightedTwoDesignSize (d : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ (x : Fin n → EuclideanSpace ℂ (Fin d)) (w : Fin n → ℝ),
    IsWeightedTwoDesign d n x w}

/-- Definitional unfolding of `minWeightedTwoDesignSize`. -/
theorem minWeightedTwoDesignSize_def (d : ℕ) :
    minWeightedTwoDesignSize d =
      sInf {n : ℕ | ∃ (x : Fin n → EuclideanSpace ℂ (Fin d)) (w : Fin n → ℝ),
        IsWeightedTwoDesign d n x w} := by
  rfl

/-- Any weighted `2`-design on an index type `κ` for coordinates `ι` with `|ι| = d` bounds
`n(d) ≤ |κ|`. -/
theorem minWeightedTwoDesignSize_le_card_of_isWeightedTwoDesignOn {d : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hd : Fintype.card ι = d) {x : κ → EuclideanSpace ℂ ι} {w : κ → ℝ}
    (hxw : IsWeightedTwoDesignOn ι κ x w) :
    minWeightedTwoDesignSize d ≤ Fintype.card κ := by
  classical
  have eι : Fin d ≃ ι := (Fin.castOrderIso hd.symm).toEquiv.trans (Fintype.equivFin ι).symm
  have eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  exact Nat.sInf_le ⟨_, _, hxw.congr eι eκ⟩

end WeightedTwoDesign

/-! ### 2. The Pandey--Iverson--King--Mixon Quantum Channel and Entanglement Breaking Rank -/

noncomputable section QuantumChannelEBR

/-- The symmetric quantum channel `Φ_d(X) = (1 / (d + 1)) • ((Tr X) I + X)` on `M_d(ℂ)`
from Pandey--Paulsen--Prakash--Rahaman (2020) and Iverson--King--Mixon (2021). -/
def pandeyChannel (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := (1 / ((d : ℂ) + 1)) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + X)
  map_add' X Y := by
    simp only [Matrix.trace_add, add_smul, smul_add]
    abel
  map_smul' c X := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.trace_smul, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- Definitional unfolding of `pandeyChannel`. -/
theorem pandeyChannel_def (d : ℕ) :
    ⇑(pandeyChannel d) =
      fun X ↦ (1 / ((d : ℂ) + 1)) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + X) := by
  rfl

/-- Pointwise evaluation formula for `pandeyChannel`. -/
@[simp]
theorem pandeyChannel_apply (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    pandeyChannel d X = (1 / ((d : ℂ) + 1)) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + X) := by
  rfl

/-- A linear map `Φ : M_A(ℂ) →ₗ[ℂ] M_B(ℂ)` is **completely positive** if for every ancilla
dimension `k : ℕ`, applying `Φ` blockwise to any positive semidefinite matrix in `M_{k × A}(ℂ)`
produces a positive semidefinite matrix in `M_{k × B}(ℂ)`. -/
def IsCompletelyPositive {A B : Type*} (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × A) (Fin k × A) ℂ), M.PosSemidef →
    (Matrix.of fun (p q : Fin k × B) ↦
      Φ (Matrix.of fun a₁ a₂ ↦ M (p.1, a₁) (q.1, a₂)) p.2 q.2).PosSemidef

/-- A linear map `Φ : M_A(ℂ) →ₗ[ℂ] M_B(ℂ)` is **trace preserving** if `Tr(Φ(X)) = Tr(X)` for all
`X ∈ M_A(ℂ)`. -/
def IsTracePreserving {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, (Φ X).trace = X.trace

/-- A linear map `Φ : M_A(ℂ) →ₗ[ℂ] M_B(ℂ)` is a **quantum channel** (`IsCPTP`) if it is
completely positive and trace preserving. -/
def IsCPTP {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- `pandeyChannel d` is a quantum channel (`IsCPTP`) for every `d : ℕ`. -/
theorem isCPTP_pandeyChannel (d : ℕ) :
    IsCPTP (pandeyChannel d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hc_ne : ((d : ℂ) + 1) ≠ 0 := by
    have : ((d : ℝ) + 1 : ℝ) ≠ 0 := hd_pos.ne'
    exact_mod_cast this
  refine ⟨fun k M hM ↦ ?_, fun X ↦ ?_⟩
  · have hamp : (Matrix.of fun (p q : Fin k × Fin d) ↦
        pandeyChannel d (Matrix.of fun a₁ a₂ ↦ M (p.1, a₁) (q.1, a₂)) p.2 q.2) =
        ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) •
          (M.partialTraceRight ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) + M) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.of_apply, pandeyChannel_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply,
        Matrix.partialTraceRight_apply]
      push_cast
      rfl
    rw [hamp]
    have hpsd1 : (M.partialTraceRight ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef :=
      hM.partialTraceRight.kronecker Matrix.PosSemidef.one
    exact (hpsd1.add hM).smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, rfl⟩)
  · simp only [pandeyChannel_apply, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    have hfactor : X.trace * (d : ℂ) + X.trace = ((d : ℂ) + 1) * X.trace := by ring
    rw [hfactor, one_div, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]

/-- A linear map `Φ : M_A(ℂ) →ₗ[ℂ] M_B(ℂ)` is **entanglement breaking of rank at most `n`**
if it admits an `n`-term Holevo/separable form `Φ(X) = ∑ k, Tr(R_k X) S_k` with `R_k, S_k ≥ 0`. -/
def IsEntanglementBreakingWithRank {A B : Type*} [Fintype A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (n : ℕ) : Prop :=
  ∃ (R : Fin n → Matrix A A ℂ) (S : Fin n → Matrix B B ℂ),
    (∀ k, (R k).PosSemidef) ∧ (∀ k, (S k).PosSemidef) ∧
      ∀ X : Matrix A A ℂ, Φ X = ∑ k : Fin n, (R k * X).trace • S k

/-- Definitional unfolding of `IsEntanglementBreakingWithRank`. -/
theorem isEntanglementBreakingWithRank_def {A B : Type*} [Fintype A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (n : ℕ) :
    IsEntanglementBreakingWithRank Φ n =
      (∃ (R : Fin n → Matrix A A ℂ) (S : Fin n → Matrix B B ℂ),
        (∀ k, (R k).PosSemidef) ∧ (∀ k, (S k).PosSemidef) ∧
          ∀ X : Matrix A A ℂ, Φ X = ∑ k : Fin n, (R k * X).trace • S k) := by
  rfl

/-- Characterization of `IsEntanglementBreakingWithRank`. -/
@[simp]
theorem isEntanglementBreakingWithRank_iff {A B : Type*} [Fintype A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {n : ℕ} :
    IsEntanglementBreakingWithRank Φ n ↔
      ∃ (R : Fin n → Matrix A A ℂ) (S : Fin n → Matrix B B ℂ),
        (∀ k, (R k).PosSemidef) ∧ (∀ k, (S k).PosSemidef) ∧
          ∀ X : Matrix A A ℂ, Φ X = ∑ k : Fin n, (R k * X).trace • S k := by
  exact Iff.rfl

/-- Entanglement breaking rank `ebr(Φ)` as the minimum number of separable terms. -/
def entanglementBreakingRank {A B : Type*} [Fintype A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℕ :=
  sInf {n : ℕ | IsEntanglementBreakingWithRank Φ n}

/-- Definitional unfolding of `entanglementBreakingRank`. -/
theorem entanglementBreakingRank_def {A B : Type*} [Fintype A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    entanglementBreakingRank Φ = sInf {n : ℕ | IsEntanglementBreakingWithRank Φ n} := by
  rfl

end QuantumChannelEBR

/-! ### 3. The Bodmann--Haas Construction and Sidon Sets -/

noncomputable section BodmannHaasAndSidon

/-- The character vector `x_α ∈ ℂ^S` in the Bodmann--Haas construction, defined by
`x_α(s) = (1 / √|S|) * α(s)`. -/
def bodmannHaasCharVec {G : Type*} [AddCommGroup G] (S : Finset G) (α : AddChar G ℂ) :
    EuclideanSpace ℂ S :=
  WithLp.toLp 2 fun s : S ↦ (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) * α s

/-- Definitional unfolding of `bodmannHaasCharVec`. -/
theorem bodmannHaasCharVec_def {G : Type*} [AddCommGroup G] (S : Finset G) (α : AddChar G ℂ) :
    bodmannHaasCharVec S α =
      WithLp.toLp 2 fun s : S ↦ (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) * α s := by
  rfl

/-- Coordinate evaluation of `bodmannHaasCharVec`. -/
@[simp]
theorem bodmannHaasCharVec_apply {G : Type*} [AddCommGroup G] (S : Finset G) (α : AddChar G ℂ)
    (s : S) :
    bodmannHaasCharVec S α s = (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) * α s := by
  rfl

/-- Each character vector `bodmannHaasCharVec S α` has unit norm when `S.Nonempty`. -/
theorem norm_bodmannHaasCharVec {G : Type*} [AddCommGroup G] [Finite G]
    {S : Finset G} (hS : S.Nonempty) (α : AddChar G ℂ) :
    ‖bodmannHaasCharVec S α‖ = 1 := by
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsq : ‖bodmannHaasCharVec S α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm_α : ∀ s : S, ‖α s‖ = 1 := fun s ↦ AddChar.norm_apply α s
    simp only [bodmannHaasCharVec_apply, norm_mul, hnorm_α, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hS_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ hS_pos.ne'
  nlinarith [norm_nonneg (bodmannHaasCharVec S α)]

/-- The standard basis vector `e_r ∈ ℂ^S` in the Bodmann--Haas construction. -/
def bodmannHaasBasisVec {G : Type*} (S : Finset G) (r : S) :
    EuclideanSpace ℂ S :=
  EuclideanSpace.basisFun S ℂ r

/-- Definitional unfolding of `bodmannHaasBasisVec`. -/
theorem bodmannHaasBasisVec_def {G : Type*} (S : Finset G) (r : S) :
    bodmannHaasBasisVec S r = EuclideanSpace.basisFun S ℂ r := by
  rfl

/-- Coordinate evaluation of `bodmannHaasBasisVec`. -/
@[simp]
theorem bodmannHaasBasisVec_apply {G : Type*} (S : Finset G) [DecidableEq G] (r s : S) :
    bodmannHaasBasisVec S r s = if s = r then (1 : ℂ) else 0 := by
  simp [bodmannHaasBasisVec, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Each standard basis vector `bodmannHaasBasisVec S r` has unit norm. -/
theorem norm_bodmannHaasBasisVec {G : Type*} (S : Finset G) (r : S) :
    ‖bodmannHaasBasisVec S r‖ = 1 :=
  (EuclideanSpace.basisFun S ℂ).orthonormal.1 r

/-- The full Bodmann--Haas vector family `{x_α}_{α ∈ Ĝ} ∪ {e_r}_{r ∈ S}` in `ℂ^S`. -/
def bodmannHaasVectors {G : Type*} [AddCommGroup G] (S : Finset G) :
    AddChar G ℂ ⊕ S → EuclideanSpace ℂ S :=
  Sum.elim (bodmannHaasCharVec S) (bodmannHaasBasisVec S)

/-- Definitional unfolding of `bodmannHaasVectors`. -/
theorem bodmannHaasVectors_def {G : Type*} [AddCommGroup G] (S : Finset G) :
    bodmannHaasVectors S = Sum.elim (bodmannHaasCharVec S) (bodmannHaasBasisVec S) := by
  rfl

/-- Left branch evaluation of `bodmannHaasVectors`. -/
@[simp]
theorem bodmannHaasVectors_inl {G : Type*} [AddCommGroup G] (S : Finset G)
    (α : AddChar G ℂ) :
    bodmannHaasVectors S (Sum.inl α) = bodmannHaasCharVec S α := by
  rfl

/-- Right branch evaluation of `bodmannHaasVectors`. -/
@[simp]
theorem bodmannHaasVectors_inr {G : Type*} [AddCommGroup G] (S : Finset G)
    (r : S) :
    bodmannHaasVectors S (Sum.inr r) = bodmannHaasBasisVec S r := by
  rfl

/-- Every vector in `bodmannHaasVectors S` has unit norm when `S.Nonempty`. -/
theorem norm_bodmannHaasVectors {G : Type*} [AddCommGroup G] [Finite G]
    {S : Finset G} (hS : S.Nonempty) (i : AddChar G ℂ ⊕ S) :
    ‖bodmannHaasVectors S i‖ = 1 := by
  rcases i with α | r
  · exact norm_bodmannHaasCharVec hS α
  · exact norm_bodmannHaasBasisVec S r

/-- A subset `S` of an additive commutative monoid satisfies `Set.IsAddSidon` iff the multiset sum
map `{a, b} ↦ a + b` on `Sym2 S` is injective. -/
theorem isAddSidon_iff_sym2_injective {G : Type*} [AddCommMonoid G] (S : Set G) :
    Set.IsAddSidon S ↔
      Function.Injective
        (Sym2.lift ⟨fun (a b : S) ↦ (a : G) + (b : G), fun a b ↦ add_comm (a : G) (b : G)⟩) := by
  rw [Set.isAddSidon_iff]
  refine ⟨fun h p q hpq ↦ ?_, fun h a ha b hb c hc d hd habcd ↦ ?_⟩
  · rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    simpa only [Sym2.lift_mk, Sym2.eq_iff, Subtype.ext_iff] using
      h a.2 b.2 c.2 d.2 hpq
  · have heq := @h s(⟨a, ha⟩, ⟨b, hb⟩) s(⟨c, hc⟩, ⟨d, hd⟩) habcd
    simpa only [Sym2.eq_iff, Subtype.ext_iff] using heq

/-- Multiplicative Sidon subsets of a commutative group `G` correspond to additive Sidon subsets
in `Additive G`. -/
theorem isAddSidon_toAdd_iff_isMulSidon {G : Type*} [CommGroup G] (S : Set G) :
    Set.IsAddSidon ((fun x : G ↦ Additive.ofMul x) '' S) ↔ Set.IsMulSidon S := by
  refine ⟨fun h a ha b hb c hc d hd habcd ↦ ?_, fun h ↦ ?_⟩
  · have hsum : Additive.ofMul a + Additive.ofMul b = Additive.ofMul c + Additive.ofMul d :=
      congrArg Additive.ofMul habcd
    rcases h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ hsum with
      ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact Or.inl ⟨Additive.ofMul.injective hac, Additive.ofMul.injective hbd⟩
    · exact Or.inr ⟨Additive.ofMul.injective had, Additive.ofMul.injective hbc⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ habcd
    have hmul : a * b = c * d := Additive.ofMul.injective habcd
    rcases h ha hb hc hd hmul with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- `m(d)`: the cardinality of the smallest finite abelian group containing an additive Sidon set
of size `d`. -/
def minSidonGroupSize (d : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Finset G),
    Fintype.card G = N ∧ S.Nonempty ∧ S.card = d ∧ Set.IsAddSidon (S : Set G)}

/-- Definitional unfolding of `minSidonGroupSize`. -/
theorem minSidonGroupSize_def (d : ℕ) :
    minSidonGroupSize d =
      sInf {N : ℕ | ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Finset G),
        Fintype.card G = N ∧ S.Nonempty ∧ S.card = d ∧ Set.IsAddSidon (S : Set G)} := by
  rfl

/-- Any finite abelian group `G` (in any universe) containing an additive Sidon set `S` of size
at least `d` (`1 ≤ d`) yields `m(d) ≤ |G|`. -/
theorem minSidonGroupSize_le_card_of_isAddSidon {d : ℕ} (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G] [Fintype G] {S : Finset G} (hSd : d ≤ S.card)
    (hS : Set.IsAddSidon (S : Set G)) :
    minSidonGroupSize d ≤ Fintype.card G := by
  classical
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hSd
  have hTne : T.Nonempty := Finset.card_pos.mp (hTcard.symm ▸ hd)
  have hTSidon : Set.IsAddSidon (T : Set G) := hS.mono (Finset.coe_subset.mpr hTS)
  let G' := { _x : Fin (Fintype.card G) // True }
  let e : G ≃ G' := (Fintype.equivFin G).trans (Equiv.subtypeUnivEquiv fun _ ↦ trivial).symm
  let instGrp : AddCommGroup G' := Equiv.addCommGroup e.symm
  let instFin : Fintype G' := inferInstance
  let eAdd : G ≃+ G' :=
    { toEquiv := e
      map_add' := fun x y ↦ by
        simp only [e]
        change e (x + y) = e (e.symm (e x) + e.symm (e y))
        simp }
  let T' : Finset G' := T.map eAdd.toEquiv.toEmbedding
  have hT'ne : T'.Nonempty := by simpa [T'] using hTne
  have hT'card : T'.card = d := by rw [Finset.card_map, hTcard]
  have hT'Sidon : Set.IsAddSidon (T' : Set G') := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ habcd
    rw [Finset.mem_coe, Finset.mem_map] at hx₁ hx₂ hx₃ hx₄
    rcases hx₁ with ⟨a, ha, rfl⟩
    rcases hx₂ with ⟨b, hb, rfl⟩
    rcases hx₃ with ⟨c, hc, rfl⟩
    rcases hx₄ with ⟨d', hd', rfl⟩
    have hsum : a + b = c + d' := by
      have habcd' : eAdd a + eAdd b = eAdd c + eAdd d' := habcd
      exact eAdd.injective ((map_add eAdd a b).trans (habcd'.trans (map_add eAdd c d').symm))
    rcases hTSidon (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) (Finset.mem_coe.mp hc)
        (Finset.mem_coe.mp hd') hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hcard' : Fintype.card G' = Fintype.card G := (Fintype.card_congr e).symm
  exact Nat.sInf_le ⟨G', instGrp, instFin, T', hcard', hT'ne, hT'card, hT'Sidon⟩

end BodmannHaasAndSidon

end Papers.arxiv_2501_14938
