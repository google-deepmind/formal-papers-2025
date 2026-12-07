module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, Trygve Johnsen, "On the
   hull-variation problem of equivalent vector rank metric codes", arXiv:2505.08506 (v2),
   https://arxiv.org/abs/2505.08506v2, DOI: https://doi.org/10.3934/amc.2026005. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2505_08506.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.InformationTheory.Coding.Systematic.Basic

/-!
# Systematic Hull Decomposition, Hamming Hull-Variation, and Crux Matrices

This module formalizes the systematic hull generator-matrix decomposition, the Hamming-metric
hull-variation theorems over finite fields of cardinality `q > 3`, and the crux-matrix
constructions from Section 3 of Duy Ho and Trygve Johnsen, *On the hull-variation problem of
equivalent vector rank-metric codes* (`arXiv:2505.08506v2`):

1. **Systematic hull block decomposition**: up to `e : Fin h ⊕ Fin (n - h) ≃ Fin n`, any `[n, k]`
   linear code `C` of hull dimension `h` admits a full-row-rank generator matrix `[I_h, A; 0, B]`
   with `A A^\top + I_h = 0`, `A B^\top = 0`, and `B B^\top` invertible, plus Gram-rank formulas.
2. **Hamming hull-variation for `q > 3`**: over a finite field `F` with `|F| > 3`, every linear
   code `C` is monomially equivalent to a code of hull dimension `\ell` for every
   `0 \le \ell \le C.\mathrm{hullDim}`, and in particular to an LCD code.
3. **Crux matrices in `\mathrm{GL}_s(F)`**: the lower unitriangular blocks `Z_2` and `Z_3`, their
   block-diagonal combinations `cruxBlockDiag` for `s = 2a + 3b \ge 2`, and diagonal unit matrices
   `cruxDiag` yield `Y \in \mathrm{GL}_s(F)` with `Y Y^\top - I_s` invertible.

## Main declarations

* `exists_systematic_hull_generatorMatrix`, `fromBlocks_mul_transpose_of_hull_cond`,
  `rank_fromBlocks_three_diag`: systematic hull decomposition and Gram rank.
* `exists_unit_sq_ne_one_of_three_lt_card`,
  `exists_isMonomialEquivalent_hullDim_eq_of_three_lt_card`,
  `exists_isMonomialEquivalent_isLCD_of_three_lt_card`: Hamming hull variation and LCD equivalence.
* `cruxMatrixZ2`, `cruxMatrixZ3`, `cruxBlockDiag`, `exists_eq_two_mul_add_three_mul`, `cruxDiag`,
  `exists_gl_isUnit_mul_transpose_sub_one_of_two_le`,
  `exists_gl_isUnit_mul_transpose_sub_one_of_three_lt_card`: crux matrices.

## Source correspondence

* `Hull201025__3_.tex`:
  * Theorem 3.1 (`\label{carletlcd}`, lines 364–366):
    `exists_isMonomialEquivalent_isLCD_of_three_lt_card`.
  * Theorem 3.2 (`\label{sanlinglcd}`, lines 370–373):
    `exists_isMonomialEquivalent_hullDim_eq_of_three_lt_card`.
  * Lemma 3.3 (`\label{crux}`, lines 381–447): `cruxMatrixZ2`, `cruxMatrixZ3`, `cruxBlockDiag`,
    `exists_eq_two_mul_add_three_mul`, `cruxDiag`,
    `exists_gl_isUnit_mul_transpose_sub_one_of_two_le`,
    `exists_gl_isUnit_mul_transpose_sub_one_of_three_lt_card`.
  * Proof of Theorem 3.4, Step 1 & Equation (2) (`\label{hullcond}`, lines 460–492):
    `exists_systematic_hull_generatorMatrix`, `fromBlocks_mul_transpose_of_hull_cond`,
    `rank_fromBlocks_three_diag`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.arxiv_2505_08506

/-! ### 1. Systematic hull block decomposition and block Gram-rank helpers -/

section SystematicHullDecomposition

private lemma submatrix_id_equiv_mul_transpose {R κ ι ι' : Type*} [Fintype ι] [Fintype ι']
    [Mul R] [AddCommMonoid R] (N : Matrix κ ι' R) (e : ι ≃ ι') :
    N.submatrix id e * (N.submatrix id e)ᵀ = N * Nᵀ := by
  rw [Matrix.transpose_submatrix]; exact Matrix.submatrix_mul_equiv N Nᵀ id e id

private lemma single_one_vecMul {R m n : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    (M : Matrix m n R) (i : m) : Pi.single i (1 : R) ᵥ* M = M.row i := by
  ext j; rw [Matrix.vecMul, dotProduct, Fintype.sum_eq_single i]
  · simp
  · intro k hk; simp [Pi.single_eq_of_ne hk]

private lemma rank_fromBlocks_zero {L κ₁ κ₂ μ₁ μ₂ : Type*} [Field L] [Fintype μ₁] [Fintype μ₂]
    (A : Matrix κ₁ μ₁ L) (D : Matrix κ₂ μ₂ L) :
    (Matrix.fromBlocks A (0 : Matrix κ₁ μ₂ L) (0 : Matrix κ₂ μ₁ L) D).rank = A.rank + D.rank := by
  let M := Matrix.fromBlocks A (0 : Matrix κ₁ μ₂ L) (0 : Matrix κ₂ μ₁ L) D
  let f : LinearMap.range M.mulVecLin →ₗ[L]
      LinearMap.range A.mulVecLin × LinearMap.range D.mulVecLin :=
    { toFun := fun y ↦
        (⟨y.1 ∘ Sum.inl, by obtain ⟨x, hx⟩ := y.2; exact ⟨x ∘ Sum.inl, by
            simpa [M, Matrix.fromBlocks_mulVec] using congrArg (· ∘ Sum.inl) hx⟩⟩,
         ⟨y.1 ∘ Sum.inr, by obtain ⟨x, hx⟩ := y.2; exact ⟨x ∘ Sum.inr, by
            simpa [M, Matrix.fromBlocks_mulVec] using congrArg (· ∘ Sum.inr) hx⟩⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective f := by
    refine ⟨fun y z hyz ↦ Subtype.ext ?_, fun ⟨⟨_, x₁, rfl⟩, ⟨_, x₂, rfl⟩⟩ ↦ ?_⟩
    · ext (i | j)
      · exact congrFun (congrArg Subtype.val (congrArg Prod.fst hyz)) i
      · exact congrFun (congrArg Subtype.val (congrArg Prod.snd hyz)) j
    · exact ⟨⟨Sum.elim (A *ᵥ x₁) (D *ᵥ x₂),
        ⟨Sum.elim x₁ x₂, by simp [M, Matrix.fromBlocks_mulVec]⟩⟩,
        Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  exact (LinearEquiv.ofBijective f hbij).finrank_eq.trans Module.finrank_prod

private lemma isUnit_of_rank_eq_card {L κ : Type*} [Field L] [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ L} (hrank : M.rank = Fintype.card κ) : IsUnit M := by
  have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
  let Rinv : Matrix κ κ L := Matrix.of fun i j ↦ (hsurj (Pi.single j 1)).choose i
  have hmul : M * Rinv = 1 := by
    ext i j; change (M *ᵥ fun r ↦ Rinv r j) i = (1 : Matrix κ κ L) i j
    simpa [Rinv, Matrix.one_apply, Pi.single_apply, eq_comm] using
      congrFun (hsurj (Pi.single j 1)).choose_spec i
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (Matrix.isUnit_det_of_right_inverse hmul)

/-- For blocks `X`, `A`, and `B` satisfying `A * Aᵀ + 1 = 0` and `A * Bᵀ = 0`, the Gram matrix of
`Matrix.fromBlocks X A 0 B` simplifies to `Matrix.fromBlocks (X * Xᵀ - 1) 0 0 (B * Bᵀ)`. -/
theorem fromBlocks_mul_transpose_of_hull_cond {L κ₁ κ₂ μ : Type*} [CommRing L]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype μ] (X : Matrix κ₁ κ₁ L) (A : Matrix κ₁ μ L)
    (B : Matrix κ₂ μ L) (hAA : A * Aᵀ + 1 = 0) (hAB : A * Bᵀ = 0) :
    Matrix.fromBlocks X A 0 B * (Matrix.fromBlocks X A 0 B)ᵀ =
      Matrix.fromBlocks (X * Xᵀ - 1) 0 0 (B * Bᵀ) := by
  have hAA' : A * Aᵀ = -1 := eq_neg_of_add_eq_zero_left hAA
  have hBA : B * Aᵀ = 0 := by
    rw [← Matrix.transpose_transpose B, ← Matrix.transpose_mul, hAB, Matrix.transpose_zero]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [hAA', hAB, hBA, sub_eq_add_neg]

/-- If `U` and `W` are invertible square matrices over a field `L`, the three-block diagonal
matrix `\mathrm{diag}(U, 0, W)` has rank `|\kappa_1| + |\kappa_3|`. -/
theorem rank_fromBlocks_three_diag {L κ₁ κ₂ κ₃ : Type*} [Field L]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [Fintype κ₃] [DecidableEq κ₃]
    {U : Matrix κ₁ κ₁ L} {W : Matrix κ₃ κ₃ L} (hU : IsUnit U) (hW : IsUnit W) :
    (Matrix.fromBlocks
      (Matrix.fromBlocks U (0 : Matrix κ₁ κ₂ L) (0 : Matrix κ₂ κ₁ L) (0 : Matrix κ₂ κ₂ L))
      0 0 W).rank = Fintype.card κ₁ + Fintype.card κ₃ := by
  rw [rank_fromBlocks_zero, rank_fromBlocks_zero, Matrix.rank_of_isUnit U hU, Matrix.rank_zero,
    Matrix.rank_of_isUnit W hW, add_zero]

/-- Every linear code `C ≤ (Fin n → L)` of dimension `k` and Euclidean hull dimension `h` admits,
up to a coordinate bijection `e : Fin h ⊕ Fin (n - h) ≃ Fin n`, a full-row-rank generator matrix
of the block form `[I_h, A; 0, B]` satisfying `A * Aᵀ + 1 = 0`, `A * Bᵀ = 0`, and
`IsUnit (B * Bᵀ)`. -/
theorem exists_systematic_hull_generatorMatrix {L : Type*} [Field L] {n : ℕ}
    (C : TauCeti.LinearCode L (Fin n)) {h k : ℕ}
    (hh : C.hullDim = h) (hk : Module.finrank L C = k) :
    ∃ (_ : h ≤ k) (_ : h ≤ n) (e : Fin h ⊕ Fin (n - h) ≃ Fin n)
      (A : Matrix (Fin h) (Fin (n - h)) L) (B : Matrix (Fin (k - h)) (Fin (n - h)) L),
      let G : Matrix (Fin h ⊕ Fin (k - h)) (Fin n) L :=
        (Matrix.fromBlocks (1 : Matrix (Fin h) (Fin h) L) A 0 B).submatrix id e.symm
      C.IsGeneratorMatrix G ∧ LinearIndependent L G.row ∧
      A * Aᵀ + 1 = 0 ∧ A * Bᵀ = 0 ∧ IsUnit (B * Bᵀ) := by
  classical
  have hhk : h ≤ k := by have := Submodule.hullDim_le_finrank C; omega
  have hkn : k ≤ n := by
    have hle := Submodule.finrank_le C; rw [Module.finrank_fin_fun L] at hle; omega
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet C.euclideanHull
  have hcards : Fintype.card s = h := by
    rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank, ← Submodule.hullDim_def, hh]
  have hcardsc : Fintype.card ↥(sᶜ) = n - h := by
    have hsum := Fintype.card_congr (Equiv.Set.sumCompl s)
    rw [Fintype.card_sum, Fintype.card_fin, hcards] at hsum; omega
  let e₁ : Fin h ≃ s := (Fintype.equivFinOfCardEq hcards).symm
  let e₂ : Fin (n - h) ≃ ↥(sᶜ) := (Fintype.equivFinOfCardEq hcardsc).symm
  let e : Fin h ⊕ Fin (n - h) ≃ Fin n := (e₁.sumCongr e₂).trans (Equiv.Set.sumCompl s)
  let A : Matrix (Fin h) (Fin (n - h)) L := hs.generatorMatrix.submatrix e₁ (Subtype.val ∘ e₂)
  let GH₀ : Matrix (Fin h) (Fin h ⊕ Fin (n - h)) L :=
    Matrix.fromCols (1 : Matrix (Fin h) (Fin h) L) A
  have hGH₀_sub : hs.generatorMatrix.submatrix e₁ e = GH₀ := by
    ext r (i | _)
    · simpa [e, GH₀, Matrix.one_apply, e₁.injective.eq_iff] using
        congrFun (congrFun hs.generatorMatrix_submatrix (e₁ r)) (e₁ i)
    · rfl
  let fe : (Fin n → L) ≃ₗ[L] (Fin h ⊕ Fin (n - h) → L) := LinearEquiv.funCongrLeft L L e
  let C₀ : TauCeti.LinearCode L (Fin h ⊕ Fin (n - h)) := C.map fe.toLinearMap
  have hGH₀_gen : GH₀.generatedBy = C₀.euclideanHull := by
    have hrow_reidx : (hs.generatorMatrix.submatrix e₁ id).generatedBy = C.euclideanHull := by
      refine Eq.trans ?_ hs.generatedBy_generatorMatrix
      rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows]; congr 1; ext x
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨e₁ r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨e₁.symm r, by rw [← hr]; ext i; simp⟩⟩
    have hc : GH₀ = (hs.generatorMatrix.submatrix e₁ id).submatrix id e := hGH₀_sub.symm
    rw [hc, Matrix.generatedBy_submatrix_equiv, hrow_reidx]
    simpa [C₀, fe] using (Submodule.euclideanHull_map_funCongrLeft C e.symm).symm
  let projL : (Fin h ⊕ Fin (n - h) → L) →ₗ[L] (Fin h → L) := LinearMap.funLeft L L Sum.inl
  let K₀ : Submodule L (Fin h ⊕ Fin (n - h) → L) := C₀ ⊓ LinearMap.ker projL
  have hHull_le_C₀ : C₀.euclideanHull ≤ C₀ := Submodule.euclideanHull_le_self C₀
  have hsup : C₀.euclideanHull ⊔ K₀ = C₀ := by
    refine le_antisymm (sup_le hHull_le_C₀ inf_le_left) fun x hx ↦ ?_
    let a : Fin h → L := x ∘ Sum.inl
    have ha_mem : a ᵥ* GH₀ ∈ C₀.euclideanHull :=
      hGH₀_gen ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hdiff_mem : x - a ᵥ* GH₀ ∈ K₀ := by
      refine Submodule.mem_inf.mpr ⟨C₀.sub_mem hx (hHull_le_C₀ ha_mem), LinearMap.mem_ker.mpr ?_⟩
      ext i; simp [projL, GH₀, a]
    exact (show x = a ᵥ* GH₀ + (x - a ᵥ* GH₀) by abel) ▸ Submodule.add_mem_sup ha_mem hdiff_mem
  have hinf : C₀.euclideanHull ⊓ K₀ = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    obtain ⟨hxH, -, hxker⟩ := (Submodule.mem_inf.mp hx).imp_right Submodule.mem_inf.mp
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hGH₀_gen.symm ▸ hxH)
    have ha0 : a = 0 := by ext i; simpa [projL, GH₀] using congrFun (LinearMap.mem_ker.mp hxker) i
    simp [ha0]
  have hfinC₀ : Module.finrank L C₀ = k := by
    simpa [C₀, fe, hk] using LinearEquiv.finrank_map_eq fe C
  have hfinH₀ : Module.finrank L C₀.euclideanHull = h := by
    rw [← Submodule.hullDim_def]
    simpa [C₀, fe, hh] using Submodule.hullDim_map_funCongrLeft C e.symm
  have hfinK₀ : Module.finrank L K₀ = k - h := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq C₀.euclideanHull K₀
    rw [hsup, hinf, finrank_bot, hfinC₀, hfinH₀] at hmod; omega
  let bK : Module.Basis (Fin (k - h)) L K₀ := (Module.finBasis L K₀).reindex (finCongr hfinK₀)
  let B : Matrix (Fin (k - h)) (Fin (n - h)) L :=
    Matrix.of fun r j ↦ (bK r : Fin h ⊕ Fin (n - h) → L) (Sum.inr j)
  let G₀ : Matrix (Fin h ⊕ Fin (k - h)) (Fin h ⊕ Fin (n - h)) L :=
    Matrix.fromBlocks (1 : Matrix (Fin h) (Fin h) L) A 0 B
  have hrow_inl (r : Fin h) : G₀.row (Sum.inl r) = GH₀.row r := by ext (_ | _) <;> rfl
  have hrow_inr (r : Fin (k - h)) : G₀.row (Sum.inr r) = (bK r : Fin h ⊕ Fin (n - h) → L) := by
    ext (i | _)
    · exact (congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (bK r).2).2) i).symm
    · rfl
  have hG₀_gen : G₀.generatedBy = C₀ := by
    refine le_antisymm (Matrix.generatedBy_le_iff.mpr ?_) ?_
    · rintro (r | r)
      · rw [hrow_inl]; exact hHull_le_C₀ (hGH₀_gen ▸ GH₀.row_mem_generatedBy r)
      · rw [hrow_inr]; exact (Submodule.mem_inf.mp (bK r).2).1
    · rw [← hsup, sup_le_iff]; refine ⟨?_, fun x hx ↦ ?_⟩
      · rw [← hGH₀_gen, Matrix.generatedBy_le_iff]
        intro r; rw [← hrow_inl]; exact G₀.row_mem_generatedBy (Sum.inl r)
      · have hbx : (⟨x, hx⟩ : K₀) ∈ Submodule.span L (Set.range bK) := by rw [bK.span_eq]; trivial
        have hmapK := Submodule.mem_map_of_mem (f := K₀.subtype) hbx
        rw [LinearMap.map_span, ← Set.range_comp] at hmapK
        refine Submodule.span_le.mpr ?_ hmapK; rintro _ ⟨r, rfl⟩
        change (bK r : Fin h ⊕ Fin (n - h) → L) ∈ G₀.generatedBy
        rw [← hrow_inr]; exact G₀.row_mem_generatedBy (Sum.inr r)
  have hG₀_li : LinearIndependent L G₀.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.generatedBy_eq_span_rows, hG₀_gen, hfinC₀, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]; omega
  have hGram_top (r : Fin h) : (G₀ * G₀ᵀ).row (Sum.inl r) = 0 := by
    rw [← single_one_vecMul, ← Matrix.vecMul_mem_euclideanDual_generatedBy_iff,
      single_one_vecMul, hrow_inl, hG₀_gen]
    exact Submodule.euclideanHull_le_euclideanDual C₀ (hGH₀_gen ▸ GH₀.row_mem_generatedBy r)
  have hGram_expand :
      G₀ * G₀ᵀ = Matrix.fromBlocks (1 + A * Aᵀ) (A * Bᵀ) (B * Aᵀ) (B * Bᵀ) := by
    simp [G₀, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hAA : A * Aᵀ + 1 = 0 := by
    rw [add_comm]; ext r s'; simpa [hGram_expand] using congrFun (hGram_top r) (Sum.inl s')
  have hAB : A * Bᵀ = 0 := by
    ext r s'; simpa [hGram_expand] using congrFun (hGram_top r) (Sum.inr s')
  have hBB : IsUnit (B * Bᵀ) := by
    have hG₀_gram : G₀ * G₀ᵀ = Matrix.fromBlocks (0 : Matrix (Fin h) (Fin h) L) 0 0 (B * Bᵀ) := by
      simpa [G₀] using fromBlocks_mul_transpose_of_hull_cond (1 : Matrix (Fin h) (Fin h) L) A B
        hAA hAB
    have hrank_G₀ := Matrix.rank_mul_transpose_add_hullDim_generatedBy hG₀_li
    rw [hG₀_gen, Submodule.hullDim_def, hfinH₀, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, hG₀_gram, rank_fromBlocks_zero, Matrix.rank_zero, zero_add] at hrank_G₀
    exact isUnit_of_rank_eq_card (by rw [Fintype.card_fin]; omega)
  refine ⟨hhk, le_trans hhk hkn, e, A, B, ?_⟩; dsimp only; refine ⟨?_, ?_, hAA, hAB, hBB⟩
  · rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_submatrix_equiv, hG₀_gen]
    have hsymm : LinearEquiv.funCongrLeft L L e.symm = fe.symm := rfl
    rw [hsymm]; ext x
    rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
      LinearEquiv.symm_apply_apply]
  · let fes : (Fin h ⊕ Fin (n - h) → L) ≃ₗ[L] (Fin n → L) := LinearEquiv.funCongrLeft L L e.symm
    have hrow_comp : (G₀.submatrix id e.symm).row = fes.toLinearMap ∘ G₀.row := by ext r i; rfl
    rw [hrow_comp]
    exact (LinearMap.linearIndependent_iff fes.toLinearMap (LinearEquiv.ker fes)).mpr hG₀_li

end SystematicHullDecomposition

/-! ### 2. Hamming hull-variation over finite fields of cardinality `q > 3` -/

section HammingHullVariation

/-- Any finite field `F` with `3 < Fintype.card F` has a unit `u : Fˣ` with `(u : F) ^ 2 ≠ 1`. -/
theorem exists_unit_sq_ne_one_of_three_lt_card {F : Type*} [Field F] [Fintype F]
    (hq : 3 < Fintype.card F) : ∃ u : Fˣ, (u : F) ^ 2 ≠ 1 := by
  classical
  let S : Finset F := {0, 1, -1}
  have hS : S.card ≤ 3 := (Finset.card_insert_le 0 {1, -1}).trans
    (Nat.add_le_add_right (Finset.card_insert_le 1 {-1}) 1)
  have hlt : S.card < (Finset.univ : Finset F).card := by rw [Finset.card_univ]; omega
  obtain ⟨x, -, hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
  refine ⟨Units.mk0 x hxS.1, ?_⟩; rw [Units.val_mk0, ne_eq, sq_eq_one_iff]
  rintro (rfl | rfl); exacts [hxS.2.1 rfl, hxS.2.2 rfl]

/-- Over any finite field `F` with `3 < Fintype.card F`, every linear code `C ≤ (Fin n → F)` is
monomially equivalent to a linear code `C'` of hull dimension `ℓ` for every `ℓ ≤ C.hullDim`. -/
theorem exists_isMonomialEquivalent_hullDim_eq_of_three_lt_card {F : Type*} [Field F] [Fintype F]
    (hq : 3 < Fintype.card F) {n : ℕ} (C : TauCeti.LinearCode F (Fin n)) {ℓ : ℕ}
    (hℓ : ℓ ≤ C.hullDim) :
    ∃ C' : TauCeti.LinearCode F (Fin n), TauCeti.IsMonomialEquivalent C C' ∧ C'.hullDim = ℓ := by
  set h := C.hullDim; set k := Module.finrank F C
  obtain ⟨hhk, _, e, A, B, hG, hli, hAA, hAB, hBB⟩ :=
    exists_systematic_hull_generatorMatrix C (h := h) (k := k) rfl rfl
  obtain ⟨a, ha⟩ := exists_unit_sq_ne_one_of_three_lt_card hq
  let eh : Fin (h - ℓ) ⊕ Fin ℓ ≃ Fin h := finSumFinEquiv.trans (finCongr (by omega))
  let uh : Fin (h - ℓ) ⊕ Fin ℓ → Fˣ := Sum.elim (fun _ ↦ a) (fun _ ↦ 1)
  let u₀ : Fin h ⊕ Fin (n - h) → Fˣ := Sum.elim (uh ∘ eh.symm) (fun _ ↦ 1)
  let u : Fin n → Fˣ := u₀ ∘ e.symm
  refine ⟨C.unitDiagScale u, Submodule.isMonomialEquivalent_unitDiagScale C u, ?_⟩
  let G : Matrix (Fin h ⊕ Fin (k - h)) (Fin n) F :=
    (Matrix.fromBlocks (1 : Matrix (Fin h) (Fin h) F) A 0 B).submatrix id e.symm
  let G' : Matrix (Fin h ⊕ Fin (k - h)) (Fin n) F := G * Matrix.diagonal fun i ↦ (u i : F)
  have hG' : TauCeti.LinearCode.IsGeneratorMatrix (C.unitDiagScale u) G' := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_mul_diagonal_units,
      (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  have hli' : LinearIndependent F G'.row :=
    (Matrix.linearIndependent_row_mul_diagonal_units_iff G u).mpr hli
  rw [hullDim_eq_sub_rank_mul_transpose hG' hli']
  let X : Matrix (Fin h) (Fin h) F := Matrix.diagonal fun i ↦ (uh (eh.symm i) : F)
  have hG'_eq : G' = (Matrix.fromBlocks X A 0 B).submatrix id e.symm := by
    have hdiag_e : (Matrix.diagonal fun i : Fin n ↦ (u i : F)) =
        (Matrix.diagonal fun j ↦ (u₀ j : F)).submatrix e.symm e.symm := by simp [u]
    have hdiag_u₀ : (Matrix.diagonal fun j ↦ (u₀ j : F)) =
        Matrix.fromBlocks X (0 : Matrix (Fin h) (Fin (n - h)) F)
          0 (1 : Matrix (Fin (n - h)) (Fin (n - h)) F) := by
      rw [← Matrix.diagonal_one, Matrix.fromBlocks_diagonal]; congr 1; ext (_ | _) <;> rfl
    change G * Matrix.diagonal (fun i ↦ (u i : F)) = _
    rw [hdiag_e, Matrix.submatrix_mul_equiv, hdiag_u₀, Matrix.fromBlocks_multiply]; simp
  have hGram : G' * G'ᵀ = Matrix.fromBlocks (X * Xᵀ - 1) 0 0 (B * Bᵀ) := by
    rw [hG'_eq, submatrix_id_equiv_mul_transpose]
    exact fromBlocks_mul_transpose_of_hull_cond X A B hAA hAB
  let U : Matrix (Fin (h - ℓ)) (Fin (h - ℓ)) F := Matrix.diagonal fun _ ↦ (a : F) ^ 2 - 1
  have hU : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr <| by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ sub_ne_zero.mpr ha)
  have hXX : (X * Xᵀ - 1).submatrix eh eh =
      Matrix.fromBlocks U (0 : Matrix (Fin (h - ℓ)) (Fin ℓ) F)
        (0 : Matrix (Fin ℓ) (Fin (h - ℓ)) F) (0 : Matrix (Fin ℓ) (Fin ℓ) F) := by
    have hX_diag : X * Xᵀ - 1 = Matrix.diagonal fun i ↦ (uh (eh.symm i) : F) ^ 2 - 1 := by
      simp [X, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
        ← Matrix.diagonal_sub, sq]
    rw [hX_diag, Matrix.submatrix_diagonal_equiv, ← Matrix.diagonal_zero,
      Matrix.fromBlocks_diagonal]; congr 1; ext (_ | _) <;> simp [uh]
  have hrank_XX : (X * Xᵀ - 1).rank = h - ℓ := by
    rw [← Matrix.rank_submatrix (X * Xᵀ - 1) eh eh, hXX, rank_fromBlocks_zero,
      Matrix.rank_of_isUnit U hU, Matrix.rank_zero, Fintype.card_fin, add_zero]
  have hrank : (G' * G'ᵀ).rank = (h - ℓ) + (k - h) := by
    rw [hGram, rank_fromBlocks_zero, hrank_XX, Matrix.rank_of_isUnit (B * Bᵀ) hBB,
      Fintype.card_fin]
  rw [hrank, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

/-- Over any finite field `F` with `3 < Fintype.card F`, every linear code `C ≤ (Fin n → F)` is
monomially equivalent to a linear complementary dual (LCD) code. -/
theorem exists_isMonomialEquivalent_isLCD_of_three_lt_card {F : Type*} [Field F] [Fintype F]
    (hq : 3 < Fintype.card F) {n : ℕ} (C : TauCeti.LinearCode F (Fin n)) :
    ∃ C' : TauCeti.LinearCode F (Fin n), TauCeti.IsMonomialEquivalent C C' ∧ C'.IsLCD := by
  obtain ⟨C', hEq, hhull⟩ :=
    exists_isMonomialEquivalent_hullDim_eq_of_three_lt_card hq C (Nat.zero_le C.hullDim)
  exact ⟨C', hEq, (Submodule.isLCD_iff_hullDim_eq_zero C').mpr hhull⟩

end HammingHullVariation

/-! ### 3. Crux matrices and invertibility of `Y Yᵀ - I_s` -/

section CruxMatrices

/-- The `2 × 2` lower unitriangular crux matrix `Z_2 = [1, 0; 1, 1]` over a ring `R`. -/
def cruxMatrixZ2 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![1, 1]]

/-- Definitional unfolding of `cruxMatrixZ2`. -/
theorem cruxMatrixZ2_def (R : Type*) [Ring R] :
    cruxMatrixZ2 R = Matrix.of ![![1, 0], ![1, 1]] := by rfl

@[simp] theorem cruxMatrixZ2_apply (R : Type*) [Ring R] (i j : Fin 2) :
    cruxMatrixZ2 R i j = ![![(1 : R), 0], ![1, 1]] i j := by rfl

/-- The `3 × 3` lower unitriangular crux matrix `Z_3 = [1, 0, 0; 1, 1, 0; 0, 1, 1]`. -/
def cruxMatrixZ3 (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 1, 1]]

/-- Definitional unfolding of `cruxMatrixZ3`. -/
theorem cruxMatrixZ3_def (R : Type*) [Ring R] :
    cruxMatrixZ3 R = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 1, 1]] := by rfl

@[simp] theorem cruxMatrixZ3_apply (R : Type*) [Ring R] (i j : Fin 3) :
    cruxMatrixZ3 R i j = ![![(1 : R), 0, 0], ![1, 1, 0], ![0, 1, 1]] i j := by rfl

/-- The determinant of `cruxMatrixZ2 R` equals `1` over any commutative ring `R`. -/
@[simp] theorem det_cruxMatrixZ2 (R : Type*) [CommRing R] : (cruxMatrixZ2 R).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- The determinant of `cruxMatrixZ3 R` equals `1` over any commutative ring `R`. -/
@[simp] theorem det_cruxMatrixZ3 (R : Type*) [CommRing R] : (cruxMatrixZ3 R).det = 1 := by
  rw [Matrix.det_fin_three]; simp

/-- `cruxMatrixZ2 R` is invertible over any commutative ring `R`. -/
theorem isUnit_cruxMatrixZ2 (R : Type*) [CommRing R] : IsUnit (cruxMatrixZ2 R) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr ((det_cruxMatrixZ2 R).symm ▸ isUnit_one)

/-- `cruxMatrixZ3 R` is invertible over any commutative ring `R`. -/
theorem isUnit_cruxMatrixZ3 (R : Type*) [CommRing R] : IsUnit (cruxMatrixZ3 R) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr ((det_cruxMatrixZ3 R).symm ▸ isUnit_one)

/-- Explicit evaluation of `Z_2 Z_2ᵀ - I_2 = [0, 1; 1, 1]` over any ring `R`. -/
theorem cruxMatrixZ2_mul_transpose_sub_one (R : Type*) [Ring R] :
    cruxMatrixZ2 R * (cruxMatrixZ2 R)ᵀ - 1 = Matrix.of ![![0, 1], ![1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit evaluation of `Z_3 Z_3ᵀ - I_3 = [0, 1, 0; 1, 1, 1; 0, 1, 1]` over any ring `R`. -/
theorem cruxMatrixZ3_mul_transpose_sub_one (R : Type*) [Ring R] :
    cruxMatrixZ3 R * (cruxMatrixZ3 R)ᵀ - 1 = Matrix.of ![![0, 1, 0], ![1, 1, 1], ![0, 1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The determinant of `Z_2 Z_2ᵀ - I_2` equals `-1` over any commutative ring `R`. -/
@[simp] theorem det_cruxMatrixZ2_mul_transpose_sub_one (R : Type*) [CommRing R] :
    (cruxMatrixZ2 R * (cruxMatrixZ2 R)ᵀ - 1).det = -1 := by
  rw [cruxMatrixZ2_mul_transpose_sub_one, Matrix.det_fin_two]; simp

/-- The determinant of `Z_3 Z_3ᵀ - I_3` equals `-1` over any commutative ring `R`. -/
@[simp] theorem det_cruxMatrixZ3_mul_transpose_sub_one (R : Type*) [CommRing R] :
    (cruxMatrixZ3 R * (cruxMatrixZ3 R)ᵀ - 1).det = -1 := by
  rw [cruxMatrixZ3_mul_transpose_sub_one, Matrix.det_fin_three]; simp

/-- `Z_2 Z_2ᵀ - I_2` is invertible over any commutative ring `R`. -/
theorem isUnit_cruxMatrixZ2_mul_transpose_sub_one (R : Type*) [CommRing R] :
    IsUnit (cruxMatrixZ2 R * (cruxMatrixZ2 R)ᵀ - 1) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr ((det_cruxMatrixZ2_mul_transpose_sub_one R).symm ▸
    isUnit_one.neg)

/-- `Z_3 Z_3ᵀ - I_3` is invertible over any commutative ring `R`. -/
theorem isUnit_cruxMatrixZ3_mul_transpose_sub_one (R : Type*) [CommRing R] :
    IsUnit (cruxMatrixZ3 R * (cruxMatrixZ3 R)ᵀ - 1) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr ((det_cruxMatrixZ3_mul_transpose_sub_one R).symm ▸
    isUnit_one.neg)

/-- Block-diagonal `(2a + 3b) × (2a + 3b)` crux matrix assembling `a` contiguous diagonal blocks
equal to `cruxMatrixZ2 R` followed by `b` contiguous diagonal blocks equal to `cruxMatrixZ3 R`. -/
def cruxBlockDiag (R : Type*) [CommRing R] (a b : ℕ) :
    Matrix (Fin (2 * a + 3 * b)) (Fin (2 * a + 3 * b)) R :=
  let e₂ := ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm a 2))
  let e₃ := ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm b 3))
  let ec := (e₂.sumCongr e₃).trans finSumFinEquiv
  Matrix.reindex ec ec (Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin a ↦ cruxMatrixZ2 R) 0
    0 (Matrix.blockDiagonal fun _ : Fin b ↦ cruxMatrixZ3 R))

/-- Definitional unfolding of `cruxBlockDiag`. -/
theorem cruxBlockDiag_def (R : Type*) [CommRing R] (a b : ℕ) :
    cruxBlockDiag R a b =
      let e₂ := ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm a 2))
      let e₃ := ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm b 3))
      let ec := (e₂.sumCongr e₃).trans finSumFinEquiv
      Matrix.reindex ec ec
        (Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin a ↦ cruxMatrixZ2 R) 0 0
          (Matrix.blockDiagonal fun _ : Fin b ↦ cruxMatrixZ3 R)) := by rfl

/-- The determinant of `cruxBlockDiag R a b` equals `1` over any commutative ring `R`. -/
@[simp] theorem det_cruxBlockDiag (R : Type*) [CommRing R] (a b : ℕ) :
    (cruxBlockDiag R a b).det = 1 := by
  rw [cruxBlockDiag_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_blockDiagonal, Matrix.det_blockDiagonal]; simp

/-- `cruxBlockDiag R a b` is invertible over any commutative ring `R`. -/
theorem isUnit_cruxBlockDiag (R : Type*) [CommRing R] (a b : ℕ) : IsUnit (cruxBlockDiag R a b) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr ((det_cruxBlockDiag R a b).symm ▸ isUnit_one)

/-- Determinant of `cruxBlockDiag R a b * (cruxBlockDiag R a b)ᵀ - 1` equals `(-1) ^ (a + b)`. -/
@[simp] theorem det_cruxBlockDiag_mul_transpose_sub_one (R : Type*) [CommRing R] (a b : ℕ) :
    (cruxBlockDiag R a b * (cruxBlockDiag R a b)ᵀ - 1).det = (-1 : R) ^ (a + b) := by
  let e₂ : Fin 2 × Fin a ≃ Fin (2 * a) :=
    ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm a 2))
  let e₃ : Fin 3 × Fin b ≃ Fin (3 * b) :=
    ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm b 3))
  let ec := (e₂.sumCongr e₃).trans finSumFinEquiv
  let D₂ := Matrix.blockDiagonal fun _ : Fin a ↦ cruxMatrixZ2 R
  let D₃ := Matrix.blockDiagonal fun _ : Fin b ↦ cruxMatrixZ3 R
  have hreidx : cruxBlockDiag R a b * (cruxBlockDiag R a b)ᵀ - 1 =
      Matrix.reindex ec ec (Matrix.fromBlocks (D₂ * D₂ᵀ - 1) 0 0 (D₃ * D₃ᵀ - 1)) := by
    have h1 : (1 : Matrix _ _ R) = Matrix.reindexRingEquiv R ec 1 := by simp
    have hmul : cruxBlockDiag R a b * (cruxBlockDiag R a b)ᵀ = Matrix.reindexRingEquiv R ec
        (Matrix.fromBlocks D₂ 0 0 D₃ * (Matrix.fromBlocks D₂ 0 0 D₃)ᵀ) := by
      rw [map_mul, cruxBlockDiag_def]; rfl
    rw [hmul, h1, ← map_sub, Matrix.coe_reindexRingEquiv]; congr 1
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    ext (_ | _) (_ | _) <;> simp [Matrix.one_apply]
  have hD₂ : D₂ * D₂ᵀ - 1 = Matrix.blockDiagonal fun _ ↦ cruxMatrixZ2 R * (cruxMatrixZ2 R)ᵀ - 1 :=
    by simp only [D₂, Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_sub]; rfl
  have hD₃ : D₃ * D₃ᵀ - 1 = Matrix.blockDiagonal fun _ ↦ cruxMatrixZ3 R * (cruxMatrixZ3 R)ᵀ - 1 :=
    by simp only [D₃, Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_sub]; rfl
  rw [hreidx, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hD₂, hD₃,
    Matrix.det_blockDiagonal, Matrix.det_blockDiagonal]; simp [pow_add]

/-- `cruxBlockDiag R a b * (cruxBlockDiag R a b)ᵀ - 1` is invertible over any commutative ring. -/
theorem isUnit_cruxBlockDiag_mul_transpose_sub_one (R : Type*) [CommRing R] (a b : ℕ) :
    IsUnit (cruxBlockDiag R a b * (cruxBlockDiag R a b)ᵀ - 1) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    ((det_cruxBlockDiag_mul_transpose_sub_one R a b).symm ▸ isUnit_one.neg.pow (a + b))

/-- Every natural number `s ≥ 2` can be written as `s = 2 * a + 3 * b` for some `a, b : ℕ`. -/
theorem exists_eq_two_mul_add_three_mul {s : ℕ} (hs : 2 ≤ s) : ∃ a b : ℕ, s = 2 * a + 3 * b := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · exact ⟨s / 2, 0, by omega⟩
  · exact ⟨(s - 3) / 2, 1, by omega⟩

/-- The `s × s` diagonal crux matrix `\mathrm{diag}(a_1, \dots, a_s)` for `a : Fin s → Rˣ`. -/
def cruxDiag {R : Type*} [CommRing R] {s : ℕ} (a : Fin s → Rˣ) : Matrix (Fin s) (Fin s) R :=
  Matrix.diagonal fun i ↦ (a i : R)

/-- Definitional unfolding of `cruxDiag`. -/
theorem cruxDiag_def {R : Type*} [CommRing R] {s : ℕ} (a : Fin s → Rˣ) :
    cruxDiag a = Matrix.diagonal fun i ↦ (a i : R) := by rfl

@[simp] theorem cruxDiag_apply {R : Type*} [CommRing R] {s : ℕ} (a : Fin s → Rˣ) (i j : Fin s) :
    cruxDiag a i j = Matrix.diagonal (fun k ↦ (a k : R)) i j := by rfl

/-- `cruxDiag a` is invertible over any commutative ring `R`. -/
theorem isUnit_cruxDiag {R : Type*} [CommRing R] {s : ℕ} (a : Fin s → Rˣ) :
    IsUnit (cruxDiag a) := by
  rw [Matrix.isUnit_iff_isUnit_det, cruxDiag_def, Matrix.det_diagonal]
  exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
    fun i _ ↦ (a i).isUnit

/-- Over a field `F`, if `(a i : F) ^ 2 ≠ 1` for every `i : Fin s`, then
`cruxDiag a * (cruxDiag a)ᵀ - 1` is invertible. -/
theorem isUnit_cruxDiag_mul_transpose_sub_one {F : Type*} [Field F] {s : ℕ} {a : Fin s → Fˣ}
    (ha : ∀ i, (a i : F) ^ 2 ≠ 1) : IsUnit (cruxDiag a * (cruxDiag a)ᵀ - 1) := by
  have hdiag : cruxDiag a * (cruxDiag a)ᵀ - 1 = Matrix.diagonal fun i ↦ (a i : F) ^ 2 - 1 := by
    simp [cruxDiag_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one, ← Matrix.diagonal_sub, sq]
  rw [hdiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (ha i))

/-- Over any field `F` and for every `s ≥ 2`, there exists `Y ∈ GL_s(F)` such that
`Y * Yᵀ - I_s` is invertible. -/
theorem exists_gl_isUnit_mul_transpose_sub_one_of_two_le (F : Type*) [Field F] {s : ℕ}
    (hs : 2 ≤ s) : ∃ Y : Matrix.GeneralLinearGroup (Fin s) F, IsUnit (Y.1 * Y.1ᵀ - 1) := by
  obtain ⟨a, b, rfl⟩ := exists_eq_two_mul_add_three_mul hs
  exact ⟨(isUnit_cruxBlockDiag F a b).unit,
    by simpa using isUnit_cruxBlockDiag_mul_transpose_sub_one F a b⟩

/-- Over any finite field `F` with `3 < Fintype.card F` and for every `s : ℕ`, there exists
`Y ∈ GL_s(F)` such that `Y * Yᵀ - I_s` is invertible. -/
theorem exists_gl_isUnit_mul_transpose_sub_one_of_three_lt_card {F : Type*} [Field F] [Fintype F]
    (hq : 3 < Fintype.card F) (s : ℕ) :
    ∃ Y : Matrix.GeneralLinearGroup (Fin s) F, IsUnit (Y.1 * Y.1ᵀ - 1) := by
  obtain ⟨u, hu⟩ := exists_unit_sq_ne_one_of_three_lt_card hq
  let a : Fin s → Fˣ := fun _ ↦ u
  exact ⟨(isUnit_cruxDiag a).unit,
    by simpa using isUnit_cruxDiag_mul_transpose_sub_one (a := a) fun _ ↦ hu⟩

end CruxMatrices

end Papers.arxiv_2505_08506
