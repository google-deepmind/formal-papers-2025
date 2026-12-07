module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.ComplexMcCormick
public import Papers.arxiv_2511_05258.DPSHierarchy

import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Tensor RLT Procedure, Tensor McCormick Inequalities, and Alphabet Rewriting

Section 4.1.4 (`L1069-1160`) of *Convex semidefinite tensor optimization
and quantum entanglement* (`arXiv:2511.05258v1`) under standard Lean axioms:
- **Kronecker RLT & Tensor McCormick (Eq. (25a–c), Prop. 7 `L1089`, Thm. 2 `L1106`)**: `hermIdMat`,
  `posSemidef_hermKronReindex_map`, `kroneckerRLT_affine_posSemidef`, `tensorMcCormickValid`,
  `tensorMcCormickValid_of_cond2`, `tensorMcCormickValid_of_eq`,
  `aggMcCormickValid_of_tensorMcCormickValid`.
- **Multipartite subset ops & `L1131` erratum**: `partialTraceSubset`, `partialTransposeSubset`,
  `hermPartialTraceSubset`, `hermPartialTransposeSubset`, `verbatimDoubleSumL1131_fails_trace`.
- **Alphabet rewriting & Step 1 factor positivity (Theorem 3)**: `evalBaseWord`,
  `evalExtWord`, `evalExtWord_eq_partialTrace_partialTranspose`, `thm_rewrite`, `evalFactorAtoms`,
  `evalFactorAtoms_posSemidef_and_zero`.

## Main declarations

- `Papers.arxiv_2511_05258.hermIdMat`, `Papers.arxiv_2511_05258.tensorMcCormickValid`,
  `Papers.arxiv_2511_05258.tensorMcCormickValid_of_eq`,
  `Papers.arxiv_2511_05258.aggMcCormickValid_of_tensorMcCormickValid`.
- `Papers.arxiv_2511_05258.partialTraceSubset`,
  `Papers.arxiv_2511_05258.partialTransposeSubset`,
  `Papers.arxiv_2511_05258.verbatimDoubleSumL1131_fails_trace`.
- `Papers.arxiv_2511_05258.evalBaseWord`, `Papers.arxiv_2511_05258.evalExtWord`,
  `Papers.arxiv_2511_05258.evalExtWord_eq_partialTrace_partialTranspose`,
  `Papers.arxiv_2511_05258.thm_rewrite`,
  `Papers.arxiv_2511_05258.evalFactorAtoms`,
  `Papers.arxiv_2511_05258.evalFactorAtoms_posSemidef_and_zero`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258v1`, Section 4.1.4):
Kronecker RLT (`L1073-1077`), Eq. (25a–c) (`L1080-1085`), Prop. 7 (`L1089`), Thm. 2 (`L1106`),
repaired Eq. (26) (`L1131`), Eq. (27) (`L1134`), Theorem 3
(`L1146`), and Step 1 (`L1154-1160`); Steps 2–4, Example `L1174`, and DPS recovery appear in
`TensorRLTRecovery.lean`.

## Formalization Notes

- `paperv2.tex:1131`: sums independently over `i_k, j_k` for `k ∈ S` instead of
  contracting `i_k = j_k`. On `outerSelf ![1, -1]` (`trace = 2`), `verbatimDoubleSumL1131` gives
  trace `0 ≠ 2`, whereas repaired `partialTraceSubset` preserves trace and PSD.
-/

public section

namespace Papers.arxiv_2511_05258

open scoped ComplexOrder Kronecker

/-! ### 1. General Kronecker RLT and Tensor McCormick inequalities (`eq.psd`) -/

/-- Hermitian identity matrix `I_d` in `Matrix.HermFrobenius (Fin d)`. -/
def hermIdMat (d : ℕ) : Matrix.HermFrobenius (Fin d) :=
  Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one

lemma hermIdMat_def (d : ℕ) :
    hermIdMat d = Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one := by rfl

@[simp, grind =] lemma toMatrix_hermIdMat (d : ℕ) :
    (hermIdMat d).toMatrix = (1 : Matrix (Fin d) (Fin d) ℂ) := by rfl

/-- General Kronecker RLT product-of-PSD lemma (`L1073-1075`): `F x ⪰ 0` and `H y ⪰ 0` imply
`F x ⊗ H y ⪰ 0` under `hermKronReindex`. -/
theorem posSemidef_hermKronReindex_map {α β : Type*} {p_A p_B : ℕ}
    (F : α → Matrix.HermFrobenius (Fin p_A)) (H : β → Matrix.HermFrobenius (Fin p_B))
    {x : α} {y : β} (hF : (F x).toMatrix.PosSemidef) (hH : (H y).toMatrix.PosSemidef) :
    (hermKronReindex (F x) (H y)).toMatrix.PosSemidef := by
  rw [toMatrix_hermKronReindex, Matrix.posSemidef_submatrix_equiv]; exact hF.kronecker hH

theorem hermKronReindex_hermIdMat (d_A d_B : ℕ) :
    hermKronReindex (hermIdMat d_A) (hermIdMat d_B) = hermIdMat (d_A * d_B) := by
  apply Matrix.HermFrobenius.ext; intro p q
  simp only [toMatrix_hermKronReindex, Matrix.submatrix_apply, toMatrix_hermIdMat,
    Matrix.one_kronecker_one, Matrix.one_apply, (deltaIdx d_A d_B).symm.injective.eq_iff]

private lemma hermKronReindex_add_left {d_A d_B : ℕ} (A₁ A₂ : Matrix.HermFrobenius (Fin d_A))
    (B : Matrix.HermFrobenius (Fin d_B)) :
    hermKronReindex (A₁ + A₂) B = hermKronReindex A₁ B + hermKronReindex A₂ B := by
  ext p q; simp [toMatrix_hermKronReindex]; ring

private lemma hermKronReindex_add_right {d_A d_B : ℕ} (A : Matrix.HermFrobenius (Fin d_A))
    (B₁ B₂ : Matrix.HermFrobenius (Fin d_B)) :
    hermKronReindex A (B₁ + B₂) = hermKronReindex A B₁ + hermKronReindex A B₂ := by
  ext p q; simp [toMatrix_hermKronReindex]; ring

private lemma hermKronReindex_sub_left {d_A d_B : ℕ} (A₁ A₂ : Matrix.HermFrobenius (Fin d_A))
    (B : Matrix.HermFrobenius (Fin d_B)) :
    hermKronReindex (A₁ - A₂) B = hermKronReindex A₁ B - hermKronReindex A₂ B := by
  ext p q; simp [toMatrix_hermKronReindex]; ring

private lemma hermKronReindex_sub_right {d_A d_B : ℕ} (A : Matrix.HermFrobenius (Fin d_A))
    (B₁ B₂ : Matrix.HermFrobenius (Fin d_B)) :
    hermKronReindex A (B₁ - B₂) = hermKronReindex A B₁ - hermKronReindex A B₂ := by
  ext p q; simp [toMatrix_hermKronReindex]; ring

/-- Affine Kronecker RLT linearization (`L1075-1077`): if `F₀ + L_A Z_A ⪰ 0`,
`H₀ + L_B Z_B ⪰ 0`, and `R = L_A Z_A ⊗ L_B Z_B`, the linearized sum is PSD. -/
theorem kroneckerRLT_affine_posSemidef {d_A d_B p_A p_B : ℕ}
    (F₀ : Matrix.HermFrobenius (Fin p_A)) (H₀ : Matrix.HermFrobenius (Fin p_B))
    (L_A : Matrix.HermFrobenius (Fin d_A) →ₗ[ℝ] Matrix.HermFrobenius (Fin p_A))
    (L_B : Matrix.HermFrobenius (Fin d_B) →ₗ[ℝ] Matrix.HermFrobenius (Fin p_B))
    {Z_A : Matrix.HermFrobenius (Fin d_A)} {Z_B : Matrix.HermFrobenius (Fin d_B)}
    {R : Matrix.HermFrobenius (Fin (p_A * p_B))}
    (hF : (F₀ + L_A Z_A).toMatrix.PosSemidef) (hH : (H₀ + L_B Z_B).toMatrix.PosSemidef)
    (hR : R = hermKronReindex (L_A Z_A) (L_B Z_B)) :
    (hermKronReindex F₀ H₀ + hermKronReindex F₀ (L_B Z_B) +
      hermKronReindex (L_A Z_A) H₀ + R).toMatrix.PosSemidef := by
  have hEq : hermKronReindex F₀ H₀ + hermKronReindex F₀ (L_B Z_B) +
      hermKronReindex (L_A Z_A) H₀ + R = hermKronReindex (F₀ + L_A Z_A) (H₀ + L_B Z_B) := by
    rw [hR, hermKronReindex_add_left, hermKronReindex_add_right, hermKronReindex_add_right]; abel
  rw [hEq]
  exact posSemidef_hermKronReindex_map (fun x ↦ F₀ + L_A x) (fun y ↦ H₀ + L_B y) hF hH

/-- Tensor McCormick inequalities (`eq.psd`): `Z_k ⪯ I ⊗ Z_B`, `Z_k ⪯ Z_A ⊗ I`, and
`Z_k ⪰ I ⊗ Z_B + Z_A ⊗ I - I` under `hermKronReindex`. -/
def tensorMcCormickValid {d_A d_B : ℕ} (Z_k : Matrix.HermFrobenius (Fin (d_A * d_B)))
    (Z_A : Matrix.HermFrobenius (Fin d_A)) (Z_B : Matrix.HermFrobenius (Fin d_B)) : Prop :=
  (hermKronReindex (hermIdMat d_A) Z_B - Z_k).toMatrix.PosSemidef ∧
  (hermKronReindex Z_A (hermIdMat d_B) - Z_k).toMatrix.PosSemidef ∧
  (Z_k - (hermKronReindex (hermIdMat d_A) Z_B + hermKronReindex Z_A (hermIdMat d_B) -
    hermIdMat (d_A * d_B))).toMatrix.PosSemidef

lemma tensorMcCormickValid_def {d_A d_B : ℕ} (Z_k : Matrix.HermFrobenius (Fin (d_A * d_B)))
    (Z_A : Matrix.HermFrobenius (Fin d_A)) (Z_B : Matrix.HermFrobenius (Fin d_B)) :
    tensorMcCormickValid Z_k Z_A Z_B =
      ((hermKronReindex (hermIdMat d_A) Z_B - Z_k).toMatrix.PosSemidef ∧
      (hermKronReindex Z_A (hermIdMat d_B) - Z_k).toMatrix.PosSemidef ∧
      (Z_k - (hermKronReindex (hermIdMat d_A) Z_B + hermKronReindex Z_A (hermIdMat d_B) -
        hermIdMat (d_A * d_B))).toMatrix.PosSemidef) := by rfl

@[simp, grind =] lemma tensorMcCormickValid_iff {d_A d_B : ℕ}
    (Z_k : Matrix.HermFrobenius (Fin (d_A * d_B)))
    (Z_A : Matrix.HermFrobenius (Fin d_A)) (Z_B : Matrix.HermFrobenius (Fin d_B)) :
    tensorMcCormickValid Z_k Z_A Z_B ↔
      (hermKronReindex (hermIdMat d_A) Z_B - Z_k).toMatrix.PosSemidef ∧
      (hermKronReindex Z_A (hermIdMat d_B) - Z_k).toMatrix.PosSemidef ∧
      (Z_k - (hermKronReindex (hermIdMat d_A) Z_B + hermKronReindex Z_A (hermIdMat d_B) -
        hermIdMat (d_A * d_B))).toMatrix.PosSemidef := by rfl

section MatrixOrderView
open scoped MatrixOrder

/-- Matrix-order characterization of `tensorMcCormickValid`. -/
theorem tensorMcCormickValid_order_iff {d_A d_B : ℕ}
    (Z_k : Matrix.HermFrobenius (Fin (d_A * d_B)))
    (Z_A : Matrix.HermFrobenius (Fin d_A)) (Z_B : Matrix.HermFrobenius (Fin d_B)) :
    tensorMcCormickValid Z_k Z_A Z_B ↔
      Z_k.toMatrix ≤ (hermKronReindex (hermIdMat d_A) Z_B).toMatrix ∧
      Z_k.toMatrix ≤ (hermKronReindex Z_A (hermIdMat d_B)).toMatrix ∧
      (hermKronReindex (hermIdMat d_A) Z_B + hermKronReindex Z_A (hermIdMat d_B) -
        hermIdMat (d_A * d_B)).toMatrix ≤ Z_k.toMatrix := by
  simp only [tensorMcCormickValid_iff, Matrix.le_iff, map_sub]

end MatrixOrderView

/-- Tensor McCormick inequalities hold whenever `0 ⪯ Z_A ⪯ I`, `0 ⪯ Z_B ⪯ I`, and
`Z_k = Z_A ⊗ Z_B`. -/
theorem tensorMcCormickValid_of_cond2 {d_A d_B : ℕ} {Z_A : Matrix.HermFrobenius (Fin d_A)}
    {Z_B : Matrix.HermFrobenius (Fin d_B)} (hA : cond2 Z_A.toMatrix) (hB : cond2 Z_B.toMatrix) :
    tensorMcCormickValid (hermKronReindex Z_A Z_B) Z_A Z_B := by
  rw [cond2_iff] at hA hB
  have hIA : (hermIdMat d_A - Z_A).toMatrix.PosSemidef := by
    simpa [map_sub, toMatrix_hermIdMat] using hA.2
  have hIB : (hermIdMat d_B - Z_B).toMatrix.PosSemidef := by
    simpa [map_sub, toMatrix_hermIdMat] using hB.2
  rw [tensorMcCormickValid_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [← hermKronReindex_sub_left]
    exact posSemidef_hermKronReindex_map (fun X ↦ X) (fun Y ↦ Y) hIA hB.1
  · rw [← hermKronReindex_sub_right]
    exact posSemidef_hermKronReindex_map (fun X ↦ X) (fun Y ↦ Y) hA.1 hIB
  · have hEq : hermKronReindex Z_A Z_B - (hermKronReindex (hermIdMat d_A) Z_B +
        hermKronReindex Z_A (hermIdMat d_B) - hermIdMat (d_A * d_B)) =
        hermKronReindex (hermIdMat d_A - Z_A) (hermIdMat d_B - Z_B) := by
      rw [hermKronReindex_sub_left, hermKronReindex_sub_right, hermKronReindex_sub_right,
        hermKronReindex_hermIdMat]; abel
    rw [hEq]; exact posSemidef_hermKronReindex_map (fun X ↦ X) (fun Y ↦ Y) hIA hIB

/-- Proposition (`L1089`): density matrices `Z_A, Z_B` satisfy `tensorMcCormickValid` at
`Z_k = Z_A ⊗ Z_B`. -/
theorem tensorMcCormickValid_of_eq {d_A d_B : ℕ} {Z_A : Matrix.HermFrobenius (Fin d_A)}
    {Z_B : Matrix.HermFrobenius (Fin d_B)} (hA : Z_A ∈ densitySet (Fin d_A))
    (hB : Z_B ∈ densitySet (Fin d_B)) :
    tensorMcCormickValid (hermKronReindex Z_A Z_B) Z_A Z_B :=
  tensorMcCormickValid_of_cond2 (cond1_imp_cond2 (cond1_iff.mpr (mem_densitySet_iff.mp hA)))
    (cond1_imp_cond2 (cond1_iff.mpr (mem_densitySet_iff.mp hB)))

/-! ### 2. Tensor McCormick implies Aggregated McCormick (`thm L1106`) -/

private lemma psd_diag_re_nonneg {n : Type*} {M : Matrix n n ℂ} (hM : M.PosSemidef) (p : n) :
    0 ≤ (M p p).re := (RCLike.nonneg_iff.mp (hM.diag_nonneg (i := p))).1

private lemma psd_twoByTwo_quad {n : Type*} {M : Matrix n n ℂ} (hM : M.PosSemidef) (p q : n)
    (v : Fin 2 → ℂ) :
    0 ≤ (v 0 * star (v 0)).re * (M p p).re + (v 1 * star (v 1)).re * (M q q).re +
      2 * (star (v 0) * v 1 * M p q).re := by
  have hnn := (hM.submatrix ![p, q]).re_dotProduct_nonneg v
  have hqp : M q p = star (M p q) := (congrFun (congrFun hM.isHermitian.eq q) p).symm
  have hpp : (M p p).im = 0 := (RCLike.nonneg_iff.mp (hM.diag_nonneg (i := p))).2
  have hqq : (M q q).im = 0 := (RCLike.nonneg_iff.mp (hM.diag_nonneg (i := q))).2
  change 0 ≤ (star v ⬝ᵥ Matrix.mulVec (M.submatrix ![p, q] ![p, q]) v).re at hnn
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, hqp, RCLike.star_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, hpp, hqq] at hnn ⊢
  linarith

private lemma psd_offDiag_lin_bounds {n : Type*} {M : Matrix n n ℂ} (hM : M.PosSemidef)
    (p q : n) :
    -((M p p).re + (M q q).re) ≤ 2 * (M p q).re ∧ 2 * (M p q).re ≤ (M p p).re + (M q q).re ∧
      -((M p p).re + (M q q).re) ≤ 2 * (M p q).im ∧ 2 * (M p q).im ≤ (M p p).re + (M q q).re := by
  have h1 : 0 ≤ (M p p).re + (M q q).re + 2 * (M p q).re := by
    simpa [RCLike.star_def] using psd_twoByTwo_quad hM p q ![1, 1]
  have h2 : 0 ≤ (M p p).re + (M q q).re - 2 * (M p q).re := by
    have h := psd_twoByTwo_quad hM p q ![1, -1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_one, one_mul,
      Complex.one_re, map_neg, neg_mul, mul_neg, neg_neg, Complex.neg_re, mul_one] at h
    linarith
  have h3 : 0 ≤ (M p p).re + (M q q).re + 2 * (M p q).im := by
    have h := psd_twoByTwo_quad hM p q ![1, -Complex.I]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_one, one_mul,
      Complex.one_re, map_neg, Complex.conj_I, neg_neg, mul_neg, neg_mul, Complex.I_mul_I,
      Complex.neg_re, Complex.I_re, Complex.I_im, Complex.mul_re] at h
    linarith
  have h4 : 0 ≤ (M p p).re + (M q q).re - 2 * (M p q).im := by
    have h := psd_twoByTwo_quad hM p q ![1, Complex.I]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_one, one_mul,
      Complex.one_re, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, Complex.I_re,
      Complex.I_im, Complex.mul_re] at h
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma densitySet_offDiag_l1_le {d : ℕ} {Z : Matrix.HermFrobenius (Fin d)}
    (hZ : Z ∈ densitySet (Fin d)) {a b : Fin d} (hab : a ≠ b) :
    |(Z.toMatrix a b).re| ≤ 1 / 2 ∧ |(Z.toMatrix a b).im| ≤ 1 / 2 ∧
      |(Z.toMatrix a b).re| + |(Z.toMatrix a b).im| ≤ 3 / 4 := by
  have hsum_le : (Z.toMatrix a a).re + (Z.toMatrix b b).re ≤ 1 := by
    have htr : ∑ k : Fin d, (Z.toMatrix k k).re = 1 := by
      simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re hZ.2
    have hpair : (Z.toMatrix a a).re + (Z.toMatrix b b).re =
        ∑ k ∈ ({a, b} : Finset (Fin d)), (Z.toMatrix k k).re :=
      (Finset.sum_pair hab (f := fun k : Fin d ↦ (Z.toMatrix k k).re)).symm
    calc (Z.toMatrix a a).re + (Z.toMatrix b b).re
        = ∑ k ∈ ({a, b} : Finset (Fin d)), (Z.toMatrix k k).re := hpair
      _ ≤ ∑ k : Fin d, (Z.toMatrix k k).re := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun k _ _ ↦ psd_diag_re_nonneg hZ.1 k
      _ = 1 := htr
  have hxy : (Z.toMatrix a b).re ^ 2 + (Z.toMatrix a b).im ^ 2 ≤
      (Z.toMatrix a a).re * (Z.toMatrix b b).re := by
    simpa [Complex.normSq_apply, sq] using hZ.1.normSq_le a b
  have hsq : (Z.toMatrix a b).re ^ 2 + (Z.toMatrix a b).im ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((Z.toMatrix a a).re - (Z.toMatrix b b).re),
      psd_diag_re_nonneg hZ.1 a, psd_diag_re_nonneg hZ.1 b]
  refine ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (Z.toMatrix a b).im],
      by nlinarith [sq_nonneg (Z.toMatrix a b).im]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg (Z.toMatrix a b).re],
      by nlinarith [sq_nonneg (Z.toMatrix a b).re]⟩, ?_⟩
  have habs_sq : (|(Z.toMatrix a b).re| + |(Z.toMatrix a b).im|) ^ 2 ≤ 1 / 2 := by
    have hsq' : |(Z.toMatrix a b).re| ^ 2 + |(Z.toMatrix a b).im| ^ 2 ≤ 1 / 4 := by
      simpa [sq_abs] using hsq
    nlinarith [sq_nonneg (|(Z.toMatrix a b).re| - |(Z.toMatrix a b).im|)]
  nlinarith [abs_nonneg (Z.toMatrix a b).re, abs_nonneg (Z.toMatrix a b).im]

private lemma aggMcCormickValid_symm {BuA BuB BvA BvB : IntervalBox} {uA uB vA vB μAB νAB : ℝ}
    (h : aggMcCormickValid BuA BuB BvA BvB uA uB vA vB μAB νAB) :
    aggMcCormickValid BuB BuA BvB BvA uB uA vB vA μAB νAB := by
  rw [aggMcCormickValid_iff] at h ⊢
  have hu (B₁ B₂ : IntervalBox) (x y : ℝ) (i : Fin 2) :
      IntervalBox.underPair B₁ B₂ x y i = IntervalBox.underPair B₂ B₁ y x i := by
    fin_cases i <;> simp [IntervalBox.underPair_apply, IntervalBox.underEstUpper_def,
      IntervalBox.underEstLower_def] <;> ring
  have ho (B₁ B₂ : IntervalBox) (x y : ℝ) (i : Fin 2) :
      IntervalBox.overPair B₁ B₂ x y i = IntervalBox.overPair B₂ B₁ y x (1 - i) := by
    fin_cases i <;> simp [IntervalBox.overPair_apply, IntervalBox.overEstLeft_def,
      IntervalBox.overEstRight_def] <;> ring
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hu, ho]; exact h.1 i (1 - j)
  · rw [ho, hu]; exact h.2.1 (1 - i) j
  · rw [hu BuB BvA uB vA i, hu BvB BuA vB uA j, add_comm]; exact h.2.2.1 j i
  · rw [ho BuB BvA uB vA i, ho BvB BuA vB uA j, add_comm]; exact h.2.2.2 (1 - j) (1 - i)

private lemma aggMcCormick_diag_case {uA uB μ : ℝ} (h0 : 0 ≤ μ) (hB : μ ≤ uB) (hA : μ ≤ uA)
    (hL : uB + uA - 1 ≤ μ) :
    aggMcCormickValid .unitBox .unitBox .zeroBox .zeroBox uA uB 0 0 μ 0 := by
  rw [aggMcCormickValid_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    · fin_cases i <;> fin_cases j <;>
        simp [IntervalBox.underPair_apply, IntervalBox.overPair_apply,
          IntervalBox.underEstUpper_def, IntervalBox.underEstLower_def,
          IntervalBox.overEstLeft_def, IntervalBox.overEstRight_def] <;>
        linarith only [h0, hB, hA, hL]

private lemma aggMcCormick_A_diag_case {uA uB vB μ ν : ℝ}
    (hμ1 : -uA ≤ μ) (hμ2 : μ ≤ uA) (hμ3 : uA + uB - 1 ≤ μ) (hμ4 : μ ≤ 1 - uA + uB)
    (hν1 : -uA ≤ ν) (hν2 : ν ≤ uA) (hν3 : uA + vB - 1 ≤ ν) (hν4 : ν ≤ 1 - uA + vB) :
    aggMcCormickValid .unitBox .symmUnitBox .zeroBox .symmUnitBox uA uB 0 vB μ ν := by
  rw [aggMcCormickValid_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    · fin_cases i <;> fin_cases j <;>
        simp [IntervalBox.underPair_apply, IntervalBox.overPair_apply,
          IntervalBox.underEstUpper_def, IntervalBox.underEstLower_def,
          IntervalBox.overEstLeft_def, IntervalBox.overEstRight_def] <;>
        linarith only [hμ1, hμ2, hμ3, hμ4, hν1, hν2, hν3, hν4]

private lemma aggMcCormick_offDiag_case {uA uB vA vB μ ν : ℝ}
    (hA : |uA| + |vA| ≤ 3 / 4) (hB : |uB| + |vB| ≤ 3 / 4)
    (hμ : |μ| ≤ 1 / 2) (hν : |ν| ≤ 1 / 2) :
    aggMcCormickValid .symmUnitBox .symmUnitBox .symmUnitBox .symmUnitBox uA uB vA vB μ ν := by
  have hu (x y : ℝ) (i : Fin 2) :
      IntervalBox.underPair .symmUnitBox .symmUnitBox x y i ≤ |x| + |y| - 1 := by
    fin_cases i <;> simp [IntervalBox.underPair_apply, IntervalBox.underEstUpper_def,
      IntervalBox.underEstLower_def] <;> linarith only [le_abs_self x, neg_le_abs x, le_abs_self y,
        neg_le_abs y]
  have ho (x y : ℝ) (i : Fin 2) :
      1 - (|x| + |y|) ≤ IntervalBox.overPair .symmUnitBox .symmUnitBox x y i := by
    fin_cases i <;> simp [IntervalBox.overPair_apply, IntervalBox.overEstLeft_def,
      IntervalBox.overEstRight_def] <;> linarith only [le_abs_self x, neg_le_abs x, le_abs_self y,
        neg_le_abs y]
  obtain ⟨hμ1, hμ2⟩ := abs_le.mp hμ; obtain ⟨hν1, hν2⟩ := abs_le.mp hν
  rw [aggMcCormickValid_iff]
  exact ⟨fun i j ↦ by linarith only [hu uA uB i, ho vA vB j, hA, hB, hμ1],
    fun i j ↦ by linarith only [ho uA uB i, hu vA vB j, hA, hB, hμ2],
    fun i j ↦ by linarith only [hu uA vB i, hu vA uB j, hA, hB, hν1],
    fun i j ↦ by linarith only [ho uA vB i, ho vA uB j, hA, hB, hν2]⟩

/-- Theorem (`L1106`): density matrices `Z_k, Z_A, Z_B` satisfying `tensorMcCormickValid` also
satisfy entrywise `aggMcCormickValid` on `defaultRealBox` and `defaultImagBox`. -/
theorem aggMcCormickValid_of_tensorMcCormickValid {d_A d_B : ℕ}
    {Z_k : Matrix.HermFrobenius (Fin (d_A * d_B))}
    {Z_A : Matrix.HermFrobenius (Fin d_A)} {Z_B : Matrix.HermFrobenius (Fin d_B)}
    (hk : Z_k ∈ densitySet (Fin (d_A * d_B))) (hA : Z_A ∈ densitySet (Fin d_A))
    (hB : Z_B ∈ densitySet (Fin d_B)) (hT : tensorMcCormickValid Z_k Z_A Z_B)
    (i_A j_A : Fin d_A) (i_B j_B : Fin d_B) :
    aggMcCormickValid (defaultRealBox i_A j_A) (defaultRealBox i_B j_B)
      (defaultImagBox i_A j_A) (defaultImagBox i_B j_B)
      (Z_A.toMatrix i_A j_A).re (Z_B.toMatrix i_B j_B).re
      (Z_A.toMatrix i_A j_A).im (Z_B.toMatrix i_B j_B).im
      (Z_k.toMatrix (deltaIdx d_A d_B (i_A, i_B)) (deltaIdx d_A d_B (j_A, j_B))).re
      (Z_k.toMatrix (deltaIdx d_A d_B (i_A, i_B)) (deltaIdx d_A d_B (j_A, j_B))).im := by
  rw [tensorMcCormickValid_iff] at hT; rcases hT with ⟨hIB, hAI, hLB⟩
  by_cases hAeq : i_A = j_A <;> by_cases hBeq : i_B = j_B
  · subst hAeq; subst hBeq
    let p := deltaIdx d_A d_B (i_A, i_B)
    have hμ0 : 0 ≤ (Z_k.toMatrix p p).re := psd_diag_re_nonneg hk.1 p
    have hν0 : (Z_k.toMatrix p p).im = 0 := (RCLike.nonneg_iff.mp (hk.1.diag_nonneg (i := p))).2
    have hvA0 : (Z_A.toMatrix i_A i_A).im = 0 :=
      (RCLike.nonneg_iff.mp (hA.1.diag_nonneg (i := i_A))).2
    have hvB0 : (Z_B.toMatrix i_B i_B).im = 0 :=
      (RCLike.nonneg_iff.mp (hB.1.diag_nonneg (i := i_B))).2
    have hμB : (Z_k.toMatrix p p).re ≤ (Z_B.toMatrix i_B i_B).re := by
      simpa [p, map_sub, toMatrix_hermKronReindex_deltaIdx] using psd_diag_re_nonneg hIB p
    have hμA : (Z_k.toMatrix p p).re ≤ (Z_A.toMatrix i_A i_A).re := by
      simpa [p, map_sub, toMatrix_hermKronReindex_deltaIdx] using psd_diag_re_nonneg hAI p
    have hμL : (Z_B.toMatrix i_B i_B).re + (Z_A.toMatrix i_A i_A).re - 1 ≤
        (Z_k.toMatrix p p).re := by
      have h := psd_diag_re_nonneg hLB p
      simp only [p, map_sub, map_add, Matrix.sub_apply, Matrix.add_apply,
        toMatrix_hermKronReindex_deltaIdx, toMatrix_hermIdMat, Matrix.one_apply_eq, one_mul,
        mul_one, Complex.sub_re, Complex.add_re, Complex.one_re] at h
      linarith only [h]
    simp only [defaultRealBox_diag, defaultImagBox_diag]
    rw [hvA0, hvB0, hν0]; exact aggMcCormick_diag_case hμ0 hμB hμA hμL
  · subst hAeq
    let p := deltaIdx d_A d_B (i_A, i_B); let q := deltaIdx d_A d_B (i_A, j_B)
    have huA0 : 0 ≤ (Z_A.toMatrix i_A i_A).re := psd_diag_re_nonneg hA.1 i_A
    have huA1 : (Z_A.toMatrix i_A i_A).re ≤ 1 := by
      simpa [IntervalBox.mem_iff] using (re_mem_defaultRealBox_of_mem_densitySet hA i_A i_A).2
    have hvA0 : (Z_A.toMatrix i_A i_A).im = 0 :=
      (RCLike.nonneg_iff.mp (hA.1.diag_nonneg (i := i_A))).2
    have hZk_b := psd_offDiag_lin_bounds hk.1 p q; have hAI_b := psd_offDiag_lin_bounds hAI p q
    have hIB_b := psd_offDiag_lin_bounds hIB p q; have hLB_b := psd_offDiag_lin_bounds hLB p q
    have hpq : p ≠ q := fun heq ↦ hBeq (congrArg Prod.snd ((deltaIdx d_A d_B).injective heq))
    simp only [p, q, map_sub, map_add, Matrix.sub_apply, Matrix.add_apply,
      toMatrix_hermKronReindex_deltaIdx, toMatrix_hermIdMat, Matrix.one_apply, hpq, hBeq,
      ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, one_mul, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, add_zero]
      at hAI_b hIB_b hLB_b
    simp only [defaultRealBox_diag, defaultRealBox_of_ne hBeq, defaultImagBox_diag,
      defaultImagBox_of_ne hBeq]
    rw [hvA0]
    exact aggMcCormick_A_diag_case
      (by linarith only [huA0, hZk_b.1, hAI_b.2.1]) (by linarith only [huA0, hZk_b.2.1, hAI_b.1])
      (by linarith only [huA1, hIB_b.2.1, hLB_b.1]) (by linarith only [huA1, hIB_b.1, hLB_b.2.1])
      (by linarith only [huA0, hZk_b.2.2.1, hAI_b.2.2.2])
      (by linarith only [huA0, hZk_b.2.2.2, hAI_b.2.2.1])
      (by linarith only [huA1, hIB_b.2.2.2, hLB_b.2.2.1])
      (by linarith only [huA1, hIB_b.2.2.1, hLB_b.2.2.2])
  · subst hBeq
    let p := deltaIdx d_A d_B (i_A, i_B); let q := deltaIdx d_A d_B (j_A, i_B)
    have huB0 : 0 ≤ (Z_B.toMatrix i_B i_B).re := psd_diag_re_nonneg hB.1 i_B
    have huB1 : (Z_B.toMatrix i_B i_B).re ≤ 1 := by
      simpa [IntervalBox.mem_iff] using (re_mem_defaultRealBox_of_mem_densitySet hB i_B i_B).2
    have hvB0 : (Z_B.toMatrix i_B i_B).im = 0 :=
      (RCLike.nonneg_iff.mp (hB.1.diag_nonneg (i := i_B))).2
    have hZk_b := psd_offDiag_lin_bounds hk.1 p q; have hIB_b := psd_offDiag_lin_bounds hIB p q
    have hAI_b := psd_offDiag_lin_bounds hAI p q; have hLB_b := psd_offDiag_lin_bounds hLB p q
    have hpq : p ≠ q := fun heq ↦ hAeq (congrArg Prod.fst ((deltaIdx d_A d_B).injective heq))
    simp only [p, q, map_sub, map_add, Matrix.sub_apply, Matrix.add_apply,
      toMatrix_hermKronReindex_deltaIdx, toMatrix_hermIdMat, Matrix.one_apply, hpq, hAeq,
      ↓reduceIte, mul_one, zero_mul, sub_zero, one_mul, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.one_re, Complex.zero_re, Complex.zero_im, zero_add]
      at hIB_b hAI_b hLB_b
    simp only [defaultRealBox_of_ne hAeq, defaultRealBox_diag, defaultImagBox_of_ne hAeq,
      defaultImagBox_diag]
    rw [hvB0]
    exact aggMcCormickValid_symm <| aggMcCormick_A_diag_case
      (by linarith only [huB0, hZk_b.1, hIB_b.2.1]) (by linarith only [huB0, hZk_b.2.1, hIB_b.1])
      (by linarith only [huB1, hAI_b.2.1, hLB_b.1]) (by linarith only [huB1, hAI_b.1, hLB_b.2.1])
      (by linarith only [huB0, hZk_b.2.2.1, hIB_b.2.2.2])
      (by linarith only [huB0, hZk_b.2.2.2, hIB_b.2.2.1])
      (by linarith only [huB1, hAI_b.2.2.2, hLB_b.2.2.1])
      (by linarith only [huB1, hAI_b.2.2.1, hLB_b.2.2.2])
  · have hpq : deltaIdx d_A d_B (i_A, i_B) ≠ deltaIdx d_A d_B (j_A, j_B) :=
      fun heq ↦ hAeq (congrArg Prod.fst ((deltaIdx d_A d_B).injective heq))
    obtain ⟨hμ, hν, _⟩ := densitySet_offDiag_l1_le hk hpq
    obtain ⟨_, _, hAl1⟩ := densitySet_offDiag_l1_le hA hAeq
    obtain ⟨_, _, hBl1⟩ := densitySet_offDiag_l1_le hB hBeq
    simp only [defaultRealBox_of_ne hAeq, defaultRealBox_of_ne hBeq,
      defaultImagBox_of_ne hAeq, defaultImagBox_of_ne hBeq]
    exact aggMcCormick_offDiag_case hAl1 hBl1 hμ hν

/-! ### 3. Multipartite subset partial trace (`eq.trace`), partial transpose (`eq.transpose`),
and `L1131` counterexample -/

section MultipartiteSubset
variable {ι : Type*} {α : ι → Type*}

/-- Splitting equivalence partitioning multipartite indices `∀ k, α k` into `S` and `Sᶜ`. -/
def subsetSplitEquiv [Fintype ι] [DecidableEq ι] (α : ι → Type*) (S : Finset ι) :
    (∀ k, α k) ≃ (∀ k : S, α k.1) × (∀ k : ↥(Sᶜ : Finset ι), α k.1) where
  toFun σ := (fun k ↦ σ k.1, fun k ↦ σ k.1)
  invFun p k := if hk : k ∈ S then p.1 ⟨k, hk⟩ else p.2 ⟨k, Finset.mem_compl.mpr hk⟩
  left_inv _ := funext fun k ↦ by by_cases hk : k ∈ S <;> simp [hk]
  right_inv _ := Prod.ext (funext fun k ↦ by simp [k.2])
    (funext fun k ↦ by simp [Finset.mem_compl.mp k.2])

@[simp, grind =] lemma subsetSplitEquiv_symm_apply_mem [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) {S : Finset ι}
    (p : (∀ k : S, α k.1) × (∀ k : ↥(Sᶜ : Finset ι), α k.1)) {k : ι} (hk : k ∈ S) :
    (subsetSplitEquiv α S).symm p k = p.1 ⟨k, hk⟩ := by simp [subsetSplitEquiv, hk]

@[simp, grind =] lemma subsetSplitEquiv_symm_apply_not_mem [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) {S : Finset ι}
    (p : (∀ k : S, α k.1) × (∀ k : ↥(Sᶜ : Finset ι), α k.1)) {k : ι} (hk : k ∉ S) :
    (subsetSplitEquiv α S).symm p k = p.2 ⟨k, Finset.mem_compl.mpr hk⟩ := by
  simp [subsetSplitEquiv, hk]

/-- Repaired multipartite subset partial trace `tr_S(M)` (`eq.trace`), contracting `i_k = j_k`
for `k ∈ S`. -/
def partialTraceSubset [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] {R : Type*}
    [AddCommMonoid R] (S : Finset ι) (M : Matrix (∀ k, α k) (∀ k, α k) R) :
    Matrix (∀ k : ↥(Sᶜ : Finset ι), α k.1) (∀ k : ↥(Sᶜ : Finset ι), α k.1) R :=
  Matrix.partialTraceLeft (M.submatrix (subsetSplitEquiv α S).symm (subsetSplitEquiv α S).symm)

lemma partialTraceSubset_def [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] {R : Type*}
    [AddCommMonoid R] (S : Finset ι) (M : Matrix (∀ k, α k) (∀ k, α k) R) :
    partialTraceSubset S M = Matrix.partialTraceLeft
      (M.submatrix (subsetSplitEquiv α S).symm (subsetSplitEquiv α S).symm) := by rfl

@[simp, grind =] lemma partialTraceSubset_apply [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    {R : Type*} [AddCommMonoid R] (S : Finset ι) (M : Matrix (∀ k, α k) (∀ k, α k) R)
    (q₁ q₂ : ∀ k : ↥(Sᶜ : Finset ι), α k.1) :
    partialTraceSubset S M q₁ q₂ = ∑ p : (∀ k : S, α k.1),
      M ((subsetSplitEquiv α S).symm (p, q₁)) ((subsetSplitEquiv α S).symm (p, q₂)) := by
  simp [partialTraceSubset_def, Matrix.partialTraceLeft_apply]

/-- Repaired `partialTraceSubset` preserves matrix trace: `tr(tr_S(M)) = tr(M)`. -/
@[simp] theorem trace_partialTraceSubset [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    {R : Type*} [AddCommMonoid R] (S : Finset ι) (M : Matrix (∀ k, α k) (∀ k, α k) R) :
    (partialTraceSubset S M).trace = M.trace := by
  rw [partialTraceSubset_def, Matrix.trace_partialTraceLeft, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (subsetSplitEquiv α S).symm fun σ ↦ M σ σ

/-- Repaired `partialTraceSubset` preserves Hermiticity. -/
theorem isHermitian_partialTraceSubset [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    {R : Type*} [AddCommMonoid R] [StarAddMonoid R] (S : Finset ι)
    {M : Matrix (∀ k, α k) (∀ k, α k) R} (hM : M.IsHermitian) :
    (partialTraceSubset S M).IsHermitian := by
  ext q₁ q₂; simp only [Matrix.conjTranspose_apply, partialTraceSubset_apply, star_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq
    ((subsetSplitEquiv α S).symm (p, q₁))) ((subsetSplitEquiv α S).symm (p, q₂))

/-- Repaired `partialTraceSubset` preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceSubset [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    {R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R] (S : Finset ι)
    {M : Matrix (∀ k, α k) (∀ k, α k) R} (hM : M.PosSemidef) :
    (partialTraceSubset S M).PosSemidef := by
  rw [partialTraceSubset_def]; exact (hM.submatrix _).partialTraceLeft

/-- Partial trace of a multipartite Kronecker product `piKronecker M` on subset `S`. -/
theorem partialTraceSubset_piKronecker [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    {R : Type*} [CommSemiring R] (S : Finset ι) (M : ∀ k, Matrix (α k) (α k) R) :
    partialTraceSubset S (Matrix.piKronecker M) =
      (∏ k ∈ S, (M k).trace) • Matrix.piKronecker (fun k : ↥(Sᶜ : Finset ι) ↦ M k.1) := by
  ext q₁ q₂; rw [partialTraceSubset_apply, Matrix.smul_apply, smul_eq_mul, Matrix.piKronecker_apply]
  have hterm (p : ∀ k : S, α k.1) :
      Matrix.piKronecker M ((subsetSplitEquiv α S).symm (p, q₁))
          ((subsetSplitEquiv α S).symm (p, q₂)) =
        (∏ k : S, M k.1 (p k) (p k)) * ∏ k : ↥(Sᶜ : Finset ι), M k.1 (q₁ k) (q₂ k) := by
    rw [Matrix.piKronecker_apply, ← Finset.prod_mul_prod_compl S]; congr 1
    · rw [← Finset.prod_coe_sort S]; exact Finset.prod_congr rfl fun k _ ↦ by simp [k.2]
    · rw [← Finset.prod_coe_sort (Sᶜ)]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [Finset.mem_compl.mp k.2]
  simp_rw [hterm, ← Finset.sum_mul]; congr 1
  rw [← Fintype.prod_sum fun (k : S) a ↦ M k.1 a a, ← Finset.prod_coe_sort S]; rfl

/-- Hermitian continuous linear partial trace `hermPartialTraceSubset S`. -/
noncomputable def hermPartialTraceSubset [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    (S : Finset ι) :
    Matrix.HermFrobenius (∀ k, α k) →L[ℝ]
      Matrix.HermFrobenius (∀ k : ↥(Sᶜ : Finset ι), α k.1) :=
  LinearMap.toContinuousLinearMap
    { toFun X := Matrix.HermFrobenius.ofIsHermitian (partialTraceSubset S X.toMatrix)
        (isHermitian_partialTraceSubset S X.isHermitian_toMatrix)
      map_add' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ by
        simp [partialTraceSubset_apply, Finset.sum_add_distrib]
      map_smul' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ by
        simp [partialTraceSubset_apply, Complex.real_smul, Finset.mul_sum] }

lemma toMatrix_hermPartialTraceSubset [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    (S : Finset ι) (X : Matrix.HermFrobenius (∀ k, α k)) :
    (hermPartialTraceSubset S X).toMatrix = partialTraceSubset S X.toMatrix := by rfl

@[simp, grind =] lemma toMatrix_hermPartialTraceSubset_apply [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)] (S : Finset ι) (X : Matrix.HermFrobenius (∀ k, α k))
    (q₁ q₂ : ∀ k : ↥(Sᶜ : Finset ι), α k.1) :
    (hermPartialTraceSubset S X).toMatrix q₁ q₂ = ∑ p : (∀ k : S, α k.1),
      X.toMatrix ((subsetSplitEquiv α S).symm (p, q₁))
        ((subsetSplitEquiv α S).symm (p, q₂)) := by
  simp [toMatrix_hermPartialTraceSubset]

private lemma posSemidef_toMatrix_hermPartialTraceSubset_empty [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)] (X : Matrix.HermFrobenius (∀ k, α k)) :
    (hermPartialTraceSubset (∅ : Finset ι) X).toMatrix.PosSemidef ↔ X.toMatrix.PosSemidef := by
  let e : (∀ k : ↥((∅ : Finset ι)ᶜ : Finset ι), α k.1) ≃ (∀ k, α k) :=
    { toFun q k := q ⟨k, Finset.mem_compl.mpr (Finset.notMem_empty k)⟩
      invFun σ k := σ k.1, left_inv _ := rfl, right_inv _ := rfl }
  have huniq : Unique (∀ k : (∅ : Finset ι), α k.1) :=
    ⟨⟨fun k ↦ False.elim (Finset.notMem_empty k.1 k.2)⟩,
      fun _ ↦ funext fun k ↦ False.elim (Finset.notMem_empty k.1 k.2)⟩
  have hmat : (hermPartialTraceSubset (∅ : Finset ι) X).toMatrix = X.toMatrix.submatrix e e := by
    ext q₁ q₂
    rw [toMatrix_hermPartialTraceSubset_apply, Fintype.sum_unique, Matrix.submatrix_apply]
    congr 1
  rw [hmat, Matrix.posSemidef_submatrix_equiv]

/-- Multipartite subset partial transpose `Tr_S(M)` (`eq.transpose`), swapping row/column indices
on subsystems `k ∈ S`. -/
def partialTransposeSubset [DecidableEq ι] {R : Type*} (S : Finset ι)
    (M : Matrix (∀ k, α k) (∀ k, α k) R) : Matrix (∀ k, α k) (∀ k, α k) R :=
  Matrix.of fun σ τ ↦
    M (fun k ↦ if k ∈ S then τ k else σ k) (fun k ↦ if k ∈ S then σ k else τ k)

lemma partialTransposeSubset_def [DecidableEq ι] {R : Type*} (S : Finset ι)
    (M : Matrix (∀ k, α k) (∀ k, α k) R) :
    partialTransposeSubset S M = Matrix.of fun σ τ ↦
      M (fun k ↦ if k ∈ S then τ k else σ k) (fun k ↦ if k ∈ S then σ k else τ k) := by rfl

@[simp, grind =] lemma partialTransposeSubset_apply [DecidableEq ι] {R : Type*} (S : Finset ι)
    (M : Matrix (∀ k, α k) (∀ k, α k) R) (σ τ : ∀ k, α k) :
    partialTransposeSubset S M σ τ =
      M (fun k ↦ if k ∈ S then τ k else σ k) (fun k ↦ if k ∈ S then σ k else τ k) := by rfl

/-- Partial transpose preserves Hermiticity. -/
theorem isHermitian_partialTransposeSubset [DecidableEq ι] {R : Type*} [Star R] (S : Finset ι)
    {M : Matrix (∀ k, α k) (∀ k, α k) R} (hM : M.IsHermitian) :
    (partialTransposeSubset S M).IsHermitian := by
  ext σ τ; simp only [Matrix.conjTranspose_apply, partialTransposeSubset_apply]
  simpa only [Matrix.conjTranspose_apply] using congrFun
    (congrFun hM.eq (fun k ↦ if k ∈ S then τ k else σ k)) (fun k ↦ if k ∈ S then σ k else τ k)

/-- Partial transpose is an involution: `Tr_S(Tr_S(M)) = M`. -/
@[simp] theorem partialTransposeSubset_involutive [DecidableEq ι] {R : Type*} (S : Finset ι)
    (M : Matrix (∀ k, α k) (∀ k, α k) R) :
    partialTransposeSubset S (partialTransposeSubset S M) = M := by
  ext σ τ; simp only [partialTransposeSubset_apply]; congr 1 <;> ext k <;> split_ifs <;> rfl

/-- Partial transpose of a multipartite Kronecker product transposes factors in `S`. -/
theorem partialTransposeSubset_piKronecker [Fintype ι] [DecidableEq ι] {R : Type*} [CommMonoid R]
    (S : Finset ι) (M : ∀ k, Matrix (α k) (α k) R) :
    partialTransposeSubset S (Matrix.piKronecker M) =
      Matrix.piKronecker (fun k ↦ if k ∈ S then (M k).transpose else M k) := by
  ext σ τ; simp only [partialTransposeSubset_apply, Matrix.piKronecker_apply]
  exact Finset.prod_congr rfl fun k _ ↦ by by_cases hk : k ∈ S <;> simp [hk]

/-- Hermitian continuous linear partial transpose `hermPartialTransposeSubset S`. -/
noncomputable def hermPartialTransposeSubset [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    (S : Finset ι) :
    Matrix.HermFrobenius (∀ k, α k) →L[ℝ] Matrix.HermFrobenius (∀ k, α k) :=
  LinearMap.toContinuousLinearMap
    { toFun X := Matrix.HermFrobenius.ofIsHermitian (partialTransposeSubset S X.toMatrix)
        (isHermitian_partialTransposeSubset S X.isHermitian_toMatrix)
      map_add' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ rfl
      map_smul' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ rfl }

lemma toMatrix_hermPartialTransposeSubset [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    (S : Finset ι) (X : Matrix.HermFrobenius (∀ k, α k)) :
    (hermPartialTransposeSubset S X).toMatrix = partialTransposeSubset S X.toMatrix := by rfl

@[simp, grind =] lemma toMatrix_hermPartialTransposeSubset_apply [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)] (S : Finset ι) (X : Matrix.HermFrobenius (∀ k, α k)) (σ τ : ∀ k, α k) :
    (hermPartialTransposeSubset S X).toMatrix σ τ =
      X.toMatrix (fun k ↦ if k ∈ S then τ k else σ k)
        (fun k ↦ if k ∈ S then σ k else τ k) := by rfl

/-- Verbatim un-repaired `L1131` double-sum formula summing independently over `i_k, j_k` for
`k ∈ S`. -/
def verbatimDoubleSumL1131 [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] {R : Type*}
    [AddCommMonoid R] (S : Finset ι) (M : Matrix (∀ k, α k) (∀ k, α k) R) :
    Matrix (∀ k : ↥(Sᶜ : Finset ι), α k.1) (∀ k : ↥(Sᶜ : Finset ι), α k.1) R :=
  Matrix.of fun q₁ q₂ ↦ ∑ p₁ : (∀ k : S, α k.1), ∑ p₂ : (∀ k : S, α k.1),
    M ((subsetSplitEquiv α S).symm (p₁, q₁)) ((subsetSplitEquiv α S).symm (p₂, q₂))

lemma verbatimDoubleSumL1131_def [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] {R : Type*}
    [AddCommMonoid R] (S : Finset ι) (M : Matrix (∀ k, α k) (∀ k, α k) R) :
    verbatimDoubleSumL1131 S M = Matrix.of fun q₁ q₂ ↦
      ∑ p₁ : (∀ k : S, α k.1), ∑ p₂ : (∀ k : S, α k.1),
        M ((subsetSplitEquiv α S).symm (p₁, q₁)) ((subsetSplitEquiv α S).symm (p₂, q₂)) := by
  rfl

@[simp, grind =] lemma verbatimDoubleSumL1131_apply [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)] {R : Type*} [AddCommMonoid R] (S : Finset ι)
    (M : Matrix (∀ k, α k) (∀ k, α k) R) (q₁ q₂ : ∀ k : ↥(Sᶜ : Finset ι), α k.1) :
    verbatimDoubleSumL1131 S M q₁ q₂ = ∑ p₁ : (∀ k : S, α k.1), ∑ p₂ : (∀ k : S, α k.1),
      M ((subsetSplitEquiv α S).symm (p₁, q₁)) ((subsetSplitEquiv α S).symm (p₂, q₂)) := by
  rfl

/-- Erratum counterexample (`paperv2.tex:1131`): on `outerSelf ![1, -1]` (rank-1 PSD matrix of
trace `2`), `verbatimDoubleSumL1131` gives trace `0 ≠ 2`, whereas `partialTraceSubset` gives `2`.
-/
theorem verbatimDoubleSumL1131_fails_trace :
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let M : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
      Matrix.piKronecker fun _ : Fin 1 ↦ (Matrix.HermFrobenius.outerSelf v).toMatrix
    M.PosSemidef ∧ M.trace = 2 ∧
      (partialTraceSubset (Finset.univ : Finset (Fin 1)) M).trace = 2 ∧
      (verbatimDoubleSumL1131 (Finset.univ : Finset (Fin 1)) M).trace = 0 ∧
      (verbatimDoubleSumL1131 (Finset.univ : Finset (Fin 1)) M).trace ≠ M.trace := by
  intro v M
  have hMpsd : M.PosSemidef :=
    Matrix.PosSemidef.piKronecker fun _ ↦ Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf v
  have hv_tr : (Matrix.HermFrobenius.outerSelf v).toMatrix.trace = 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, Pi.star_apply,
      RCLike.star_def, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hMtr : M.trace = 2 := by
    rw [show M = Matrix.piKronecker fun _ : Fin 1 ↦ (Matrix.HermFrobenius.outerSelf v).toMatrix
      from rfl, Matrix.trace_piKronecker, Fin.prod_univ_one, hv_tr]
  have hptr : (partialTraceSubset (Finset.univ : Finset (Fin 1)) M).trace = 2 := by
    rw [trace_partialTraceSubset, hMtr]
  have hverb : (verbatimDoubleSumL1131 (Finset.univ : Finset (Fin 1)) M).trace = 0 := by
    have : Unique (∀ k : ↥((Finset.univ : Finset (Fin 1))ᶜ), Fin 2) :=
      ⟨⟨fun k ↦ False.elim (Finset.mem_compl.mp k.2 (Finset.mem_univ k.1))⟩,
        fun _ ↦ funext fun k ↦ False.elim (Finset.mem_compl.mp k.2 (Finset.mem_univ k.1))⟩
    rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, verbatimDoubleSumL1131_apply]
    let e1 : (∀ _ : (Finset.univ : Finset (Fin 1)), Fin 2) ≃ Fin 2 :=
      { toFun p := p ⟨0, Finset.mem_univ 0⟩, invFun a _ := a,
        left_inv p := funext fun ⟨k, _⟩ ↦ by obtain rfl : k = 0 := Fin.eq_zero k; rfl,
        right_inv _ := rfl }
    rw [← Equiv.sum_comp e1.symm]; simp_rw [← Equiv.sum_comp e1.symm]
    have hM_entry (a b : Fin 2) (q : ∀ k : ↥((Finset.univ : Finset (Fin 1))ᶜ), Fin 2) :
        M ((subsetSplitEquiv (fun _ ↦ Fin 2) Finset.univ).symm (e1.symm a, q))
          ((subsetSplitEquiv (fun _ ↦ Fin 2) Finset.univ).symm (e1.symm b, q)) =
          (Matrix.HermFrobenius.outerSelf v).toMatrix a b := by
      rw [show M = Matrix.piKronecker fun _ : Fin 1 ↦ (Matrix.HermFrobenius.outerSelf v).toMatrix
        from rfl, Matrix.piKronecker_apply, Fin.prod_univ_one,
        subsetSplitEquiv_symm_apply_mem _ _ (Finset.mem_univ 0),
        subsetSplitEquiv_symm_apply_mem _ _ (Finset.mem_univ 0)]; rfl
    trans (∑ x : Fin 2, ∑ y : Fin 2, (Matrix.HermFrobenius.outerSelf v).toMatrix x y)
    · exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hM_entry x y _
    · simp only [Fin.sum_univ_two, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
        Pi.star_apply, RCLike.star_def, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  exact ⟨hMpsd, hMtr, hptr, hverb, by rw [hverb, hMtr]; norm_num⟩

end MultipartiteSubset

/-! ### 4. Alphabet rewriting (`thm.rewrite`) and Step 1 constraint-factor positivity -/

/-- Mode index of a `BaseFactor N`. -/
@[expose] def BaseFactor.mode {N : Type*} : BaseFactor N → N | .var k => k | .id k => k
/-- Mode index of an `ExtFactor N`. -/
@[expose] def ExtFactor.mode {N : Type*} : ExtFactor N → N
  | .var k => k | .transpose k => k | .id k => k | .traceVar k => k | .traceTranspose k => k
/-- Whether an `ExtFactor N` is a scalar trace symbol. -/
@[expose] def ExtFactor.isTrace {N : Type*} : ExtFactor N → Bool
  | .var _ => false | .transpose _ => false | .id _ => false
  | .traceVar _ => true | .traceTranspose _ => true
/-- Whether an `ExtFactor N` involves transposition. -/
@[expose] def ExtFactor.isTranspose {N : Type*} : ExtFactor N → Bool
  | .var _ => false | .transpose _ => true | .id _ => false
  | .traceVar _ => false | .traceTranspose _ => true
/-- Map `ExtFactor N` to its underlying `BaseFactor N` symbol before partial trace/transpose. -/
@[expose] def ExtFactor.toBase {N : Type*} : ExtFactor N → BaseFactor N
  | .var k => .var k | .transpose k => .var k | .id k => .id k
  | .traceVar k => .var k | .traceTranspose k => .var k
@[simp] lemma ExtFactor.mode_toBase {N : Type*} (f : ExtFactor N) :
    f.toBase.mode = f.mode := by cases f <;> rfl
/-- Mode index of a `FactorAtom N`. -/
@[expose] def FactorAtom.mode {N : Type*} : FactorAtom N → N
  | .pos k => k | .subFromId k => k | .transposePos k => k | .transposeSubFromId k => k
  | .traceSubOne k => k | .traceTransposeSubOne k => k
/-- Whether a `FactorAtom N` is a scalar trace-minus-one constraint. -/
@[expose] def FactorAtom.isScalar {N : Type*} : FactorAtom N → Bool
  | .pos _ => false | .subFromId _ => false | .transposePos _ => false
  | .transposeSubFromId _ => false | .traceSubOne _ => true | .traceTransposeSubOne _ => true

/-- Hermitian transpose of a `Matrix.HermFrobenius`. -/
noncomputable def hermTranspose {n : Type*} (X : Matrix.HermFrobenius n) :
    Matrix.HermFrobenius n :=
  Matrix.HermFrobenius.ofIsHermitian X.toMatrix.transpose X.isHermitian_toMatrix.transpose

@[simp, grind =] lemma toMatrix_hermTranspose {n : Type*} (X : Matrix.HermFrobenius n) :
    (hermTranspose X).toMatrix = X.toMatrix.transpose := by rfl

/-- Canonical equivalence transporting `TensorIdx d₁` to `TensorIdx d₂` along `n₁ = n₂`. -/
def tensorIdxCongr {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (hn : n₁ = n₂) (hd : ∀ i : Fin n₁, d₁ i = d₂ (i.cast hn)) :
    TensorIdx d₁ ≃ TensorIdx d₂ where
  toFun σ j := Fin.cast (hd (j.cast hn.symm) ▸ by simp) (σ (j.cast hn.symm))
  invFun τ i := Fin.cast (hd i).symm (τ (i.cast hn))
  left_inv σ := funext fun i ↦ by subst hn; simp
  right_inv τ := funext fun j ↦ by subst hn; simp

@[simp, grind =] lemma tensorIdxCongr_apply {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (hn : n₁ = n₂) (hd : ∀ i : Fin n₁, d₁ i = d₂ (i.cast hn)) (σ : TensorIdx d₁) (j : Fin n₂) :
    tensorIdxCongr hn hd σ j =
      Fin.cast (hd (j.cast hn.symm) ▸ by simp) (σ (j.cast hn.symm)) := by rfl

@[simp, grind =] lemma tensorIdxCongr_symm_apply {n₁ n₂ : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (hn : n₁ = n₂) (hd : ∀ i : Fin n₁, d₁ i = d₂ (i.cast hn)) (τ : TensorIdx d₂) (i : Fin n₁) :
    (tensorIdxCongr hn hd).symm τ i = Fin.cast (hd i).symm (τ (i.cast hn)) := by rfl

/-- Evaluate a single `BaseFactor N` to a Hermitian matrix on its mode. -/
@[expose] noncomputable def BaseFactor.eval {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    (f : BaseFactor N) → Matrix.HermFrobenius (Fin (d f.mode))
  | .var k => Z k | .id k => hermIdMat (d k)

/-- Dimension vector of a base word `s : List (BaseFactor N)`. -/
abbrev baseWordDims {N : Type*} (d : N → ℕ) (s : List (BaseFactor N)) : Fin s.length → ℕ :=
  fun i ↦ d (s[i]).mode

/-- Evaluate a base tensor monomial `s : List (BaseFactor N)` as `∏_i f_i`. -/
noncomputable def evalBaseWord {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (s : List (BaseFactor N)) :
    HermTensorSpace (baseWordDims d s) :=
  Matrix.HermFrobenius.ofIsHermitian
    (Matrix.piKronecker fun i : Fin s.length ↦ (s[i].eval d Z).toMatrix)
    (Matrix.IsHermitian.piKronecker fun i ↦ (s[i].eval d Z).isHermitian_toMatrix)

lemma evalBaseWord_def {N : Type*} (d : N → ℕ) (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k)))
    (s : List (BaseFactor N)) :
    (evalBaseWord d Z s).toMatrix =
      Matrix.piKronecker fun i : Fin s.length ↦ (s[i].eval d Z).toMatrix := by rfl

@[simp, grind =] lemma toMatrix_evalBaseWord_apply {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (s : List (BaseFactor N))
    (σ τ : TensorIdx (baseWordDims d s)) :
    (evalBaseWord d Z s).toMatrix σ τ =
      ∏ i : Fin s.length, (s[i].eval d Z).toMatrix (σ i) (τ i) := by
  simp [evalBaseWord_def]

/-- Untraced sublist of `w : List (ExtFactor N)`. -/
@[expose] def extUntraced {N : Type*} (w : List (ExtFactor N)) : List (ExtFactor N) :=
  w.filter fun f ↦ !f.isTrace

/-- Dimension vector of the untraced factors of `w : List (ExtFactor N)`. -/
abbrev extWordDims {N : Type*} (d : N → ℕ) (w : List (ExtFactor N)) :
    Fin (extUntraced w).length → ℕ :=
  fun i ↦ d ((extUntraced w)[i]).mode

/-- Scalar trace product of `w : List (ExtFactor N)`. -/
noncomputable def extWordScalar {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (w : List (ExtFactor N)) : ℝ :=
  ((w.filter fun f ↦ f.isTrace).map fun f ↦ (Z f.mode).toMatrix.trace.re).prod

lemma extWordScalar_nil {N : Type*} (d : N → ℕ) (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    extWordScalar d Z [] = 1 := by simp [extWordScalar]

lemma extWordScalar_cons_false {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) {f : ExtFactor N}
    (w : List (ExtFactor N)) (hf : f.isTrace = false) :
    extWordScalar d Z (f :: w) = extWordScalar d Z w := by
  simp [extWordScalar, hf]

lemma extWordScalar_cons_true {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) {f : ExtFactor N}
    (w : List (ExtFactor N)) (hf : f.isTrace = true) :
    extWordScalar d Z (f :: w) = (Z f.mode).toMatrix.trace.re * extWordScalar d Z w := by
  simp [extWordScalar, hf]

/-- Evaluate an `ExtFactor N` to its matrix factor (`Z_k`, `Z_k^⊤`, or `I_k`). -/
@[expose] noncomputable def ExtFactor.matrixEval {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    (f : ExtFactor N) → Matrix.HermFrobenius (Fin (d f.mode))
  | .var k => Z k | .transpose k => hermTranspose (Z k) | .id k => hermIdMat (d k)
  | .traceVar k => Z k | .traceTranspose k => hermTranspose (Z k)

/-- Evaluate an extended tensor monomial `w : List (ExtFactor N)` in
`HermTensorSpace (extWordDims d w)`. -/
noncomputable def evalExtWord {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (w : List (ExtFactor N)) :
    HermTensorSpace (extWordDims d w) :=
  extWordScalar d Z w • Matrix.HermFrobenius.ofIsHermitian
    (Matrix.piKronecker fun i : Fin (extUntraced w).length ↦
      ((extUntraced w)[i].matrixEval d Z).toMatrix)
    (Matrix.IsHermitian.piKronecker fun i ↦
      ((extUntraced w)[i].matrixEval d Z).isHermitian_toMatrix)

lemma evalExtWord_def {N : Type*} (d : N → ℕ) (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k)))
    (w : List (ExtFactor N)) :
    (evalExtWord d Z w).toMatrix = extWordScalar d Z w •
      Matrix.piKronecker fun i : Fin (extUntraced w).length ↦
        ((extUntraced w)[i].matrixEval d Z).toMatrix := by rfl

/-- Trace-symbol positions in `w : List (ExtFactor N)`. -/
@[expose] def extTraceSet {N : Type*} (w : List (ExtFactor N)) : Finset (Fin w.length) :=
  Finset.univ.filter fun i ↦ (w[i]).isTrace = true

@[simp, grind =] lemma mem_extTraceSet_iff {N : Type*} (w : List (ExtFactor N))
    (i : Fin w.length) : i ∈ extTraceSet w ↔ (w[i]).isTrace = true := by
  simp [extTraceSet]

/-- Transpose-symbol positions in `w : List (ExtFactor N)`. -/
@[expose] def extTransposeSet {N : Type*} (w : List (ExtFactor N)) : Finset (Fin w.length) :=
  Finset.univ.filter fun i ↦ (w[i]).isTranspose = true

@[simp, grind =] lemma mem_extTransposeSet_iff {N : Type*} (w : List (ExtFactor N))
    (i : Fin w.length) : i ∈ extTransposeSet w ↔ (w[i]).isTranspose = true := by
  simp [extTransposeSet]

private lemma list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i] = l₂[i] := by
  subst h; rfl

private lemma hermEval_congr {N α : Type*} {d : N → ℕ} (mode : α → N)
    (F : (x : α) → Matrix.HermFrobenius (Fin (d (mode x))))
    {x y : α} (hxy : x = y) {a b : Fin (d (mode x))} {a' b' : Fin (d (mode y))}
    (ha : a.1 = a'.1) (hb : b.1 = b'.1) :
    (F x).toMatrix a b = (F y).toMatrix a' b' := by
  subst hxy; rw [Fin.ext ha, Fin.ext hb]

lemma extUntraced_cons_true {N : Type*} {f : ExtFactor N} (tl : List (ExtFactor N))
    (hf : f.isTrace = true) : extUntraced (f :: tl) = extUntraced tl := by
  simp only [extUntraced, List.filter_cons, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

lemma extUntraced_cons_false {N : Type*} {f : ExtFactor N} (tl : List (ExtFactor N))
    (hf : f.isTrace = false) : extUntraced (f :: tl) = f :: extUntraced tl := by
  simp only [extUntraced, List.filter_cons, hf, Bool.not_false, ↓reduceIte]

private def untracedEquiv {N : Type*} : (w : List (ExtFactor N)) →
    {i : Fin w.length // (w[i]).isTrace = false} ≃ Fin (extUntraced w).length
  | [] => @Equiv.equivOfIsEmpty _ _ ⟨fun i ↦ i.1.elim0⟩ ⟨fun j ↦ j.elim0⟩
  | f :: tl =>
    let ih := untracedEquiv tl
    if hf : f.isTrace = true then
      have hfil : extUntraced (f :: tl) = extUntraced tl := extUntraced_cons_true tl hf
      have hlen : (extUntraced (f :: tl)).length = (extUntraced tl).length :=
        congrArg List.length hfil
      let e₁ : {i : Fin (tl.length + 1) // ((f :: tl)[i]).isTrace = false} ≃
          {i : Fin tl.length // (tl[i]).isTrace = false} :=
        { toFun i :=
            have h0 : i.1 ≠ 0 := fun h ↦ by have := i.2; simp [h, hf] at this
            ⟨i.1.pred h0, by have := i.2; rw [← Fin.succ_pred i.1 h0] at this; exact this⟩
          invFun k := ⟨k.1.succ, k.2⟩
          left_inv i := Subtype.ext (Fin.succ_pred i.1 fun h ↦ by
            have := i.2; simp [h, hf] at this)
          right_inv k := Subtype.ext (Fin.pred_succ k.1 (h := Fin.succ_ne_zero k.1)) }
      (e₁.trans ih).trans (Fin.castOrderIso hlen.symm).toEquiv
    else
      have hnf : f.isTrace = false := Bool.eq_false_iff.mpr hf
      have hfil : extUntraced (f :: tl) = f :: extUntraced tl := extUntraced_cons_false tl hnf
      have hlen : (extUntraced (f :: tl)).length = (extUntraced tl).length + 1 := by
        rw [hfil, List.length_cons]
      let e₁ : {i : Fin (tl.length + 1) // ((f :: tl)[i]).isTrace = false} ≃
          Fin ((extUntraced tl).length + 1) :=
        { toFun i := if h0 : i.1 = 0 then 0 else
            (ih ⟨i.1.pred h0, by
              have := i.2; rw [← Fin.succ_pred i.1 h0] at this; exact this⟩).succ
          invFun j := if h0 : j = 0 then ⟨0, hnf⟩ else
            let k := ih.symm (j.pred h0); ⟨k.1.succ, k.2⟩
          left_inv i := by
            by_cases h0 : i.1 = 0
            · ext; simp [h0]
            · ext; simp [h0, Fin.succ_pred]
          right_inv j := by
            by_cases h0 : j = 0
            · simp [h0]
            · dsimp only; simp only [h0, ↓reduceDIte, Fin.succ_ne_zero]
              have hsub : (⟨((ih.symm (j.pred h0)).1.succ).pred (Fin.succ_ne_zero _),
                  by simpa only [Fin.pred_succ] using (ih.symm (j.pred h0)).2⟩ :
                  {i : Fin tl.length // (tl[i]).isTrace = false}) =
                  ih.symm (j.pred h0) :=
                Subtype.ext (Fin.pred_succ _ (h := Fin.succ_ne_zero _))
              rw [hsub, Equiv.apply_symm_apply, Fin.succ_pred] }
      e₁.trans (Fin.castOrderIso hlen.symm).toEquiv

private lemma untracedEquiv_symm_getElem {N : Type*} :
    ∀ (w : List (ExtFactor N)) (j : Fin (extUntraced w).length),
      w[((untracedEquiv w).symm j).1] = (extUntraced w)[j]
  | [], j => j.elim0
  | f :: tl, j => by
    by_cases hf : f.isTrace = true
    · have hfil : extUntraced (f :: tl) = extUntraced tl := extUntraced_cons_true tl hf
      have hlen : (extUntraced (f :: tl)).length = (extUntraced tl).length :=
        congrArg List.length hfil
      have ih := untracedEquiv_symm_getElem tl (j.cast hlen)
      have heq : ((untracedEquiv (f :: tl)).symm j).1 =
          ((untracedEquiv tl).symm (j.cast hlen)).1.succ := by
        simp [untracedEquiv, hf]
      have h1 : (f :: tl)[((untracedEquiv (f :: tl)).symm j).1] =
          tl[((untracedEquiv tl).symm (j.cast hlen)).1] := by
        rw [congrArg (fun k : Fin (tl.length + 1) ↦ (f :: tl)[k]) heq]
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
      exact h1.trans (ih.trans (list_getElem_eq_of_eq hfil.symm j.1 (by omega) j.isLt))
    · have hnf : f.isTrace = false := Bool.eq_false_iff.mpr hf
      have hfil : extUntraced (f :: tl) = f :: extUntraced tl := extUntraced_cons_false tl hnf
      have hlen : (extUntraced (f :: tl)).length = (extUntraced tl).length + 1 := by
        rw [hfil, List.length_cons]
      have hrhs : (extUntraced (f :: tl))[j] =
          (f :: extUntraced tl)[j.1]'(by rw [← hfil]; exact j.isLt) :=
        list_getElem_eq_of_eq hfil j.1 j.isLt (by rw [← hfil]; exact j.isLt)
      rw [hrhs]
      by_cases h0 : j.cast hlen = 0
      · have hj0 : j.1 = 0 := congrArg Fin.val h0
        have hs0 : ((untracedEquiv (f :: tl)).symm j).1 = 0 := by
          simp [untracedEquiv, hf, h0]
        have h1 : (f :: tl)[((untracedEquiv (f :: tl)).symm j).1] = f :=
          congrArg (fun k : Fin (tl.length + 1) ↦ (f :: tl)[k]) hs0
        have h2 : (f :: extUntraced tl)[j.1]'(by rw [← hfil]; exact j.isLt) = f := by
          simp only [hj0, List.getElem_cons_zero]
        exact h1.trans h2.symm
      · have hs_succ : ((untracedEquiv (f :: tl)).symm j).1 =
            ((untracedEquiv tl).symm ((j.cast hlen).pred h0)).1.succ := by
          simp [untracedEquiv, hf, h0]
        have hjv : ((j.cast hlen).pred h0).1 + 1 = j.1 := by
          simpa only [Fin.val_succ, Fin.val_cast] using
            congrArg Fin.val (Fin.succ_pred (j.cast hlen) h0)
        have h1 : (f :: tl)[((untracedEquiv (f :: tl)).symm j).1] =
            tl[((untracedEquiv tl).symm ((j.cast hlen).pred h0)).1] := by
          rw [congrArg (fun k : Fin (tl.length + 1) ↦ (f :: tl)[k]) hs_succ]
          simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
        have h2 : (extUntraced tl)[(j.cast hlen).pred h0] =
            (f :: extUntraced tl)[j.1]'(by rw [← hfil]; exact j.isLt) := by
          simp only [Fin.getElem_fin, ← hjv, List.getElem_cons_succ]
        exact h1.trans ((untracedEquiv_symm_getElem tl ((j.cast hlen).pred h0)).trans h2)

private def untracedPosEquiv {N : Type*} (w : List (ExtFactor N)) :
    ↥((extTraceSet w)ᶜ : Finset (Fin w.length)) ≃ Fin (extUntraced w).length where
  toFun i := untracedEquiv w ⟨i.1, Bool.eq_false_iff.mpr fun ht ↦
    Finset.mem_compl.mp i.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
  invFun j := ⟨((untracedEquiv w).symm j).1,
    Finset.mem_compl.mpr (by
      have hnt := ((untracedEquiv w).symm j).2
      simp only [extTraceSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hnt]; decide)⟩
  left_inv i := Subtype.ext <| by simp
  right_inv j := (untracedEquiv w).right_inv j

private lemma untracedPosEquiv_symm_val {N : Type*} (w : List (ExtFactor N))
    (j : Fin (extUntraced w).length) :
    ((untracedPosEquiv w).symm j).1 = ((untracedEquiv w).symm j).1 := rfl

private lemma untracedRec_at_pos {N : Type*} (w : List (ExtFactor N))
    (i : ↥((extTraceSet w)ᶜ : Finset (Fin w.length))) :
    w[i.1] = (extUntraced w)[untracedPosEquiv w i] := by
  have h1 := untracedEquiv_symm_getElem w (untracedPosEquiv w i)
  have h2 : (untracedEquiv w).symm (untracedPosEquiv w i) =
      ⟨i.1, by simpa [extTraceSet] using Finset.mem_compl.mp i.2⟩ :=
    (untracedEquiv w).left_inv _
  have h3 := congrArg (fun k : {i : Fin w.length // (w[i]).isTrace = false} ↦ w[k.1]) h2
  exact h3.symm.trans h1

/-- Equivalence identifying untraced positions `(extTraceSet w)ᶜ` with
`TensorIdx (extWordDims d w)`. -/
def untracedTensorEquiv {N : Type*} (d : N → ℕ) (w : List (ExtFactor N)) :
    (∀ i : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)), Fin (d (w[i.1]).mode)) ≃
      TensorIdx (extWordDims d w) where
  toFun σ j :=
    Fin.cast (by simp [extWordDims, ← untracedEquiv_symm_getElem w j, untracedPosEquiv_symm_val])
      (σ ((untracedPosEquiv w).symm j))
  invFun τ i := Fin.cast (by simp [extWordDims, ← untracedRec_at_pos w i])
    (τ (untracedPosEquiv w i))
  left_inv σ := funext fun i ↦ Fin.ext ((Fin.val_cast _ _).trans
    (congrArg (fun k : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)) ↦ (σ k).1)
      ((untracedPosEquiv w).left_inv i)))
  right_inv τ := funext fun j ↦ Fin.ext ((Fin.val_cast _ _).trans ((Fin.val_cast _ _).trans
    (congrArg (fun k : Fin (extUntraced w).length ↦ (τ k).1)
      ((untracedPosEquiv w).right_inv j))))

theorem extUntraced_eq_self {N : Type*} {w : List (ExtFactor N)}
    (hw : ∀ f ∈ w, f.isTrace = false) : extUntraced w = w := by
  rw [extUntraced, List.filter_eq_self]; intro f hf; simp [hw f hf]

theorem extUntraced_append_of_forall {N : Type*} {u t : List (ExtFactor N)}
    (hu : ∀ f ∈ u, f.isTrace = false) (ht : ∀ f ∈ t, f.isTrace = true) :
    extUntraced (u ++ t) = u := by
  have hnil : t.filter (fun f ↦ !f.isTrace) = [] := by
    rw [List.filter_eq_nil_iff]; intro f hf; simp [ht f hf]
  rw [extUntraced, List.filter_append, ← extUntraced, extUntraced_eq_self hu, hnil,
    List.append_nil]

private lemma untracedEquiv_val_of_prefix {N : Type*} :
    ∀ (w : List (ExtFactor N)) (i : {i : Fin w.length // (w[i]).isTrace = false})
      (_hprefix : ∀ (j : ℕ) (hj : j < i.1.1), (w[j]'(by omega)).isTrace = false),
      (untracedEquiv w i).1 = i.1.1
  | [], i, _ => i.1.elim0
  | f :: tl, ⟨i_val, hi2⟩, hprefix => by
    rcases Fin.eq_zero_or_eq_succ i_val with rfl | ⟨j, rfl⟩
    · have hf : ¬ (f.isTrace = true) := by
        have hnf : f.isTrace = false := by simpa using hi2
        simp [hnf]
      simp [untracedEquiv, hf]
    · have hnf : f.isTrace = false := by simpa using hprefix 0 (Nat.succ_pos j.1)
      have hf : ¬ (f.isTrace = true) := by simp [hnf]
      have hjnt : (tl[j]).isTrace = false := by simpa using hi2
      have ih := untracedEquiv_val_of_prefix tl ⟨j, hjnt⟩ fun k hk ↦ by
        simpa using hprefix (k + 1) (Nat.succ_lt_succ hk)
      simp [untracedEquiv, hf, ih]

theorem lt_length_extUntraced_of_prefix {N : Type*} (w : List (ExtFactor N))
    (i : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)))
    (hprefix : ∀ (j : ℕ) (hj : j < i.1.1), (w[j]'(by omega)).isTrace = false) :
    i.1.1 < (extUntraced w).length := by
  have hnt : (w[i.1]).isTrace = false := by
    simpa [mem_extTraceSet_iff] using Finset.mem_compl.mp i.2
  rw [← untracedEquiv_val_of_prefix w ⟨i.1, hnt⟩ hprefix]
  exact (untracedEquiv w ⟨i.1, hnt⟩).isLt

theorem untracedTensorEquiv_symm_apply_val {N : Type*} (d : N → ℕ)
    (w : List (ExtFactor N)) (τ : TensorIdx (extWordDims d w))
    (i : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)))
    (hlt : i.1.1 < (extUntraced w).length)
    (hprefix : ∀ (j : ℕ) (hj : j < i.1.1), (w[j]'(by omega)).isTrace = false) :
    ((untracedTensorEquiv d w).symm τ i).1 = (τ ⟨i.1.1, hlt⟩).1 := by
  have hnt : (w[i.1]).isTrace = false := by
    simpa [mem_extTraceSet_iff] using Finset.mem_compl.mp i.2
  have hpos : untracedPosEquiv w i = ⟨i.1.1, hlt⟩ :=
    Fin.ext (untracedEquiv_val_of_prefix w ⟨i.1, hnt⟩ hprefix)
  simp only [untracedTensorEquiv, Equiv.coe_fn_symm_mk, Fin.val_cast]
  exact congrArg (fun k : Fin (extUntraced w).length ↦ (τ k).1) hpos

private lemma hermTrace_re_eq_trace {n : Type*} [Fintype n] (X : Matrix.HermFrobenius n) :
    ((X.toMatrix.trace.re : ℝ) : ℂ) = X.toMatrix.trace := by
  have him : X.toMatrix.trace.im = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have h := congrArg Complex.im (congrFun (congrFun X.isHermitian_toMatrix.eq i) i)
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h; linarith
  exact Complex.ext rfl him.symm

private lemma prod_extTraceSet_eq_scalar {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    ∀ w : List (ExtFactor N),
      (∏ i ∈ extTraceSet w,
        (if i ∈ extTransposeSet w then ((w[i].toBase.eval d Z).toMatrix).transpose
          else (w[i].toBase.eval d Z).toMatrix).trace) = (extWordScalar d Z w : ℂ)
  | [] => by simp [extTraceSet, extWordScalar]
  | f :: tl => by
    have htr (g : ExtFactor N) (hg : g.isTrace = true) :
        (if g.isTranspose = true then ((g.toBase.eval d Z).toMatrix).transpose
          else (g.toBase.eval d Z).toMatrix).trace = ((Z g.mode).toMatrix.trace.re : ℂ) := by
      cases g with
      | var _ | transpose _ | id _ => simp [ExtFactor.isTrace] at hg
      | traceVar k => exact (hermTrace_re_eq_trace (Z k)).symm
      | traceTranspose k =>
        exact (Matrix.trace_transpose (Z k).toMatrix).trans (hermTrace_re_eq_trace (Z k)).symm
    have hsplit : extTraceSet (f :: tl) = (if f.isTrace = true then {0} else ∅) ∪
        (extTraceSet tl).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · by_cases hf : f.isTrace = true <;> simp [hf, extTraceSet]
      · by_cases hf : f.isTrace = true <;> simp [hf, extTraceSet]
    rw [hsplit, Finset.prod_union (by split_ifs <;> simp [Finset.disjoint_left]), Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk]
    have htl : (∏ x ∈ extTraceSet tl,
        (if x.succ ∈ extTransposeSet (f :: tl) then
            (((f :: tl)[x.succ]).toBase.eval d Z).toMatrix.transpose
          else (((f :: tl)[x.succ]).toBase.eval d Z).toMatrix).trace) =
        ∏ x ∈ extTraceSet tl,
          (if x ∈ extTransposeSet tl then ((tl[x]).toBase.eval d Z).toMatrix.transpose
            else ((tl[x]).toBase.eval d Z).toMatrix).trace :=
      Finset.prod_congr rfl fun x _ ↦ by simp [extTransposeSet]
    rw [htl, prod_extTraceSet_eq_scalar d Z tl]
    have h0 : (0 : Fin (tl.length + 1)) ∈ extTransposeSet (f :: tl) ↔ f.isTranspose = true := by
      simp [extTransposeSet]
    by_cases hf : f.isTrace = true
    · simp only [hf, ↓reduceIte, Finset.prod_singleton, extWordScalar, List.filter_cons,
        List.map_cons, List.prod_cons, Complex.ofReal_mul, h0]
      congr 1; exact htr f hf
    · simp [hf, extWordScalar]

private lemma extFactor_toBase_matrix_eq_matrixEval {N : Type*} {d : N → ℕ}
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k)))
    {x y : ExtFactor N} (hx : x.isTrace = false) (hxy : x = y)
    {a₁ b₁ : Fin (d x.mode)} {a₂ b₂ : Fin (d y.mode)}
    (ha : a₁.1 = a₂.1) (hb : b₁.1 = b₂.1) :
    (if x.isTranspose = true then
        ((x.toBase.eval d Z).toMatrix.submatrix
          (Fin.cast (congrArg d x.mode_toBase.symm))
          (Fin.cast (congrArg d x.mode_toBase.symm))).transpose
      else (x.toBase.eval d Z).toMatrix.submatrix
          (Fin.cast (congrArg d x.mode_toBase.symm))
          (Fin.cast (congrArg d x.mode_toBase.symm))) a₁ b₁ =
      (y.matrixEval d Z).toMatrix a₂ b₂ := by
  subst hxy
  cases x with
  | var k =>
    exact congrArg₂ (Z k).toMatrix
      (Fin.ext ((Fin.val_cast _ _).trans ha)) (Fin.ext ((Fin.val_cast _ _).trans hb))
  | id k =>
    exact congrArg₂ (hermIdMat (d k)).toMatrix
      (Fin.ext ((Fin.val_cast _ _).trans ha)) (Fin.ext ((Fin.val_cast _ _).trans hb))
  | transpose k =>
    exact congrArg₂ (Z k).toMatrix
      (Fin.ext ((Fin.val_cast _ _).trans hb)) (Fin.ext ((Fin.val_cast _ _).trans ha))
  | traceVar _ | traceTranspose _ => cases hx

/-- Constructive Theorem `thm.rewrite` (`L1146-1149`): every extended tensor monomial
`evalExtWord d Z w` equals `tr_{S_A}(Tr_{S_B}(evalBaseWord d Z (w.map toBase)))`. -/
theorem evalExtWord_eq_partialTrace_partialTranspose {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (w : List (ExtFactor N)) :
    evalExtWord d Z w =
      hermCongr (untracedTensorEquiv d w)
        (hermPartialTraceSubset (extTraceSet w)
          (hermPartialTransposeSubset (extTransposeSet w)
            (hermCongr (tensorIdxCongr (List.length_map ExtFactor.toBase)
                (d₂ := fun i : Fin w.length ↦ d (w[i]).mode) fun i ↦ by simp [baseWordDims])
              (evalBaseWord d Z (w.map ExtFactor.toBase))))) := by
  ext σ τ
  let M : ∀ i : Fin w.length, Matrix (Fin (d (w[i]).mode)) (Fin (d (w[i]).mode)) ℂ :=
    fun i ↦ ((w[i]).toBase.eval d Z).toMatrix.submatrix
      (Fin.cast (congrArg d (w[i]).mode_toBase.symm))
      (Fin.cast (congrArg d (w[i]).mode_toBase.symm))
  have hbase : (hermCongr (tensorIdxCongr (List.length_map ExtFactor.toBase)
        (d₂ := fun i : Fin w.length ↦ d (w[i]).mode) fun i ↦ by simp [baseWordDims])
      (evalBaseWord d Z (w.map ExtFactor.toBase))).toMatrix = Matrix.piKronecker M := by
    ext α β; simp only [toMatrix_hermCongr_apply, toMatrix_evalBaseWord_apply,
      Matrix.piKronecker_apply, M, Matrix.submatrix_apply]
    rw [← Equiv.prod_comp (Fin.castOrderIso (List.length_map ExtFactor.toBase)).toEquiv]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hget : (w.map ExtFactor.toBase)[(Fin.castOrderIso
        (List.length_map ExtFactor.toBase)).toEquiv i] = w[i].toBase := by
      simp [Fin.castOrderIso_apply, List.getElem_map]
    refine hermEval_congr BaseFactor.mode (BaseFactor.eval d Z) hget ?_ ?_
    · simp only [tensorIdxCongr_symm_apply]; exact congrArg (fun k ↦ (α k).1) (Fin.ext rfl)
    · simp only [tensorIdxCongr_symm_apply]; exact congrArg (fun k ↦ (β k).1) (Fin.ext rfl)
  have hM_tr : (∏ i ∈ extTraceSet w,
      (if i ∈ extTransposeSet w then (M i).transpose else M i).trace) =
      (extWordScalar d Z w : ℂ) := by
    rw [← prod_extTraceSet_eq_scalar d Z w]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    let e := (Fin.castOrderIso (congrArg d (w[i]).mode_toBase.symm)).toEquiv
    have htr_sub (X : Matrix (Fin (d (w[i]).toBase.mode)) (Fin (d (w[i]).toBase.mode)) ℂ) :
        (X.submatrix (Fin.cast (congrArg d (w[i]).mode_toBase.symm))
          (Fin.cast (congrArg d (w[i]).mode_toBase.symm))).trace = X.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e fun k ↦ X k k
    by_cases hi : i ∈ extTransposeSet w
    · simp only [hi, ↓reduceIte, M, Matrix.trace_transpose, htr_sub]
    · simp only [hi, ↓reduceIte, M, htr_sub]
  simp only [toMatrix_hermCongr_apply, Matrix.smul_apply, evalExtWord_def, Complex.real_smul]
  erw [toMatrix_hermPartialTraceSubset, toMatrix_hermPartialTransposeSubset, hbase,
    partialTransposeSubset_piKronecker, partialTraceSubset_piKronecker, Matrix.smul_apply,
    smul_eq_mul, hM_tr]
  congr 1; simp only [Matrix.piKronecker_apply]; rw [← Equiv.prod_comp (untracedPosEquiv w)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hnt : (w[i.1]).isTrace = false := by simpa [extTraceSet] using Finset.mem_compl.mp i.2
  have hnm := untracedRec_at_pos w i
  have htr : (i.1 ∈ extTransposeSet w) = ((w[i.1]).isTranspose = true) := by
    simp [extTransposeSet]
  have hsi : (((untracedTensorEquiv d w).symm σ i) : ℕ) = (σ (untracedPosEquiv w i)).1 := by
    simp [untracedTensorEquiv]
  have hti : (((untracedTensorEquiv d w).symm τ i) : ℕ) = (τ (untracedPosEquiv w i)).1 := by
    simp [untracedTensorEquiv]
  simpa only [M, htr] using
    (extFactor_toBase_matrix_eq_matrixEval Z hnt hnm hsi hti).symm

/-- Existential Theorem `thm.rewrite` (`L1146-1149`): every monomial in `ExtFactor N` rewrites
as `tr_{S_A}(Tr_{S_B}(S))` for some `S` over `BaseFactor N`. -/
theorem thm_rewrite {N : Type*} (d : N → ℕ) (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k)))
    (w : List (ExtFactor N)) :
    ∃ (s : List (BaseFactor N)) (S_A : Finset (Fin s.length)) (S_B : Finset (Fin s.length))
      (e : (∀ i : ↥(S_Aᶜ : Finset (Fin s.length)), Fin (d (s[i.1]).mode)) ≃
        TensorIdx (extWordDims d w)),
      evalExtWord d Z w =
        hermCongr e
          (hermPartialTraceSubset S_A (hermPartialTransposeSubset S_B (evalBaseWord d Z s))) := by
  let s := w.map ExtFactor.toBase; let hs : w.length = s.length := (List.length_map _).symm
  let eFin : Fin w.length ≃ Fin s.length := finCongr hs
  let S_A : Finset (Fin s.length) := (extTraceSet w).map eFin.toEmbedding
  let S_B : Finset (Fin s.length) := (extTransposeSet w).map eFin.toEmbedding
  let e0 : (∀ i : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)), Fin (d (w[i.1]).mode)) ≃
      (∀ i : ↥(S_Aᶜ : Finset (Fin s.length)), Fin (d (s[i.1]).mode)) :=
    { toFun σ i := Fin.cast (by simp [s, eFin]) (σ ⟨eFin.symm i.1, Finset.mem_compl.mpr (by
        intro hm; exact Finset.mem_compl.mp i.2 (Finset.mem_map_equiv.mpr hm))⟩)
      invFun τ i := Fin.cast (by simp [s, eFin]) (τ ⟨eFin i.1, Finset.mem_compl.mpr (by
        intro hm; rw [Finset.mem_map_equiv, eFin.symm_apply_apply] at hm
        exact Finset.mem_compl.mp i.2 hm)⟩)
      left_inv σ := funext fun i ↦ Fin.ext ((Fin.val_cast _ _).trans
        (congrArg (fun p : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)) ↦ (σ p).1)
          (Subtype.ext (eFin.symm_apply_apply i.1))))
      right_inv τ := funext fun j ↦ Fin.ext ((Fin.val_cast _ _).trans
        (congrArg (fun p : ↥(S_Aᶜ : Finset (Fin s.length)) ↦ (τ p).1)
          (Subtype.ext (eFin.apply_symm_apply j.1)))) }
  refine ⟨s, S_A, S_B, e0.symm.trans (untracedTensorEquiv d w), ?_⟩
  rw [evalExtWord_eq_partialTrace_partialTranspose]; ext σ τ
  simp only [toMatrix_hermCongr_apply, Equiv.symm_trans_apply, e0, Equiv.symm_symm,
    Equiv.coe_fn_mk]
  erw [toMatrix_hermPartialTraceSubset_apply, toMatrix_hermPartialTraceSubset_apply]
  let ep : (∀ i : extTraceSet w, Fin (d (w[i.1]).mode)) ≃
      (∀ i : S_A, Fin (d (s[i.1]).mode)) :=
    { toFun p j := Fin.cast (by simp [s, eFin]) (p ⟨eFin.symm j.1, Finset.mem_map_equiv.mp j.2⟩)
      invFun q i := Fin.cast (by simp [s, eFin])
        (q ⟨eFin i.1, Finset.mem_map_equiv.mpr (by simp)⟩)
      left_inv p := funext fun i ↦ Fin.ext ((Fin.val_cast _ _).trans
        (congrArg (fun r : ↥(extTraceSet w) ↦ (p r).1)
          (Subtype.ext (eFin.symm_apply_apply i.1))))
      right_inv q := funext fun j ↦ Fin.ext ((Fin.val_cast _ _).trans
        (congrArg (fun r : ↥S_A ↦ (q r).1) (Subtype.ext (eFin.apply_symm_apply j.1)))) }
  rw [← Equiv.sum_comp ep]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  erw [toMatrix_hermPartialTransposeSubset_apply, toMatrix_hermPartialTransposeSubset_apply,
    toMatrix_hermCongr_apply]
  apply congrArg₂ (evalBaseWord d Z s).toMatrix <;> ext k <;>
    · rw [tensorIdxCongr_symm_apply, Fin.val_cast]
      have hk' : k.cast (List.length_map ExtFactor.toBase) ∈ extTraceSet w ↔
          eFin.symm k ∈ extTraceSet w :=
        iff_of_eq (congrArg (· ∈ extTraceSet w)
          (Fin.ext rfl : k.cast (List.length_map ExtFactor.toBase) = eFin.symm k))
      have htr' : k.cast (List.length_map ExtFactor.toBase) ∈ extTransposeSet w ↔
          k ∈ S_B :=
        (iff_of_eq (congrArg (· ∈ extTransposeSet w)
          (Fin.ext rfl : k.cast (List.length_map ExtFactor.toBase) = eFin.symm k))).trans
          Finset.mem_map_equiv.symm
      by_cases hk : eFin.symm k ∈ extTraceSet w
      · have hkS : k ∈ S_A := Finset.mem_map_equiv.mpr hk
        simp only [subsetSplitEquiv_symm_apply_mem _ _ (hk'.mpr hk),
          subsetSplitEquiv_symm_apply_mem _ _ hkS, ep, Equiv.coe_fn_mk]
        split_ifs <;>
          exact congrArg (fun r : ↥(extTraceSet w) ↦ (p r).1) (Subtype.ext (Fin.ext rfl))
      · have hkS : k ∉ S_A := fun hm ↦ hk (Finset.mem_map_equiv.mp hm)
        by_cases hB : k ∈ S_B
        · simp only [htr'.mpr hB, hB, ↓reduceIte,
            subsetSplitEquiv_symm_apply_not_mem _ _ (mt hk'.mp hk),
            subsetSplitEquiv_symm_apply_not_mem _ _ hkS, Fin.val_cast]
          apply congrArg (fun r : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)) ↦
            ((untracedTensorEquiv d w).symm _ r).1)
          exact Subtype.ext (Fin.ext rfl)
        · simp only [mt htr'.mp hB, hB, ↓reduceIte,
            subsetSplitEquiv_symm_apply_not_mem _ _ (mt hk'.mp hk),
            subsetSplitEquiv_symm_apply_not_mem _ _ hkS, Fin.val_cast]
          apply congrArg (fun r : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)) ↦
            ((untracedTensorEquiv d w).symm _ r).1)
          exact Subtype.ext (Fin.ext rfl)

/-- Satisfaction predicate for a factor constraint atom `a : FactorAtom N`. -/
@[expose] def FactorAtom.Satisfies {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) : FactorAtom N → Prop
  | .pos k => (Z k).toMatrix.PosSemidef
  | .subFromId k => (hermIdMat (d k) - Z k).toMatrix.PosSemidef
  | .transposePos k => (hermTranspose (Z k)).toMatrix.PosSemidef
  | .transposeSubFromId k => (hermIdMat (d k) - hermTranspose (Z k)).toMatrix.PosSemidef
  | .traceSubOne k => (Z k).toMatrix.trace = 1
  | .traceTransposeSubOne k => (hermTranspose (Z k)).toMatrix.trace = 1

/-- Every density matrix `Z k ∈ densitySet (Fin (d k))` satisfies all 6 `FactorAtom` constraints.
-/
theorem FactorAtom.satisfies_of_mem_densitySet {N : Type*} {d : N → ℕ}
    {Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))} {a : FactorAtom N}
    (ha : Z a.mode ∈ densitySet (Fin (d a.mode))) : a.Satisfies d Z := by
  cases a with
  | pos k => exact ha.1
  | subFromId k =>
    dsimp only [FactorAtom.mode] at ha
    simpa [FactorAtom.Satisfies, map_sub, toMatrix_hermIdMat] using
      (cond2_iff.mp (cond1_imp_cond2 (cond1_iff.mpr (mem_densitySet_iff.mp ha)))).2
  | transposePos k => exact ha.1.transpose
  | transposeSubFromId k =>
    dsimp only [FactorAtom.mode] at ha
    have h1Z := (cond2_iff.mp (cond1_imp_cond2 (cond1_iff.mpr (mem_densitySet_iff.mp ha)))).2
    simpa [FactorAtom.Satisfies, map_sub, toMatrix_hermIdMat, toMatrix_hermTranspose,
      Matrix.transpose_sub, Matrix.transpose_one] using h1Z.transpose
  | traceSubOne k => exact ha.2
  | traceTransposeSubOne k =>
    dsimp only [FactorAtom.Satisfies, FactorAtom.mode] at ha ⊢
    simp only [toMatrix_hermTranspose, Matrix.trace_transpose]; exact ha.2

/-- Non-scalar matrix atoms in `atoms : List (FactorAtom N)`. -/
@[expose] def atomMatrixList {N : Type*} (atoms : List (FactorAtom N)) : List (FactorAtom N) :=
  atoms.filter fun a ↦ !a.isScalar

/-- Dimension vector of `atomMatrixList atoms`. -/
abbrev atomDims {N : Type*} (d : N → ℕ) (atoms : List (FactorAtom N)) :
    Fin (atomMatrixList atoms).length → ℕ :=
  fun i ↦ d ((atomMatrixList atoms)[i]).mode

/-- Matrix evaluation of a `FactorAtom N`. -/
@[expose] noncomputable def FactorAtom.matrixEval {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    (a : FactorAtom N) → Matrix.HermFrobenius (Fin (d a.mode))
  | .pos k => Z k | .subFromId k => hermIdMat (d k) - Z k
  | .transposePos k => hermTranspose (Z k)
  | .transposeSubFromId k => hermIdMat (d k) - hermTranspose (Z k)
  | .traceSubOne k => Z k | .traceTransposeSubOne k => hermTranspose (Z k)

/-- Scalar evaluation of a `FactorAtom N` (`tr(Z_k) - 1` or `1` for matrix factors). -/
@[expose] noncomputable def FactorAtom.scalarEval {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) : FactorAtom N → ℝ
  | .traceSubOne k | .traceTransposeSubOne k => (Z k).toMatrix.trace.re - 1
  | _ => 1

/-- Step 1 tensor product `∏_{f ∈ atoms} f` in `HermTensorSpace (atomDims d atoms)`. -/
noncomputable def evalFactorAtoms {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (atoms : List (FactorAtom N)) :
    HermTensorSpace (atomDims d atoms) :=
  ((atoms.map (FactorAtom.scalarEval d Z)).prod) • Matrix.HermFrobenius.ofIsHermitian
    (Matrix.piKronecker fun i : Fin (atomMatrixList atoms).length ↦
      ((atomMatrixList atoms)[i].matrixEval d Z).toMatrix)
    (Matrix.IsHermitian.piKronecker fun i ↦
      ((atomMatrixList atoms)[i].matrixEval d Z).isHermitian_toMatrix)

lemma evalFactorAtoms_def {N : Type*} (d : N → ℕ) (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k)))
    (atoms : List (FactorAtom N)) :
    (evalFactorAtoms d Z atoms).toMatrix = ((atoms.map (FactorAtom.scalarEval d Z)).prod) •
      Matrix.piKronecker fun i : Fin (atomMatrixList atoms).length ↦
        ((atomMatrixList atoms)[i].matrixEval d Z).toMatrix := by rfl

private lemma FactorAtom.posSemidef_matrixEval_of_satisfies {N : Type*} {d : N → ℕ}
    {Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))} {a : FactorAtom N}
    (h : a.Satisfies d Z) (hn : a.isScalar = false) :
    (a.matrixEval d Z).toMatrix.PosSemidef := by
  cases a with
  | pos _ | subFromId _ | transposePos _ | transposeSubFromId _ => exact h
  | traceSubOne _ | traceTransposeSubOne _ => cases hn

/-- Step 1 soundness: `evalFactorAtoms d Z atoms` is PSD (and `0` if any atom is scalar). -/
theorem evalFactorAtoms_posSemidef_and_zero {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (atoms : List (FactorAtom N))
    (hsat : ∀ a ∈ atoms, a.Satisfies d Z) :
    (evalFactorAtoms d Z atoms).toMatrix.PosSemidef ∧
      ((∃ a ∈ atoms, a.isScalar = true) → evalFactorAtoms d Z atoms = 0) := by
  have hzero (a : FactorAtom N) (ha : a ∈ atoms) (hsc : a.isScalar = true) :
      a.scalarEval d Z = 0 := by
    have hs := hsat a ha; cases a with
    | traceSubOne k => have := congrArg Complex.re hs; simp [FactorAtom.scalarEval, this]
    | traceTransposeSubOne k =>
      have := congrArg Complex.re hs
      simp only [toMatrix_hermTranspose, Matrix.trace_transpose] at this
      simp [FactorAtom.scalarEval, this]
    | pos _ | subFromId _ | transposePos _ | transposeSubFromId _ =>
      simp [FactorAtom.isScalar] at hsc
  have hzero_all (h : ∃ a ∈ atoms, a.isScalar = true) : evalFactorAtoms d Z atoms = 0 := by
    rcases h with ⟨a, ha, hsc⟩
    rw [← Matrix.HermFrobenius.toMatrix_eq_zero_iff, evalFactorAtoms_def,
      List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, hzero a ha hsc⟩), zero_smul]
  refine ⟨?_, hzero_all⟩
  by_cases hsc : ∃ a ∈ atoms, a.isScalar = true
  · rw [hzero_all hsc]; simp [Matrix.PosSemidef.zero]
  · have hprod : (atoms.map (FactorAtom.scalarEval d Z)).prod = 1 :=
      List.prod_eq_one fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨a, ha, rfl⟩
        have hnot : a.isScalar = false := Bool.eq_false_iff.mpr fun h ↦ hsc ⟨a, ha, h⟩
        cases a <;> simp_all [FactorAtom.scalarEval, FactorAtom.isScalar]
    rw [evalFactorAtoms_def, hprod, one_smul]
    refine Matrix.PosSemidef.piKronecker fun i ↦ ?_
    have hi := List.mem_filter.mp (List.getElem_mem i.isLt)
    exact FactorAtom.posSemidef_matrixEval_of_satisfies (hsat _ hi.1)
      (by simpa [Bool.not_eq_true'] using hi.2)

section RLTAPISimp
variable {N : Type*}
@[simp] lemma BaseFactor.mode_var (k : N) : (BaseFactor.var k).mode = k := rfl
@[simp] lemma BaseFactor.mode_id (k : N) : (BaseFactor.id k).mode = k := rfl
@[simp] lemma ExtFactor.mode_var (k : N) : (ExtFactor.var k).mode = k := rfl
@[simp] lemma ExtFactor.mode_transpose (k : N) : (ExtFactor.transpose k).mode = k := rfl
@[simp] lemma ExtFactor.mode_id (k : N) : (ExtFactor.id k).mode = k := rfl
@[simp] lemma ExtFactor.mode_traceVar (k : N) : (ExtFactor.traceVar k).mode = k := rfl
@[simp] lemma ExtFactor.mode_traceTranspose (k : N) : (ExtFactor.traceTranspose k).mode = k := rfl
@[simp] lemma ExtFactor.isTrace_var (k : N) : (ExtFactor.var k).isTrace = false := rfl
@[simp] lemma ExtFactor.isTrace_transpose (k : N) : (ExtFactor.transpose k).isTrace = false := rfl
@[simp] lemma ExtFactor.isTrace_id (k : N) : (ExtFactor.id k).isTrace = false := rfl
@[simp] lemma ExtFactor.isTrace_traceVar (k : N) : (ExtFactor.traceVar k).isTrace = true := rfl
@[simp] lemma ExtFactor.isTrace_traceTranspose (k : N) :
    (ExtFactor.traceTranspose k).isTrace = true := rfl
@[simp] lemma ExtFactor.isTranspose_var (k : N) : (ExtFactor.var k).isTranspose = false := rfl
@[simp] lemma ExtFactor.isTranspose_transpose (k : N) :
    (ExtFactor.transpose k).isTranspose = true := rfl
@[simp] lemma ExtFactor.isTranspose_id (k : N) : (ExtFactor.id k).isTranspose = false := rfl
@[simp] lemma ExtFactor.isTranspose_traceVar (k : N) :
    (ExtFactor.traceVar k).isTranspose = false := rfl
@[simp] lemma ExtFactor.isTranspose_traceTranspose (k : N) :
    (ExtFactor.traceTranspose k).isTranspose = true := rfl
@[simp] lemma ExtFactor.toBase_var (k : N) : (ExtFactor.var k).toBase = .var k := rfl
@[simp] lemma ExtFactor.toBase_transpose (k : N) : (ExtFactor.transpose k).toBase = .var k := rfl
@[simp] lemma ExtFactor.toBase_id (k : N) : (ExtFactor.id k).toBase = .id k := rfl
@[simp] lemma ExtFactor.toBase_traceVar (k : N) : (ExtFactor.traceVar k).toBase = .var k := rfl
@[simp] lemma ExtFactor.toBase_traceTranspose (k : N) :
    (ExtFactor.traceTranspose k).toBase = .var k := rfl
@[simp] lemma FactorAtom.mode_pos (k : N) : (FactorAtom.pos k).mode = k := rfl
@[simp] lemma FactorAtom.mode_subFromId (k : N) : (FactorAtom.subFromId k).mode = k := rfl
@[simp] lemma FactorAtom.mode_transposePos (k : N) : (FactorAtom.transposePos k).mode = k := rfl
@[simp] lemma FactorAtom.mode_transposeSubFromId (k : N) :
    (FactorAtom.transposeSubFromId k).mode = k := rfl
@[simp] lemma FactorAtom.mode_traceSubOne (k : N) : (FactorAtom.traceSubOne k).mode = k := rfl
@[simp] lemma FactorAtom.mode_traceTransposeSubOne (k : N) :
    (FactorAtom.traceTransposeSubOne k).mode = k := rfl
@[simp] lemma FactorAtom.isScalar_pos (k : N) : (FactorAtom.pos k).isScalar = false := rfl
@[simp] lemma FactorAtom.isScalar_subFromId (k : N) :
    (FactorAtom.subFromId k).isScalar = false := rfl
@[simp] lemma FactorAtom.isScalar_transposePos (k : N) :
    (FactorAtom.transposePos k).isScalar = false := rfl
@[simp] lemma FactorAtom.isScalar_transposeSubFromId (k : N) :
    (FactorAtom.transposeSubFromId k).isScalar = false := rfl
@[simp] lemma FactorAtom.isScalar_traceSubOne (k : N) :
    (FactorAtom.traceSubOne k).isScalar = true := rfl
@[simp] lemma FactorAtom.isScalar_traceTransposeSubOne (k : N) :
    (FactorAtom.traceTransposeSubOne k).isScalar = true := rfl
lemma extUntraced_def (w : List (ExtFactor N)) : extUntraced w = w.filter fun f ↦ !f.isTrace := rfl
@[simp] lemma extUntraced_nil : extUntraced ([] : List (ExtFactor N)) = [] := rfl
lemma atomMatrixList_def (atoms : List (FactorAtom N)) :
    atomMatrixList atoms = atoms.filter fun a ↦ !a.isScalar := rfl
@[simp] lemma atomMatrixList_nil : atomMatrixList ([] : List (FactorAtom N)) = [] := rfl
variable (d : N → ℕ) (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k)))
lemma BaseFactor.eval_var (k : N) : (BaseFactor.var k).eval d Z = Z k := rfl
lemma BaseFactor.eval_id (k : N) : (BaseFactor.id k).eval d Z = hermIdMat (d k) := rfl
lemma baseWordDims_apply (s : List (BaseFactor N)) (i : Fin s.length) :
    baseWordDims d s i = d (s[i]).mode := rfl
lemma extWordScalar_def (w : List (ExtFactor N)) :
    extWordScalar d Z w = ((w.filter fun f ↦ f.isTrace).map fun f ↦
      (Z f.mode).toMatrix.trace.re).prod := by rfl
lemma ExtFactor.matrixEval_var (k : N) : (ExtFactor.var k).matrixEval d Z = Z k := rfl
lemma ExtFactor.matrixEval_transpose (k : N) :
    (ExtFactor.transpose k).matrixEval d Z = hermTranspose (Z k) := rfl
lemma ExtFactor.matrixEval_id (k : N) : (ExtFactor.id k).matrixEval d Z = hermIdMat (d k) := rfl
lemma atomDims_apply (atoms : List (FactorAtom N)) (i : Fin (atomMatrixList atoms).length) :
    atomDims d atoms i = d ((atomMatrixList atoms)[i]).mode := rfl
lemma FactorAtom.matrixEval_pos (k : N) : (FactorAtom.pos k).matrixEval d Z = Z k := rfl
lemma FactorAtom.matrixEval_subFromId (k : N) :
    (FactorAtom.subFromId k).matrixEval d Z = hermIdMat (d k) - Z k := rfl
lemma FactorAtom.matrixEval_transposePos (k : N) :
    (FactorAtom.transposePos k).matrixEval d Z = hermTranspose (Z k) := rfl
lemma FactorAtom.matrixEval_transposeSubFromId (k : N) :
    (FactorAtom.transposeSubFromId k).matrixEval d Z = hermIdMat (d k) - hermTranspose (Z k) := rfl
@[simp] lemma FactorAtom.scalarEval_pos (k : N) : (FactorAtom.pos k).scalarEval d Z = 1 := rfl
@[simp] lemma FactorAtom.scalarEval_subFromId (k : N) :
    (FactorAtom.subFromId k).scalarEval d Z = 1 := rfl
@[simp] lemma FactorAtom.scalarEval_transposePos (k : N) :
    (FactorAtom.transposePos k).scalarEval d Z = 1 := rfl
@[simp] lemma FactorAtom.scalarEval_transposeSubFromId (k : N) :
    (FactorAtom.transposeSubFromId k).scalarEval d Z = 1 := rfl
@[simp] lemma FactorAtom.scalarEval_traceSubOne (k : N) :
    (FactorAtom.traceSubOne k).scalarEval d Z = (Z k).toMatrix.trace.re - 1 := rfl
@[simp] lemma FactorAtom.scalarEval_traceTransposeSubOne (k : N) :
    (FactorAtom.traceTransposeSubOne k).scalarEval d Z = (Z k).toMatrix.trace.re - 1 := rfl
end RLTAPISimp

attribute [nolint defsWithUnderscore]
  hermIdMat tensorMcCormickValid subsetSplitEquiv partialTraceSubset hermPartialTraceSubset
  partialTransposeSubset hermPartialTransposeSubset verbatimDoubleSumL1131 BaseFactor.mode
  ExtFactor.mode ExtFactor.isTrace ExtFactor.isTranspose ExtFactor.toBase FactorAtom.mode
  FactorAtom.isScalar hermTranspose tensorIdxCongr BaseFactor.eval baseWordDims evalBaseWord
  extUntraced extWordDims extWordScalar ExtFactor.matrixEval evalExtWord extTraceSet
  extTransposeSet untracedTensorEquiv FactorAtom.Satisfies atomMatrixList atomDims
  FactorAtom.matrixEval FactorAtom.scalarEval evalFactorAtoms

end Papers.arxiv_2511_05258
