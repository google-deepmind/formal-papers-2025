module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Vladislav Trifonov,
   Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets, "Deep Learning for Subspace
   Regression", arXiv:2509.23249 (v4), https://arxiv.org/abs/2509.23249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23249.GeodesicEmbedding

import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import Papers.arxiv_2509_23249.LossFunctions

/-!
# Grassmann Geodesic Dimension-Embedding Lemma (Lemma 1)

This module proves Lemma 1 (`lemma1_geodesic_embedding`, `subreg.tex:429-473`) for ALL ambient
and target dimensions `k₁ < k₂ ≤ n`: any horizontal SVD Grassmann geodesic `A(t)` in
`Gr(k₁, n)` embeds isometrically into a horizontal SVD Grassmann geodesic `B(t)` in `Gr(k₂, n)`
satisfying `S(A t) ≤ S(B t)`, `loss1 (B t) (A t) = 0`, `‖(B t)ᵀ A t‖_F^2 = k₁`, and strict
speed reduction `‖B'(t)‖_F^2 < ‖A'(t)‖_F^2` whenever `‖A'(t)‖_F^2 ≠ 0`. It also records the
constant-curve counterexample (`lemma1_constant_curve_counterexample`) refuting the
literal `"unless ‖A'(t)‖_F^2 ≠ 0"` wording in `subreg.tex:432`.

## Main declarations

* `exists_orthonormal_compl_cols`: orthogonal-complement extension of an orthonormal-column
  matrix `M ∈ ℝ^{n × m}` to `k₂ - m` additional orthonormal columns (`m ≤ k₂ ≤ n`).
* `lemma1_geodesic_embedding`: Lemma 1 (`subreg.tex:429-473`) for all `k₁ < k₂ ≤ n`.
* `lemma1_constant_curve_counterexample`: constant-geodesic witness refuting the literal
  `"unless ‖A'(t)‖_F^2 ≠ 0"` phrasing in `subreg.tex:432`.

## Source correspondence

* Appendix B (`subreg.tex:429-473`, Lemma 1):
  `exists_orthonormal_compl_cols`, `lemma1_geodesic_embedding`.

## Formalization notes

* `subreg.tex:432` (`arXiv:2509.23249v4`) writes `"inequality is strict unless ‖A'(t)‖_F^2 ≠ 0"`
  where `"if ‖A'(t)‖_F^2 ≠ 0"` (or `"unless ‖A'(t)‖_F^2 = 0"`) is intended. When
  `‖A'(t)‖_F^2 = 0` (`lemma1_constant_curve_counterexample`), `‖B'(t)‖_F^2 < 0` is impossible.
-/

public section

open scoped Matrix InnerProductSpace
open Module

namespace Papers.arxiv_2509_23249

/-! ### 1. Orthonormal Column Extension and Block Matrix Helpers -/

section BlockHelpers

private noncomputable def joinSumEquiv {a b c : ℕ} (hab : a + b = c) :
    Fin a ⊕ Fin b ≃ Fin c :=
  finSumFinEquiv.trans (Fin.castOrderIso hab).toEquiv

private noncomputable def joinCols {n a b c : ℕ} (hab : a + b = c)
    (X : Matrix (Fin n) (Fin a) ℝ) (Y : Matrix (Fin n) (Fin b) ℝ) :
    Matrix (Fin n) (Fin c) ℝ :=
  Matrix.of fun r k ↦ Sum.elim (X r) (Y r) ((joinSumEquiv hab).symm k)

private lemma joinCols_transpose_mul_joinCols {n a b c : ℕ} (hab : a + b = c)
    (X₁ X₂ : Matrix (Fin n) (Fin a) ℝ) (Y₁ Y₂ : Matrix (Fin n) (Fin b) ℝ) :
    (joinCols hab X₁ Y₁)ᵀ * joinCols hab X₂ Y₂ =
      (Matrix.fromBlocks (X₁ᵀ * X₂) (X₁ᵀ * Y₂) (Y₁ᵀ * X₂) (Y₁ᵀ * Y₂)).submatrix
        (joinSumEquiv hab).symm (joinSumEquiv hab).symm := by
  ext p q
  rw [Matrix.mul_apply, Matrix.submatrix_apply]
  rcases h1 : (joinSumEquiv hab).symm p with i | i <;>
    rcases h2 : (joinSumEquiv hab).symm q with j | j <;>
    simp [joinCols, h1, h2, Matrix.mul_apply, Matrix.transpose_apply]

private lemma joinCols_orthonormal {n a b c : ℕ} (hab : a + b = c)
    {X : Matrix (Fin n) (Fin a) ℝ} {Y : Matrix (Fin n) (Fin b) ℝ}
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (hXY : Xᵀ * Y = 0) :
    (joinCols hab X Y)ᵀ * joinCols hab X Y = 1 := by
  have hYX : Yᵀ * X = 0 := by
    calc Yᵀ * X = (Xᵀ * Y)ᵀ := by simp [Matrix.transpose_mul]
      _ = 0 := by rw [hXY, Matrix.transpose_zero]
  rw [joinCols_transpose_mul_joinCols, hX, hY, hXY, hYX]
  ext p q
  rw [Matrix.submatrix_apply, Matrix.one_apply]
  rcases h1 : (joinSumEquiv hab).symm p with i | i <;>
    rcases h2 : (joinSumEquiv hab).symm q with j | j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.one_apply]
  · simp [← (joinSumEquiv hab).symm.injective.eq_iff, h1, h2]
  · simp [← (joinSumEquiv hab).symm.injective.eq_iff, h1, h2]
  · simp [← (joinSumEquiv hab).symm.injective.eq_iff, h1, h2]
  · simp [← (joinSumEquiv hab).symm.injective.eq_iff, h1, h2]

private noncomputable def joinRows {a b c m : ℕ} (hab : a + b = c)
    (X : Matrix (Fin a) (Fin m) ℝ) (Y : Matrix (Fin b) (Fin m) ℝ) :
    Matrix (Fin c) (Fin m) ℝ :=
  Matrix.of fun k j ↦ Sum.elim (fun i ↦ X i j) (fun i ↦ Y i j) ((joinSumEquiv hab).symm k)

private lemma joinCols_mul_joinRows {n a b c m : ℕ} (hab : a + b = c)
    (L₁ : Matrix (Fin n) (Fin a) ℝ) (L₂ : Matrix (Fin n) (Fin b) ℝ)
    (R₁ : Matrix (Fin a) (Fin m) ℝ) (R₂ : Matrix (Fin b) (Fin m) ℝ) :
    joinCols hab L₁ L₂ * joinRows hab R₁ R₂ = L₁ * R₁ + L₂ * R₂ := by
  ext r col
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Fintype.sum_equiv (joinSumEquiv hab) _
    (fun k ↦ joinCols hab L₁ L₂ r k * joinRows hab R₁ R₂ k col) (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · simp [joinCols, joinRows]
  · simp [joinCols, joinRows]

private noncomputable def blockDiagSq {a b c : ℕ} (hab : a + b = c)
    (Y₁ : Matrix (Fin a) (Fin a) ℝ) (Y₂ : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin c) (Fin c) ℝ :=
  (Matrix.fromBlocks Y₁ 0 0 Y₂).submatrix (joinSumEquiv hab).symm (joinSumEquiv hab).symm

private lemma blockDiagSq_transpose {a b c : ℕ} (hab : a + b = c)
    (Y₁ : Matrix (Fin a) (Fin a) ℝ) (Y₂ : Matrix (Fin b) (Fin b) ℝ) :
    (blockDiagSq hab Y₁ Y₂)ᵀ = blockDiagSq hab Y₁ᵀ Y₂ᵀ := by
  ext p q
  rw [Matrix.transpose_apply, blockDiagSq, blockDiagSq, Matrix.submatrix_apply,
    Matrix.submatrix_apply]
  rcases (joinSumEquiv hab).symm p <;> rcases (joinSumEquiv hab).symm q <;> simp

private lemma blockDiagSq_mul {a b c : ℕ} (hab : a + b = c)
    (Y₁ Z₁ : Matrix (Fin a) (Fin a) ℝ) (Y₂ Z₂ : Matrix (Fin b) (Fin b) ℝ) :
    blockDiagSq hab Y₁ Y₂ * blockDiagSq hab Z₁ Z₂ =
      blockDiagSq hab (Y₁ * Z₁) (Y₂ * Z₂) := by
  rw [blockDiagSq, blockDiagSq, Matrix.submatrix_mul_equiv]
  rw [Matrix.fromBlocks_multiply]
  simp [blockDiagSq]

private lemma blockDiagSq_one {a b c : ℕ} (hab : a + b = c) :
    blockDiagSq hab (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) = 1 := by
  ext p q
  rw [blockDiagSq, Matrix.submatrix_apply, Matrix.one_apply]
  rcases h1 : (joinSumEquiv hab).symm p with i | i <;>
    rcases h2 : (joinSumEquiv hab).symm q with j | j <;>
    simp [Matrix.one_apply, ← (joinSumEquiv hab).symm.injective.eq_iff, h1, h2]

private lemma joinCols_mul_blockDiagSq {n a b c : ℕ} (hab : a + b = c)
    (X : Matrix (Fin n) (Fin a) ℝ) (Y : Matrix (Fin n) (Fin b) ℝ)
    (Z₁ : Matrix (Fin a) (Fin a) ℝ) (Z₂ : Matrix (Fin b) (Fin b) ℝ) :
    joinCols hab X Y * blockDiagSq hab Z₁ Z₂ = joinCols hab (X * Z₁) (Y * Z₂) := by
  ext r q
  rw [Matrix.mul_apply]
  rw [← Fintype.sum_equiv (joinSumEquiv hab) _
    (fun k ↦ joinCols hab X Y r k * blockDiagSq hab Z₁ Z₂ k q) (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type]
  rcases hq : (joinSumEquiv hab).symm q with j | j
  · have hleft :
        (∑ i : Fin a, joinCols hab X Y r (joinSumEquiv hab (Sum.inl i)) *
          blockDiagSq hab Z₁ Z₂ (joinSumEquiv hab (Sum.inl i)) q) = (X * Z₁) r j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [joinCols, blockDiagSq, hq]
    have hright :
        (∑ i : Fin b, joinCols hab X Y r (joinSumEquiv hab (Sum.inr i)) *
          blockDiagSq hab Z₁ Z₂ (joinSumEquiv hab (Sum.inr i)) q) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [joinCols, blockDiagSq, hq]
    rw [hleft, hright, add_zero]
    simp [joinCols, hq]
  · have hleft :
        (∑ i : Fin a, joinCols hab X Y r (joinSumEquiv hab (Sum.inl i)) *
          blockDiagSq hab Z₁ Z₂ (joinSumEquiv hab (Sum.inl i)) q) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [joinCols, blockDiagSq, hq]
    have hright :
        (∑ i : Fin b, joinCols hab X Y r (joinSumEquiv hab (Sum.inr i)) *
          blockDiagSq hab Z₁ Z₂ (joinSumEquiv hab (Sum.inr i)) q) = (Y * Z₂) r j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [joinCols, blockDiagSq, hq]
    rw [hleft, hright, zero_add]
    simp [joinCols, hq]

private lemma diagonal_joinVec {a b c : ℕ} (hab : a + b = c)
    (f : Fin a → ℝ) (g : Fin b → ℝ) :
    Matrix.diagonal (Sum.elim f g ∘ (joinSumEquiv hab).symm) =
      blockDiagSq hab (Matrix.diagonal f) (Matrix.diagonal g) := by
  ext p q
  rw [blockDiagSq, Matrix.submatrix_apply, Matrix.diagonal_apply]
  rcases h1 : (joinSumEquiv hab).symm p with i | i <;>
    rcases h2 : (joinSumEquiv hab).symm q with j | j <;>
    simp [Matrix.diagonal_apply, ← (joinSumEquiv hab).symm.injective.eq_iff, h1, h2]

private lemma frobeniusSq_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq Mᵀ = frobeniusSq M := by
  rw [frobeniusSq_def, frobeniusSq_def, Finset.sum_comm]
  rfl

private lemma frobeniusSq_zero_matrix {m n : ℕ} :
    frobeniusSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [frobeniusSq_def]

private lemma deriv_matrix_const {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    deriv (fun _ ↦ M) t = 0 :=
  hasDerivAt_matrix_deriv (hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_const t (M i j))

private lemma isReducedQR_of_orthonormal {n k : ℕ} {Q : Matrix (Fin n) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : IsReducedQR Q Q 1 := by
  rw [isReducedQR_def]
  refine ⟨hQ, ?_, fun _ ↦ by simp, (Matrix.mul_one Q).symm⟩
  intro i j hij
  have hne : i ≠ j := Fin.ne_of_gt hij
  simp [hne]

private lemma joinCols_transpose_mul_right {n a b c m : ℕ} (hab : a + b = c)
    (X : Matrix (Fin n) (Fin a) ℝ) (Y : Matrix (Fin n) (Fin b) ℝ)
    (Z : Matrix (Fin n) (Fin m) ℝ) (h : (joinCols hab X Y)ᵀ * Z = 0) :
    Xᵀ * Z = 0 ∧ Yᵀ * Z = 0 := by
  constructor
  · ext i j
    have hdot := congrFun (congrFun h (joinSumEquiv hab (Sum.inl i))) j
    rw [Matrix.mul_apply, Matrix.zero_apply] at hdot
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hdot
    simp [joinCols, Matrix.transpose_apply]
  · ext i j
    have hdot := congrFun (congrFun h (joinSumEquiv hab (Sum.inr i))) j
    rw [Matrix.mul_apply, Matrix.zero_apply] at hdot
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hdot
    simp [joinCols, Matrix.transpose_apply]

end BlockHelpers

/-! ### 2. Orthonormal Extension and Lemma 1 (`subreg.tex:429-473`) -/

section LemmaOne

/-- Given an orthonormal-column matrix `M : Matrix (Fin n) (Fin m) ℝ` (`Mᵀ * M = 1`) and
`m ≤ k₂ ≤ n`, there exists an orthonormal-column complement `Q_ext` with `k₂ - m` columns
orthogonal to all columns of `M`. -/
theorem exists_orthonormal_compl_cols {n m k₂ : ℕ} (hmk₂ : m ≤ k₂) (hk₂n : k₂ ≤ n)
    {M : Matrix (Fin n) (Fin m) ℝ} (hM : Mᵀ * M = 1) :
    ∃ Q_ext : Matrix (Fin n) (Fin (k₂ - m)) ℝ, Q_extᵀ * Q_ext = 1 ∧ Mᵀ * Q_ext = 0 := by
  let v : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (M.col j)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hdot := congrFun (congrFun hM j₁) j₂
    rw [Matrix.mul_apply, Matrix.one_apply] at hdot
    rw [PiLp.inner_apply]
    refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hdot
    simp [v, RCLike.inner_apply, Matrix.col_apply, Matrix.transpose_apply]
    ring
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
  have hdimS : Module.finrank ℝ S = m := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hdimOrth : Module.finrank ℝ Sᗮ = n - m := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [hdimS, finrank_euclideanSpace_fin] at hadd
    omega
  let b := stdOrthonormalBasis ℝ Sᗮ
  let idx : Fin (k₂ - m) → Fin (Module.finrank ℝ Sᗮ) := fun j ↦ ⟨j.1, by omega⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ hj ↦ by
    apply Fin.ext
    simpa [idx] using congrArg Fin.val hj
  let Q_ext : Matrix (Fin n) (Fin (k₂ - m)) ℝ :=
    Matrix.of fun r j ↦ ((b (idx j) : Sᗮ) : EuclideanSpace ℝ (Fin n)) r
  refine ⟨Q_ext, ?_, ?_⟩
  · ext j₁ j₂
    have hb := orthonormal_iff_ite.mp b.orthonormal (idx j₁) (idx j₂)
    have hcoe :
        ⟪((b (idx j₁) : Sᗮ) : EuclideanSpace ℝ (Fin n)),
          ((b (idx j₂) : Sᗮ) : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          ⟪b (idx j₁), b (idx j₂)⟫_ℝ :=
      rfl
    have hinner :
        ⟪((b (idx j₁) : Sᗮ) : EuclideanSpace ℝ (Fin n)),
          ((b (idx j₂) : Sᗮ) : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          if j₁ = j₂ then 1 else 0 := by
      simp only [hcoe, hb, hidx_inj.eq_iff]
    rw [Matrix.mul_apply, Matrix.one_apply, ← hinner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Q_ext, RCLike.inner_apply, Matrix.transpose_apply]
    ring
  · ext i j
    have hv_mem : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hb_mem : ((b (idx j) : Sᗮ) : EuclideanSpace ℝ (Fin n)) ∈ Sᗮ := (b (idx j)).2
    have hinner := Submodule.inner_right_of_mem_orthogonal hv_mem hb_mem
    rw [Matrix.mul_apply, Matrix.zero_apply, ← hinner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Q_ext, v, RCLike.inner_apply, Matrix.col_apply, Matrix.transpose_apply]
    ring

private lemma lemma1_case_zero {n k₁ k₂ : ℕ} (hk₁₂ : k₁ < k₂) (hk₂n : k₂ ≤ n) {t₀ : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k₁) ℝ}
    {A₀ U : Matrix (Fin n) (Fin k₁) ℝ} {Y : Matrix (Fin k₁) (Fin k₁) ℝ} {σ : Fin k₁ → ℝ}
    (hA₀ : A₀ᵀ * A₀ = 1) (hY'Y : Y * Yᵀ = 1) (hσ0 : ∀ i, σ i = 0)
    (hcurve : ∀ t, A t = GrassmannGeodesicCurve A₀ U Y σ t₀ t)
    (hA : IsGrassmannGeodesicAt t₀ A) :
    ∃ B : ℝ → Matrix (Fin n) (Fin k₂) ℝ,
      IsGrassmannGeodesicAt t₀ B ∧
      (∀ t, (B t)ᵀ * B t = 1) ∧
      (∀ t, subspaceOfMatrix (A t) ≤ subspaceOfMatrix (B t)) ∧
      (∀ t, loss1 (B t) (A t) = 0) ∧
      (∀ t, frobeniusSq ((B t)ᵀ * A t) = (k₁ : ℝ)) ∧
      (∀ t, frobeniusSq (deriv B t) ≤ frobeniusSq (deriv A t)) ∧
      (∀ t, frobeniusSq (deriv A t) ≠ 0 → frobeniusSq (deriv B t) < frobeniusSq (deriv A t)) := by
  have hd : k₁ + (k₂ - k₁) = k₂ := Nat.add_sub_of_le hk₁₂.le
  obtain ⟨Q_ext, hQ_orth, hAQ⟩ := exists_orthonormal_compl_cols hk₁₂.le hk₂n hA₀
  let B₀ : Matrix (Fin n) (Fin k₂) ℝ := joinCols hd A₀ Q_ext
  have hB₀ : B₀ᵀ * B₀ = 1 := joinCols_orthonormal hd hA₀ hQ_orth hAQ
  let B : ℝ → Matrix (Fin n) (Fin k₂) ℝ := GrassmannGeodesicCurve B₀ 0 1 0 t₀
  have hB_geo : IsGrassmannGeodesicAt t₀ B := by
    rw [isGrassmannGeodesicAt_def]
    refine ⟨B₀, 0, 1, 0, hB₀, by simp, by simp, fun _ ↦ le_rfl, by simp, ?_, ?_, fun _ ↦ rfl⟩
    · intro i j hi; simp at hi
    · intro i _; ext r; simp
  have hA_const : ∀ t, A t = A₀ := by
    intro t
    rw [hcurve t, grassmannGeodesicCurve_def]
    simp only [hσ0, zero_mul, Real.cos_zero, Real.sin_zero]
    have hdiag0 : Matrix.diagonal (fun _ : Fin k₁ ↦ (0 : ℝ)) = 0 := Matrix.diagonal_zero
    rw [Matrix.diagonal_one, hdiag0, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, Matrix.mul_assoc, hY'Y, Matrix.mul_one]
  have hB_const : ∀ t, B t = B₀ := fun t ↦ by
    simp [B, grassmannGeodesicCurve_def]
  let M : Matrix (Fin k₂) (Fin k₁) ℝ := joinRows hd (1 : Matrix (Fin k₁) (Fin k₁) ℝ) 0
  have hBM : ∀ t, B t * M = A t := fun t ↦ by
    rw [hB_const t, hA_const t]
    simp [B₀, M, joinCols_mul_joinRows]
  have hsub : ∀ t, subspaceOfMatrix (A t) ≤ subspaceOfMatrix (B t) := by
    intro t v hv
    rw [mem_subspaceOfMatrix_iff] at hv ⊢
    rcases hv with ⟨α, rfl⟩
    exact ⟨M *ᵥ α, by rw [Matrix.mulVec_mulVec, hBM t]⟩
  have hloss : ∀ t, loss1 (B t) (A t) = 0 := by
    intro t
    have hArank : (A t).rank = k₁ := rank_eq_of_transpose_mul_self_eq_one (hA.transpose_mul_self t)
    have hBrank : (B t).rank = k₂ :=
      rank_eq_of_transpose_mul_self_eq_one (hB_geo.transpose_mul_self t)
    exact (loss1_eq_zero_iff hBrank hArank).mpr (hsub t)
  have hfrob : ∀ t, frobeniusSq ((B t)ᵀ * A t) = (k₁ : ℝ) := by
    intro t
    have hQRA : IsReducedQR (A t) (A t) 1 := isReducedQR_of_orthonormal (hA.transpose_mul_self t)
    have hQRB : IsReducedQR (B t) (B t) 1 :=
      isReducedQR_of_orthonormal (hB_geo.transpose_mul_self t)
    have h1 := loss1OfQR_eq_loss1 hQRB hQRA
    rw [hloss t, loss1OfQR_def, sub_eq_zero] at h1
    calc frobeniusSq ((B t)ᵀ * A t)
        = frobeniusSq (((B t)ᵀ * A t)ᵀ) := (frobeniusSq_transpose _).symm
      _ = frobeniusSq ((A t)ᵀ * B t) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (k₁ : ℝ) := h1.symm
  have hderivA : ∀ t, frobeniusSq (deriv A t) = 0 := fun t ↦ by
    have hfn : A = fun _ ↦ A₀ := funext hA_const
    rw [hfn, deriv_matrix_const, frobeniusSq_zero_matrix]
  have hderivB : ∀ t, frobeniusSq (deriv B t) = 0 := fun t ↦ by
    have hfn : B = fun _ ↦ B₀ := funext hB_const
    rw [hfn, deriv_matrix_const, frobeniusSq_zero_matrix]
  exact ⟨B, hB_geo, hB_geo.transpose_mul_self, hsub, hloss, hfrob,
    fun t ↦ by simp [hderivA t, hderivB t],
    fun t hne ↦ absurd (hderivA t) hne⟩

private lemma lemma1_case_pos {n k₁ k₂ : ℕ} (hk₁₂ : k₁ < k₂) (hk₂n : k₂ ≤ n) {t₀ : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k₁) ℝ}
    {A₀ U : Matrix (Fin n) (Fin k₁) ℝ} {Y : Matrix (Fin k₁) (Fin k₁) ℝ} {σ : Fin k₁ → ℝ}
    (hA₀ : A₀ᵀ * A₀ = 1) (hYY' : Yᵀ * Y = 1) (hY'Y : Y * Yᵀ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hAU : A₀ᵀ * U = 0)
    (hUU : ∀ i j, 0 < σ i → 0 < σ j → (Uᵀ * U) i j = if i = j then 1 else 0)
    (hU0 : ∀ i, σ i = 0 → U.col i = 0)
    (hcurve : ∀ t, A t = GrassmannGeodesicCurve A₀ U Y σ t₀ t)
    (hA : IsGrassmannGeodesicAt t₀ A) (i₀ : Fin k₁) (hi₀ : 0 < σ i₀) :
    ∃ B : ℝ → Matrix (Fin n) (Fin k₂) ℝ,
      IsGrassmannGeodesicAt t₀ B ∧
      (∀ t, (B t)ᵀ * B t = 1) ∧
      (∀ t, subspaceOfMatrix (A t) ≤ subspaceOfMatrix (B t)) ∧
      (∀ t, loss1 (B t) (A t) = 0) ∧
      (∀ t, frobeniusSq ((B t)ᵀ * A t) = (k₁ : ℝ)) ∧
      (∀ t, frobeniusSq (deriv B t) ≤ frobeniusSq (deriv A t)) ∧
      (∀ t, frobeniusSq (deriv A t) ≠ 0 → frobeniusSq (deriv B t) < frobeniusSq (deriv A t)) := by
  classical
  let P_pos : Finset (Fin k₁) := Finset.univ.filter (fun i : Fin k₁ ↦ 0 < σ i)
  have hi₀_mem : i₀ ∈ P_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
  have hP_pos : 1 ≤ P_pos.card := Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
  let d : ℕ := k₂ - k₁
  let s : ℕ := min P_pos.card d
  have hs_pos : 1 ≤ s := le_min hP_pos (by omega)
  have hs_le_P : s ≤ P_pos.card := min_le_left _ _
  have hs_le_d : s ≤ d := min_le_right _ _
  obtain ⟨K, hKP, hKcard⟩ := Finset.exists_subset_card_eq hs_le_P
  have hcard : s = Fintype.card K := by rw [Fintype.card_coe, hKcard]
  let eK : Fin s ≃ K := (Fin.castOrderIso hcard).toEquiv.trans (Fintype.equivFin K).symm
  let κ : Fin s → Fin k₁ := fun j ↦ (eK j).1
  have hκ_inj : Function.Injective κ := Subtype.val_injective.comp eK.injective
  have hκ_mem : ∀ j : Fin s, κ j ∈ K := fun j ↦ (eK j).2
  have hκ_pos : ∀ j : Fin s, 0 < σ (κ j) := fun j ↦ (Finset.mem_filter.mp (hKP (hκ_mem j))).2
  let sigmaTilde : Fin k₁ → ℝ := fun i ↦ if i ∈ K then 0 else σ i
  let UTilde : Matrix (Fin n) (Fin k₁) ℝ := Matrix.of fun r i ↦ if i ∈ K then 0 else U r i
  let UK : Matrix (Fin n) (Fin s) ℝ := Matrix.of fun r j ↦ U r (κ j)
  have hUK_orth : UKᵀ * UK = 1 := by
    ext j₁ j₂
    have hdot := hUU (κ j₁) (κ j₂) (hκ_pos j₁) (hκ_pos j₂)
    simpa [UK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hκ_inj.eq_iff] using hdot
  have hAUK : A₀ᵀ * UK = 0 := by
    ext i j
    have hdot := congrFun (congrFun hAU i) (κ j)
    simpa [UK, Matrix.mul_apply, Matrix.transpose_apply] using hdot
  let M₁ : Matrix (Fin n) (Fin (k₁ + s)) ℝ := joinCols rfl A₀ UK
  have hM₁ : M₁ᵀ * M₁ = 1 := joinCols_orthonormal rfl hA₀ hUK_orth hAUK
  have hk₁s_le : k₁ + s ≤ k₂ := by omega
  obtain ⟨Q_ext, hQ_orth, hM₁Q⟩ := exists_orthonormal_compl_cols hk₁s_le hk₂n hM₁
  let t_rem : ℕ := k₂ - (k₁ + s)
  have hsd : s + t_rem = d := by omega
  have hkd : k₁ + d = k₂ := Nat.add_sub_of_le hk₁₂.le
  obtain ⟨hAQ, hUKQ⟩ := joinCols_transpose_mul_right rfl A₀ UK Q_ext hM₁Q
  let B_right : Matrix (Fin n) (Fin d) ℝ := joinCols hsd UK Q_ext
  have hB_right_orth : B_rightᵀ * B_right = 1 := joinCols_orthonormal hsd hUK_orth hQ_orth hUKQ
  have hAB_right : A₀ᵀ * B_right = 0 := by
    ext i col
    rw [Matrix.mul_apply]
    rcases hcol : (joinSumEquiv hsd).symm col with j | q
    · have hdot := congrFun (congrFun hAUK i) j
      simpa [B_right, joinCols, hcol, Matrix.mul_apply, Matrix.transpose_apply] using hdot
    · have hdot := congrFun (congrFun hAQ i) q
      simpa [B_right, joinCols, hcol, Matrix.mul_apply, Matrix.transpose_apply] using hdot
  let B₀ : Matrix (Fin n) (Fin k₂) ℝ := joinCols hkd A₀ B_right
  have hB₀ : B₀ᵀ * B₀ = 1 := joinCols_orthonormal hkd hA₀ hB_right_orth hAB_right
  let U_B : Matrix (Fin n) (Fin k₂) ℝ := joinCols hkd UTilde 0
  let Y_B : Matrix (Fin k₂) (Fin k₂) ℝ := blockDiagSq hkd Y (1 : Matrix (Fin d) (Fin d) ℝ)
  let σ_B : Fin k₂ → ℝ := Sum.elim sigmaTilde (fun _ : Fin d ↦ (0 : ℝ)) ∘ (joinSumEquiv hkd).symm
  have hYB1 : Y_Bᵀ * Y_B = 1 := by
    rw [blockDiagSq_transpose, blockDiagSq_mul, hYY', Matrix.transpose_one, Matrix.mul_one,
      blockDiagSq_one]
  have hYB2 : Y_B * Y_Bᵀ = 1 := by
    rw [blockDiagSq_transpose, blockDiagSq_mul, hY'Y, Matrix.transpose_one, Matrix.mul_one,
      blockDiagSq_one]
  have hσB_nonneg : ∀ j, 0 ≤ σ_B j := by
    intro j
    rcases hj : (joinSumEquiv hkd).symm j with i | _
    · simp only [σ_B, Function.comp_apply, hj, Sum.elim_inl, sigmaTilde]
      split_ifs <;> [exact le_rfl; exact hσ i]
    · simp [σ_B, hj]
  have hAUTilde : A₀ᵀ * UTilde = 0 := by
    ext i col
    by_cases hcol : col ∈ K
    · simp [UTilde, hcol, Matrix.mul_apply]
    · have hdot := congrFun (congrFun hAU i) col
      simpa [UTilde, hcol, Matrix.mul_apply] using hdot
  have hUK_UTilde : UKᵀ * UTilde = 0 := by
    ext j col
    by_cases hcol : col ∈ K
    · simp [UTilde, hcol, Matrix.mul_apply]
    · by_cases hs0 : σ col = 0
      · have hcol0 : U.col col = 0 := hU0 col hs0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hr : U r col = 0 := congrFun hcol0 r
        simp [UTilde, hcol, hr]
      · have hpos_col : 0 < σ col := lt_of_le_of_ne (hσ col) (Ne.symm hs0)
        have hne : κ j ≠ col := fun h ↦ hcol (h ▸ hκ_mem j)
        have hdot := hUU (κ j) col (hκ_pos j) hpos_col
        simp only [hne, ite_false] at hdot
        simpa [UK, UTilde, hcol, Matrix.mul_apply, Matrix.transpose_apply] using hdot
  have hQ_UTilde : Q_extᵀ * UTilde = 0 := by
    by_cases hle : d ≤ P_pos.card
    · have ht0 : t_rem = 0 := by omega
      ext q col
      have hq : (q : ℕ) < t_rem := q.2
      omega
    · have hKeq : K = P_pos := Finset.eq_of_subset_of_card_le hKP (by omega)
      have hUTilde0 : UTilde = 0 := by
        ext r col
        by_cases hcol : col ∈ K
        · simp [UTilde, hcol]
        · have hnot : ¬ (0 < σ col) := fun hp ↦
            hcol (hKeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ col, hp⟩)
          have hs0 : σ col = 0 := le_antisymm (not_lt.mp hnot) (hσ col)
          have hr : U r col = 0 := congrFun (hU0 col hs0) r
          simp [UTilde, hcol, hr]
      rw [hUTilde0, Matrix.mul_zero]
  have hB_right_UTilde : B_rightᵀ * UTilde = 0 := by
    ext col i
    rcases hcol : (joinSumEquiv hsd).symm col with j | q
    · have hdot := congrFun (congrFun hUK_UTilde j) i
      simpa [B_right, joinCols, hcol, Matrix.mul_apply, Matrix.transpose_apply, Function.swap]
        using hdot
    · have hdot := congrFun (congrFun hQ_UTilde q) i
      simpa [B_right, joinCols, hcol, Matrix.mul_apply, Matrix.transpose_apply, Function.swap]
        using hdot
  have hB₀U_B : B₀ᵀ * U_B = 0 := by
    rw [show B₀ = joinCols hkd A₀ B_right from rfl, show U_B = joinCols hkd UTilde 0 from rfl,
      joinCols_transpose_mul_joinCols, hAUTilde, hB_right_UTilde, Matrix.mul_zero]
    ext p q
    rw [Matrix.submatrix_apply, Matrix.zero_apply]
    rcases (joinSumEquiv hkd).symm p <;> rcases (joinSumEquiv hkd).symm q <;> simp
  have hUB_orth : ∀ i j, 0 < σ_B i → 0 < σ_B j → (U_Bᵀ * U_B) i j = if i = j then 1 else 0 := by
    intro p q hp hq
    rcases hp0 : (joinSumEquiv hkd).symm p with i | _
    · rcases hq0 : (joinSumEquiv hkd).symm q with j | _
      · have hp' : 0 < sigmaTilde i := by simpa [σ_B, hp0] using hp
        have hq' : 0 < sigmaTilde j := by simpa [σ_B, hq0] using hq
        have hiK : i ∉ K := fun h ↦ by simp [sigmaTilde, h] at hp'
        have hjK : j ∉ K := fun h ↦ by simp [sigmaTilde, h] at hq'
        have hsi : 0 < σ i := by simpa [sigmaTilde, hiK] using hp'
        have hsj : 0 < σ j := by simpa [sigmaTilde, hjK] using hq'
        have hdot := hUU i j hsi hsj
        have hij : i = j ↔ p = q := by
          simp [← (joinSumEquiv hkd).symm.injective.eq_iff, hp0, hq0]
        simpa [U_B, joinCols, hp0, hq0, UTilde, hiK, hjK, hij, Matrix.mul_apply,
          Matrix.transpose_apply, Function.swap] using hdot
      · exfalso; simp [σ_B, hq0] at hq
    · exfalso; simp [σ_B, hp0] at hp
  have hUB_zero : ∀ p, σ_B p = 0 → U_B.col p = 0 := by
    intro p hp
    ext r
    rcases hp0 : (joinSumEquiv hkd).symm p with i | _
    · have hp' : sigmaTilde i = 0 := by simpa [σ_B, hp0] using hp
      by_cases hiK : i ∈ K
      · simp [U_B, joinCols, hp0, UTilde, hiK, Matrix.col_apply]
      · have hsi : σ i = 0 := by simpa [sigmaTilde, hiK] using hp'
        have hr : U r i = 0 := congrFun (hU0 i hsi) r
        simp [U_B, joinCols, hp0, UTilde, hiK, hr, Matrix.col_apply]
    · simp [U_B, joinCols, hp0, Matrix.col_apply]
  let B : ℝ → Matrix (Fin n) (Fin k₂) ℝ := GrassmannGeodesicCurve B₀ U_B Y_B σ_B t₀
  have hB_geo : IsGrassmannGeodesicAt t₀ B := by
    rw [isGrassmannGeodesicAt_def]
    exact ⟨B₀, U_B, Y_B, σ_B, hB₀, hYB1, hYB2, hσB_nonneg, hB₀U_B, hUB_orth, hUB_zero, fun _ ↦ rfl⟩
  have hBM : ∀ t, ∃ M : Matrix (Fin k₂) (Fin k₁) ℝ, B t * M = A t := by
    intro t
    let c : Fin k₁ → ℝ := fun i ↦ Real.cos (σ i * (t - t₀))
    let sv : Fin k₁ → ℝ := fun i ↦ Real.sin (σ i * (t - t₀))
    let cTilde : Fin k₁ → ℝ := fun i ↦ Real.cos (sigmaTilde i * (t - t₀))
    let sTilde : Fin k₁ → ℝ := fun i ↦ Real.sin (sigmaTilde i * (t - t₀))
    let M₁ : Matrix (Fin k₁) (Fin k₁) ℝ :=
      Y * Matrix.diagonal (fun i ↦ if i ∈ K then c i else 1) * Yᵀ
    let M₂_top : Matrix (Fin s) (Fin k₁) ℝ := Matrix.of fun j col ↦ sv (κ j) * Y col (κ j)
    let M₂ : Matrix (Fin d) (Fin k₁) ℝ := joinRows hsd M₂_top 0
    let M : Matrix (Fin k₂) (Fin k₁) ℝ := joinRows hkd M₁ M₂
    refine ⟨M, ?_⟩
    have hcos_eq : (fun p ↦ Real.cos (σ_B p * (t - t₀))) =
        Sum.elim cTilde (fun _ : Fin d ↦ (1 : ℝ)) ∘ (joinSumEquiv hkd).symm := by
      ext p
      rcases hp0 : (joinSumEquiv hkd).symm p with i | _ <;> simp [σ_B, hp0, cTilde]
    have hsin_eq : (fun p ↦ Real.sin (σ_B p * (t - t₀))) =
        Sum.elim sTilde (fun _ : Fin d ↦ (0 : ℝ)) ∘ (joinSumEquiv hkd).symm := by
      ext p
      rcases hp0 : (joinSumEquiv hkd).symm p with i | _ <;> simp [σ_B, hp0, sTilde]
    have hB_split : B t =
        joinCols hkd (A₀ * Y * Matrix.diagonal cTilde * Yᵀ + UTilde * Matrix.diagonal sTilde * Yᵀ)
          B_right := by
      dsimp only [B]
      rw [grassmannGeodesicCurve_def]
      rw [hcos_eq, hsin_eq, diagonal_joinVec, diagonal_joinVec, Matrix.diagonal_one,
        Matrix.diagonal_zero]
      rw [show B₀ = joinCols hkd A₀ B_right from rfl, show U_B = joinCols hkd UTilde 0 from rfl,
        show Y_B = blockDiagSq hkd Y 1 from rfl, blockDiagSq_transpose]
      rw [joinCols_mul_blockDiagSq, joinCols_mul_blockDiagSq, joinCols_mul_blockDiagSq,
        joinCols_mul_blockDiagSq, joinCols_mul_blockDiagSq]
      simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul]
      ext r p
      rcases hp0 : (joinSumEquiv hkd).symm p with i | q
      · simp [Matrix.add_apply, joinCols, hp0]
      · simp [Matrix.add_apply, joinCols, hp0]
    rw [hB_split, joinCols_mul_joinRows, Matrix.add_mul, hcurve t, grassmannGeodesicCurve_def]
    have hc_prod :
        (A₀ * Y * Matrix.diagonal cTilde * Yᵀ) * M₁ = A₀ * Y * Matrix.diagonal c * Yᵀ := by
      dsimp only [M₁]
      have hdiag :
          Matrix.diagonal cTilde * Matrix.diagonal (fun i ↦ if i ∈ K then c i else 1) =
            Matrix.diagonal c := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        by_cases hi : i ∈ K <;> simp [c, cTilde, sigmaTilde, hi]
      calc (A₀ * Y * Matrix.diagonal cTilde * Yᵀ) *
            (Y * Matrix.diagonal (fun i ↦ if i ∈ K then c i else 1) * Yᵀ)
          = A₀ * Y * (Matrix.diagonal cTilde * (Yᵀ * Y) *
              Matrix.diagonal (fun i ↦ if i ∈ K then c i else 1)) * Yᵀ := by
            simp only [Matrix.mul_assoc]
        _ = A₀ * Y * Matrix.diagonal c * Yᵀ := by rw [hYY', Matrix.mul_one, hdiag]
    have hs_prod :
        (UTilde * Matrix.diagonal sTilde * Yᵀ) * M₁ = UTilde * Matrix.diagonal sTilde * Yᵀ := by
      dsimp only [M₁]
      have hdiag :
          Matrix.diagonal sTilde * Matrix.diagonal (fun i ↦ if i ∈ K then c i else 1) =
            Matrix.diagonal sTilde := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        by_cases hi : i ∈ K <;> simp [sTilde, sigmaTilde, hi]
      calc (UTilde * Matrix.diagonal sTilde * Yᵀ) *
            (Y * Matrix.diagonal (fun i ↦ if i ∈ K then c i else 1) * Yᵀ)
          = UTilde * (Matrix.diagonal sTilde * (Yᵀ * Y) *
              Matrix.diagonal (fun i ↦ if i ∈ K then c i else 1)) * Yᵀ := by
            simp only [Matrix.mul_assoc]
        _ = UTilde * Matrix.diagonal sTilde * Yᵀ := by rw [hYY', Matrix.mul_one, hdiag]
    have hU_split :
        UTilde * Matrix.diagonal sTilde * Yᵀ + B_right * M₂ = U * Matrix.diagonal sv * Yᵀ := by
      have hBM2 : B_right * M₂ = UK * M₂_top := by
        simp [B_right, M₂, joinCols_mul_joinRows]
      rw [hBM2]
      ext r col
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hleft :
          (∑ i : Fin k₁, (UTilde * Matrix.diagonal sTilde) r i * Yᵀ i col) =
            ∑ i : Fin k₁, if i ∈ K then 0 else U r i * sv i * Y col i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        by_cases hi : i ∈ K <;> simp [sv, UTilde, sTilde, sigmaTilde, hi]
      have hright :
          (∑ j : Fin s, UK r j * M₂_top j col) =
            ∑ i ∈ K, U r i * sv i * Y col i := by
        rw [← Finset.sum_coe_sort K]
        refine Fintype.sum_equiv eK
          (fun j ↦ UK r j * M₂_top j col)
          (fun x : K ↦ U r x.1 * sv x.1 * Y col x.1) fun j ↦ ?_
        simp [UK, M₂_top, κ, mul_assoc]
      have hfull :
          (∑ i : Fin k₁, (U * Matrix.diagonal sv) r i * Yᵀ i col) =
            ∑ i : Fin k₁, U r i * sv i * Y col i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      have hf1 :
          (∑ i : Fin k₁, if i ∈ K then 0 else U r i * sv i * Y col i) =
            ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ K), U r i * sv i * Y col i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ K <;> simp [hi]
      have hf2 : Finset.univ.filter (fun i ↦ i ∈ K) = K := by ext i; simp
      have hadd := Finset.sum_filter_not_add_sum_filter Finset.univ (fun i ↦ i ∈ K)
        (f := fun i ↦ U r i * sv i * Y col i)
      rw [hf2] at hadd
      rw [hleft, hright, hfull, hf1, hadd]
    rw [hc_prod, hs_prod, add_assoc, hU_split]
  have hsub : ∀ t, subspaceOfMatrix (A t) ≤ subspaceOfMatrix (B t) := by
    intro t v hv
    rw [mem_subspaceOfMatrix_iff] at hv ⊢
    rcases hv with ⟨α, rfl⟩
    obtain ⟨M, hBMt⟩ := hBM t
    exact ⟨M *ᵥ α, by rw [Matrix.mulVec_mulVec, hBMt]⟩
  have hloss : ∀ t, loss1 (B t) (A t) = 0 := by
    intro t
    have hArank : (A t).rank = k₁ := rank_eq_of_transpose_mul_self_eq_one (hA.transpose_mul_self t)
    have hBrank : (B t).rank = k₂ :=
      rank_eq_of_transpose_mul_self_eq_one (hB_geo.transpose_mul_self t)
    exact (loss1_eq_zero_iff hBrank hArank).mpr (hsub t)
  have hfrob : ∀ t, frobeniusSq ((B t)ᵀ * A t) = (k₁ : ℝ) := by
    intro t
    have hQRA : IsReducedQR (A t) (A t) 1 := isReducedQR_of_orthonormal (hA.transpose_mul_self t)
    have hQRB : IsReducedQR (B t) (B t) 1 :=
      isReducedQR_of_orthonormal (hB_geo.transpose_mul_self t)
    have h1 := loss1OfQR_eq_loss1 hQRB hQRA
    rw [hloss t, loss1OfQR_def, sub_eq_zero] at h1
    calc frobeniusSq ((B t)ᵀ * A t)
        = frobeniusSq (((B t)ᵀ * A t)ᵀ) := (frobeniusSq_transpose _).symm
      _ = frobeniusSq ((A t)ᵀ * B t) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (k₁ : ℝ) := h1.symm
  have hderivA : ∀ t, frobeniusSq (deriv A t) = ∑ i : Fin k₁, σ i ^ 2 := by
    intro t
    rw [show A = GrassmannGeodesicCurve A₀ U Y σ t₀ from funext hcurve]
    exact frobeniusSq_deriv_grassmannGeodesicCurve hA₀ hYY' hAU hUU hσ t₀ t
  have hderivB : ∀ t, frobeniusSq (deriv B t) = ∑ i : Fin k₁, sigmaTilde i ^ 2 := by
    intro t
    rw [frobeniusSq_deriv_grassmannGeodesicCurve hB₀ hYB1 hB₀U_B hUB_orth hσB_nonneg t₀ t]
    rw [← Fintype.sum_equiv (joinSumEquiv hkd) _ (fun p ↦ σ_B p ^ 2) (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    have h0 : (∑ q : Fin d, σ_B (joinSumEquiv hkd (Sum.inr q)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by simp [σ_B]
    have h1 : (∑ i : Fin k₁, σ_B (joinSumEquiv hkd (Sum.inl i)) ^ 2) =
        ∑ i : Fin k₁, sigmaTilde i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [σ_B]
    rw [h0, add_zero, h1]
  have hlt : ∀ t, frobeniusSq (deriv B t) < frobeniusSq (deriv A t) := by
    intro t
    rw [hderivB t, hderivA t]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, True := ⟨⟨0, hs_pos⟩, trivial⟩
    have hk₀_mem : κ j₀ ∈ K := hκ_mem j₀
    have hk₀_pos : 0 < σ (κ j₀) := hκ_pos j₀
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨κ j₀, Finset.mem_univ _, ?_⟩
    · by_cases hi : i ∈ K <;> simp [sigmaTilde, hi, sq_nonneg]
    · simp only [sigmaTilde, hk₀_mem, ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact sq_pos_of_pos hk₀_pos
  exact ⟨B, hB_geo, hB_geo.transpose_mul_self, hsub, hloss, hfrob,
    fun t ↦ (hlt t).le, fun t _ ↦ hlt t⟩

/-- **Lemma 1 (`subreg.tex:429-473`)**: Any horizontal SVD Grassmann geodesic `A(t)` in
`Gr(k₁, n)` embeds isometrically into a horizontal SVD Grassmann geodesic `B(t)` in `Gr(k₂, n)`
for any `k₁ < k₂ ≤ n`, preserving column-space inclusion `S(A t) ≤ S(B t)`, achieving zero
loss `loss1 (B t) (A t) = 0` and `‖(B t)ᵀ A t‖_F^2 = k₁`, and strictly decreasing speed
`‖B'(t)‖_F^2 < ‖A'(t)‖_F^2` whenever `‖A'(t)‖_F^2 ≠ 0`. -/
theorem lemma1_geodesic_embedding {n k₁ k₂ : ℕ} (hk₁₂ : k₁ < k₂) (hk₂n : k₂ ≤ n) {t₀ : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k₁) ℝ} (hA : IsGrassmannGeodesicAt t₀ A) :
    ∃ B : ℝ → Matrix (Fin n) (Fin k₂) ℝ,
      IsGrassmannGeodesicAt t₀ B ∧
      (∀ t, (B t)ᵀ * B t = 1) ∧
      (∀ t, subspaceOfMatrix (A t) ≤ subspaceOfMatrix (B t)) ∧
      (∀ t, loss1 (B t) (A t) = 0) ∧
      (∀ t, frobeniusSq ((B t)ᵀ * A t) = (k₁ : ℝ)) ∧
      (∀ t, frobeniusSq (deriv B t) ≤ frobeniusSq (deriv A t)) ∧
      (∀ t, frobeniusSq (deriv A t) ≠ 0 → frobeniusSq (deriv B t) < frobeniusSq (deriv A t)) := by
  have hA' : IsGrassmannGeodesicAt t₀ A := hA
  rw [isGrassmannGeodesicAt_def] at hA
  rcases hA with ⟨A₀, U, Y, σ, hA₀, hYY', hY'Y, hσ, hAU, hUU, hU0, hcurve⟩
  by_cases hzero : ∀ i : Fin k₁, σ i = 0
  · exact lemma1_case_zero hk₁₂ hk₂n hA₀ hY'Y hzero hcurve hA'
  · push Not at hzero
    obtain ⟨i₀, hi₀⟩ := hzero
    exact lemma1_case_pos hk₁₂ hk₂n hA₀ hYY' hY'Y hσ hAU hUU hU0 hcurve hA' i₀
      (lt_of_le_of_ne (hσ i₀) (Ne.symm hi₀))

/-- Constant-curve counterexample (`subreg.tex:432`): for the constant geodesic `A t = [1; 0]` in
`Gr(1, 2)`, `‖A'(t)‖_F^2 = 0` everywhere, so no curve `B : ℝ → ℝ^{2 × 2}` can satisfy strict
speed reduction `‖B'(0)‖_F^2 < ‖A'(0)‖_F^2`, refuting the literal `"unless ‖A'(t)‖_F^2 ≠ 0"`
wording in `subreg.tex:432`. -/
theorem lemma1_constant_curve_counterexample :
    ∃ A : ℝ → Matrix (Fin 2) (Fin 1) ℝ,
      IsGrassmannGeodesicAt 0 A ∧
      (∀ t, (A t)ᵀ * A t = 1) ∧
      (∀ t, frobeniusSq (deriv A t) = 0) ∧
      ∀ B : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
        ¬ (frobeniusSq (deriv B 0) < frobeniusSq (deriv A 0)) := by
  let A₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let A : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ A₀
  have hA₀ : A₀ᵀ * A₀ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [A₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hgeo : IsGrassmannGeodesicAt 0 A := by
    rw [isGrassmannGeodesicAt_def]
    refine ⟨A₀, 0, 1, 0, hA₀, by simp, by simp, fun _ ↦ le_rfl, by simp, ?_, ?_, fun t ↦ ?_⟩
    · intro i j hi; simp at hi
    · intro i _; ext r; simp
    · simp [A, grassmannGeodesicCurve_def]
  have hderiv : ∀ t, frobeniusSq (deriv A t) = 0 := fun t ↦ by
    dsimp only [A]
    rw [deriv_matrix_const, frobeniusSq_zero_matrix]
  refine ⟨A, hgeo, fun _ ↦ hA₀, hderiv, fun B hlt ↦ ?_⟩
  rw [hderiv 0] at hlt
  exact (not_lt_of_ge (frobeniusSq_nonneg (deriv B 0))) hlt

end LemmaOne

end Papers.arxiv_2509_23249
