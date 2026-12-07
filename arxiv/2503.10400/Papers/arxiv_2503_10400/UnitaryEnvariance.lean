module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Sone, Akram Touil, Kenji Maeda, Paola
   Cappellaro, Sebastian Deffner, "No-go theorem for environment-assisted invariance in
   non-unitary dynamics", arXiv:2503.10400 (v3), https://arxiv.org/abs/2503.10400, DOI:
   https://doi.org/10.1088/1367-2630/ade46f. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10400.Defs
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Unitary Envariance, SVD, and Schmidt Decomposition

Formalizes Section 2.1 and Appendix C (`eq:generic_pure`–`eq:unitaryform`, `app:eq:reduced`) of
`arXiv:2503.10400v3` using standard Lean axioms: singular value decomposition and Schmidt
decomposition of bipartite pure states, orthonormal complement extension, reduced-state formulas,
the product-state rank criterion, Paris's (2005) characterization of local envariant unitaries,
subspace uniqueness, channel-level envariance equivalence, and a Bell-state witness.

## Main declarations

- `Papers.«arxiv-2503.10400».rectDiag`, `Papers.«arxiv-2503.10400».exists_svd_bipartiteMatrix`,
  `Papers.«arxiv-2503.10400».exists_schmidtDecomp`.
- `Papers.«arxiv-2503.10400».exists_orthonormalCols_complement`,
  `Papers.«arxiv-2503.10400».reducedLeft_pureState_of_isSchmidtDecomp`,
  `Papers.«arxiv-2503.10400».reducedRight_pureState_of_isSchmidtDecomp`.
- `Papers.«arxiv-2503.10400».isProductState_iff_schmidtRank_eq_one`.
- `Papers.«arxiv-2503.10400».starEntrywise`, `Papers.«arxiv-2503.10400».paris_rs_sigma_eq_iff`,
  `Papers.«arxiv-2503.10400».paris_unitary_envariance_iff`,
  `Papers.«arxiv-2503.10400».paris_unitary_envariance_pos_iff`,
  `Papers.«arxiv-2503.10400».unitary_envariance_unique_on_subspace`,
  `Papers.«arxiv-2503.10400».unitary_envariance_unique_of_card_eq`,
  `Papers.«arxiv-2503.10400».isEnvariancePair_unitary_iff`,
  `Papers.«arxiv-2503.10400».bellState_unitaryEnvariance_witness`.

## Source correspondence

Corresponds to `outputFinal.tex` (`arXiv:2503.10400v3`):
Section 2.1 (`\label{eq:generic_pure}`, `\label{eq:bipartite_entangle}`,
`\label{eq:envariance_unitary_relation}`, `\label{eq:unitaryform}`) and Appendix C
(`\label{app:eq:reduced}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10400

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

open QuantumInformation

/-! ### Section 1: Entrywise Conjugation and Rectangular Diagonal Helpers -/

section Helpers

/-- Rectangular `s × e` diagonal matrix placing `d k` on the `(k, k)` diagonal entry
(with respect to `Fintype.equivFin`) for `k < min (Fintype.card s) (Fintype.card e)` and `0`
elsewhere. -/
def rectDiag (s e : Type*) [Fintype s] [Fintype e]
    (d : Fin (min (Fintype.card s) (Fintype.card e)) → ℂ) : Matrix s e ℂ :=
  Matrix.of fun i j ↦
    if h : (Fintype.equivFin s i : ℕ) = (Fintype.equivFin e j : ℕ) then
      d ⟨(Fintype.equivFin s i : ℕ),
        lt_min (Fintype.equivFin s i).isLt (h ▸ (Fintype.equivFin e j).isLt)⟩
    else 0

/-- Definitional unfolding of `rectDiag`. -/
theorem rectDiag_def (s e : Type*) [Fintype s] [Fintype e]
    (d : Fin (min (Fintype.card s) (Fintype.card e)) → ℂ) :
    rectDiag s e d = Matrix.of fun i j ↦
      if h : (Fintype.equivFin s i : ℕ) = (Fintype.equivFin e j : ℕ) then
        d ⟨(Fintype.equivFin s i : ℕ),
          lt_min (Fintype.equivFin s i).isLt (h ▸ (Fintype.equivFin e j).isLt)⟩
      else 0 := by rfl

/-- Entrywise evaluation of `rectDiag`. -/
@[simp, grind =]
theorem rectDiag_apply (s e : Type*) [Fintype s] [Fintype e]
    (d : Fin (min (Fintype.card s) (Fintype.card e)) → ℂ) (i : s) (j : e) :
    rectDiag s e d i j =
      if h : (Fintype.equivFin s i : ℕ) = (Fintype.equivFin e j : ℕ) then
        d ⟨(Fintype.equivFin s i : ℕ),
          lt_min (Fintype.equivFin s i).isLt (h ▸ (Fintype.equivFin e j).isLt)⟩
      else 0 := by rfl

private lemma rectDiag_eq_sum {s e : Type*} [Fintype s] [Fintype e] [DecidableEq s]
    [DecidableEq e] (d : Fin (min (Fintype.card s) (Fintype.card e)) → ℂ) (a : s) (b : e) :
    rectDiag s e d a b = ∑ k : Fin (min (Fintype.card s) (Fintype.card e)),
      if a = (Fintype.equivFin s).symm (Fin.castLE (min_le_left _ _) k) ∧
         b = (Fintype.equivFin e).symm (Fin.castLE (min_le_right _ _) k) then d k else 0 := by
  rw [rectDiag_apply]
  split_ifs with h
  · let k₀ : Fin (min (Fintype.card s) (Fintype.card e)) :=
      ⟨(Fintype.equivFin s a : ℕ),
        lt_min (Fintype.equivFin s a).isLt (h ▸ (Fintype.equivFin e b).isLt)⟩
    rw [Finset.sum_eq_single k₀
      (fun k _ hk ↦ ite_eq_right_iff.mpr fun ⟨ha, _⟩ ↦ False.elim <| hk <| Fin.ext <| by
        simpa [k₀] using congrArg (fun x ↦ (Fintype.equivFin s x : ℕ)) ha.symm)
      (fun h' ↦ absurd (Finset.mem_univ _) h')]
    have ha : a = (Fintype.equivFin s).symm (Fin.castLE (min_le_left _ _) k₀) := by
      apply (Fintype.equivFin s).injective; ext; simp [k₀]
    have hb : b = (Fintype.equivFin e).symm (Fin.castLE (min_le_right _ _) k₀) := by
      apply (Fintype.equivFin e).injective; ext; simp [k₀, h]
    rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne ⟨ha, hb⟩)]
  · symm
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ False.elim <| h ?_
    have h1 := congrArg (fun x ↦ (Fintype.equivFin s x : ℕ)) ha
    have h2 := congrArg (fun x ↦ (Fintype.equivFin e x : ℕ)) hb
    simp only [Equiv.apply_symm_apply, Fin.val_castLE] at h1 h2; exact h1.trans h2.symm

private lemma mul_rectDiag_mul_transpose_apply {s e : Type*} [Fintype s] [Fintype e]
    (U : Matrix s s ℂ) (V : Matrix e e ℂ)
    (d : Fin (min (Fintype.card s) (Fintype.card e)) → ℂ) (i : s) (j : e) :
    (U * rectDiag s e d * Vᵀ) i j =
      ∑ k : Fin (min (Fintype.card s) (Fintype.card e)),
        U i ((Fintype.equivFin s).symm (Fin.castLE (min_le_left _ _) k)) * d k *
          V j ((Fintype.equivFin e).symm (Fin.castLE (min_le_right _ _) k)) := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rectDiag_eq_sum, Finset.mul_sum,
    Finset.sum_mul]
  have h1 : ∀ b : e, (∑ x : s, ∑ k : Fin (min (Fintype.card s) (Fintype.card e)),
      U i x * (if x = (Fintype.equivFin s).symm (Fin.castLE (min_le_left _ _) k) ∧
        b = (Fintype.equivFin e).symm (Fin.castLE (min_le_right _ _) k) then d k else 0) *
      V j b) =
      ∑ k : Fin (min (Fintype.card s) (Fintype.card e)),
        if b = (Fintype.equivFin e).symm (Fin.castLE (min_le_right _ _) k) then
          U i ((Fintype.equivFin s).symm (Fin.castLE (min_le_left _ _) k)) * d k * V j b
        else 0 := by
    intro b; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hb : b = (Fintype.equivFin e).symm (Fin.castLE (min_le_right _ _) k)
    · simp only [hb, and_true, ↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']; simp
    · simp [hb]
  refine (Finset.sum_congr rfl fun b _ ↦ h1 b).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_ite_eq']; simp

/-- Entrywise complex conjugate `M^*` of a complex matrix `M`. -/
def starEntrywise {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℂ :=
  M.map star

/-- Definitional unfolding of `starEntrywise`. -/
theorem starEntrywise_def {m n : Type*} (M : Matrix m n ℂ) :
    starEntrywise M = M.map star := by rfl

/-- Entrywise evaluation of `starEntrywise`. -/
@[simp, grind =]
theorem starEntrywise_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    starEntrywise M i j = star (M i j) := by rfl

/-- Entrywise complex conjugation is involutive. -/
@[simp] theorem starEntrywise_starEntrywise {m n : Type*} (M : Matrix m n ℂ) :
    starEntrywise (starEntrywise M) = M := by ext i j; simp

/-- Entrywise conjugation preserves the zero matrix. -/
@[simp] theorem starEntrywise_zero {m n : Type*} :
    starEntrywise (0 : Matrix m n ℂ) = 0 := by ext i j; simp

/-- Entrywise conjugation preserves the identity matrix. -/
@[simp] theorem starEntrywise_one {n : Type*} [DecidableEq n] :
    starEntrywise (1 : Matrix n n ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Entrywise conjugation of a conjugate transpose equals the transpose. -/
@[simp] theorem starEntrywise_conjTranspose {m n : Type*} (M : Matrix m n ℂ) :
    starEntrywise Mᴴ = Mᵀ := by ext i j; simp

/-- Entrywise conjugation of a transpose equals the conjugate transpose. -/
@[simp] theorem starEntrywise_transpose {m n : Type*} (M : Matrix m n ℂ) :
    starEntrywise Mᵀ = Mᴴ := by ext i j; simp

/-- Entrywise conjugation distributes over matrix multiplication. -/
theorem starEntrywise_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    starEntrywise (A * B) = starEntrywise A * starEntrywise B := by
  ext i j; simp only [starEntrywise_apply, Matrix.mul_apply, star_sum, star_mul']

/-- Entrywise conjugation of a diagonal matrix conjugates the diagonal entries. -/
theorem starEntrywise_diagonal {n : Type*} [DecidableEq n] (d : n → ℂ) :
    starEntrywise (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ star (d i)) := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.2

/-- Entrywise complex conjugation preserves the unitary group. -/
theorem starEntrywise_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    starEntrywise U ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  have h1 : starEntrywise U * (starEntrywise U)ᴴ = starEntrywise (U * Uᴴ) := by
    rw [starEntrywise_mul]; congr 1
  rw [h1, hU, starEntrywise_one]

/-- Matrix transposition preserves the unitary group. -/
theorem transpose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᵀ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU' := unitary_conj_mul ⟨U, hU⟩
  calc Uᵀ * (Uᵀ)ᴴ = Uᵀ * (Uᴴ)ᵀ := by congr 1
    _ = (Uᴴ * U)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = 1 := by rw [hU', Matrix.transpose_one]

/-- For unitary `U`, `U^* * Uᵀ = 1`. -/
theorem starEntrywise_mul_transpose_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    starEntrywise (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᵀ = 1 := by
  calc starEntrywise (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᵀ
      = ((U : Matrix n n ℂ)ᴴ)ᵀ * (U : Matrix n n ℂ)ᵀ := by congr 1
    _ = ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = 1 := by rw [unitary_mul_conj U, Matrix.transpose_one]

/-- For unitary `U`, `Uᵀ * U^* = 1`. -/
theorem transpose_mul_starEntrywise_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᵀ * starEntrywise (U : Matrix n n ℂ) = 1 := by
  calc (U : Matrix n n ℂ)ᵀ * starEntrywise (U : Matrix n n ℂ)
      = (U : Matrix n n ℂ)ᵀ * ((U : Matrix n n ℂ)ᴴ)ᵀ := by congr 1
    _ = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ))ᵀ := (Matrix.transpose_mul _ _).symm
    _ = 1 := by rw [unitary_conj_mul U, Matrix.transpose_one]

/-- Injectivity of `bipartiteMatrix`. -/
theorem bipartiteMatrix_inj {s e : Type*} {ψ φ : s × e → ℂ} :
    bipartiteMatrix ψ = bipartiteMatrix φ ↔ ψ = φ :=
  ⟨fun h ↦ funext fun ⟨i, j⟩ ↦ by
      simpa [bipartiteMatrix_apply] using congrArg (fun M : Matrix s e ℂ ↦ M i j) h,
   by rintro rfl; rfl⟩

private lemma eq_zero_of_mul_conjTranspose_eq_zero {m n : Type*} [Fintype n]
    {B : Matrix m n ℂ} (h : B * Bᴴ = 0) : B = 0 := by
  ext i j
  have hdiag := congrArg (fun M : Matrix m m ℂ ↦ (M i i).re) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    Complex.zero_re] at hdiag
  have hsum : ∑ k : n, ‖B i k‖ ^ 2 = 0 := by
    simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re] at hdiag
    exact hdiag
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖B i k‖).mp hsum j
      (Finset.mem_univ j)))

private lemma diagonal_mul_inv_eq_one {d : ℕ} {c : Fin d → ℂ} (hc : ∀ k, c k ≠ 0) :
    Matrix.diagonal c * Matrix.diagonal (fun k ↦ (c k)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext a b; by_cases hab : a = b
  · subst hab; simp [mul_inv_cancel₀ (hc a)]
  · simp [hab]

private lemma diagonal_inv_mul_eq_one {d : ℕ} {c : Fin d → ℂ} (hc : ∀ k, c k ≠ 0) :
    Matrix.diagonal (fun k ↦ (c k)⁻¹) * Matrix.diagonal c = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext a b; by_cases hab : a = b
  · subst hab; simp [inv_mul_cancel₀ (hc a)]
  · simp [hab]

end Helpers

/-! ### Section 2: SVD, Schmidt Decomposition, and Reduced States -/

section SchmidtAndSVD

private lemma toEuclideanLin_eq_withLp_mulVecLin {s e : Type*} [Fintype e] [DecidableEq e]
    (M : Matrix s e ℂ) :
    (WithLp.linearEquiv 2 ℂ (s → ℂ)).toLinearMap ∘ₗ M.toEuclideanLin =
      M.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℂ (e → ℂ)).toLinearMap := by
  ext x i; simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma finrank_range_toEuclideanLin {s e : Type*} [Fintype e] [DecidableEq e]
    (M : Matrix s e ℂ) :
    Module.finrank ℂ (LinearMap.range M.toEuclideanLin) =
      Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
  let eS := WithLp.linearEquiv 2 ℂ (s → ℂ)
  let eE := WithLp.linearEquiv 2 ℂ (e → ℂ)
  have h1 := LinearMap.range_comp M.toEuclideanLin eS.toLinearMap
  have h2 : LinearMap.range (M.mulVecLin ∘ₗ eE.toLinearMap) = LinearMap.range M.mulVecLin := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [toEuclideanLin_eq_withLp_mulVecLin M] at h1
  rw [← h2, h1, LinearEquiv.finrank_map_eq]

/-- Singular value decomposition (`eq:generic_pure`) of `bipartiteMatrix ψ`: there exist
unitary matrices `Ω_S`, `Ω_E` and antitone nonnegative singular values `σ` such that
`bipartiteMatrix ψ = Ω_S * rectDiag s e σ * Ω_Eᵀ` and `schmidtRank ψ` equals the number of
strictly positive singular values. -/
theorem exists_svd_bipartiteMatrix {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (ψ : s × e → ℂ) :
    ∃ (Ω_S : Matrix.unitaryGroup s ℂ) (Ω_E : Matrix.unitaryGroup e ℂ)
      (σ : Fin (min (Fintype.card s) (Fintype.card e)) → ℝ),
      (∀ k, 0 ≤ σ k) ∧ Antitone σ ∧
      bipartiteMatrix ψ =
        (Ω_S : Matrix s s ℂ) * rectDiag s e (fun k ↦ (σ k : ℂ)) * (Ω_E : Matrix e e ℂ)ᵀ ∧
      schmidtRank ψ = (Finset.univ.filter fun k ↦ 0 < σ k).card := by
  let A : EuclideanSpace ℂ e →ₗ[ℂ] EuclideanSpace ℂ s := (bipartiteMatrix ψ).toEuclideanLin
  let eE := (EuclideanSpace.basisFun e ℂ).reindex (Fintype.equivFin e)
  let eS := (EuclideanSpace.basisFun s ℂ).reindex (Fintype.equivFin s)
  obtain ⟨U, V, hA⟩ := A.exists_linearIsometryEquiv_eq_comp_toLin_comp eE eS
  have hcS : (U : EuclideanSpace ℂ s →ₗ[ℂ] EuclideanSpace ℂ s) =
      U.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcE : (V : EuclideanSpace ℂ e →ₗ[ℂ] EuclideanSpace ℂ e) =
      V.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hcS, hcE] at hA
  let bE := (EuclideanSpace.basisFun e ℂ).toBasis
  let bS := (EuclideanSpace.basisFun s ℂ).toBasis
  let Ω_S : Matrix.unitaryGroup s ℂ := ⟨U.toMatrix bS bS, U.toMatrix_mem_unitaryGroup _ _⟩
  let Vmat : Matrix e e ℂ := V.toMatrix bE bE
  let Ω_E : Matrix.unitaryGroup e ℂ :=
    ⟨Vmatᵀ, transpose_mem_unitaryGroup (V.toMatrix_mem_unitaryGroup _ _)⟩
  let σ : Fin (min (Fintype.card s) (Fintype.card e)) → ℝ := fun k ↦ A.singularValues k
  refine ⟨Ω_S, Ω_E, σ, fun k ↦ A.singularValues_nonneg k,
    fun _ _ h ↦ A.singularValues_antitone h, ?_, ?_⟩
  · have hmat := congrArg (LinearMap.toMatrix bE bS) hA
    have hLHS : LinearMap.toMatrix bE bS A = bipartiteMatrix ψ := by
      simp only [A, Matrix.toEuclideanLin_eq_toLin_orthonormal, bE, bS, LinearMap.toMatrix_toLin]
    rw [hLHS, LinearMap.toMatrix_comp bE bS bS, LinearMap.toMatrix_comp bE bE bS] at hmat
    have hVmat : (Ω_E : Matrix e e ℂ)ᵀ = Vmat := Matrix.transpose_transpose Vmat
    rw [hmat, ← Matrix.mul_assoc, hVmat]
    congr 2
    ext i j
    rw [LinearMap.toMatrix_apply, rectDiag_apply]
    have hbe : bE j = eE (Fintype.equivFin e j) := by
      simp [bE, eE, OrthonormalBasis.reindex_apply]
    rw [hbe, ← eE.coe_toBasis, Matrix.toLin_self]
    simp only [map_sum, map_smul, eS, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.reindex_apply]
    have hrepr (l : Fin (Fintype.card s)) :
        bS.repr ((EuclideanSpace.basisFun s ℂ) ((Fintype.equivFin s).symm l)) i =
          if l = Fintype.equivFin s i then 1 else 0 := by
      change bS.repr (bS ((Fintype.equivFin s).symm l)) i = _
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; simpa using congrArg (Fintype.equivFin s) h1
      · exfalso; apply h1; simpa using congrArg (Fintype.equivFin s).symm h2
      · rfl
    simp only [Finsupp.coe_finsetSum, Finsupp.smul_apply, Finset.sum_apply, smul_eq_mul, hrepr]
    rw [Finset.sum_eq_single (Fintype.equivFin s i)
      (fun l _ hl ↦ by simp [hl]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, mul_one, Matrix.of_apply]
    split_ifs with hij
    · simp [σ, hij]
    · rfl
  · have hr_eq : schmidtRank ψ = Module.finrank ℂ (LinearMap.range A) := by
      rw [schmidtRank_def, finrank_range_toEuclideanLin]
    have hr_le : schmidtRank ψ ≤ min (Fintype.card s) (Fintype.card e) := hr_eq ▸ le_min
      ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace)
      ((LinearMap.finrank_range_le A).trans_eq finrank_euclideanSpace)
    have hfilt : (Finset.univ.filter fun k : Fin (min (Fintype.card s) (Fintype.card e)) ↦
        0 < σ k) =
        Finset.univ.filter fun k : Fin (min (Fintype.card s) (Fintype.card e)) ↦
          (k : ℕ) < schmidtRank ψ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, hr_eq]
      have hnz : A.singularValues k ≠ 0 ↔ (k : ℕ) < Module.finrank ℂ (LinearMap.range A) := by
        rw [ne_eq, A.singularValues_eq_zero_iff_le_finrank_range, not_le]
      exact ⟨fun hk ↦ hnz.mp hk.ne',
        fun hk ↦ lt_of_le_of_ne (A.singularValues_nonneg k) (hnz.mpr hk).symm⟩
    rw [hfilt]
    refine Eq.trans (by simp :
      schmidtRank ψ = (Finset.univ : Finset (Fin (schmidtRank ψ))).card) ?_
    refine Finset.card_bij (fun j _ ↦ Fin.castLE hr_le j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- A normalized bipartite pure state has Schmidt rank at least `1`. -/
theorem one_le_schmidtRank_of_isUnitVec {s e : Type*} [Fintype s] [Fintype e]
    {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) : 1 ≤ schmidtRank ψ := by
  classical
  by_contra hlt
  have h0 : schmidtRank ψ = 0 := Nat.lt_one_iff.mp (lt_of_not_ge hlt)
  rw [schmidtRank_def, Module.finrank_eq_zero_iff] at h0
  have hzero : bipartiteMatrix ψ = 0 := by
    ext i j
    have hm : (bipartiteMatrix ψ).mulVecLin (fun x ↦ if x = j then 1 else 0) ∈
        LinearMap.range (bipartiteMatrix ψ).mulVecLin := ⟨_, rfl⟩
    obtain ⟨a, ha, ham⟩ := h0 ⟨_, hm⟩
    have hm0 := (smul_eq_zero.mp (congrArg Subtype.val ham)).resolve_left ha
    simpa [Matrix.mulVec, dotProduct] using congrFun hm0 i
  have hsum : ∑ p : s × e, ‖ψ p‖ ^ 2 = 0 := Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ by
    have hij := congrArg (fun M : Matrix s e ℂ ↦ M i j) hzero
    simp [bipartiteMatrix_apply] at hij; simp [hij]
  rw [isUnitVec_iff.mp hψ] at hsum; norm_num at hsum

/-- The Schmidt rank is bounded by `min (Fintype.card s) (Fintype.card e)`. -/
theorem schmidtRank_le_min_card {s e : Type*} [Fintype s] [Fintype e]
    (ψ : s × e → ℂ) : schmidtRank ψ ≤ min (Fintype.card s) (Fintype.card e) := by
  rw [schmidtRank_def]
  exact le_min ((Submodule.finrank_le _).trans_eq (Module.finrank_pi ℂ))
    ((LinearMap.finrank_range_le _).trans_eq (Module.finrank_pi ℂ))

private lemma antitone_nonneg_pos_iff_lt {m d : ℕ} {σ : Fin m → ℝ}
    (h0 : ∀ k, 0 ≤ σ k) (hanti : Antitone σ)
    (hcard : (Finset.univ.filter fun k ↦ 0 < σ k).card = d) (k : Fin m) :
    0 < σ k ↔ (k : ℕ) < d := by
  let S := Finset.univ.filter fun k : Fin m ↦ 0 < σ k
  constructor
  · intro hk
    have hsub : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) ≤ (k : ℕ)) ⊆ S := fun j hj ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hk (hanti hj)
    have hfilt_card :
        (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) ≤ (k : ℕ)).card = (k : ℕ) + 1 := by
      rw [← Fintype.card_fin ((k : ℕ) + 1), ← Finset.card_univ]; symm
      refine Finset.card_bij (fun a _ ↦ ⟨a, by omega⟩)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp a.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦ ⟨⟨j, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)
    have hle := (Finset.card_le_card hsub).trans_eq hcard
    rw [hfilt_card] at hle; exact hle
  · intro hk; by_contra hle
    have hle0 : σ k = 0 := le_antisymm (not_lt.mp hle) (h0 k)
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (k : ℕ)) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
      by_contra hkj; linarith [hanti (not_lt.mp hkj)]
    have hfilt_le : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < (k : ℕ)).card ≤ (k : ℕ) :=
      (Finset.card_le_card_of_injOn (t := Finset.range (k : ℕ)) (fun j : Fin m ↦ (j : ℕ))
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range (k : ℕ))
    have hle' := (Finset.card_le_card hsub).trans hfilt_le
    rw [hcard] at hle'; omega

/-- Schmidt decomposition (`eq:bipartite_entangle`) of any normalized bipartite pure state `ψ`. -/
theorem exists_schmidtDecomp {s e : Type*} [Fintype s] [Fintype e] {ψ : s × e → ℂ}
    (hψ : IsUnitVec ψ) :
    1 ≤ schmidtRank ψ ∧
    schmidtRank ψ ≤ min (Fintype.card s) (Fintype.card e) ∧
    ∃ (r : Fin (schmidtRank ψ) → ℝ)
      (V_S : Matrix s (Fin (schmidtRank ψ)) ℂ)
      (V_E : Matrix e (Fin (schmidtRank ψ)) ℂ),
      (∀ k, 0 < r k) ∧ Antitone r ∧
      IsSchmidtDecomp ψ (fun k ↦ (r k : ℂ)) V_S V_E ∧
      ∑ k, ‖(r k : ℂ)‖ ^ 2 = 1 := by
  classical
  have hd1 := one_le_schmidtRank_of_isUnitVec hψ
  have hdmin := schmidtRank_le_min_card ψ
  refine ⟨hd1, hdmin, ?_⟩
  obtain ⟨Ω_S, Ω_E, σ, hσ0, hσanti, hsvd, hcard⟩ := exists_svd_bipartiteMatrix ψ
  have hpos := antitone_nonneg_pos_iff_lt hσ0 hσanti hcard.symm
  let r : Fin (schmidtRank ψ) → ℝ := fun k ↦ σ (Fin.castLE hdmin k)
  let V_S : Matrix s (Fin (schmidtRank ψ)) ℂ := Matrix.of fun i k ↦
    (Ω_S : Matrix s s ℂ) i
      ((Fintype.equivFin s).symm (Fin.castLE (hdmin.trans (min_le_left _ _)) k))
  let V_E : Matrix e (Fin (schmidtRank ψ)) ℂ := Matrix.of fun j k ↦
    (Ω_E : Matrix e e ℂ) j
      ((Fintype.equivFin e).symm (Fin.castLE (hdmin.trans (min_le_right _ _)) k))
  have hr_pos : ∀ k, 0 < r k := fun k ↦ (hpos _).mpr k.isLt
  have hVS : IsOrthonormalCols V_S := by
    rw [isOrthonormalCols_iff]; ext a b
    have hab := congrArg (fun M : Matrix s s ℂ ↦
      M ((Fintype.equivFin s).symm (Fin.castLE (hdmin.trans (min_le_left _ _)) a))
        ((Fintype.equivFin s).symm (Fin.castLE (hdmin.trans (min_le_left _ _)) b)))
      (unitary_conj_mul Ω_S)
    simpa [V_S, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.ext_iff] using hab
  have hVE : IsOrthonormalCols V_E := by
    rw [isOrthonormalCols_iff]; ext a b
    have hab := congrArg (fun M : Matrix e e ℂ ↦
      M ((Fintype.equivFin e).symm (Fin.castLE (hdmin.trans (min_le_right _ _)) a))
        ((Fintype.equivFin e).symm (Fin.castLE (hdmin.trans (min_le_right _ _)) b)))
      (unitary_conj_mul Ω_E)
    simpa [V_E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.ext_iff] using hab
  have hbm : bipartiteMatrix ψ = V_S * Matrix.diagonal (fun k ↦ (r k : ℂ)) * V_Eᵀ := by
    rw [hsvd]; ext i j; rw [mul_rectDiag_mul_transpose_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, V_S, V_E,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let f : Fin (min (Fintype.card s) (Fintype.card e)) → ℂ := fun k ↦
      (Ω_S : Matrix s s ℂ) i ((Fintype.equivFin s).symm (Fin.castLE (min_le_left _ _) k)) *
        (σ k : ℂ) *
      (Ω_E : Matrix e e ℂ) j ((Fintype.equivFin e).symm (Fin.castLE (min_le_right _ _) k))
    change ∑ k, f k = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (min (Fintype.card s) (Fintype.card e)) ↦ (k : ℕ) < schmidtRank ψ)]
    have hrest : ∑ k ∈ Finset.univ.filter
        (fun k : Fin (min (Fintype.card s) (Fintype.card e)) ↦ ¬ (k : ℕ) < schmidtRank ψ),
        f k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : σ k = 0 := le_antisymm
        (not_lt.mp fun hp ↦ (Finset.mem_filter.mp hk).2 ((hpos k).mp hp)) (hσ0 k)
      simp [f, hk0]
    rw [hrest, add_zero]; symm
    refine Finset.sum_bij (fun k _ ↦ Fin.castLE hdmin k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hnorm : ∑ k : Fin (schmidtRank ψ), ‖(r k : ℂ)‖ ^ 2 = 1 := by
    have htr1 : (bipartiteMatrix ψ * (bipartiteMatrix ψ)ᴴ).trace =
        ((∑ p : s × e, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        bipartiteMatrix_apply, Complex.ofReal_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hVEt : V_Eᵀ * (V_Eᵀ)ᴴ = 1 := by
      calc V_Eᵀ * (V_Eᵀ)ᴴ = V_Eᵀ * (V_Eᴴ)ᵀ := by congr 1
        _ = (V_Eᴴ * V_E)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = 1 := by rw [isOrthonormalCols_iff.mp hVE, Matrix.transpose_one]
    have hmul : bipartiteMatrix ψ * (bipartiteMatrix ψ)ᴴ =
        V_S * (Matrix.diagonal (fun k ↦ (r k : ℂ)) *
          (Matrix.diagonal (fun k ↦ (r k : ℂ)))ᴴ) * V_Sᴴ := by
      rw [hbm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V_Eᵀ (V_Eᵀ)ᴴ, hVEt, Matrix.one_mul]
    have htr2 : (bipartiteMatrix ψ * (bipartiteMatrix ψ)ᴴ).trace =
        ((∑ k : Fin (schmidtRank ψ), ‖(r k : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hmul, Matrix.trace_mul_cycle, isOrthonormalCols_iff.mp hVS, Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Pi.star_apply,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
    have htr := htr1.symm.trans htr2
    rw [isUnitVec_iff.mp hψ] at htr; exact Complex.ofReal_inj.mp htr.symm
  exact ⟨r, V_S, V_E, hr_pos, fun _ _ h ↦ hσanti h,
    isSchmidtDecomp_iff.mpr ⟨hVS, hVE, fun k ↦ Complex.ofReal_ne_zero.mpr (hr_pos k).ne', hbm⟩,
    hnorm⟩

/-- Any orthonormal-column matrix `V : Matrix n (Fin d) ℂ` satisfies `d ≤ Fintype.card n`. -/
theorem IsOrthonormalCols.le_card {n : Type*} {d : ℕ} [Fintype n]
    {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V) : d ≤ Fintype.card n := by
  have hinj : Function.Injective V.mulVecLin := fun x y hxy ↦ by
    have hmul := congrArg Vᴴ.mulVec hxy
    simp only [Matrix.mulVecLin_apply] at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, isOrthonormalCols_iff.mp hV,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact hmul
  calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
    _ = Module.finrank ℂ (Fin d → ℂ) := (Module.finrank_pi ℂ).symm
    _ ≤ Module.finrank ℂ (n → ℂ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card n := Module.finrank_pi ℂ

/-- Extension of an orthonormal-column matrix `V : Matrix n (Fin d) ℂ` to its orthogonal
complement `W : Matrix n (Fin (Fintype.card n - d)) ℂ`. -/
theorem exists_orthonormalCols_complement {n : Type*} {d : ℕ} [Fintype n] [DecidableEq n]
    {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V) :
    ∃ W : Matrix n (Fin (Fintype.card n - d)) ℂ,
      IsOrthonormalCols W ∧ Vᴴ * W = 0 ∧ Wᴴ * V = 0 ∧ subspaceProj V + subspaceProj W = 1 := by
  let N := Fintype.card n
  have hd : d ≤ N := hV.le_card
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card (Fin d ⊕ Fin (N - d)) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Nat.add_sub_of_le hd]
  let v : Fin d ⊕ Fin (N - d) → EuclideanSpace ℂ n :=
    Sum.elim (fun k ↦ WithLp.toLp 2 (fun i ↦ V i k)) (fun _ ↦ 0)
  have hv : Orthonormal ℂ ((Set.range Sum.inl).domRestrict v) := by
    rw [orthonormal_iff_ite]; intro a b
    obtain ⟨ka, hka⟩ := a.2; obtain ⟨kb, hkb⟩ := b.2
    have ha' : a.1 = Sum.inl ka := hka.symm; have hb' : b.1 = Sum.inl kb := hkb.symm
    simp only [Set.domRestrict_apply, ha', hb', v, Sum.elim_inl, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply]
    have hVab := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M ka kb)
      (isOrthonormalCols_iff.mp hV)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hVab
    rw [show (∑ i : n, V i kb * star (V i ka)) = if ka = kb then 1 else 0 by
      simpa [mul_comm] using hVab]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Subtype.ext (ha'.trans (h1 ▸ hb'.symm))) h2
    · exfalso; apply h1; simpa [ha', hb'] using congrArg Subtype.val h2
    · rfl
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  let W : Matrix n (Fin (N - d)) ℂ := Matrix.of fun i j ↦ (b (Sum.inr j)).ofLp i
  let U : Matrix n (Fin d ⊕ Fin (N - d)) ℂ := Matrix.of fun i x ↦ (b x).ofLp i
  have hUV : ∀ i k, U i (Sum.inl k) = V i k := fun i k ↦ by
    simpa [U, v] using congrArg (fun x : EuclideanSpace ℂ n ↦ x.ofLp i) (hb (Sum.inl k) ⟨k, rfl⟩)
  have hUW : ∀ i j, U i (Sum.inr j) = W i j := fun _ _ ↦ rfl
  have hU_left : Uᴴ * U = 1 := by
    ext x y
    have horth := (orthonormal_iff_ite.mp b.orthonormal) x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply] at horth
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using
      horth
  let eqv : n ≃ Fin d ⊕ Fin (N - d) := Fintype.equivOfCardEq <| by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hd]
  let Usq : Matrix n n ℂ := U.submatrix id eqv
  have hUsq_left : Usqᴴ * Usq = 1 := by
    ext j₁ j₂
    simpa [Usq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix _ _ ℂ ↦ M (eqv j₁) (eqv j₂)) hU_left
  have hU_right : U * Uᴴ = 1 := by
    ext i₁ i₂
    have h := congrArg (fun M : Matrix n n ℂ ↦ M i₁ i₂) (mul_eq_one_comm.mp hUsq_left)
    simp only [Usq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at h
    have h' : (∑ x : Fin d ⊕ Fin (N - d), U i₁ x * star (U i₂ x)) =
        if i₁ = i₂ then 1 else 0 := by
      rw [← Fintype.sum_equiv eqv _ (fun x ↦ U i₁ x * star (U i₂ x)) (fun _ ↦ rfl)]
      exact h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_sum_type] using h'
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rw [isOrthonormalCols_iff]; ext j₁ j₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hUW] using
      congrArg (fun M : Matrix _ _ ℂ ↦ M (Sum.inr j₁) (Sum.inr j₂)) hU_left
  · ext k j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hUV, hUW] using
      congrArg (fun M : Matrix _ _ ℂ ↦ M (Sum.inl k) (Sum.inr j)) hU_left
  · ext j k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hUV, hUW] using
      congrArg (fun M : Matrix _ _ ℂ ↦ M (Sum.inr j) (Sum.inl k)) hU_left
  · ext i₁ i₂
    simpa [subspaceProj_def, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_sum_type, hUV, hUW] using
      congrArg (fun M : Matrix n n ℂ ↦ M i₁ i₂) hU_right

/-- Reduced state on subsystem `S` (`app:eq:reduced`) from a Schmidt decomposition. -/
theorem reducedLeft_pureState_of_isSchmidtDecomp {s e : Type*} [Fintype s] [Fintype e]
    {d : ℕ} {ψ : s × e → ℂ} {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E) :
    reducedLeft (CStarMatrix.pureState ψ) =
      CStarMatrix.ofMatrix
        (V_S * Matrix.diagonal (fun k ↦ ((‖c k‖ ^ 2 : ℝ) : ℂ)) * V_Sᴴ) := by
  obtain ⟨_, hVE, _, hbm⟩ := isSchmidtDecomp_iff.mp hsch
  rw [reducedLeft_def, CStarMatrix.partialTraceRightCP_def, ofMatrix_symm_pureState,
    Matrix.partialTraceRight_pureVecDensity, ← bipartiteMatrix_def]
  congr 1
  have hVEt : V_Eᵀ * (V_Eᵀ)ᴴ = 1 := by
    calc V_Eᵀ * (V_Eᵀ)ᴴ = V_Eᵀ * (V_Eᴴ)ᵀ := by congr 1
      _ = (V_Eᴴ * V_E)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [isOrthonormalCols_iff.mp hVE, Matrix.transpose_one]
  have hdiag : Matrix.diagonal c * (Matrix.diagonal c)ᴴ =
      Matrix.diagonal (fun k ↦ ((‖c k‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext k
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hbm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V_Eᵀ (V_Eᵀ)ᴴ, hVEt, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal c), hdiag]

/-- Reduced state on subsystem `E` (`app:eq:reduced`) from a Schmidt decomposition. -/
theorem reducedRight_pureState_of_isSchmidtDecomp {s e : Type*} [Fintype s] [Fintype e]
    {d : ℕ} {ψ : s × e → ℂ} {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E) :
    reducedRight (CStarMatrix.pureState ψ) =
      CStarMatrix.ofMatrix
        (V_E * Matrix.diagonal (fun k ↦ ((‖c k‖ ^ 2 : ℝ) : ℂ)) * V_Eᴴ) := by
  obtain ⟨hVS, _, _, hbm⟩ := isSchmidtDecomp_iff.mp hsch
  rw [reducedRight_def, CStarMatrix.partialTraceLeftCP_def, ofMatrix_symm_pureState,
    Matrix.partialTraceLeft_pureVecDensity, ← bipartiteMatrix_def]
  congr 1
  have hdiag : (Matrix.diagonal c)ᴴ * Matrix.diagonal c =
      Matrix.diagonal (fun k ↦ ((‖c k‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext k
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hbm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hinner : (V_Eᵀ)ᴴ * ((Matrix.diagonal c)ᴴ * (V_Sᴴ * (V_S * (Matrix.diagonal c * V_Eᵀ)))) =
      (V_Eᵀ)ᴴ * (Matrix.diagonal (fun k ↦ ((‖c k‖ ^ 2 : ℝ) : ℂ)) * V_Eᵀ) := by
    rw [← Matrix.mul_assoc V_Sᴴ V_S, isOrthonormalCols_iff.mp hVS, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal c)ᴴ, hdiag]
  simp only [Matrix.mul_assoc]
  rw [hinner, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  have hVEt : ((V_Eᵀ)ᴴ)ᵀ = V_Eᴴ := by ext k j; simp
  rw [hVEt, Matrix.mul_assoc]

end SchmidtAndSVD

/-! ### Section 3: Product-State Criterion -/

section ProductState

/-- A normalized bipartite pure state `ψ` is a product state `u ⊗ v` iff its Schmidt rank is `1`.
-/
theorem isProductState_iff_schmidtRank_eq_one {s e : Type*} [Fintype s] [Fintype e]
    {ψ : s × e → ℂ} (hψ : IsUnitVec ψ) :
    (∃ (u : s → ℂ) (v : e → ℂ), IsUnitVec u ∧ IsUnitVec v ∧ ψ = fun p ↦ u p.1 * v p.2) ↔
      schmidtRank ψ = 1 := by
  constructor
  · rintro ⟨u, v, _, _, rfl⟩
    have h1 := one_le_schmidtRank_of_isUnitVec hψ
    have hle : schmidtRank (fun p : s × e ↦ u p.1 * v p.2) ≤ 1 := by
      rw [schmidtRank_def]
      have hsub : LinearMap.range (bipartiteMatrix (fun p : s × e ↦ u p.1 * v p.2)).mulVecLin ≤
          Submodule.span ℂ {u} := by
        rintro _ ⟨x, rfl⟩
        have hvec : (bipartiteMatrix (fun p : s × e ↦ u p.1 * v p.2)).mulVecLin x =
            (∑ j : e, v j * x j) • u := by
          ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            bipartiteMatrix_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        exact hvec ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact (Submodule.finrank_mono hsub).trans
        ((finrank_span_le_card ({u} : Set (s → ℂ))).trans (by simp))
    omega
  · intro hd
    obtain ⟨_, _, r, V_S, V_E, _, _, hsch, hnorm⟩ := exists_schmidtDecomp hψ
    obtain ⟨hVS, hVE, _, hbm⟩ := isSchmidtDecomp_iff.mp hsch
    let k₀ : Fin (schmidtRank ψ) := ⟨0, hd ▸ Nat.zero_lt_one⟩
    have hk_uniq : ∀ k : Fin (schmidtRank ψ), k = k₀ := fun k ↦ by ext; have := k.isLt; omega
    have hc_norm : ‖(r k₀ : ℂ)‖ ^ 2 = 1 := by
      simpa [Finset.sum_eq_single k₀ (fun k _ hk ↦ absurd (hk_uniq k) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h)] using hnorm
    refine ⟨fun i ↦ V_S i k₀, fun j ↦ (r k₀ : ℂ) * V_E j k₀, ?_, ?_, ?_⟩
    · rw [isUnitVec_iff]
      have h1 := congrArg (fun M : Matrix (Fin (schmidtRank ψ)) (Fin (schmidtRank ψ)) ℂ ↦
        (M k₀ k₀).re) (isOrthonormalCols_iff.mp hVS)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Complex.one_re] at h1
      convert h1 using 1; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    · rw [isUnitVec_iff]
      have h1 := congrArg (fun M : Matrix (Fin (schmidtRank ψ)) (Fin (schmidtRank ψ)) ℂ ↦
        (M k₀ k₀).re) (isOrthonormalCols_iff.mp hVE)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Complex.one_re] at h1
      have hsumE : ∑ j : e, ‖V_E j k₀‖ ^ 2 = 1 := by
        convert h1 using 1; rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, hc_norm, hsumE, one_mul]
    · ext ⟨i, j⟩
      have hij := congrArg (fun M : Matrix s e ℂ ↦ M i j) hbm
      rw [bipartiteMatrix_apply] at hij; rw [hij]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ absurd (hk_uniq k) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; ring

end ProductState

/-! ### Section 4: Paris (2005) Unitary Envariance Characterization -/

section ParisUnitary

/-- Paris's transformed matrix equation (`eq:envariance_unitary_relation`):
given `Ψ = Ω_S * S * Ω_Eᵀ`, `(U_S ⊗ U_E) |ψ⟩ = |ψ⟩` holds iff `R_S * S = S * R_E^*`, where
`R_S = Ω_Sᴴ * U_S * Ω_S` and `R_E = Ω_Eᴴ * U_E * Ω_E`. -/
theorem paris_rs_sigma_eq_iff {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ψ : s × e → ℂ}
    {Ω_S : Matrix.unitaryGroup s ℂ} {Ω_E : Matrix.unitaryGroup e ℂ}
    {S : Matrix s e ℂ}
    (hψ : bipartiteMatrix ψ = (Ω_S : Matrix s s ℂ) * S * (Ω_E : Matrix e e ℂ)ᵀ)
    (U_S : Matrix.unitaryGroup s ℂ) (U_E : Matrix.unitaryGroup e ℂ) :
    ((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *ᵥ ψ = ψ ↔
      ((Ω_S : Matrix s s ℂ)ᴴ * (U_S : Matrix s s ℂ) * (Ω_S : Matrix s s ℂ)) * S =
        S * starEntrywise
          ((Ω_E : Matrix e e ℂ)ᴴ * (U_E : Matrix e e ℂ) * (Ω_E : Matrix e e ℂ)) := by
  let R_S : Matrix.unitaryGroup s ℂ := ⟨(Ω_S : Matrix s s ℂ)ᴴ * (U_S : Matrix s s ℂ) *
    (Ω_S : Matrix s s ℂ), Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem Ω_S.2) U_S.2)
      Ω_S.2⟩
  let R_E : Matrix.unitaryGroup e ℂ := ⟨(Ω_E : Matrix e e ℂ)ᴴ * (U_E : Matrix e e ℂ) *
    (Ω_E : Matrix e e ℂ), Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem Ω_E.2) U_E.2)
      Ω_E.2⟩
  have hREt : (R_E : Matrix e e ℂ)ᵀ =
      (Ω_E : Matrix e e ℂ)ᵀ * (U_E : Matrix e e ℂ)ᵀ * starEntrywise (Ω_E : Matrix e e ℂ) := by
    have hstar : ((Ω_E : Matrix e e ℂ)ᴴ)ᵀ = starEntrywise (Ω_E : Matrix e e ℂ) := by ext i j; simp
    change ((Ω_E : Matrix e e ℂ)ᴴ * (U_E : Matrix e e ℂ) * (Ω_E : Matrix e e ℂ))ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hstar, Matrix.mul_assoc]
  rw [← bipartiteMatrix_inj, bipartiteMatrix_kronecker_mulVec, hψ]
  constructor
  · intro h
    have h1 := congrArg (fun M : Matrix s e ℂ ↦ (Ω_S : Matrix s s ℂ)ᴴ * M *
      starEntrywise (Ω_E : Matrix e e ℂ)) h
    have hL : (Ω_S : Matrix s s ℂ)ᴴ *
        ((U_S : Matrix s s ℂ) * ((Ω_S : Matrix s s ℂ) * S * (Ω_E : Matrix e e ℂ)ᵀ) *
          (U_E : Matrix e e ℂ)ᵀ) *
        starEntrywise (Ω_E : Matrix e e ℂ) =
        (R_S : Matrix s s ℂ) * S * (R_E : Matrix e e ℂ)ᵀ := by
      change _ = ((Ω_S : Matrix s s ℂ)ᴴ * (U_S : Matrix s s ℂ) * (Ω_S : Matrix s s ℂ)) * S *
        (R_E : Matrix e e ℂ)ᵀ
      rw [hREt]; simp only [Matrix.mul_assoc]
    have hR : (Ω_S : Matrix s s ℂ)ᴴ * ((Ω_S : Matrix s s ℂ) * S * (Ω_E : Matrix e e ℂ)ᵀ) *
        starEntrywise (Ω_E : Matrix e e ℂ) = S := by
      simp only [Matrix.mul_assoc, transpose_mul_starEntrywise_of_unitary, Matrix.mul_one]
      rw [← Matrix.mul_assoc (Ω_S : Matrix s s ℂ)ᴴ, unitary_conj_mul, Matrix.one_mul]
    rw [hL, hR] at h1
    have h2 : (R_S : Matrix s s ℂ) * S = S * starEntrywise (R_E : Matrix e e ℂ) := by
      simpa only [Matrix.mul_assoc, transpose_mul_starEntrywise_of_unitary, Matrix.mul_one] using
        congrArg (fun M : Matrix s e ℂ ↦ M * starEntrywise (R_E : Matrix e e ℂ)) h1
    exact h2
  · intro h
    have h' : (R_S : Matrix s s ℂ) * S = S * starEntrywise (R_E : Matrix e e ℂ) := h
    have h1 : (R_S : Matrix s s ℂ) * S * (R_E : Matrix e e ℂ)ᵀ = S := by
      rw [h', Matrix.mul_assoc, starEntrywise_mul_transpose_of_unitary, Matrix.mul_one]
    have h2 := congrArg (fun M : Matrix s e ℂ ↦
      (Ω_S : Matrix s s ℂ) * M * (Ω_E : Matrix e e ℂ)ᵀ) h1
    have hL : (Ω_S : Matrix s s ℂ) * ((R_S : Matrix s s ℂ) * S * (R_E : Matrix e e ℂ)ᵀ) *
        (Ω_E : Matrix e e ℂ)ᵀ =
        (U_S : Matrix s s ℂ) * ((Ω_S : Matrix s s ℂ) * S * (Ω_E : Matrix e e ℂ)ᵀ) *
          (U_E : Matrix e e ℂ)ᵀ := by
      change (Ω_S : Matrix s s ℂ) *
          (((Ω_S : Matrix s s ℂ)ᴴ * (U_S : Matrix s s ℂ) * (Ω_S : Matrix s s ℂ)) * S *
            (R_E : Matrix e e ℂ)ᵀ) * (Ω_E : Matrix e e ℂ)ᵀ = _
      rw [hREt]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Ω_S : Matrix s s ℂ), unitary_mul_conj, Matrix.one_mul,
        starEntrywise_mul_transpose_of_unitary, Matrix.mul_one]
    exact hL ▸ h2

private lemma unitary_mul_isOrthonormalCols_of_comp_eq_zero {n : Type*} {d : ℕ}
    [Fintype n] [DecidableEq n] {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    (U : Matrix n n ℂ) (hQ : compProj V * U * subspaceProj V = 0) :
    U * V = V * (Vᴴ * U * V) := by
  have hPV : subspaceProj V * V = V := by
    simp only [subspaceProj_def, Matrix.mul_assoc, isOrthonormalCols_iff.mp hV, Matrix.mul_one]
  have hPQ : subspaceProj V + compProj V = 1 := by simp [compProj_def]
  calc U * V = (subspaceProj V + compProj V) * U * V := by rw [hPQ, Matrix.one_mul]
    _ = subspaceProj V * U * V + compProj V * U * (subspaceProj V * V) := by
        rw [Matrix.add_mul, Matrix.add_mul, hPV]
    _ = V * (Vᴴ * U * V) := by
        rw [← Matrix.mul_assoc (compProj V * U), hQ, Matrix.zero_mul, add_zero]
        simp only [subspaceProj_def, Matrix.mul_assoc]

/-- If `U` is unitary and `compProj V * U * subspaceProj V = 0`, then `U` is block-diagonal
(`subspaceProj V * U * compProj V = 0`) and its `d × d` restriction `Vᴴ * U * V` is unitary. -/
theorem isOrthonormalCols_mul_unitary_subspace_of_comp_eq_zero {n : Type*} {d : ℕ}
    [Fintype n] [DecidableEq n] {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    (U : Matrix.unitaryGroup n ℂ)
    (hQ : compProj V * (U : Matrix n n ℂ) * subspaceProj V = 0) :
    subspaceProj V * (U : Matrix n n ℂ) * compProj V = 0 ∧
      Vᴴ * (U : Matrix n n ℂ) * V ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  let P := subspaceProj V; let Q := compProj V; let Um : Matrix n n ℂ := U; let Ud := Vᴴ * Um * V
  have hPh : Pᴴ = P := (isHermitian_subspaceProj V).eq
  have hQh : Qᴴ = Q := (isHermitian_compProj V).eq
  have hPQ_add : P + Q = 1 := by simp [P, Q, compProj_def]
  have hUV : Um * V = V * Ud := unitary_mul_isOrthonormalCols_of_comp_eq_zero hV Um hQ
  have hUd_left : Udᴴ * Ud = 1 := by
    calc Udᴴ * Ud = Udᴴ * (Vᴴ * V) * Ud := by rw [isOrthonormalCols_iff.mp hV, Matrix.mul_one]
      _ = (Um * V)ᴴ * (Um * V) := by
          rw [hUV]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * (Umᴴ * Um) * V := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [unitary_conj_mul U, Matrix.mul_one, isOrthonormalCols_iff.mp hV]
  have hUd_right : Ud * Udᴴ = 1 := mul_eq_one_comm.mp hUd_left
  let A := P * Um * P; let B := P * Um * Q
  have hAAh : A * Aᴴ = P := by
    have hA : A = V * Ud * Vᴴ := by simp only [A, P, subspaceProj_def, Ud, Matrix.mul_assoc]
    rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, isOrthonormalCols_iff.mp hV, Matrix.one_mul,
      ← Matrix.mul_assoc Ud Udᴴ, hUd_right, Matrix.one_mul, ← subspaceProj_def]
  have hABh : (A + B) * (A + B)ᴴ = P := by
    have hAB : A + B = P * Um := by
      calc A + B = P * Um * (P + Q) := by simp only [A, B, Matrix.mul_add]
        _ = P * Um := by rw [hPQ_add, Matrix.mul_one]
    rw [hAB, Matrix.conjTranspose_mul, hPh]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Um Umᴴ, unitary_mul_conj U, Matrix.one_mul, subspaceProj_mul_self hV]
  have hAB_orth : A * Bᴴ = 0 := by
    simp only [A, B, Matrix.conjTranspose_mul, hPh, hQh, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Q, subspaceProj_mul_compProj hV, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_zero]
  have hBA_orth : B * Aᴴ = 0 := by
    simp only [A, B, Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, compProj_mul_subspaceProj hV, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_zero]
  have hBBh : B * Bᴴ = 0 := by
    have hexp : (A + B) * (A + B)ᴴ = A * Aᴴ + A * Bᴴ + B * Aᴴ + B * Bᴴ := by
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    rw [hABh, hAAh, hAB_orth, hBA_orth, add_zero, add_zero] at hexp
    exact (add_left_cancel (show P + 0 = P + B * Bᴴ by rw [add_zero]; exact hexp)).symm
  refine ⟨eq_zero_of_mul_conjTranspose_eq_zero hBBh, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact hUd_right

/-- Symmetric companion to `isOrthonormalCols_mul_unitary_subspace_of_comp_eq_zero`. -/
theorem isOrthonormalCols_mul_unitary_subspace_of_sub_comp_eq_zero {n : Type*} {d : ℕ}
    [Fintype n] [DecidableEq n] {V : Matrix n (Fin d) ℂ} (hV : IsOrthonormalCols V)
    (U : Matrix.unitaryGroup n ℂ)
    (hQ : subspaceProj V * (U : Matrix n n ℂ) * compProj V = 0) :
    compProj V * (U : Matrix n n ℂ) * subspaceProj V = 0 ∧
      Vᴴ * (U : Matrix n n ℂ) * V ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hUstar : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ := by
    simp [Matrix.star_eq_conjTranspose]
  have hQ' : compProj V * ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
      subspaceProj V = 0 := by
    rw [hUstar]
    simpa only [Matrix.conjTranspose_mul, (isHermitian_compProj V).eq,
      (isHermitian_subspaceProj V).eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hQ
  obtain ⟨h1, h2⟩ := isOrthonormalCols_mul_unitary_subspace_of_comp_eq_zero hV (star U) hQ'
  rw [hUstar] at h1 h2
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_mul, (isHermitian_compProj V).eq,
      (isHermitian_subspaceProj V).eq, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1
  · have h2' : (Vᴴ * (U : Matrix n n ℂ) * V)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using h2
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem h2'

/-- Paris's (2005) unitary envariance characterization (`eq:unitaryform`):
under `IsSchmidtDecomp ψ c V_S V_E`, `(U_S ⊗ U_E) |ψ⟩ = |ψ⟩` iff both `U_S` and `U_E` preserve
the Schmidt support subspaces and the `d × d` blocks satisfy
`(V_Sᴴ * U_S * V_S) * diagonal c = diagonal c * (V_Eᴴ * U_E * V_E)^*`. -/
theorem paris_unitary_envariance_iff {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {d : ℕ} {ψ : s × e → ℂ} {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E)
    (U_S : Matrix.unitaryGroup s ℂ) (U_E : Matrix.unitaryGroup e ℂ) :
    ((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *ᵥ ψ = ψ ↔
      compProj V_S * (U_S : Matrix s s ℂ) * subspaceProj V_S = 0 ∧
      subspaceProj V_S * (U_S : Matrix s s ℂ) * compProj V_S = 0 ∧
      compProj V_E * (U_E : Matrix e e ℂ) * subspaceProj V_E = 0 ∧
      subspaceProj V_E * (U_E : Matrix e e ℂ) * compProj V_E = 0 ∧
      (V_Sᴴ * (U_S : Matrix s s ℂ) * V_S) * Matrix.diagonal c =
        Matrix.diagonal c * starEntrywise (V_Eᴴ * (U_E : Matrix e e ℂ) * V_E) := by
  obtain ⟨hVS, hVE, hc, hbm⟩ := isSchmidtDecomp_iff.mp hsch
  let D := Matrix.diagonal c
  have hVE_t : V_Eᵀ * starEntrywise V_E = 1 := by
    calc V_Eᵀ * starEntrywise V_E = V_Eᵀ * (V_Eᴴ)ᵀ := by congr 1
      _ = (V_Eᴴ * V_E)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [isOrthonormalCols_iff.mp hVE, Matrix.transpose_one]
  rw [← bipartiteMatrix_inj, bipartiteMatrix_kronecker_mulVec, hbm]
  constructor
  · intro h
    have h' : (U_S : Matrix s s ℂ) * (V_S * D * V_Eᵀ) =
        (V_S * D * V_Eᵀ) * starEntrywise (U_E : Matrix e e ℂ) := by
      have h1 := congrArg (fun M : Matrix s e ℂ ↦ M * starEntrywise (U_E : Matrix e e ℂ)) h
      simpa only [Matrix.mul_assoc, transpose_mul_starEntrywise_of_unitary, Matrix.mul_one] using
        h1
    have hQS : compProj V_S * (U_S : Matrix s s ℂ) * subspaceProj V_S = 0 := by
      have hQS_V : compProj V_S * V_S = 0 := by
        rw [compProj_def, Matrix.sub_mul, Matrix.one_mul, subspaceProj_def, Matrix.mul_assoc,
          isOrthonormalCols_iff.mp hVS, Matrix.mul_one, sub_self]
      have h1 := congrArg (fun M : Matrix s e ℂ ↦
        compProj V_S * M * starEntrywise V_E * Matrix.diagonal (fun k ↦ (c k)⁻¹)) h'
      have hL : compProj V_S * ((U_S : Matrix s s ℂ) * (V_S * D * V_Eᵀ)) *
          starEntrywise V_E * Matrix.diagonal (fun k ↦ (c k)⁻¹) =
          compProj V_S * (U_S : Matrix s s ℂ) * V_S := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V_Eᵀ (starEntrywise V_E), hVE_t, Matrix.one_mul,
          diagonal_mul_inv_eq_one hc, Matrix.mul_one]
      have hR : compProj V_S * (V_S * D * V_Eᵀ * starEntrywise (U_E : Matrix e e ℂ)) *
          starEntrywise V_E * Matrix.diagonal (fun k ↦ (c k)⁻¹) = 0 := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (compProj V_S) V_S, hQS_V, Matrix.zero_mul]
      rw [hL, hR] at h1
      calc compProj V_S * (U_S : Matrix s s ℂ) * subspaceProj V_S
          = (compProj V_S * (U_S : Matrix s s ℂ) * V_S) * V_Sᴴ := by
              simp only [subspaceProj_def, Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.zero_mul]
    obtain ⟨hPS, _⟩ := isOrthonormalCols_mul_unitary_subspace_of_comp_eq_zero hVS U_S hQS
    have hstar : starEntrywise (V_Sᴴ * (U_S : Matrix s s ℂ) * V_S) * starEntrywise D * V_Eᴴ =
        starEntrywise D * V_Eᴴ * (U_E : Matrix e e ℂ) := by
      have h1 := congrArg (fun M : Matrix s e ℂ ↦ V_Sᴴ * M) h'
      have hL : V_Sᴴ * ((U_S : Matrix s s ℂ) * (V_S * D * V_Eᵀ)) =
          (V_Sᴴ * (U_S : Matrix s s ℂ) * V_S) * D * V_Eᵀ := by simp only [Matrix.mul_assoc]
      have hR : V_Sᴴ * (V_S * D * V_Eᵀ * starEntrywise (U_E : Matrix e e ℂ)) =
          D * V_Eᵀ * starEntrywise (U_E : Matrix e e ℂ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V_Sᴴ V_S, isOrthonormalCols_iff.mp hVS, Matrix.one_mul]
      rw [hL, hR] at h1
      simpa only [starEntrywise_mul, starEntrywise_transpose, starEntrywise_starEntrywise] using
        congrArg starEntrywise h1
    have hPE : subspaceProj V_E * (U_E : Matrix e e ℂ) * compProj V_E = 0 := by
      have hVE_Q : V_Eᴴ * compProj V_E = 0 := by
        rw [compProj_def, Matrix.mul_sub, Matrix.mul_one, subspaceProj_def, ← Matrix.mul_assoc,
          isOrthonormalCols_iff.mp hVE, Matrix.one_mul, sub_self]
      have hc' : ∀ k, star (c k) ≠ 0 := fun k ↦ star_ne_zero.mpr (hc k)
      have h1 := congrArg (fun M : Matrix (Fin d) e ℂ ↦
        Matrix.diagonal (fun k ↦ (star (c k))⁻¹) * (M * compProj V_E)) hstar
      have hL : Matrix.diagonal (fun k ↦ (star (c k))⁻¹) *
          (starEntrywise (V_Sᴴ * (U_S : Matrix s s ℂ) * V_S) * starEntrywise D * V_Eᴴ *
            compProj V_E) = 0 := by
        simp only [Matrix.mul_assoc]
        rw [hVE_Q, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
      have hR : Matrix.diagonal (fun k ↦ (star (c k))⁻¹) *
          (starEntrywise D * V_Eᴴ * (U_E : Matrix e e ℂ) * compProj V_E) =
          V_Eᴴ * (U_E : Matrix e e ℂ) * compProj V_E := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc _ (starEntrywise D), starEntrywise_diagonal,
          diagonal_inv_mul_eq_one hc', Matrix.one_mul]
      rw [hL, hR] at h1
      calc subspaceProj V_E * (U_E : Matrix e e ℂ) * compProj V_E
          = V_E * (V_Eᴴ * (U_E : Matrix e e ℂ) * compProj V_E) := by
              simp only [subspaceProj_def, Matrix.mul_assoc]
        _ = 0 := by rw [← h1, Matrix.mul_zero]
    obtain ⟨hQE, _⟩ := isOrthonormalCols_mul_unitary_subspace_of_sub_comp_eq_zero hVE U_E hPE
    have hblock : (V_Sᴴ * (U_S : Matrix s s ℂ) * V_S) * D =
        D * starEntrywise (V_Eᴴ * (U_E : Matrix e e ℂ) * V_E) := by
      have h1 := congrArg (fun M : Matrix s e ℂ ↦ V_Sᴴ * M * starEntrywise V_E) h'
      have hL : V_Sᴴ * ((U_S : Matrix s s ℂ) * (V_S * D * V_Eᵀ)) * starEntrywise V_E =
          (V_Sᴴ * (U_S : Matrix s s ℂ) * V_S) * D := by
        simp only [Matrix.mul_assoc]
        rw [hVE_t, Matrix.mul_one]
      have hR : V_Sᴴ * (V_S * D * V_Eᵀ * starEntrywise (U_E : Matrix e e ℂ)) *
          starEntrywise V_E = D * starEntrywise (V_Eᴴ * (U_E : Matrix e e ℂ) * V_E) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V_Sᴴ V_S, isOrthonormalCols_iff.mp hVS, Matrix.one_mul,
          ← starEntrywise_conjTranspose]
        simp only [← starEntrywise_mul]
      rw [hL, hR] at h1; exact h1
    exact ⟨hQS, hPS, hQE, hPE, hblock⟩
  · rintro ⟨hQS, _, hQE, _, hblock⟩
    obtain ⟨_, hUS_unit⟩ := isOrthonormalCols_mul_unitary_subspace_of_comp_eq_zero hVS U_S hQS
    obtain ⟨_, hUE_unit⟩ := isOrthonormalCols_mul_unitary_subspace_of_comp_eq_zero hVE U_E hQE
    let U_Sd : Matrix.unitaryGroup (Fin d) ℂ := ⟨V_Sᴴ * (U_S : Matrix s s ℂ) * V_S, hUS_unit⟩
    let U_Ed : Matrix.unitaryGroup (Fin d) ℂ := ⟨V_Eᴴ * (U_E : Matrix e e ℂ) * V_E, hUE_unit⟩
    have hUSV : (U_S : Matrix s s ℂ) * V_S = V_S * (U_Sd : Matrix (Fin d) (Fin d) ℂ) :=
      unitary_mul_isOrthonormalCols_of_comp_eq_zero hVS (U_S : Matrix s s ℂ) hQS
    have hUEV : (U_E : Matrix e e ℂ) * V_E = V_E * (U_Ed : Matrix (Fin d) (Fin d) ℂ) :=
      unitary_mul_isOrthonormalCols_of_comp_eq_zero hVE (U_E : Matrix e e ℂ) hQE
    have hconj_t : (U_Sd : Matrix (Fin d) (Fin d) ℂ) * D * (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ =
        D := by
      change (V_Sᴴ * (U_S : Matrix s s ℂ) * V_S) * D * (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ = D
      rw [hblock, Matrix.mul_assoc]
      change D * (starEntrywise (U_Ed : Matrix (Fin d) (Fin d) ℂ) *
        (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ) = D
      rw [starEntrywise_mul_transpose_of_unitary, Matrix.mul_one]
    have hVE_UEt : V_Eᵀ * (U_E : Matrix e e ℂ)ᵀ = (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ * V_Eᵀ := by
      rw [← Matrix.transpose_mul, hUEV, Matrix.transpose_mul]
    calc (U_S : Matrix s s ℂ) * (V_S * D * V_Eᵀ) * (U_E : Matrix e e ℂ)ᵀ
        = ((U_S : Matrix s s ℂ) * V_S) * D * (V_Eᵀ * (U_E : Matrix e e ℂ)ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = V_S * ((U_Sd : Matrix (Fin d) (Fin d) ℂ) * D *
            (U_Ed : Matrix (Fin d) (Fin d) ℂ)ᵀ) * V_Eᵀ := by
            rw [hUSV, hVE_UEt]; simp only [Matrix.mul_assoc]
      _ = V_S * D * V_Eᵀ := by rw [hconj_t]

private lemma equal_schmidt_weight_block_diag {d : ℕ} {r : Fin d → ℝ} (hr : ∀ k, 0 < r k)
    {U_Sd U_Ed : Matrix (Fin d) (Fin d) ℂ}
    (hUS : U_Sd ∈ Matrix.unitaryGroup (Fin d) ℂ) (hUE : U_Ed ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hblock : U_Sd * Matrix.diagonal (fun k ↦ (r k : ℂ)) =
      Matrix.diagonal (fun k ↦ (r k : ℂ)) * starEntrywise U_Ed) :
    (∀ k ℓ, r k ≠ r ℓ → U_Sd k ℓ = 0 ∧ U_Ed k ℓ = 0) ∧ U_Ed = starEntrywise U_Sd := by
  let D := Matrix.diagonal (fun k : Fin d ↦ (r k : ℂ))
  have hDh : Dᴴ = D := by rw [Matrix.diagonal_conjTranspose]; congr 1; funext k; simp
  have hUE_star : starEntrywise U_Ed * (starEntrywise U_Ed)ᴴ = 1 :=
    unitary_mul_conj ⟨starEntrywise U_Ed, starEntrywise_unitary hUE⟩
  have hD2_comm : U_Sd * (D * D) = (D * D) * U_Sd := by
    have hprod := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M * Mᴴ) hblock
    have hL : (U_Sd * D) * (U_Sd * D)ᴴ = U_Sd * (D * D) * U_Sdᴴ := by
      rw [Matrix.conjTranspose_mul, hDh]; simp only [Matrix.mul_assoc]
    have hR : (D * starEntrywise U_Ed) * (D * starEntrywise U_Ed)ᴴ = D * D := by
      rw [Matrix.conjTranspose_mul, hDh]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (starEntrywise U_Ed), hUE_star, Matrix.one_mul]
    rw [hL, hR] at hprod
    have h2 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M * U_Sd) hprod
    simpa only [Matrix.mul_assoc, unitary_conj_mul ⟨U_Sd, hUS⟩, Matrix.mul_one] using h2
  have hne_zero : ∀ k ℓ, r k ≠ r ℓ → U_Sd k ℓ = 0 ∧ U_Ed k ℓ = 0 := fun k ℓ hne ↦ by
    have hkℓ := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k ℓ) hD2_comm
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at hkℓ
    have hdiff : ((r ℓ : ℂ) ^ 2 - (r k : ℂ) ^ 2) * U_Sd k ℓ = 0 := by
      simp_rw [← sq] at hkℓ
      linear_combination hkℓ
    have hsq_ne : (r ℓ : ℂ) ^ 2 - (r k : ℂ) ^ 2 ≠ 0 := fun hz ↦ by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub] at hz
      have hreal : r ℓ ^ 2 = r k ^ 2 := sub_eq_zero.mp (Complex.ofReal_inj.mp hz)
      exact hne ((sq_eq_sq₀ (hr ℓ).le (hr k).le).mp hreal).symm
    have hSd0 : U_Sd k ℓ = 0 := (mul_eq_zero.mp hdiff).resolve_left hsq_ne
    have hblk := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k ℓ) hblock
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, starEntrywise_apply, hSd0,
      zero_mul] at hblk
    have hst : star (U_Ed k ℓ) = 0 :=
      (mul_eq_zero.mp hblk.symm).resolve_left (Complex.ofReal_ne_zero.mpr (hr k).ne')
    exact ⟨hSd0, by simpa using congrArg star hst⟩
  refine ⟨hne_zero, ?_⟩
  ext k ℓ; rw [starEntrywise_apply]
  by_cases hEq : r k = r ℓ
  · have hblk := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k ℓ) hblock
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, starEntrywise_apply, hEq] at hblk
    have hcancel : U_Sd k ℓ = star (U_Ed k ℓ) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr ℓ).ne')
      linear_combination hblk
    simpa using (congrArg star hcancel).symm
  · obtain ⟨hSd0, hEd0⟩ := hne_zero k ℓ hEq; simp [hSd0, hEd0]

/-- Positive-coefficient specialization (`eq:unitaryform`) of `paris_unitary_envariance_iff`:
when `c k = (r k : ℂ)` with `0 < r k`, `(U_S ⊗ U_E) |ψ⟩ = |ψ⟩` holds iff `U_S` and `U_E` preserve
the Schmidt support subspaces, act block-diagonally across distinct Schmidt weights (`r k ≠ r ℓ`),
and satisfy `V_Eᴴ * U_E * V_E = (V_Sᴴ * U_S * V_S)^*`. -/
theorem paris_unitary_envariance_pos_iff {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {d : ℕ} {ψ : s × e → ℂ} {r : Fin d → ℝ}
    (hr : ∀ k, 0 < r k) {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ (fun k ↦ (r k : ℂ)) V_S V_E)
    (U_S : Matrix.unitaryGroup s ℂ) (U_E : Matrix.unitaryGroup e ℂ) :
    ((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *ᵥ ψ = ψ ↔
      compProj V_S * (U_S : Matrix s s ℂ) * subspaceProj V_S = 0 ∧
      subspaceProj V_S * (U_S : Matrix s s ℂ) * compProj V_S = 0 ∧
      compProj V_E * (U_E : Matrix e e ℂ) * subspaceProj V_E = 0 ∧
      subspaceProj V_E * (U_E : Matrix e e ℂ) * compProj V_E = 0 ∧
      (∀ k ℓ, r k ≠ r ℓ →
        (V_Sᴴ * (U_S : Matrix s s ℂ) * V_S) k ℓ = 0 ∧
        (V_Eᴴ * (U_E : Matrix e e ℂ) * V_E) k ℓ = 0) ∧
      V_Eᴴ * (U_E : Matrix e e ℂ) * V_E =
        starEntrywise (V_Sᴴ * (U_S : Matrix s s ℂ) * V_S) := by
  rw [paris_unitary_envariance_iff hsch]
  obtain ⟨hVS, hVE, _, _⟩ := isSchmidtDecomp_iff.mp hsch
  constructor
  · rintro ⟨hQS, hPS, hQE, hPE, hblock⟩
    obtain ⟨_, hUS⟩ := isOrthonormalCols_mul_unitary_subspace_of_comp_eq_zero hVS U_S hQS
    obtain ⟨_, hUE⟩ := isOrthonormalCols_mul_unitary_subspace_of_comp_eq_zero hVE U_E hQE
    obtain ⟨hdiag, hstar⟩ := equal_schmidt_weight_block_diag hr hUS hUE hblock
    exact ⟨hQS, hPS, hQE, hPE, hdiag, hstar⟩
  · rintro ⟨hQS, hPS, hQE, hPE, hdiag, hstar⟩
    refine ⟨hQS, hPS, hQE, hPE, ?_⟩
    ext k ℓ
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, starEntrywise_apply, hstar, star_star]
    by_cases hEq : r k = r ℓ
    · rw [hEq, mul_comm]
    · simp [(hdiag k ℓ hEq).1]

/-- Uniqueness of the environment envariant unitary on the Schmidt support subspace `E_d`:
given `U_S`, any two solutions `U_E₁`, `U_E₂` satisfy `V_Eᴴ * U_E₁ * V_E = V_Eᴴ * U_E₂ * V_E`. -/
theorem unitary_envariance_unique_on_subspace {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {d : ℕ} {ψ : s × e → ℂ} {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E)
    (U_S : Matrix.unitaryGroup s ℂ)
    (U_E₁ U_E₂ : Matrix.unitaryGroup e ℂ)
    (h₁ : ((U_S : Matrix s s ℂ) ⊗ₖ (U_E₁ : Matrix e e ℂ)) *ᵥ ψ = ψ)
    (h₂ : ((U_S : Matrix s s ℂ) ⊗ₖ (U_E₂ : Matrix e e ℂ)) *ᵥ ψ = ψ) :
    V_Eᴴ * (U_E₁ : Matrix e e ℂ) * V_E = V_Eᴴ * (U_E₂ : Matrix e e ℂ) * V_E := by
  have hb₁ := (paris_unitary_envariance_iff hsch U_S U_E₁).mp h₁
  have hb₂ := (paris_unitary_envariance_iff hsch U_S U_E₂).mp h₂
  have heq := hb₁.2.2.2.2.symm.trans hb₂.2.2.2.2
  have hc := (isSchmidtDecomp_iff.mp hsch).2.2.1
  have hstar : starEntrywise (V_Eᴴ * (U_E₁ : Matrix e e ℂ) * V_E) =
      starEntrywise (V_Eᴴ * (U_E₂ : Matrix e e ℂ) * V_E) := by
    simpa only [← Matrix.mul_assoc, diagonal_inv_mul_eq_one hc, Matrix.one_mul] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ Matrix.diagonal (fun k ↦ (c k)⁻¹) * M) heq
  simpa only [starEntrywise_starEntrywise] using congrArg starEntrywise hstar

/-- When `d = Fintype.card e` (full environment support), the environment envariant unitary
`U_E` is uniquely determined on all of `E`. -/
theorem unitary_envariance_unique_of_card_eq {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {d : ℕ} {ψ : s × e → ℂ} {c : Fin d → ℂ}
    {V_S : Matrix s (Fin d) ℂ} {V_E : Matrix e (Fin d) ℂ}
    (hsch : IsSchmidtDecomp ψ c V_S V_E) (hd : d = Fintype.card e)
    (U_S : Matrix.unitaryGroup s ℂ)
    (U_E₁ U_E₂ : Matrix.unitaryGroup e ℂ)
    (h₁ : ((U_S : Matrix s s ℂ) ⊗ₖ (U_E₁ : Matrix e e ℂ)) *ᵥ ψ = ψ)
    (h₂ : ((U_S : Matrix s s ℂ) ⊗ₖ (U_E₂ : Matrix e e ℂ)) *ᵥ ψ = ψ) :
    U_E₁ = U_E₂ := by
  have hsub := unitary_envariance_unique_on_subspace hsch U_S U_E₁ U_E₂ h₁ h₂
  have hVE := (isSchmidtDecomp_iff.mp hsch).2.1
  let eqv : e ≃ Fin d := Fintype.equivFinOfCardEq hd.symm
  let Vsq : Matrix (Fin d) (Fin d) ℂ := V_E.submatrix eqv.symm id
  have hVsq_left : Vsqᴴ * Vsq = 1 := by
    ext a b
    have h1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M a b) (isOrthonormalCols_iff.mp hVE)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    simp only [Vsq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [← h1]
    exact Fintype.sum_equiv eqv.symm _ (fun j ↦ star (V_E j a) * V_E j b) (fun _ ↦ rfl)
  have hVE_right : V_E * V_Eᴴ = 1 := by
    ext i j
    simpa [Vsq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M (eqv i) (eqv j))
        (mul_eq_one_comm.mp hVsq_left)
  have hmat := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ V_E * M * V_Eᴴ) hsub
  have hmat' : (V_E * V_Eᴴ) * (U_E₁ : Matrix e e ℂ) * (V_E * V_Eᴴ) =
      (V_E * V_Eᴴ) * (U_E₂ : Matrix e e ℂ) * (V_E * V_Eᴴ) := by
    simpa only [Matrix.mul_assoc] using hmat
  simp only [hVE_right, Matrix.one_mul, Matrix.mul_one] at hmat'
  exact Subtype.ext hmat'

/-- Action of a tensor product of unitary channels on any bipartite matrix `X`. -/
theorem kronecker_unitaryQuantumChannel_apply {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e]
    (U_S : Matrix.unitaryGroup s ℂ) (U_E : Matrix.unitaryGroup e ℂ)
    (X : CStarMatrix (s × e) (s × e) ℂ) :
    ((unitaryQuantumChannel U_S).kronecker (unitaryQuantumChannel U_E)) X =
      CStarMatrix.ofMatrix (((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *
        CStarMatrix.ofMatrix.symm X * ((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ))ᴴ) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  change (((unitaryQuantumChannel U_S).toCP.kronecker (unitaryQuantumChannel U_E).toCP) X)
      (a₁, a₂) (b₁, b₂) = _
  rw [CompletelyPositiveMap.kronecker_def, CompletelyPositiveMap.kroneckerLinearMap_apply]
  have hS (i₁ j₁ : s) :
      (unitaryQuantumChannel U_S).toCP (CStarMatrix.stdBasis i₁ j₁) a₁ b₁ =
        (U_S : Matrix s s ℂ) a₁ i₁ * star ((U_S : Matrix s s ℂ) b₁ j₁) := by
    rw [QuantumChannel.toCP_apply, unitaryQuantumChannel_apply, CStarMatrix.ofMatrix_apply]
    simp [CStarMatrix.stdBasis_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, ite_and]
  have hE (i₂ j₂ : e) :
      (unitaryQuantumChannel U_E).toCP (CStarMatrix.stdBasis i₂ j₂) a₂ b₂ =
        (U_E : Matrix e e ℂ) a₂ i₂ * star ((U_E : Matrix e e ℂ) b₂ j₂) := by
    rw [QuantumChannel.toCP_apply, unitaryQuantumChannel_apply, CStarMatrix.ofMatrix_apply]
    simp [CStarMatrix.stdBasis_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, ite_and]
  simp_rw [hS, hE]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kronecker_apply, Fintype.sum_prod_type, CStarMatrix.ofMatrix_symm_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [star_mul']; ring

/-- Action of a tensor product of unitary channels on a pure state `CStarMatrix.pureState ψ`. -/
theorem kronecker_unitaryQuantumChannel_pureState {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e]
    (U_S : Matrix.unitaryGroup s ℂ) (U_E : Matrix.unitaryGroup e ℂ) (ψ : s × e → ℂ) :
    ((unitaryQuantumChannel U_S).kronecker (unitaryQuantumChannel U_E))
        (CStarMatrix.pureState ψ) =
      CStarMatrix.pureState (((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *ᵥ ψ) := by
  rw [kronecker_unitaryQuantumChannel_apply, ofMatrix_symm_pureState]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [CStarMatrix.ofMatrix_apply, CStarMatrix.pureState_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.pureVecDensity_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Channel-level envariance for local unitaries equals state-vector envariance up to a global
unit-modulus phase `ω`. -/
theorem isEnvariancePair_unitary_iff {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] (ψ : s × e → ℂ)
    (U_S : Matrix.unitaryGroup s ℂ) (U_E : Matrix.unitaryGroup e ℂ) :
    IsEnvariancePair (CStarMatrix.pureState ψ)
        (unitaryQuantumChannel U_S) (unitaryQuantumChannel U_E) ↔
      ∃ ω : ℂ, ‖ω‖ = 1 ∧
        ((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *ᵥ ψ = ω • ψ := by
  rw [isEnvariancePair_iff, kronecker_unitaryQuantumChannel_pureState]
  set φ := ((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *ᵥ ψ
  constructor
  · intro h
    by_cases hψ0 : ψ = 0
    · refine ⟨1, norm_one, ?_⟩
      ext p
      have hp := congrArg (fun Z : CStarMatrix (s × e) (s × e) ℂ ↦ (Z p p).re) h
      simp only [CStarMatrix.pureState_apply, hψ0, Pi.zero_apply, star_zero, mul_zero,
        Complex.zero_re] at hp
      have hnorm : ‖φ p‖ ^ 2 = 0 := by
        simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re] at hp
        exact hp
      simp [hψ0, norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)]
    · have hex : ∃ p₀ : s × e, ψ p₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hψ0 (funext hall)
      obtain ⟨p₀, hp₀⟩ := hex
      have hdiag := congrArg (fun Z : CStarMatrix (s × e) (s × e) ℂ ↦ (Z p₀ p₀).re) h
      simp only [CStarMatrix.pureState_apply] at hdiag
      have hnorm_sq : ‖φ p₀‖ ^ 2 = ‖ψ p₀‖ ^ 2 := by
        simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re] at hdiag
        exact hdiag
      have hnorm_eq : ‖φ p₀‖ = ‖ψ p₀‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
      let ω : ℂ := φ p₀ / ψ p₀
      have hω_norm : ‖ω‖ = 1 := by simp [ω, hnorm_eq, hp₀]
      have hω_mul : ω * star ω = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm, one_pow,
          Complex.ofReal_one]
      refine ⟨ω, hω_norm, funext fun p ↦ ?_⟩
      have hp := congrArg (fun Z : CStarMatrix (s × e) (s × e) ℂ ↦ Z p p₀) h
      simp only [CStarMatrix.pureState_apply] at hp
      rw [(div_mul_cancel₀ (φ p₀) hp₀).symm, star_mul'] at hp
      have hp' : φ p * star ω = ψ p :=
        mul_right_cancel₀ (star_ne_zero.mpr hp₀) (by linear_combination hp)
      calc φ p = (φ p * star ω) * ω := by
              rw [mul_assoc, mul_comm (star ω) ω, hω_mul, mul_one]
        _ = (ω • ψ) p := by rw [hp']; simp [mul_comm]
  · rintro ⟨ω, hω, hφ⟩
    have hω_mul : ω * star ω = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
        Complex.ofReal_one]
    ext p q
    change φ p * star (φ q) = ψ p * star (ψ q)
    rw [hφ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul']
    linear_combination (ψ p * star (ψ q)) * hω_mul

/-- Sufficiency of vector-level unitary envariance `(U_S ⊗ U_E) |ψ⟩ = |ψ⟩` for channel-level
envariance `IsEnvariancePair (CStarMatrix.pureState ψ)`. -/
theorem isEnvariancePair_unitary_of_mulVec_eq {s e : Type*} [Fintype s] [Fintype e]
    [DecidableEq s] [DecidableEq e] {ψ : s × e → ℂ}
    {U_S : Matrix.unitaryGroup s ℂ} {U_E : Matrix.unitaryGroup e ℂ}
    (h : ((U_S : Matrix s s ℂ) ⊗ₖ (U_E : Matrix e e ℂ)) *ᵥ ψ = ψ) :
    IsEnvariancePair (CStarMatrix.pureState ψ)
      (unitaryQuantumChannel U_S) (unitaryQuantumChannel U_E) :=
  (isEnvariancePair_unitary_iff ψ U_S U_E).mpr ⟨1, norm_one, by simpa using h⟩

end ParisUnitary

/-! ### Section 5: Non-Vacuity Witness (Bell State under Pauli-X ⊗ Pauli-X) -/

section Witness

/-- Non-vacuity witness on `Fin 2 × Fin 2`: the Bell state `Matrix.bellState` is a normalized
rank-2 bipartite pure state admitting a Schmidt decomposition and is envariant under the Pauli-X
unitary pair `(X, X)`. -/
theorem bellState_unitaryEnvariance_witness :
    ∃ (X : Matrix.unitaryGroup (Fin 2) ℂ),
      IsUnitVec Matrix.bellState ∧
      schmidtRank Matrix.bellState = 2 ∧
      IsSchmidtDecomp Matrix.bellState (fun _ : Fin 2 ↦ ((Real.sqrt 2)⁻¹ : ℂ)) 1 1 ∧
      ((X : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (X : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ Matrix.bellState =
        Matrix.bellState ∧
      IsEnvariancePair (CStarMatrix.pureState Matrix.bellState)
        (unitaryQuantumChannel X) (unitaryQuantumChannel X) := by
  let Xm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hXm : Xm ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Xm, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let X : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Xm, hXm⟩
  have hunit : IsUnitVec Matrix.bellState := by
    rw [isUnitVec_iff]; exact Matrix.sum_norm_sq_bellState
  have hsch : IsSchmidtDecomp Matrix.bellState (fun _ : Fin 2 ↦ ((Real.sqrt 2)⁻¹ : ℂ)) 1 1 := by
    rw [isSchmidtDecomp_iff, isOrthonormalCols_iff]
    refine ⟨by simp, by simp,
      fun _ ↦ inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bipartiteMatrix_apply, Matrix.bellState_apply, Matrix.mul_apply]
  have hrank : schmidtRank Matrix.bellState = 2 := by
    rw [schmidtRank_def]
    have htop : LinearMap.range (bipartiteMatrix Matrix.bellState).mulVecLin = ⊤ := by
      rw [eq_top_iff]; intro v _
      refine ⟨(Real.sqrt 2 : ℂ) • v, ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, bipartiteMatrix_apply, Matrix.bellState_apply]
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hmul : ((X : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (X : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
      Matrix.bellState = Matrix.bellState := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp [X, Xm, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.bellState_apply]
  exact ⟨X, hunit, hrank, hsch, hmul, isEnvariancePair_unitary_of_mulVec_eq hmul⟩

end Witness

end Papers.arxiv_2503_10400
