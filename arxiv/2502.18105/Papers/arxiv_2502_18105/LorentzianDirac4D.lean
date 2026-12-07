module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.ExplicitTwistRealization
public import Papers.arxiv_2502_18105.OrthochronousSpin
public import Papers.arxiv_2502_18105.TwistedSpinConnection
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.ThreeOne

import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# 4D Lorentzian Chiral Dirac Representation, `TauCeti` Bridge, and Covariance

Formalization of the four-dimensional Lorentzian chiral Dirac spinor model in Section 3.4
(`L1600–1676`) of Gaston Nieuviarts, *Emergence of Lorentz symmetry from an almost-commutative
twisted spectral triple* (`arXiv:2502.18105v3`), under standard Lean axioms:

1. Four-dimensional chiral Dirac matrices `diracGamma4D`
   and Minkowski signature `eta4 = ![1, -1, -1, -1]`, bridged index-for-index to
   `TauCeti.diracGamma` and `TauCeti.diracChirality`.
2. Chiral grading `diracGamma5`, antiunitary charge conjugation `diracJ4 = (-i γ²) ∘ cc`
   (`diracC4`), and fundamental twist matrix `diracK4 = γ^{(0)} = explicitTwistMatrix diracGamma4D
   eta4`.
3. Canonical Clifford equivalence `diracClifford4Equiv`, signed-Hermiticity and
   conjugation-invariance verification, `K₄`-unitarity of Weyl spinor transformations
   `TauCeti.diracWeyl s` (`s ∈ Spin(3,1)`) via `TauCeti.conjTranspose_diracWeyl_mul_mul`, and
   Lorentz covariance of the flat 4D Dirac operator `diracOpFlat4D` and Dirac Lagrangian
   `diracLagrangian4D` under both coordinate and Clifford transformations.

## Main declarations

* `Papers.arxiv_2502_18105.eta4`, `Papers.arxiv_2502_18105.diracGamma4D`,
  `Papers.arxiv_2502_18105.diracGamma4D_eq_tauCeti_diracGamma`,
  `Papers.arxiv_2502_18105.diracGamma4D_anticomm`
* `Papers.arxiv_2502_18105.diracGamma5`, `Papers.arxiv_2502_18105.diracC4`,
  `Papers.arxiv_2502_18105.diracJ4`, `Papers.arxiv_2502_18105.diracK4`
* `Papers.arxiv_2502_18105.diracClifford4Equiv`,
  `Papers.arxiv_2502_18105.diracWeyl_isKUnitary`,
  `Papers.arxiv_2502_18105.diracOpFlat4D`,
  `Papers.arxiv_2502_18105.diracLagrangian4D`,
  `Papers.arxiv_2502_18105.diracOpFlat4D_lorentz_covariant`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.4 (`L1600–1676`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Complex Matrix
open scoped InnerProductSpace ComplexStarModule Matrix TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### 4D Lorentzian Chiral Dirac Matrices, `TauCeti` Bridge, and Covariance (`L1600–1676`) -/

section LorentzianDirac4D

/-- Standard 4D Minkowski signature vector `η = (1, -1, -1, -1)`. -/
@[expose] def eta4 : Fin 4 → ℝ := ![1, -1, -1, -1]

theorem eta4_def : eta4 = ![1, -1, -1, -1] := rfl
@[simp] theorem eta4_zero : eta4 0 = 1 := rfl
@[simp] theorem eta4_one : eta4 1 = -1 := rfl
@[simp] theorem eta4_two : eta4 2 = -1 := rfl
@[simp] theorem eta4_three : eta4 3 = -1 := rfl

theorem isCausalSignVec_eta4 : PseudoEuclidean.IsCausalSignVec eta4 := fun i ↦ by
  fin_cases i <;> norm_num

/-- Standard Pauli matrix `σ_{i+1}` (`i : Fin 3`) realized via `TauCeti.pauli`. -/
@[expose] def pauliMat (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single i 1)

theorem pauliMat_def (i : Fin 3) : pauliMat i = TauCeti.pauli (Pi.single i 1) := rfl

/-- Chiral Weyl upper-right 2×2 blocks `σ^a = (1, -σ₁, -σ₂, -σ₃)` (`L1609`). -/
@[expose] def chiralSigma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => -pauliMat 0
  | 2 => -pauliMat 1
  | 3 => -pauliMat 2

/-- Chiral Weyl lower-left 2×2 blocks `σ̃^a = (1, σ₁, σ₂, σ₃)` (`L1609`). -/
@[expose] def chiralSigmaTilde : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => pauliMat 0
  | 2 => pauliMat 1
  | 3 => pauliMat 2

/-- 4D chiral Dirac matrices `γ^a = [[0, σ^a], [σ̃^a, 0]]` (`\label{EDirac}`, `L1603–1607`). -/
@[expose] def diracGamma4D (a : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 (chiralSigma a) (chiralSigmaTilde a) 0

theorem diracGamma4D_def (a : Fin 4) :
    diracGamma4D a = Matrix.fromBlocks 0 (chiralSigma a) (chiralSigmaTilde a) 0 := rfl

/-- Exact index-matched correspondence between `diracGamma4D` and `TauCeti.diracGamma` (`L1603`). -/
theorem diracGamma4D_eq_tauCeti_diracGamma :
    diracGamma4D 0 = TauCeti.diracGamma 0 ∧
    diracGamma4D 1 = TauCeti.diracGamma 2 ∧
    diracGamma4D 2 = TauCeti.diracGamma 3 ∧
    diracGamma4D 3 = TauCeti.diracGamma 1 := by
  rw [TauCeti.diracGamma_zero, TauCeti.diracGamma_one, TauCeti.diracGamma_two,
    TauCeti.diracGamma_three]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [diracGamma4D_def, chiralSigma, chiralSigmaTilde, pauliMat_def, TauCeti.pauli_apply]

private def tauCetiDiracIdx : Fin 4 → Fin 4 := ![0, 2, 3, 1]

private lemma diracGamma4D_eq_tauCeti (a : Fin 4) :
    diracGamma4D a = TauCeti.diracGamma (tauCetiDiracIdx a) := by
  fin_cases a
  · exact diracGamma4D_eq_tauCeti_diracGamma.1
  · exact diracGamma4D_eq_tauCeti_diracGamma.2.1
  · exact diracGamma4D_eq_tauCeti_diracGamma.2.2.1
  · exact diracGamma4D_eq_tauCeti_diracGamma.2.2.2

theorem diracGamma4D_anticomm (a b : Fin 4) :
    diracGamma4D a * diracGamma4D b + diracGamma4D b * diracGamma4D a =
      (if a = b then (2 * eta4 a : ℂ) else 0) • 1 := by
  rw [diracGamma4D_eq_tauCeti a, diracGamma4D_eq_tauCeti b,
    TauCeti.diracGamma_mul_add_mul_swap]
  fin_cases a <;> fin_cases b <;>
    simp [tauCetiDiracIdx, TauCeti.realCliffordWeight_of_lt, TauCeti.realCliffordWeight_of_le]

theorem diracGamma4D_conjTranspose (a : Fin 4) :
    Matrix.conjTranspose (diracGamma4D a) = (eta4 a : ℂ) • diracGamma4D a := by
  have h0 : Matrix.conjTranspose (diracGamma4D 0) = (eta4 0 : ℂ) • diracGamma4D 0 := by
    rw [diracGamma4D_eq_tauCeti_diracGamma.1, TauCeti.diracGamma_zero,
      Matrix.fromBlocks_conjTranspose]
    simp
  have h1 : Matrix.conjTranspose (diracGamma4D 1) = (eta4 1 : ℂ) • diracGamma4D 1 := by
    rw [diracGamma4D_eq_tauCeti_diracGamma.2.1, TauCeti.diracGamma_two,
      Matrix.fromBlocks_conjTranspose, eta4_one, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul, Matrix.fromBlocks_neg]
    simp only [Matrix.conjTranspose_zero, neg_zero]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have h2 : Matrix.conjTranspose (diracGamma4D 2) = (eta4 2 : ℂ) • diracGamma4D 2 := by
    rw [diracGamma4D_eq_tauCeti_diracGamma.2.2.1, TauCeti.diracGamma_three,
      Matrix.fromBlocks_conjTranspose, eta4_two, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul, Matrix.fromBlocks_neg]
    simp only [Matrix.conjTranspose_zero, neg_zero]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have h3 : Matrix.conjTranspose (diracGamma4D 3) = (eta4 3 : ℂ) • diracGamma4D 3 := by
    rw [diracGamma4D_eq_tauCeti_diracGamma.2.2.2, TauCeti.diracGamma_one,
      Matrix.fromBlocks_conjTranspose, eta4_three, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul, Matrix.fromBlocks_neg]
    simp only [Matrix.conjTranspose_zero, neg_zero]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem diracGamma4D_mem_unitaryGroup (a : Fin 4) :
    diracGamma4D a ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, diracGamma4D_conjTranspose]
  have hsq : diracGamma4D a * diracGamma4D a = (eta4 a : ℂ) • 1 := by
    have h := diracGamma4D_anticomm a a
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ← two_smul ℂ, ← smul_smul] at h
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
  rw [Algebra.smul_mul_assoc, hsq, smul_smul, ← Complex.ofReal_mul, isCausalSignVec_eta4.mul_self,
    Complex.ofReal_one, one_smul]

private lemma matConj_fromBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    matConj (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (matConj A) (matConj B) (matConj C) (matConj D) := by
  ext (i | i) (j | j) <;> simp [matConj_apply]

theorem diracGamma4D_matConj :
    matConj (diracGamma4D 0) = diracGamma4D 0 ∧
    matConj (diracGamma4D 1) = diracGamma4D 1 ∧
    matConj (diracGamma4D 2) = -diracGamma4D 2 ∧
    matConj (diracGamma4D 3) = diracGamma4D 3 := by
  rw [diracGamma4D_eq_tauCeti_diracGamma.1, diracGamma4D_eq_tauCeti_diracGamma.2.1,
    diracGamma4D_eq_tauCeti_diracGamma.2.2.1, diracGamma4D_eq_tauCeti_diracGamma.2.2.2,
    TauCeti.diracGamma_zero, TauCeti.diracGamma_two, TauCeti.diracGamma_three,
    TauCeti.diracGamma_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matConj_fromBlocks]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [matConj_apply]
  · rw [matConj_fromBlocks]; congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matConj_apply]
  · rw [matConj_fromBlocks, Matrix.fromBlocks_neg]; congr 1 <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> simp [matConj_apply]
  · rw [matConj_fromBlocks]; congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matConj_apply]

/-- Chiral grading matrix `Γ = -i γ⁰ γ¹ γ² γ³` (`L1623`). -/
@[expose] def diracGamma5 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  (-Complex.I) • (diracGamma4D 0 * diracGamma4D 1 * diracGamma4D 2 * diracGamma4D 3)

theorem diracGamma5_def :
    diracGamma5 =
      (-Complex.I) • (diracGamma4D 0 * diracGamma4D 1 * diracGamma4D 2 * diracGamma4D 3) :=
  rfl

theorem diracGamma5_eq : diracGamma5 = Matrix.fromBlocks (-1) 0 0 1 := by
  rw [diracGamma5_def, diracGamma4D_eq_tauCeti_diracGamma.1,
    diracGamma4D_eq_tauCeti_diracGamma.2.1, diracGamma4D_eq_tauCeti_diracGamma.2.2.1,
    diracGamma4D_eq_tauCeti_diracGamma.2.2.2, TauCeti.diracGamma_zero, TauCeti.diracGamma_two,
    TauCeti.diracGamma_three, TauCeti.diracGamma_one]
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp

theorem diracGamma5_eq_neg_tauCeti_diracChirality :
    diracGamma5 = -TauCeti.diracChirality := by
  rw [diracGamma5_eq, TauCeti.diracChirality_eq, Matrix.fromBlocks_neg, neg_zero, neg_neg]

theorem explicitGradingMatrix_diracGamma4D_eq :
    explicitGradingMatrix (m := 2) 1 diracGamma4D = TauCeti.diracChirality ∧
      explicitGradingMatrix (m := 2) 1 diracGamma4D = -diracGamma5 := by
  have h1 : explicitGradingMatrix (m := 2) 1 diracGamma4D = TauCeti.diracChirality := by
    rw [explicitGradingMatrix_def, TauCeti.diracChirality_eq]
    have hI : Complex.I ^ (-((2 : ℤ) * (2 * 2 - 1) + 1)) = Complex.I := by norm_num [Complex.I_sq]
    have hsort : (Finset.univ : Finset (Fin 4)).sort (· ≤ ·) = [0, 1, 2, 3] := by
      let l := (Finset.univ : Finset (Fin 4)).sort (· ≤ ·)
      have hlen : l.length = 4 := (Finset.length_sort _).trans (by decide)
      have hs : l.Pairwise (· < ·) := (Finset.univ : Finset (Fin 4)).sortedLT_sort.pairwise
      change l = [0, 1, 2, 3]
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | e⟩⟩⟩⟩ <;> simp at hlen
      cases hs with | cons ha hb =>
      cases hb with | cons hb' hc =>
      cases hc with | cons hc' _ =>
      have h1 : a.val < b.val := ha b (by simp)
      have h2 : b.val < c.val := hb' c (by simp)
      have h3 : c.val < d.val := hc' d (by simp)
      have h4 : d.val < 4 := d.isLt
      simp [show a = 0 from Fin.ext (by omega), show b = 1 from Fin.ext (by omega),
        show c = 2 from Fin.ext (by omega), show d = 3 from Fin.ext (by omega)]
    have hexp : -(((2 : ℕ) : ℤ) * (2 * ((2 : ℕ) : ℤ) - 1) + ((1 : ℕ) : ℤ)) =
        -((2 : ℤ) * (2 * 2 - 1) + 1) := by norm_num
    rw [matrixBasisProd_def, hsort, hexp, hI]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      diracGamma4D_eq_tauCeti_diracGamma.1, diracGamma4D_eq_tauCeti_diracGamma.2.1,
      diracGamma4D_eq_tauCeti_diracGamma.2.2.1, diracGamma4D_eq_tauCeti_diracGamma.2.2.2,
      TauCeti.diracGamma_zero, TauCeti.diracGamma_two, TauCeti.diracGamma_three,
      TauCeti.diracGamma_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
  exact ⟨h1, by rw [h1, diracGamma5_eq_neg_tauCeti_diracChirality, neg_neg]⟩

theorem diracGamma5_props :
    diracGamma5 * diracGamma5 = 1 ∧ Matrix.conjTranspose diracGamma5 = diracGamma5 ∧
      diracGamma5 ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ ∧
      ∀ a : Fin 4, diracGamma5 * diracGamma4D a = -(diracGamma4D a * diracGamma5) := by
  have hsq : diracGamma5 * diracGamma5 = 1 := by
    rw [diracGamma5_eq, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; simp
  have hadj : Matrix.conjTranspose diracGamma5 = diracGamma5 := by
    rw [diracGamma5_eq, Matrix.fromBlocks_conjTranspose]; simp
  have hunit : diracGamma5 ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by rw [Matrix.star_eq_conjTranspose, hadj, hsq])
  have hcomm : ∀ a : Fin 4, diracGamma5 * diracGamma4D a = -(diracGamma4D a * diracGamma5) := by
    intro a
    rw [diracGamma5_eq_neg_tauCeti_diracChirality, diracGamma4D_eq_tauCeti a,
      Matrix.neg_mul, Matrix.mul_neg, TauCeti.diracChirality_mul_diracGamma, neg_neg]
  exact ⟨hsq, hadj, hunit, hcomm⟩

/-- 4D chiral charge conjugation matrix `C₄ = -i γ²` (`L1627`). -/
@[expose] def diracC4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  (-Complex.I) • diracGamma4D 2

theorem diracC4_def : diracC4 = (-Complex.I) • diracGamma4D 2 := rfl

theorem diracC4_mem_unitaryGroup : diracC4 ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, diracC4_def,
    Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp (diracGamma4D_mem_unitaryGroup 2)]
  simp

/-- 4D chiral antiunitary charge conjugation operator `J₄ = (-i γ²) ∘ cc` (`L1627`). -/
@[expose] def diracJ4 :
    EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
  realOpOfMatrix diracC4 diracC4_mem_unitaryGroup

theorem diracJ4_def : diracJ4 = realOpOfMatrix diracC4 diracC4_mem_unitaryGroup := rfl

/-- Fundamental twist matrix `K₄ = γ^{(0)} = [[0, 1], [1, 0]]` in 4D Lorentzian signature (`L1629`).
-/
@[expose] def diracK4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := diracGamma4D 0

theorem diracK4_def : diracK4 = diracGamma4D 0 := rfl

theorem diracK4_eq_fromBlocks : diracK4 = Matrix.fromBlocks 0 1 1 0 := by
  rw [diracK4_def, diracGamma4D_eq_tauCeti_diracGamma.1, TauCeti.diracGamma_zero]

theorem diracK4_eq_explicitTwistMatrix :
    diracK4 = explicitTwistMatrix (m := 2) diracGamma4D eta4 := by
  have hpos : (Finset.univ.filter fun a : Fin 4 ↦ eta4 a = 1) = {0} := by
    ext a; fin_cases a <;> simp <;> norm_num
  have hodd : Odd ({0} : Finset (Fin 4)).card := by decide
  rw [explicitTwistMatrix_def, hpos, ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
  simp [diracK4_def]

theorem diracK4_props :
    diracK4 * diracK4 = 1 ∧ Matrix.conjTranspose diracK4 = diracK4 ∧
      diracK4 ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ ∧
      IsFundamentalTwist (Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4) ∧
      (∀ a : Fin 4, diracK4 * diracGamma4D a * diracK4 = (eta4 a : ℂ) • diracGamma4D a) ∧
      diracK4 * diracGamma5 = -(diracGamma5 * diracK4) := by
  have hKsq : diracK4 * diracK4 = 1 := by
    rw [diracK4_eq_fromBlocks, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; simp
  have hKadj : Matrix.conjTranspose diracK4 = diracK4 := by
    rw [diracK4_def, diracGamma4D_conjTranspose]; simp
  have hKunit : diracK4 ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by rw [Matrix.star_eq_conjTranspose, hKadj, hKsq])
  have hKfund : IsFundamentalTwist (Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4) := by
    rw [isFundamentalTwist_iff, Unitary.mem_iff, IsSelfAdjoint,
      ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)), Matrix.star_eq_conjTranspose, hKadj,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))]
    exact ⟨⟨congrArg _ hKsq, congrArg _ hKsq⟩, rfl⟩
  have hconj : ∀ a : Fin 4, diracK4 * diracGamma4D a * diracK4 = (eta4 a : ℂ) • diracGamma4D a := by
    rw [diracK4_eq_explicitTwistMatrix]
    exact (explicitTwistMatrix_props (m := 2) diracGamma4D eta4 isCausalSignVec_eta4
      diracGamma4D_anticomm diracGamma4D_conjTranspose).2.2.2
  have hΓ : diracK4 * diracGamma5 = -(diracGamma5 * diracK4) := by
    rw [diracK4_def, diracGamma5_props.2.2.2 0, neg_neg]
  exact ⟨hKsq, hKadj, hKunit, hKfund, hconj, hΓ⟩

theorem diracJ4_props :
    (∀ ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2), diracJ4 (diracJ4 ψ) = ψ) ∧
      (∀ (a : Fin 4) (ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)),
        diracJ4 (Matrix.toEuclideanCLM (𝕜 := ℂ) (diracGamma4D a) ψ) =
          -Matrix.toEuclideanCLM (𝕜 := ℂ) (diracGamma4D a) (diracJ4 ψ)) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2),
        diracJ4 (Matrix.toEuclideanCLM (𝕜 := ℂ) diracGamma5 ψ) =
          -Matrix.toEuclideanCLM (𝕜 := ℂ) diracGamma5 (diracJ4 ψ)) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2),
        Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4 (diracJ4 ψ) =
          -diracJ4 (Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4 ψ)) := by
  have hγ2_sq : diracGamma4D 2 * diracGamma4D 2 = -1 := by
    have h := diracGamma4D_anticomm 2 2
    rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), eta4_two, ← two_smul ℂ, ← smul_smul] at h
    have h1 := smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
    simpa using h1
  have hC_matConj : matConj diracC4 = diracC4 := by
    rw [diracC4_def, matConj_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      diracGamma4D_matConj.2.2.1, smul_neg, ← neg_smul]
  have hC_sq : diracC4 * matConj diracC4 = 1 := by
    rw [hC_matConj, diracC4_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hγ2_sq]
    simp
  have hC_conj : ∀ a : Fin 4,
      diracC4 * matConj (diracGamma4D a) = -(diracGamma4D a * diracC4) := fun a ↦ by
    have hanti2 : ∀ b : Fin 4, b ≠ 2 → diracGamma4D 2 * diracGamma4D b =
        -(diracGamma4D b * diracGamma4D 2) := fun b hb ↦ by
      have h := diracGamma4D_anticomm 2 b
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hb), zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    have h0 : diracC4 * matConj (diracGamma4D 0) = -(diracGamma4D 0 * diracC4) := by
      rw [diracC4_def, diracGamma4D_matConj.1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hanti2 0 (by decide), smul_neg]
    have h1 : diracC4 * matConj (diracGamma4D 1) = -(diracGamma4D 1 * diracC4) := by
      rw [diracC4_def, diracGamma4D_matConj.2.1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hanti2 1 (by decide), smul_neg]
    have h2 : diracC4 * matConj (diracGamma4D 2) = -(diracGamma4D 2 * diracC4) := by
      rw [diracC4_def, diracGamma4D_matConj.2.2.1, Matrix.mul_neg, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm]
    have h3 : diracC4 * matConj (diracGamma4D 3) = -(diracGamma4D 3 * diracC4) := by
      rw [diracC4_def, diracGamma4D_matConj.2.2.2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hanti2 3 (by decide), smul_neg]
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hC_γ5 : diracC4 * matConj diracGamma5 = -(diracGamma5 * diracC4) := by
    have hγ5_conj : matConj diracGamma5 = diracGamma5 := by
      rw [diracGamma5_eq, matConj_fromBlocks]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [matConj_apply]
    rw [hγ5_conj, diracC4_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      diracGamma5_props.2.2.2 2, smul_neg, neg_neg]
  have hcc_mat : ∀ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      (ψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)),
      coordConj (Fin 2 ⊕ Fin 2) (Matrix.toEuclideanCLM (𝕜 := ℂ) M ψ) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (matConj M) (coordConj (Fin 2 ⊕ Fin 2) ψ) := fun M ψ ↦ by
    rw [← antiunitaryConjCLM_coordConj, TauCeti.SpectralTriple.antiunitaryConjCLM_apply,
      coordConj_symm, coordConj_coordConj]
  have hJ2 : ∀ ψ, diracJ4 (diracJ4 ψ) = ψ := fun ψ ↦ by
    rw [diracJ4_def, realOpOfMatrix_apply, realOpOfMatrix_apply, hcc_mat,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hC_sq, map_one, one_apply_eq_self,
      coordConj_coordConj]
  have hJγ : ∀ a ψ, diracJ4 (Matrix.toEuclideanCLM (𝕜 := ℂ) (diracGamma4D a) ψ) =
      -Matrix.toEuclideanCLM (𝕜 := ℂ) (diracGamma4D a) (diracJ4 ψ) := fun a ψ ↦ by
    rw [diracJ4_def, realOpOfMatrix_apply, realOpOfMatrix_apply, hcc_mat,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hC_conj a, map_neg, map_mul,
      neg_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hJγ5 : ∀ ψ, diracJ4 (Matrix.toEuclideanCLM (𝕜 := ℂ) diracGamma5 ψ) =
      -Matrix.toEuclideanCLM (𝕜 := ℂ) diracGamma5 (diracJ4 ψ) := fun ψ ↦ by
    rw [diracJ4_def, realOpOfMatrix_apply, realOpOfMatrix_apply, hcc_mat,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hC_γ5, map_neg, map_mul,
      neg_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  refine ⟨hJ2, hJγ, hJγ5, fun ψ ↦ ?_⟩
  rw [diracK4_def, hJγ 0 ψ, neg_neg]

/-- Canonical `ℂ`-algebra isomorphism `Cl(ℝ⁴, η) ≃ₐ[ℂ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ`
sending `e_a ↦ diracGamma4D a`. -/
def diracClifford4Equiv :
    CliffordAlgebra ((bilinQuadForm (PseudoEuclidean.signedBilinForm eta4)).baseChange ℂ) ≃ₐ[ℂ]
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  cliffordEquivMatrixOfAnticomm (m := 2) (by decide) eta4 isCausalSignVec_eta4 diracGamma4D
    diracGamma4D_anticomm

theorem isSignedHermitianRep_diracClifford4Equiv :
    IsSignedHermitianRep (PseudoEuclidean.signedBilinForm eta4) (Pi.basisFun ℝ (Fin 4)) eta4
      diracClifford4Equiv := fun a ↦ by
  dsimp only [diracClifford4Equiv]
  rw [cliffordEquivMatrixOfAnticomm_realVec (m := 2)]
  exact diracGamma4D_conjTranspose a

theorem isConjInvariantRep_diracClifford4Equiv :
    IsConjInvariantRep (bilinQuadForm (PseudoEuclidean.signedBilinForm eta4))
      diracClifford4Equiv := by
  rw [isConjInvariantRep_iff]
  intro v
  let e : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := Pi.basisFun ℝ (Fin 4)
  have hv : v = ∑ a : Fin 4, e.repr v a • e a := (e.sum_repr v).symm
  let signBar : Fin 4 → ℝ := ![1, 1, -1, 1]
  refine ⟨∑ a : Fin 4, (signBar a * e.repr v a) • e a, ?_⟩
  conv_lhs => rw [hv]
  simp only [map_sum, realVec_smul_eq_complex_smul, map_smul, matConj_sum, matConj_smul,
    Complex.star_def, Complex.conj_ofReal]
  have hreal : ∀ a : Fin 4,
      diracClifford4Equiv
        (realVec (bilinQuadForm (PseudoEuclidean.signedBilinForm eta4)) (e a)) =
        diracGamma4D a := fun a ↦
    cliffordEquivMatrixOfAnticomm_realVec (m := 2) (by decide) eta4 isCausalSignVec_eta4
      diracGamma4D diracGamma4D_anticomm a
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hreal a, Complex.ofReal_mul, ← smul_smul, smul_comm (signBar a : ℂ) (e.repr v a : ℂ)]
  congr 1
  fin_cases a
  · simp [signBar, diracGamma4D_matConj.1]
  · simp [signBar, diracGamma4D_matConj.2.1]
  · simp [signBar, diracGamma4D_matConj.2.2.1]
  · simp [signBar, diracGamma4D_matConj.2.2.2]

/-- Every Weyl spinor transformation `TauCeti.diracWeyl s` (`s ∈ Spin(3,1)`) is `K₄`-unitary and
preserves the Lorentzian Krein inner product (`L1635–1638`). -/
theorem diracWeyl_isKUnitary (s : _root_.spinGroup (TauCeti.realCliffordForm 3 1)) :
    let K_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4
    let S_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) (TauCeti.diracWeyl s)
    IsKUnitary K_CLM S_CLM ∧
      ∀ ψ φ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2),
        kreinInner K_CLM (S_CLM ψ) (S_CLM φ) = kreinInner K_CLM ψ φ := by
  intro K_CLM S_CLM
  have hKfund := diracK4_props.2.2.2.1
  have h1 : (TauCeti.diracWeyl s)ᴴ * diracK4 * TauCeti.diracWeyl s = diracK4 := by
    rw [diracK4_eq_fromBlocks]
    exact TauCeti.conjTranspose_diracWeyl_mul_mul s
  have hinv_eq : (TauCeti.diracWeyl s⁻¹)ᴴ * diracK4 * TauCeti.diracWeyl s⁻¹ = diracK4 := by
    rw [diracK4_eq_fromBlocks]
    exact TauCeti.conjTranspose_diracWeyl_mul_mul s⁻¹
  have hmul_inv : TauCeti.diracWeyl s * TauCeti.diracWeyl s⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hinv_mul : TauCeti.diracWeyl s⁻¹ * TauCeti.diracWeyl s = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : TauCeti.diracWeyl s * diracK4 * (TauCeti.diracWeyl s)ᴴ = diracK4 := by
    have hconj_mul : (TauCeti.diracWeyl s)ᴴ * (TauCeti.diracWeyl s⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hinv_mul, Matrix.conjTranspose_one]
    have h_right :
        (TauCeti.diracWeyl s * diracK4 * (TauCeti.diracWeyl s)ᴴ) * diracK4 = 1 := by
      calc (TauCeti.diracWeyl s * diracK4 * (TauCeti.diracWeyl s)ᴴ) * diracK4
          = (TauCeti.diracWeyl s * diracK4 * (TauCeti.diracWeyl s)ᴴ) *
              ((TauCeti.diracWeyl s⁻¹)ᴴ * diracK4 * TauCeti.diracWeyl s⁻¹) := by rw [hinv_eq]
        _ = TauCeti.diracWeyl s * diracK4 *
              ((TauCeti.diracWeyl s)ᴴ * (TauCeti.diracWeyl s⁻¹)ᴴ) *
              diracK4 * TauCeti.diracWeyl s⁻¹ := by simp only [Matrix.mul_assoc]
        _ = TauCeti.diracWeyl s * (diracK4 * diracK4) * TauCeti.diracWeyl s⁻¹ := by
            rw [hconj_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = TauCeti.diracWeyl s * TauCeti.diracWeyl s⁻¹ := by
            rw [diracK4_props.1, Matrix.mul_one]
        _ = 1 := hmul_inv
    calc TauCeti.diracWeyl s * diracK4 * (TauCeti.diracWeyl s)ᴴ
        = (TauCeti.diracWeyl s * diracK4 * (TauCeti.diracWeyl s)ᴴ) * (diracK4 * diracK4) := by
          rw [diracK4_props.1, Matrix.mul_one]
      _ = ((TauCeti.diracWeyl s * diracK4 * (TauCeti.diracWeyl s)ᴴ) * diracK4) * diracK4 := by
          simp only [Matrix.mul_assoc]
      _ = diracK4 := by rw [h_right, Matrix.one_mul]
  have hKU : IsKUnitary K_CLM S_CLM := by
    rw [isKUnitary_iff_star_mul_K_mul hKfund S_CLM]
    refine ⟨?_, ?_⟩
    · rw [← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)), Matrix.star_eq_conjTranspose,
        ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ))]
      exact congrArg _ h2
    · rw [← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)), Matrix.star_eq_conjTranspose,
        ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ))]
      exact congrArg _ h1
  refine ⟨hKU, fun ψ φ ↦ ?_⟩
  exact (preserves_kreinInner_iff K_CLM S_CLM).mpr
    ((isKUnitary_iff_star_mul_K_mul hKfund S_CLM).mp hKU).2 ψ φ

/-- Flat 4D Minkowski Dirac operator `(D_K ψ)(x) = i ∑ a, γ^a (∂_a ψ)(x)` (`L1653`). -/
@[expose] def diracOpFlat4D (γ : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (ψ : (Fin 4 → ℝ) → EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) (x : Fin 4 → ℝ) :
    EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
  Complex.I • ∑ a : Fin 4, Matrix.toEuclideanCLM (𝕜 := ℂ) (γ a) (partialDeriv ψ x a)

theorem diracOpFlat4D_def (γ : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (ψ : (Fin 4 → ℝ) → EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) (x : Fin 4 → ℝ) :
    diracOpFlat4D γ ψ x =
      Complex.I • ∑ a : Fin 4, Matrix.toEuclideanCLM (𝕜 := ℂ) (γ a) (partialDeriv ψ x a) := rfl

/-- Pointwise 4D Dirac Lagrangian `L_f = ⟨ψ, D_K ψ⟩_K + m ⟨ψ, ψ⟩_K = ψ̄ (D_K + m) ψ`
(`\label{EqLagDir}`, `L1642`). -/
@[expose] def diracLagrangian4D (K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (m : ℂ)
    (ψ Dψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) : ℂ :=
  kreinInner (Matrix.toEuclideanCLM (𝕜 := ℂ) K) ψ Dψ +
    m * kreinInner (Matrix.toEuclideanCLM (𝕜 := ℂ) K) ψ ψ

theorem diracLagrangian4D_def (K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (m : ℂ)
    (ψ Dψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) :
    diracLagrangian4D K m ψ Dψ =
      kreinInner (Matrix.toEuclideanCLM (𝕜 := ℂ) K) ψ Dψ +
        m * kreinInner (Matrix.toEuclideanCLM (𝕜 := ℂ) K) ψ ψ := rfl

/-- `K`-unitary invariance of the Dirac Lagrangian `L_f` (`L1639–1643`):
under `ψ ↦ S ψ`, `Dψ ↦ S Dψ` (`D_K ↦ S D_K S^{†_K}`), `L_f` is invariant. -/
theorem diracLagrangian4D_kUnitary_invariant
    {K S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hK : IsFundamentalTwist (Matrix.toEuclideanCLM (𝕜 := ℂ) K))
    (hS : IsKUnitary (Matrix.toEuclideanCLM (𝕜 := ℂ) K) (Matrix.toEuclideanCLM (𝕜 := ℂ) S))
    (m : ℂ) (ψ Dψ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) :
    let K_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) K
    let S_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) S
    diracLagrangian4D K m (S_CLM ψ) (S_CLM Dψ) = diracLagrangian4D K m ψ Dψ ∧
      adjointSpinor K_CLM (S_CLM ψ) (S_CLM Dψ) = adjointSpinor K_CLM ψ Dψ := by
  have hpres := ((isKUnitary_iff_star_mul_K_mul hK _).mp hS).2
  have hin : ∀ u v, kreinInner (Matrix.toEuclideanCLM (𝕜 := ℂ) K)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) S u) (Matrix.toEuclideanCLM (𝕜 := ℂ) S v) =
      kreinInner (Matrix.toEuclideanCLM (𝕜 := ℂ) K) u v :=
    (preserves_kreinInner_iff _ _).mpr hpres
  exact ⟨by rw [diracLagrangian4D_def, diracLagrangian4D_def, hin ψ Dψ, hin ψ ψ],
    by rw [adjointSpinor_apply, adjointSpinor_apply, hin ψ Dψ]⟩

/-- Equivalence of the two Lorentz covariance formulations (`L1645–1676`) for `D_K = i γ^a ∂_a`
under `x' = Λ x`, `ψ'(x') = S ψ(x)`, and `S γ^a S⁻¹ = ∑ b, (Λ⁻¹)^a_b γ^b`:
1. Transforming coordinates/derivatives (`∂'_a ψ'(x') = ∑ b, (Λ⁻¹)^b_a S ∂_b ψ(x)`) while keeping
   `γ^a` and `γ^{(0)} = K₄` fixed yields `D_K(ψ')(Λ x) = S (D_K(ψ)(x))` and preserves `L_f`.
2. Equivalently, keeping derivatives unchanged while transforming `γ'^a := S γ^a S⁻¹` leaves
   `γ^{(0)} = K₄` fixed (`S K₄ S^{†_{K₄}} = K₄`) and reproduces `S D_K S⁻¹`. -/
theorem diracOpFlat4D_lorentz_covariant
    {Λ Λinv : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Λinv * Λ = 1)
    {S Sinv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hS' : Sinv * S = 1)
    (hS_unit : IsKUnitary (Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) S))
    (hS_cliff : ∀ b : Fin 4,
      S * diracGamma4D b * Sinv = ∑ a : Fin 4, (Λinv b a : ℂ) • diracGamma4D a)
    (ψ : (Fin 4 → ℝ) → EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) {x : Fin 4 → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (m : ℂ) :
    let ψ' : (Fin 4 → ℝ) → EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
      fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) S (ψ (Λinv *ᵥ y))
    let γ' : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      fun a ↦ S * diracGamma4D a * Sinv
    diracOpFlat4D diracGamma4D ψ' (Λ *ᵥ x) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) S (diracOpFlat4D diracGamma4D ψ x) ∧
      diracOpFlat4D γ' ψ x =
        Matrix.toEuclideanCLM (𝕜 := ℂ) S
          (diracOpFlat4D diracGamma4D (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) Sinv (ψ y)) x) ∧
      diracLagrangian4D diracK4 m (ψ' (Λ *ᵥ x)) (diracOpFlat4D diracGamma4D ψ' (Λ *ᵥ x)) =
        diracLagrangian4D diracK4 m (ψ x) (diracOpFlat4D diracGamma4D ψ x) ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) S *
          Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4 *
          star (Matrix.toEuclideanCLM (𝕜 := ℂ) S) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4 := by
  intro ψ' γ'
  let S_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) S
  let S_ℝ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
    S_CLM.restrictScalars ℝ
  let L_inv : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (Matrix.mulVecLin Λinv).toContinuousLinearMap
  have hx_eq : L_inv (Λ *ᵥ x) = x := by
    change Λinv *ᵥ (Λ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hΛ, Matrix.one_mulVec]
  have hderiv : ∀ a : Fin 4,
      partialDeriv ψ' (Λ *ᵥ x) a =
        ∑ b : Fin 4, (Λinv b a : ℂ) • S_CLM (partialDeriv ψ x b) := fun a ↦ by
    have hψL : DifferentiableAt ℝ (fun y ↦ ψ (L_inv y)) (Λ *ᵥ x) :=
      DifferentiableAt.comp (Λ *ᵥ x) (by rwa [hx_eq]) L_inv.differentiableAt
    have hcomp1 : fderiv ℝ (fun y ↦ S_ℝ (ψ (L_inv y))) (Λ *ᵥ x) =
        S_ℝ.comp (fderiv ℝ (fun y ↦ ψ (L_inv y)) (Λ *ᵥ x)) :=
      S_ℝ.hasFDerivAt.comp (Λ *ᵥ x) hψL.hasFDerivAt |>.fderiv
    have hcomp2 : fderiv ℝ (fun y ↦ ψ (L_inv y)) (Λ *ᵥ x) =
        (fderiv ℝ ψ x).comp L_inv := by
      have h := HasFDerivAt.comp (Λ *ᵥ x) (by rw [hx_eq]; exact hψ.hasFDerivAt) L_inv.hasFDerivAt
      exact h.fderiv
    have hbasis : L_inv (Pi.single a 1) = ∑ b : Fin 4, Λinv b a • Pi.single b 1 := by
      ext b
      change (Λinv *ᵥ Pi.single a (1 : ℝ)) b = _
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [partialDeriv_def, show ψ' = fun y ↦ S_ℝ (ψ (L_inv y)) from rfl, hcomp1,
      ContinuousLinearMap.comp_apply, hcomp2, ContinuousLinearMap.comp_apply, hbasis,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_smul, ← partialDeriv_def]
    change Λinv b a • S_CLM (partialDeriv ψ x b) = (Λinv b a : ℂ) • S_CLM (partialDeriv ψ x b)
    exact (Complex.coe_smul _ _).symm
  have h1 : diracOpFlat4D diracGamma4D ψ' (Λ *ᵥ x) = S_CLM (diracOpFlat4D diracGamma4D ψ x) := by
    rw [diracOpFlat4D_def, diracOpFlat4D_def, map_smul, map_sum]
    congr 1
    simp_rw [hderiv, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hSγ := congrArg (fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (M * S)) (hS_cliff b)
    have hLhs : (S * diracGamma4D b * Sinv) * S = S * diracGamma4D b := by
      rw [Matrix.mul_assoc, hS', Matrix.mul_one]
    rw [hLhs, Finset.sum_mul, map_sum (Matrix.toEuclideanCLM (𝕜 := ℂ))] at hSγ
    have hsum_apply := congrArg (fun T : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) ↦ T (partialDeriv ψ x b)) hSγ
    simp only [sum_apply, map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)),
      map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)), smul_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hsum_apply
    exact hsum_apply.symm
  have h2 : diracOpFlat4D γ' ψ x =
      S_CLM (diracOpFlat4D diracGamma4D
        (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) Sinv (ψ y)) x) := by
    let Sinv_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) Sinv
    let Sinv_ℝ : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
      Sinv_CLM.restrictScalars ℝ
    have hderiv_sinv : ∀ a : Fin 4,
        partialDeriv (fun y ↦ Sinv_CLM (ψ y)) x a = Sinv_CLM (partialDeriv ψ x a) := fun a ↦ by
      have hc : fderiv ℝ (fun y ↦ Sinv_ℝ (ψ y)) x = Sinv_ℝ.comp (fderiv ℝ ψ x) :=
        (Sinv_ℝ.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
      rw [partialDeriv_def, show (fun y ↦ Sinv_CLM (ψ y)) = fun y ↦ Sinv_ℝ (ψ y) from rfl, hc,
        ContinuousLinearMap.comp_apply, partialDeriv_def]
      rfl
    rw [diracOpFlat4D_def, diracOpFlat4D_def, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hderiv_sinv a]
    dsimp only [γ', S_CLM, Sinv_CLM]
    simp only [map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  have h3 : diracLagrangian4D diracK4 m (ψ' (Λ *ᵥ x)) (diracOpFlat4D diracGamma4D ψ' (Λ *ᵥ x)) =
      diracLagrangian4D diracK4 m (ψ x) (diracOpFlat4D diracGamma4D ψ x) := by
    dsimp only [ψ']
    rw [show Λinv *ᵥ (Λ *ᵥ x) = x from hx_eq, h1]
    exact (diracLagrangian4D_kUnitary_invariant diracK4_props.2.2.2.1 hS_unit m (ψ x)
      (diracOpFlat4D diracGamma4D ψ x)).1
  have h4 : S_CLM * Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4 * star S_CLM =
      Matrix.toEuclideanCLM (𝕜 := ℂ) diracK4 :=
    ((isKUnitary_iff_star_mul_K_mul diracK4_props.2.2.2.1 S_CLM).mp hS_unit).1
  exact ⟨h1, h2, h3, h4⟩

end LorentzianDirac4D

end Papers.arxiv_2502_18105
