module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Single-Qubit and Multi-Qubit Pauli Bases and Density Coefficient Tensors

This module formalizes the orthonormal Pauli basis and density-matrix Pauli coefficient tensor
from `arXiv:2512.03333v2`:

* Single-qubit Pauli matrices `pauliAxis` ($X, Y, Z$) via `TauCeti.pauli`, unscaled four-element
  basis `pauliUnscaled`, and scaled orthonormal basis `scaledPauli` ($\frac{1}{\sqrt{2}}(I,X,Y,Z)$).
* Multi-qubit Pauli strings `unscaledPauliString` and `pauliString` via `Matrix.piKronecker`,
  trace and Frobenius orthonormality, completeness `eq_sum_trace_mul_pauliString`, real Pauli
  coefficient tensor `coeffTensor`, Parseval identity
  `frobeniusNorm_sq_eq_sum_sq_coeffTensor`, and `frobeniusNorm_densityMatrix_le_one`.

## Main declarations

* `pauliAxis`, `pauliUnscaled`, `scaledPauli`, `singleQubit_eq_sum_scaledPauli`.
* `unscaledPauliString`, `pauliString`, `trace_pauliString_mul_pauliString`,
  `eq_sum_trace_mul_pauliString`.
* `coeffTensor`, `eq_sum_coeffTensor_smul_pauliString`, `frobeniusNorm_sq_eq_sum_sq_coeffTensor`,
  `frobeniusNorm_densityMatrix_le_one`.

## Source correspondence

* `sn-article.tex`: `\label{eqn: def of density matrix}` (L138), `\label{def: target state}`
  (L521–530).

## Formalization Notes

None.
-/

public section

open Matrix Complex
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2512_03333

/-! ### 1. Single-qubit Pauli basis (`pauliAxis`, `pauliUnscaled`, `scaledPauli`) -/

section SingleQubitPauli

/-- The three traceless Hermitian Pauli matrices `X, Y, Z` indexed by `Fin 3`, realized via
`TauCeti.pauli`. -/
def pauliAxis (b : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single b 1)

/-- Definitional expansion of `pauliAxis`. -/
theorem pauliAxis_def (b : Fin 3) : pauliAxis b = TauCeti.pauli (Pi.single b 1) := by rfl

@[simp, grind =]
theorem pauliAxis_zero : pauliAxis 0 = !![(0 : ℂ), 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliAxis_def, TauCeti.pauli_apply]

@[simp, grind =]
theorem pauliAxis_one : pauliAxis 1 = !![(0 : ℂ), -I; I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliAxis_def, TauCeti.pauli_apply]

@[simp, grind =]
theorem pauliAxis_two : pauliAxis 2 = !![(1 : ℂ), 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliAxis_def, TauCeti.pauli_apply]

/-- Every `pauliAxis b` is Hermitian. -/
theorem isHermitian_pauliAxis (b : Fin 3) : (pauliAxis b).IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- Every `pauliAxis b` is traceless. -/
@[simp]
theorem trace_pauliAxis (b : Fin 3) : (pauliAxis b).trace = 0 :=
  TauCeti.trace_pauli _

/-- Every `pauliAxis b` squares to the identity matrix. -/
@[simp]
theorem pauliAxis_mul_self (b : Fin 3) : pauliAxis b * pauliAxis b = 1 := by
  rw [pauliAxis_def, TauCeti.pauli_mul_self]
  fin_cases b <;> simp [dotProduct, Fin.sum_univ_three]

/-- Orthogonality of `pauliAxis` matrices under the trace pairing. -/
theorem trace_pauliAxis_mul_pauliAxis (b₁ b₂ : Fin 3) :
    (pauliAxis b₁ * pauliAxis b₂).trace = if b₁ = b₂ then (2 : ℂ) else 0 := by
  rw [pauliAxis_def, pauliAxis_def, TauCeti.trace_pauli_mul_pauli]
  fin_cases b₁ <;> fin_cases b₂ <;> simp [dotProduct, Fin.sum_univ_three]

/-- Every `pauliAxis b` belongs to the `2 × 2` unitary group. -/
theorem mem_unitaryGroup_pauliAxis (b : Fin 3) :
    pauliAxis b ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (isHermitian_pauliAxis b).eq,
    pauliAxis_mul_self b]

private lemma opNorm_toEuclideanCLM_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖ = 1 := by
  have hinner := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM (M := M)).mp hM
  have hnorm : ∀ x : EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M x‖ = ‖x‖ := fun x ↦ by
    have hre := congrArg Complex.re (hinner x x)
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hre
    norm_cast at hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [hnorm x, one_mul]
  · let i0 : ι := Classical.arbitrary ι
    let e0 : EuclideanSpace ℂ ι := EuclideanSpace.single i0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hbound := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M) e0
    rwa [hnorm e0, he0, mul_one] at hbound

/-- The Euclidean operator 2-norm of `pauliAxis b` equals `1`. -/
@[simp]
theorem opNorm_toEuclideanCLM_pauliAxis (b : Fin 3) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauliAxis b)‖ = 1 :=
  opNorm_toEuclideanCLM_of_mem_unitaryGroup (mem_unitaryGroup_pauliAxis b)

/-- The unscaled four-element single-qubit Pauli basis `(I, X, Y, Z)` indexed by `Fin 4`. -/
def pauliUnscaled (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if h : i.1 = 0 then 1 else pauliAxis ⟨i.1 - 1, by omega⟩

/-- Definitional expansion of `pauliUnscaled`. -/
theorem pauliUnscaled_def (i : Fin 4) :
    pauliUnscaled i = if h : i.1 = 0 then 1 else pauliAxis ⟨i.1 - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem pauliUnscaled_zero : pauliUnscaled 0 = 1 := by rfl

@[simp, grind =]
theorem pauliUnscaled_one : pauliUnscaled 1 = pauliAxis 0 := by rfl

@[simp, grind =]
theorem pauliUnscaled_two : pauliUnscaled 2 = pauliAxis 1 := by rfl

@[simp, grind =]
theorem pauliUnscaled_three : pauliUnscaled 3 = pauliAxis 2 := by rfl

/-- Every `pauliUnscaled i` is Hermitian. -/
theorem isHermitian_pauliUnscaled (i : Fin 4) : (pauliUnscaled i).IsHermitian := by
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, pauliUnscaled_zero]; exact isHermitian_one
  · exact isHermitian_pauliAxis 0
  · exact isHermitian_pauliAxis 1
  · exact isHermitian_pauliAxis 2

/-- Every `pauliUnscaled i` squares to the identity matrix. -/
@[simp]
theorem pauliUnscaled_mul_self (i : Fin 4) : pauliUnscaled i * pauliUnscaled i = 1 := by
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, pauliUnscaled_zero, Matrix.one_mul]
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, pauliUnscaled_one, pauliAxis_mul_self]
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, pauliUnscaled_two, pauliAxis_mul_self]
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, pauliUnscaled_three, pauliAxis_mul_self]

/-- Every `pauliUnscaled i` is unitary. -/
theorem mem_unitaryGroup_pauliUnscaled (i : Fin 4) :
    pauliUnscaled i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (isHermitian_pauliUnscaled i).eq, pauliUnscaled_mul_self i]

/-- Trace orthogonality of `pauliUnscaled`: `tr(σ_i σ_j) = 2 δ_{ij}`. -/
theorem trace_pauliUnscaled_mul_pauliUnscaled (i j : Fin 4) :
    (pauliUnscaled i * pauliUnscaled j).trace = if i = j then (2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pauliUnscaled_zero, pauliUnscaled_one, pauliUnscaled_two, pauliUnscaled_three,
      pauliAxis_zero, pauliAxis_one, pauliAxis_two, trace_fin_two] <;> norm_num

/-- The Euclidean operator 2-norm of `pauliUnscaled i` equals `1`. -/
@[simp]
theorem opNorm_toEuclideanCLM_pauliUnscaled (i : Fin 4) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauliUnscaled i)‖ = 1 :=
  opNorm_toEuclideanCLM_of_mem_unitaryGroup (mem_unitaryGroup_pauliUnscaled i)

/-- The normalized single-qubit Pauli basis `σ^1, σ^2, σ^3, σ^4 = (1/√2)(I_2, X, Y, Z)`,
indexed by `Fin 4`. -/
noncomputable def scaledPauli (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliUnscaled i

/-- Definitional expansion of `scaledPauli`. -/
theorem scaledPauli_def (i : Fin 4) :
    scaledPauli i = ((1 / Real.sqrt 2 : ℝ) : ℂ) • pauliUnscaled i := by rfl

@[simp, grind =]
theorem scaledPauli_apply (i : Fin 4) (a b : Fin 2) :
    scaledPauli i a b = ((1 / Real.sqrt 2 : ℝ) : ℂ) * pauliUnscaled i a b := by
  simp [scaledPauli_def]

/-- Every `scaledPauli i` is Hermitian. -/
theorem isHermitian_scaledPauli (i : Fin 4) : (scaledPauli i).IsHermitian := by
  rw [scaledPauli_def, IsHermitian, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, (isHermitian_pauliUnscaled i).eq]

/-- Orthonormality of `scaledPauli`: `tr(σ^i σ^j) = δ_{ij}`. -/
theorem trace_scaledPauli_mul_scaledPauli (i j : Fin 4) :
    (scaledPauli i * scaledPauli j).trace = if i = j then (1 : ℂ) else 0 := by
  rw [scaledPauli_def, scaledPauli_def, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    trace_pauliUnscaled_mul_pauliUnscaled]
  split_ifs with h
  · have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [smul_eq_mul, one_div, Complex.ofReal_inv]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2)
        = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ * 2 := by ring
      _ = 1 := by rw [hs]; norm_num
  · simp

/-- The Euclidean operator 2-norm of `scaledPauli i` equals `1 / √2`. -/
@[simp]
theorem opNorm_toEuclideanCLM_scaledPauli (i : Fin 4) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (scaledPauli i)‖ = 1 / Real.sqrt 2 := by
  rw [scaledPauli_def, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), opNorm_toEuclideanCLM_pauliUnscaled, mul_one]

/-- Every `2 × 2` complex matrix expands cleanly in `scaledPauli`. -/
theorem singleQubit_eq_sum_scaledPauli (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i : Fin 4, (A * scaledPauli i).trace • scaledPauli i = A := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := by norm_num
  ext a b
  rw [Matrix.sum_apply]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  all_goals
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  all_goals
    simp only [Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul, scaledPauli_apply, trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, pauliUnscaled_zero, pauliUnscaled_one,
      pauliUnscaled_two, pauliUnscaled_three, pauliAxis_zero, pauliAxis_one, pauliAxis_two,
      one_apply_eq, one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero]
    simp
    ring_nf
    simp only [inv_pow, hs2]
    try rw [hI2]
    ring

end SingleQubitPauli

/-! ### 2. Multi-qubit Pauli strings and real coefficient tensors -/

section MultiQubitPauli

/-- Unscaled multi-qubit Pauli string `⊗_{l=1}^n τ_l^{i_l}` on `n` qubits. -/
def unscaledPauliString (n : ℕ) (i : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.piKronecker fun l ↦ pauliUnscaled (i l)

/-- Definitional expansion of `unscaledPauliString`. -/
theorem unscaledPauliString_def (n : ℕ) (i : Fin n → Fin 4) :
    unscaledPauliString n i = Matrix.piKronecker fun l ↦ pauliUnscaled (i l) := by rfl

@[simp, grind =]
theorem unscaledPauliString_apply (n : ℕ) (i : Fin n → Fin 4) (x y : Fin n → Fin 2) :
    unscaledPauliString n i x y = ∏ l : Fin n, pauliUnscaled (i l) (x l) (y l) := by
  simp [unscaledPauliString_def]

/-- Scaled orthonormal multi-qubit Pauli string `⊗_{l=1}^n σ_l^{i_l}` on `n` qubits. -/
noncomputable def pauliString (n : ℕ) (i : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.piKronecker fun l ↦ scaledPauli (i l)

/-- Definitional expansion of `pauliString`. -/
theorem pauliString_def (n : ℕ) (i : Fin n → Fin 4) :
    pauliString n i = Matrix.piKronecker fun l ↦ scaledPauli (i l) := by rfl

@[simp, grind =]
theorem pauliString_apply (n : ℕ) (i : Fin n → Fin 4) (x y : Fin n → Fin 2) :
    pauliString n i x y = ∏ l : Fin n, scaledPauli (i l) (x l) (y l) := by
  simp [pauliString_def]

/-- Relationship between `pauliString` and `unscaledPauliString`. -/
theorem pauliString_eq_smul_unscaledPauliString (n : ℕ) (i : Fin n → Fin 4) :
    pauliString n i = (((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) • unscaledPauliString n i := by
  ext x y
  simp [pauliString_apply, unscaledPauliString_apply, scaledPauli_apply, Finset.prod_mul_distrib]

/-- Every `pauliString n i` is Hermitian. -/
theorem isHermitian_pauliString (n : ℕ) (i : Fin n → Fin 4) : (pauliString n i).IsHermitian :=
  Matrix.IsHermitian.piKronecker fun l ↦ isHermitian_scaledPauli (i l)

/-- Orthonormality of `pauliString`: `tr(P_i P_j) = δ_{ij}`. -/
theorem trace_pauliString_mul_pauliString (n : ℕ) (i j : Fin n → Fin 4) :
    (pauliString n i * pauliString n j).trace = if i = j then (1 : ℂ) else 0 := by
  classical
  rw [pauliString_def, pauliString_def, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  simp_rw [trace_scaledPauli_mul_scaledPauli]
  by_cases hij : i = j
  · subst hij; simp
  · obtain ⟨l, hl⟩ := Function.ne_iff.mp hij
    simp only [eq_false hij, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

/-- Frobenius inner product of `pauliString` matrices equals `δ_{ij}`. -/
theorem frobenius_inner_pauliString (n : ℕ) (i j : Fin n → Fin 4) :
    ⟪pauliString n i, pauliString n j⟫_ℂ = if i = j then (1 : ℂ) else 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (isHermitian_pauliString n i).eq,
    trace_pauliString_mul_pauliString]

private def headTailEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  right_inv p := by ext <;> simp

private lemma pauliString_succ_submatrix (n : ℕ) (i : Fin (n + 1) → Fin 4) :
    (pauliString (n + 1) i).submatrix (headTailEquiv (Fin 2) n).symm
      (headTailEquiv (Fin 2) n).symm =
      scaledPauli (i 0) ⊗ₖ pauliString n (fun j ↦ i j.succ) := by
  ext ⟨x0, xs⟩ ⟨y0, ys⟩
  simp [pauliString_apply, headTailEquiv, Fin.prod_univ_succ]

private lemma sum_trace_mul_pauliString_add (n : ℕ)
    (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (∑ i : Fin n → Fin 4, ((A + B) * pauliString n i).trace • pauliString n i) =
      (∑ i : Fin n → Fin 4, (A * pauliString n i).trace • pauliString n i) +
        (∑ i : Fin n → Fin 4, (B * pauliString n i).trace • pauliString n i) := by
  simp only [Matrix.add_mul, trace_add, add_smul, Finset.sum_add_distrib]

private lemma sum_trace_mul_pauliString_smul (n : ℕ) (c : ℂ)
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (∑ i : Fin n → Fin 4, ((c • A) * pauliString n i).trace • pauliString n i) =
      c • (∑ i : Fin n → Fin 4, (A * pauliString n i).trace • pauliString n i) := by
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, smul_smul, Finset.smul_sum]

private lemma sum_trace_mul_pauliString_self (n : ℕ) (j : Fin n → Fin 4) :
    ∑ i : Fin n → Fin 4, (pauliString n j * pauliString n i).trace • pauliString n i =
      pauliString n j := by
  rw [Finset.sum_eq_single j]
  · simp [trace_pauliString_mul_pauliString]
  · intro i _ hij
    rw [trace_pauliString_mul_pauliString]
    simp [eq_false hij.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Completeness of `pauliString n` over `ℂ`: every `2^n × 2^n` complex matrix equals its
Pauli-string expansion. -/
theorem eq_sum_trace_mul_pauliString (n : ℕ) (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∑ i : Fin n → Fin 4, (A * pauliString n i).trace • pauliString n i = A := by
  induction n with
  | zero =>
    have hpauli : ∀ i : Fin 0 → Fin 4, pauliString 0 i = 1 := fun i ↦ by
      ext x y; rw [Subsingleton.elim x y]; simp [pauliString_apply]
    simp_rw [hpauli]
    rw [Finset.sum_eq_single (fun _ ↦ 0)]
    · rw [Matrix.mul_one]
      ext x y
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Subsingleton.elim x y,
        ↓reduceIte, mul_one, Matrix.trace, Matrix.diag_apply]
      rw [Fintype.sum_unique]
      congr 1 <;> exact Subsingleton.elim _ _
    · intro i _ hi; exact False.elim (hi (Subsingleton.elim i _))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | succ n ih =>
    let e := headTailEquiv (Fin 2) n
    let B : Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) ℂ :=
      A.submatrix e.symm e.symm
    have hB_decomp : B = ∑ a : Fin 2, ∑ b : Fin 2,
        (Matrix.single a b (1 : ℂ)) ⊗ₖ B.submatrix (a, ·) (b, ·) := by
      ext ⟨a0, xs⟩ ⟨b0, ys⟩
      simp only [Matrix.sum_apply, kronecker_apply, Matrix.single_apply, submatrix_apply]
      rw [Finset.sum_eq_single a0]
      · rw [Finset.sum_eq_single b0]
        · simp
        · intro b _ hb; simp only [ite_mul, one_mul, zero_mul, ite_eq_right_iff, and_imp]
          intro _ hbb0; exact False.elim (hb hbb0)
        · intro hb; exact False.elim (hb (Finset.mem_univ b0))
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp only [ite_mul, one_mul, zero_mul, ite_eq_right_iff, and_imp]
        intro haa0 _; exact False.elim (ha haa0)
      · intro ha; exact False.elim (ha (Finset.mem_univ a0))
    have hA_span : ∃ c : (Fin (n + 1) → Fin 4) → ℂ,
        A = ∑ i : Fin (n + 1) → Fin 4, c i • pauliString (n + 1) i := by
      have hB_span : ∀ a b : Fin 2, ∃ c : (Fin (n + 1) → Fin 4) → ℂ,
          ((Matrix.single a b (1 : ℂ)) ⊗ₖ B.submatrix (a, ·) (b, ·)).submatrix e e =
            ∑ i : Fin (n + 1) → Fin 4, c i • pauliString (n + 1) i := fun a b ↦ by
        let M1 := Matrix.single a b (1 : ℂ)
        let M2 := B.submatrix (a, ·) (b, ·)
        have hM1 : ∑ i0 : Fin 4, (M1 * scaledPauli i0).trace • scaledPauli i0 = M1 :=
          singleQubit_eq_sum_scaledPauli M1
        have hM2 : ∑ i' : Fin n → Fin 4, (M2 * pauliString n i').trace • pauliString n i' = M2 :=
          ih M2
        let f : (Fin 4 × (Fin n → Fin 4)) ≃ (Fin (n + 1) → Fin 4) :=
          (headTailEquiv (Fin 4) n).symm
        refine ⟨fun i ↦ (M1 * scaledPauli (i 0)).trace *
          (M2 * pauliString n (fun j ↦ i j.succ)).trace, ?_⟩
        ext x y
        have hsum1 : (∑ i0 : Fin 4, (M1 * scaledPauli i0).trace • scaledPauli i0) (e x).1 (e y).1 =
            M1 (e x).1 (e y).1 := congrFun₂ hM1 (e x).1 (e y).1
        have hsum2 : (∑ i' : Fin n → Fin 4, (M2 * pauliString n i').trace • pauliString n i')
            (e x).2 (e y).2 = M2 (e x).2 (e y).2 := congrFun₂ hM2 (e x).2 (e y).2
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hsum1 hsum2
        simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        change (M1 ⊗ₖ M2) (e x) (e y) =
          ∑ i : Fin (n + 1) → Fin 4,
            ((M1 * scaledPauli (i 0)).trace * (M2 * pauliString n (fun j ↦ i j.succ)).trace) *
              pauliString (n + 1) i x y
        rw [kronecker_apply, ← hsum1, ← hsum2, Finset.sum_mul]
        have hprod_sum :
            (∑ i0 : Fin 4, ((M1 * scaledPauli i0).trace * scaledPauli i0 (e x).1 (e y).1) *
              ∑ i' : Fin n → Fin 4,
                (M2 * pauliString n i').trace * pauliString n i' (e x).2 (e y).2) =
              ∑ p : Fin 4 × (Fin n → Fin 4),
                ((M1 * scaledPauli p.1).trace * (M2 * pauliString n p.2).trace) *
                  (scaledPauli p.1 (e x).1 (e y).1 * pauliString n p.2 (e x).2 (e y).2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i0 _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ ↦ by ring
        rw [hprod_sum]
        refine Fintype.sum_equiv f _ _ fun ⟨i0, i'⟩ ↦ ?_
        have hfi0 : f (i0, i') 0 = i0 := rfl
        have hfi' : (fun j : Fin n ↦ f (i0, i') j.succ) = i' := rfl
        have hps : pauliString (n + 1) (f (i0, i')) x y =
            scaledPauli i0 (e x).1 (e y).1 * pauliString n i' (e x).2 (e y).2 := by
          simp only [pauliString_apply, Fin.prod_univ_succ, hfi0]
          rfl
        rw [hfi0, hfi', hps]
      choose coeffs hcoeffs using hB_span
      refine ⟨fun i ↦ ∑ a : Fin 2, ∑ b : Fin 2, coeffs a b i, ?_⟩
      have hA_eq : A = B.submatrix e e := by ext x y; simp [B]
      rw [hA_eq, hB_decomp]
      ext x y
      simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hsub_add :
          (∑ a : Fin 2, ∑ b : Fin 2,
            ((Matrix.single a b (1 : ℂ)) ⊗ₖ B.submatrix (a, ·) (b, ·)).submatrix e e x y) =
            ∑ a : Fin 2, ∑ b : Fin 2,
              ∑ i : Fin (n + 1) → Fin 4, coeffs a b i * pauliString (n + 1) i x y := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have := congrFun₂ (hcoeffs a b) x y
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
      change (∑ a : Fin 2, ∑ b : Fin 2,
        ((Matrix.single a b (1 : ℂ)) ⊗ₖ B.submatrix (a, ·) (b, ·)).submatrix e e x y) =
        ∑ i : Fin (n + 1) → Fin 4,
          (∑ a : Fin 2, ∑ b : Fin 2, coeffs a b i) * pauliString (n + 1) i x y
      rw [hsub_add]
      simp_rw [Finset.sum_mul]
      calc (∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin (n + 1) → Fin 4,
              coeffs a b i * pauliString (n + 1) i x y)
          = ∑ a : Fin 2, ∑ i : Fin (n + 1) → Fin 4, ∑ b : Fin 2,
              coeffs a b i * pauliString (n + 1) i x y :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin (n + 1) → Fin 4, ∑ a : Fin 2, ∑ b : Fin 2,
              coeffs a b i * pauliString (n + 1) i x y :=
            Finset.sum_comm
    obtain ⟨c, hc⟩ := hA_span
    rw [hc]
    have hrep : ∀ (s : Finset (Fin (n + 1) → Fin 4)),
        (∑ i : Fin (n + 1) → Fin 4,
          ((∑ j ∈ s, c j • pauliString (n + 1) j) * pauliString (n + 1) i).trace •
            pauliString (n + 1) i) =
          ∑ j ∈ s, c j • pauliString (n + 1) j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, sum_trace_mul_pauliString_add, sum_trace_mul_pauliString_smul,
          sum_trace_mul_pauliString_self, ihs]
    exact hrep Finset.univ

/-- The real Pauli coefficient tensor `C(i_1, ..., i_n) = Re tr(ρ ∏_{l=1}^n σ_l^{i_l})`. -/
noncomputable def coeffTensor {n : ℕ}
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (i : Fin n → Fin 4) : ℝ :=
  ((ρ * pauliString n i).trace).re

/-- Definitional expansion of `coeffTensor`. -/
theorem coeffTensor_def {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    coeffTensor ρ = fun i ↦ ((ρ * pauliString n i).trace).re := by rfl

@[simp, grind =]
theorem coeffTensor_apply {n : ℕ} (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (i : Fin n → Fin 4) : coeffTensor ρ i = ((ρ * pauliString n i).trace).re := by rfl

@[simp]
theorem coeffTensor_add {n : ℕ} (ρ₁ ρ₂ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    coeffTensor (ρ₁ + ρ₂) = coeffTensor ρ₁ + coeffTensor ρ₂ := by
  ext i; simp [Matrix.add_mul]

@[simp]
theorem coeffTensor_sub {n : ℕ} (ρ₁ ρ₂ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    coeffTensor (ρ₁ - ρ₂) = coeffTensor ρ₁ - coeffTensor ρ₂ := by
  ext i; simp [Matrix.sub_mul]

@[simp]
theorem coeffTensor_smul {n : ℕ} (c : ℝ) (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    coeffTensor (c • ρ) = c • coeffTensor ρ := by
  ext i
  rw [coeffTensor_apply, Pi.smul_apply, smul_eq_mul, coeffTensor_apply,
    show c • ρ = (c : ℂ) • ρ from by ext x y; simp, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- If `ρ` is Hermitian, then `tr(ρ P_i)` is real for every Pauli string `P_i`. -/
theorem trace_mul_pauliString_im_eq_zero {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsHermitian) (i : Fin n → Fin 4) :
    ((ρ * pauliString n i).trace).im = 0 := by
  have hconj : star (ρ * pauliString n i).trace = (ρ * pauliString n i).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
      (isHermitian_pauliString n i).eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For any Hermitian matrix `ρ`, `ρ = ∑ i, C(i) P_i`. -/
theorem eq_sum_coeffTensor_smul_pauliString {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    ∑ i : Fin n → Fin 4, (coeffTensor ρ i : ℂ) • pauliString n i = ρ := by
  conv_rhs => rw [← eq_sum_trace_mul_pauliString n ρ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  apply Complex.ext
  · rfl
  · exact (trace_mul_pauliString_im_eq_zero hρ i).symm

/-- Uniqueness of real Pauli-string expansion: `coeffTensor` recovers the coefficients `C`. -/
theorem coeffTensor_sum_real_smul_pauliString {n : ℕ} (C : (Fin n → Fin 4) → ℝ) :
    coeffTensor (∑ i : Fin n → Fin 4, (C i : ℂ) • pauliString n i) = C := by
  ext j
  simp only [coeffTensor_apply, Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
    smul_eq_mul, trace_pauliString_mul_pauliString]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Any real linear combination of `pauliString`s is Hermitian. -/
theorem isHermitian_sum_real_smul_pauliString {n : ℕ} (C : (Fin n → Fin 4) → ℝ) :
    (∑ i : Fin n → Fin 4, (C i : ℂ) • pauliString n i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isHermitian_pauliString n i).eq]

/-- Parseval identity for Hermitian matrices in the Pauli basis:
`‖ρ‖_F^2 = ∑ i, coeffTensor ρ i ^ 2`. -/
theorem frobeniusNorm_sq_eq_sum_sq_coeffTensor {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    ‖ρ‖ ^ 2 = ∑ i : Fin n → Fin 4, coeffTensor ρ i ^ 2 := by
  have hinner : ((‖ρ‖ ^ 2 : ℝ) : ℂ) = (ρᴴ * ρ).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  apply Complex.ofReal_injective
  rw [hinner, hρ.eq]
  have hmul : (∑ i : Fin n → Fin 4, (coeffTensor ρ i : ℂ) • pauliString n i) * ρ = ρ * ρ := by
    rw [eq_sum_coeffTensor_smul_pauliString hρ]
  rw [← hmul]
  simp only [Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
    Complex.ofReal_sum, sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have him : (ρ * pauliString n i).trace = ((coeffTensor ρ i : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact trace_mul_pauliString_im_eq_zero hρ i
  rw [Matrix.trace_mul_comm, him]
  push_cast; rfl

/-- Any density matrix has Frobenius norm at most `1`. -/
theorem frobeniusNorm_densityMatrix_le_one {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    ‖ρ‖ ≤ 1 := by
  have hpsd := hρ.posSemidef
  have hherm := hρ.isHermitian
  have htr : ρ.trace = 1 := hρ.trace
  have hsq_le : ‖ρ‖ ^ 2 ≤ 1 := by
    have htr_eq : (1 : ℝ) = ∑ i, hherm.eigenvalues i := by
      have htrc : ρ.trace = ∑ i, (hherm.eigenvalues i : ℂ) := hherm.trace_eq_sum_eigenvalues
      rw [htr] at htrc
      exact Complex.ofReal_injective (by simpa using htrc)
    have hnorm_sq : ‖ρ‖ ^ 2 = ∑ i, (hherm.eigenvalues i) ^ 2 := by
      let U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := hherm.eigenvectorUnitary
      have hspec : ρ = U * diagonal (fun i ↦ (hherm.eigenvalues i : ℂ)) * star U :=
        hherm.spectral_theorem
      have hconj := Matrix.frobenius_norm_sq_conj_unitary U ρ hherm.eigenvectorUnitary.prop
      have hdiag : Uᴴ * ρ * U = diagonal (fun i ↦ (hherm.eigenvalues i : ℂ)) := by
        have hu := hherm.eigenvectorUnitary.prop
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
        calc Uᴴ * ρ * U
            = (Uᴴ * U) * diagonal (fun i ↦ (hherm.eigenvalues i : ℂ)) * (Uᴴ * U) := by
              conv_lhs => arg 1; arg 2; rw [hspec]
              simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
          _ = diagonal (fun i ↦ (hherm.eigenvalues i : ℂ)) := by
              rw [hu, Matrix.one_mul, Matrix.mul_one]
      rw [← hconj, hdiag, Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp [diagonal_apply, apply_ite, Complex.normSq_ofReal, sq]
    rw [hnorm_sq]
    have hnonneg : ∀ i, 0 ≤ hherm.eigenvalues i := hpsd.eigenvalues_nonneg
    calc ∑ i, (hherm.eigenvalues i) ^ 2
        ≤ (∑ i, hherm.eigenvalues i) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ hnonneg i)
      _ = 1 := by rw [← htr_eq]; norm_num
  by_contra hlt
  push Not at hlt
  have hgt : 1 < ‖ρ‖ ^ 2 := one_lt_pow₀ hlt (by norm_num)
  linarith

end MultiQubitPauli

end Papers.arxiv_2512_03333
