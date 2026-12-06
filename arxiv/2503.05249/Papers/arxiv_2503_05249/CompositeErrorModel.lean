module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v1),
   https://arxiv.org/abs/2503.05249v1, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.PauliAlgebra
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import PaperLib.InformationTheory.QuantumChannel.Channel

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases

/-!
# Constant-Excitation Immunity, Collective Coherent Channel, and Composite Error Model

Formalization of the composite collective-coherent (CC) and multi-qubit depolarizing noise model:
1. Constant-excitation (CE) subspaces `ceSubspace` and CE density matrices `IsCEDensityMatrix`.
2. The intrinsic Hamiltonian `intrinsicEnergy`, `intrinsicHamiltonian`, `intrinsicHamiltonianMat`,
   the CC unitary `ccUnitaryMat` and channel `ccChannel`, and exact CC immunity on CE states
   (`ccChannel_apply_of_isCEDensityMatrix`, `ccUnitary_apply_of_mem_ceSubspace`).
3. The $N$-qubit depolarizing channel `depolarizingChannel`, Kraus weights `krausWeight`, and
   the composite channel `compositeErrorChannel` ($\mathcal{E}_{\mathrm{CC}} \circ
   \mathcal{E}_{\mathrm{P}}$).
4. Exact action of the CC unitary on single-qubit Pauli errors acting on CE states, showing
   `cc_comp_pauli_mem_span` in $\mathrm{span}\{\psi, X_m \psi, Y_m \psi, Z_m \psi\}$.

## Source correspondence

- `arxiv.tex`, Section II.A (`Composite error model`, Eqs. (1)-(3),
  lines 247-267) (formalized for `arXiv:2503.05249v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Constant-Excitation Subspaces and Density Matrices -/

section ConstantExcitation

/-- Number of excited qubits (`true` / $|1\rangle$ entries) in an $n$-bit string `x`. -/
@[nolint defsWithUnderscore]
def numExcited {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i ↦ x i).card

theorem numExcited_def {n : ℕ} (x : Fin n → Bool) :
    numExcited x = (Finset.univ.filter fun i ↦ x i).card := by rfl

/-- The excitation count of an $n$-bit string is at most `n`. -/
theorem numExcited_le {n : ℕ} (x : Fin n → Bool) : numExcited x ≤ n := by
  simpa [numExcited_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i)

@[simp] theorem numExcited_zero (n : ℕ) : numExcited (fun _ : Fin n ↦ false) = 0 := by
  simp [numExcited_def]

/-- Flipping a `false` bit at site `m` increases `numExcited` by `1`. -/
theorem numExcited_bitFlip_false {n : ℕ} {x : Fin n → Bool} {m : Fin n} (hm : x m = false) :
    numExcited (bitFlip m x) = numExcited x + 1 := by
  rw [numExcited_def, numExcited_def]
  have hins : (Finset.univ.filter fun i ↦ bitFlip m x i) =
      insert m (Finset.univ.filter fun i ↦ x i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases him : i = m
    · subst him; simp [hm]
    · simp [bitFlip_ne x him, him]
  rw [hins, Finset.card_insert_of_notMem (by simp [hm])]

/-- Flipping a `true` bit at site `m` decreases `numExcited` by `1`. -/
theorem numExcited_bitFlip_true {n : ℕ} {x : Fin n → Bool} {m : Fin n} (hm : x m = true) :
    numExcited x = numExcited (bitFlip m x) + 1 := by
  have h := numExcited_bitFlip_false (x := bitFlip m x) (m := m) (by simp [hm])
  rwa [bitFlip_bitFlip] at h

/-- Constant-excitation (CE) subspace of `QubitSpace n` spanned by kets with `numExcited x = w`. -/
@[nolint defsWithUnderscore]
def ceSubspace (n w : ℕ) : Submodule ℂ (QubitSpace n) where
  carrier := {ψ | ∀ x, ψ.ofLp x ≠ 0 → numExcited x = w}
  zero_mem' x hx := by simp at hx
  add_mem' {ψ φ} hψ hφ x hsum := by
    by_cases h1 : ψ.ofLp x = 0
    · exact hφ x fun h2 ↦ hsum (by simp [h1, h2])
    · exact hψ x h1
  smul_mem' c {ψ} hψ x hsmul := hψ x fun h0 ↦ hsmul (by simp [h0])

@[simp] theorem mem_ceSubspace_iff {n w : ℕ} {ψ : QubitSpace n} :
    ψ ∈ ceSubspace n w ↔ ∀ x, ψ.ofLp x ≠ 0 → numExcited x = w := by rfl

/-- A computational basis ket `ket x` lies in `ceSubspace n w` iff `numExcited x = w`. -/
theorem ket_mem_ceSubspace_iff {n w : ℕ} (x : Fin n → Bool) :
    ket x ∈ ceSubspace n w ↔ numExcited x = w := by
  refine ⟨fun h ↦ h x (by simp), fun hx y hy ↦ ?_⟩
  by_cases hyx : y = x
  · exact hyx ▸ hx
  · exact absurd (by simp [hyx] : (ket x).ofLp y = 0) hy

/-- A density matrix supported exclusively on computational basis states of excitation `w`. -/
@[nolint defsWithUnderscore]
def IsCEDensityMatrix (n w : ℕ) (ρ : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  CStarMatrix.IsDensityMatrix ρ ∧ ∀ x y, ρ x y ≠ 0 → numExcited x = w ∧ numExcited y = w

theorem isCEDensityMatrix_def (n w : ℕ) (ρ : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsCEDensityMatrix n w ρ = (CStarMatrix.IsDensityMatrix ρ ∧
      ∀ x y, ρ x y ≠ 0 → numExcited x = w ∧ numExcited y = w) := by rfl

@[simp] theorem isCEDensityMatrix_iff (n w : ℕ)
    (ρ : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsCEDensityMatrix n w ρ ↔ CStarMatrix.IsDensityMatrix ρ ∧
      ∀ x y, ρ x y ≠ 0 → numExcited x = w ∧ numExcited y = w := by rfl

/-- The rank-one density matrix `pureState ψ.ofLp` of a normalized CE state is a CE density
matrix. -/
theorem isCEDensityMatrix_pureState {n w : ℕ} {ψ : QubitSpace n}
    (hnorm : IsNormalizedState ψ) (hce : ψ ∈ ceSubspace n w) :
    IsCEDensityMatrix n w (CStarMatrix.pureState ψ.ofLp) := by
  refine ⟨CStarMatrix.isDensityMatrix_pureState ?_, fun x y hxy ↦ ?_⟩
  · have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (isNormalizedState_iff ψ).mp hnorm]; norm_num
    rw [PiLp.inner_apply] at hinner
    simpa only [RCLike.inner_apply, Complex.star_def] using hinner
  · rw [CStarMatrix.pureState_apply] at hxy
    exact ⟨hce x (left_ne_zero_of_mul hxy), hce y fun h ↦ hxy (by simp [h])⟩

end ConstantExcitation

/-! ### 2. Intrinsic Hamiltonian and Collective Coherent Channel -/

section CollectiveCoherent

/-- Eigenvalue of the intrinsic Hamiltonian $H_0 = \sum_{j=0}^{n-1} (\hbar/2) Z_j$ on basis
state `|x⟩`, parameterized by `halfHbar = \hbar/2`. -/
@[nolint defsWithUnderscore]
def intrinsicEnergy (n : ℕ) (halfHbar : ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, halfHbar * bitSpin (x j)

theorem intrinsicEnergy_def (n : ℕ) (halfHbar : ℝ) (x : Fin n → Bool) :
    intrinsicEnergy n halfHbar x = ∑ j : Fin n, halfHbar * bitSpin (x j) := by rfl

/-- Exact formula `intrinsicEnergy n halfHbar x = halfHbar * (n - 2 * numExcited x)`. -/
theorem intrinsicEnergy_eq (n : ℕ) (halfHbar : ℝ) (x : Fin n → Bool) :
    intrinsicEnergy n halfHbar x = halfHbar * ((n : ℝ) - 2 * (numExcited x : ℝ)) := by
  rw [intrinsicEnergy_def, ← Finset.mul_sum]; congr 1
  simp_rw [bitSpin_eq_one_sub_two_ite]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, show (∑ j : Fin n, if x j then (1 : ℝ) else 0) = numExcited x by
      rw [numExcited_def, Finset.sum_boole]]

/-- On excitation `w`, `intrinsicEnergy` depends only on `n`, `w`, and `halfHbar`. -/
theorem intrinsicEnergy_eq_of_numExcited {n w : ℕ} (halfHbar : ℝ) {x : Fin n → Bool}
    (hx : numExcited x = w) : intrinsicEnergy n halfHbar x = halfHbar * ((n : ℝ) - 2 * w) := by
  rw [intrinsicEnergy_eq, hx]

/-- At half-filling (`n = 2 * w` and `numExcited x = w`), the intrinsic energy vanishes. -/
theorem intrinsicEnergy_half_filling {n w : ℕ} (hn : n = 2 * w) (halfHbar : ℝ)
    {x : Fin n → Bool} (hx : numExcited x = w) : intrinsicEnergy n halfHbar x = 0 := by
  rw [intrinsicEnergy_eq_of_numExcited halfHbar hx, hn]; push_cast; ring

/-- The intrinsic multi-qubit Hamiltonian $H_0 = \sum_{j=0}^{n-1} (\hbar/2) Z_j$. -/
@[nolint defsWithUnderscore]
def intrinsicHamiltonian (n : ℕ) (halfHbar : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ j : Fin n, (halfHbar : ℂ) • pauliZOp j

theorem intrinsicHamiltonian_def (n : ℕ) (halfHbar : ℝ) :
    intrinsicHamiltonian n halfHbar = ∑ j : Fin n, (halfHbar : ℂ) • pauliZOp j := by rfl

/-- Intrinsic Hamiltonian normalized with $\hbar / 2 = 1$. -/
@[nolint defsWithUnderscore]
def intrinsicHamiltonianUnit (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  intrinsicHamiltonian n 1

theorem intrinsicHamiltonianUnit_def (n : ℕ) :
    intrinsicHamiltonianUnit n = intrinsicHamiltonian n 1 := by rfl

/-- `intrinsicHamiltonian n halfHbar` equals `diagBasisOp (intrinsicEnergy n halfHbar)`. -/
theorem intrinsicHamiltonian_eq_diagBasisOp (n : ℕ) (halfHbar : ℝ) :
    intrinsicHamiltonian n halfHbar = diagBasisOp (intrinsicEnergy n halfHbar) := by
  rw [intrinsicHamiltonian_def]
  have hterm : ∀ j : Fin n,
      (halfHbar : ℂ) • pauliZOp j = diagBasisOp (fun x ↦ halfHbar * bitSpin (x j)) := fun j ↦ by
    rw [pauliZOp_eq_diagBasisOp, ← diagBasisOp_smul]; rfl
  simp_rw [hterm, sum_diagBasisOp]; rfl

/-- At half-filling (`n = 2 * w`), `intrinsicHamiltonian` annihilates `ceSubspace n w`. -/
theorem intrinsicHamiltonian_eq_zero_of_mem_ceSubspace {n w : ℕ} (hn : n = 2 * w)
    (halfHbar : ℝ) {ψ : QubitSpace n} (hψ : ψ ∈ ceSubspace n w) :
    intrinsicHamiltonian n halfHbar ψ = 0 := by
  rw [intrinsicHamiltonian_eq_diagBasisOp]; ext x; rw [diagBasisOp_apply]
  by_cases h0 : ψ.ofLp x = 0
  · simp [h0]
  · simp [intrinsicEnergy_half_filling hn halfHbar (hψ x h0)]

/-- Matrix representation of the intrinsic Hamiltonian in the computational basis. -/
@[nolint defsWithUnderscore]
noncomputable def intrinsicHamiltonianMat (n : ℕ) (halfHbar : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ (intrinsicEnergy n halfHbar x : ℂ)

theorem intrinsicHamiltonianMat_def (n : ℕ) (halfHbar : ℝ) :
    intrinsicHamiltonianMat n halfHbar =
      Matrix.diagonal fun x ↦ (intrinsicEnergy n halfHbar x : ℂ) := by rfl

/-- `Matrix.toEuclideanLin` sends `intrinsicHamiltonianMat` to `intrinsicHamiltonian`. -/
theorem toEuclideanLin_intrinsicHamiltonianMat (n : ℕ) (halfHbar : ℝ) :
    Matrix.toEuclideanLin (intrinsicHamiltonianMat n halfHbar) =
      intrinsicHamiltonian n halfHbar := by
  rw [intrinsicHamiltonian_eq_diagBasisOp]; ext ψ x
  change (intrinsicHamiltonianMat n halfHbar *ᵥ ψ.ofLp) x = _
  rw [intrinsicHamiltonianMat_def, Matrix.mulVec_diagonal, diagBasisOp_apply]

/-- Unitary evolution matrix $\exp(-\mathrm{i}\Delta t H_0)$ of the CC error channel. -/
@[nolint defsWithUnderscore]
noncomputable def ccUnitaryMat (n : ℕ) (halfHbar dt : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (dt : ℂ)) • intrinsicHamiltonianMat n halfHbar)

theorem ccUnitaryMat_def (n : ℕ) (halfHbar dt : ℝ) : ccUnitaryMat n halfHbar dt =
    NormedSpace.exp ((-Complex.I * (dt : ℂ)) • intrinsicHamiltonianMat n halfHbar) := by rfl

/-- Explicit diagonal form of `ccUnitaryMat` via `Matrix.exp_diagonal`. -/
theorem ccUnitaryMat_eq_diagonal (n : ℕ) (halfHbar dt : ℝ) :
    ccUnitaryMat n halfHbar dt = Matrix.diagonal fun x ↦
      Complex.exp (-Complex.I * (dt : ℂ) * (intrinsicEnergy n halfHbar x : ℂ)) := by
  rw [ccUnitaryMat_def, intrinsicHamiltonianMat_def]
  have hsmul : (-Complex.I * (dt : ℂ)) •
        Matrix.diagonal (fun x ↦ (intrinsicEnergy n halfHbar x : ℂ)) =
      Matrix.diagonal (fun x ↦ -Complex.I * (dt : ℂ) * (intrinsicEnergy n halfHbar x : ℂ)) := by
    ext a b; by_cases hab : a = b <;> simp [hab, mul_assoc]
  rw [hsmul, Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- `Matrix.toEuclideanLin` sends `ccUnitaryMat` to `diagPhaseUnitary`. -/
theorem toEuclideanLin_ccUnitaryMat (n : ℕ) (halfHbar dt : ℝ) :
    Matrix.toEuclideanLin (ccUnitaryMat n halfHbar dt) =
      diagPhaseUnitary dt (intrinsicEnergy n halfHbar) := by
  ext ψ x; change (ccUnitaryMat n halfHbar dt *ᵥ ψ.ofLp) x = _
  rw [ccUnitaryMat_eq_diagonal, Matrix.mulVec_diagonal, diagPhaseUnitary_apply]

private lemma exp_neg_I_mul_conj_mul_self (a : ℝ) :
    star (Complex.exp (-Complex.I * (a : ℂ))) * Complex.exp (-Complex.I * (a : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  simp

private lemma star_ccPhase_mul_self (n : ℕ) (halfHbar dt : ℝ) (a : Fin n → Bool) :
    star (Complex.exp (-Complex.I * (dt : ℂ) * (intrinsicEnergy n halfHbar a : ℂ))) *
      Complex.exp (-Complex.I * (dt : ℂ) * (intrinsicEnergy n halfHbar a : ℂ)) = 1 := by
  have hmul : -Complex.I * (dt : ℂ) * (intrinsicEnergy n halfHbar a : ℂ) =
      -Complex.I * ((dt * intrinsicEnergy n halfHbar a : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, exp_neg_I_mul_conj_mul_self]

/-- `ccUnitaryMat` satisfies the left unitarity relation `Uᴴ * U = 1`. -/
theorem ccUnitaryMat_conjTranspose_mul_self (n : ℕ) (halfHbar dt : ℝ) :
    (ccUnitaryMat n halfHbar dt)ᴴ * ccUnitaryMat n halfHbar dt = 1 := by
  rw [ccUnitaryMat_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b; by_cases hab : a = b
  · subst hab; simpa using star_ccPhase_mul_self n halfHbar dt a
  · simp [hab]

/-- `ccUnitaryMat` satisfies the right unitarity relation `U * Uᴴ = 1`. -/
theorem ccUnitaryMat_mul_conjTranspose_self (n : ℕ) (halfHbar dt : ℝ) :
    ccUnitaryMat n halfHbar dt * (ccUnitaryMat n halfHbar dt)ᴴ = 1 := by
  rw [ccUnitaryMat_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b; by_cases hab : a = b
  · subst hab; simpa [mul_comm] using star_ccPhase_mul_self n halfHbar dt a
  · simp [hab]

/-- The collective coherent (CC) quantum channel $\mathcal{E}_{\mathrm{CC}}(\rho) =
e^{-\mathrm{i}H_0 \Delta t}\rho e^{\mathrm{i}H_0 \Delta t}$. -/
@[nolint defsWithUnderscore]
noncomputable def ccChannel (n : ℕ) (halfHbar dt : ℝ) :
    QuantumChannel (Fin n → Bool) (Fin n → Bool) :=
  QuantumChannel.ofSchrodingerKraus
    (fun _ : Unit ↦ CStarMatrix.ofMatrix (ccUnitaryMat n halfHbar dt))
    (by
      rw [Fintype.sum_unique, CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv,
        ← CStarMatrix.star_eq_conjTranspose, ← map_star, ← map_mul]
      simpa [Matrix.star_eq_conjTranspose] using congrArg
        (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n → Bool) (A := ℂ))
        (ccUnitaryMat_conjTranspose_mul_self n halfHbar dt))

theorem ccChannel_apply (n : ℕ) (halfHbar dt : ℝ)
    (X : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ccChannel n halfHbar dt X = CStarMatrix.ofMatrix (ccUnitaryMat n halfHbar dt) * X *
      (CStarMatrix.ofMatrix (ccUnitaryMat n halfHbar dt)).conjTranspose := by
  rw [ccChannel, QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_unique]

/-- **Exact CC Immunity for CE Density Matrices**: for any `n, w`, `halfHbar, dt : ℝ`, and any
CE density matrix `ρ`, `ccChannel n halfHbar dt ρ = ρ`. -/
theorem ccChannel_apply_of_isCEDensityMatrix {n w : ℕ} (halfHbar dt : ℝ)
    {ρ : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsCEDensityMatrix n w ρ) :
    ccChannel n halfHbar dt ρ = ρ := by
  rw [ccChannel_apply]; ext x y
  change (ccUnitaryMat n halfHbar dt * CStarMatrix.ofMatrix.symm ρ *
    (ccUnitaryMat n halfHbar dt)ᴴ) x y = ρ x y
  rw [ccUnitaryMat_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply]
  by_cases h0 : ρ x y = 0
  · simp [CStarMatrix.ofMatrix_symm_apply, h0]
  · obtain ⟨hx, hy⟩ := hρ.2 x y h0
    have hEx : intrinsicEnergy n halfHbar x = intrinsicEnergy n halfHbar y := by
      rw [intrinsicEnergy_eq_of_numExcited halfHbar hx,
        intrinsicEnergy_eq_of_numExcited halfHbar hy]
    rw [CStarMatrix.ofMatrix_symm_apply, hEx, mul_assoc, mul_comm (ρ x y), ← mul_assoc,
      mul_comm (Complex.exp _), star_ccPhase_mul_self n halfHbar dt y, one_mul]

/-- On `ψ ∈ ceSubspace n w`, `diagPhaseUnitary dt (intrinsicEnergy n halfHbar)` acts by global
scalar phase `exp (-i * dt * halfHbar * (n - 2w))`. -/
theorem diagPhaseUnitary_intrinsicEnergy_of_mem_ceSubspace {n w : ℕ} (halfHbar dt : ℝ)
    {ψ : QubitSpace n} (hψ : ψ ∈ ceSubspace n w) :
    diagPhaseUnitary dt (intrinsicEnergy n halfHbar) ψ = Complex.exp
      (-Complex.I * (dt : ℂ) * ((halfHbar * ((n : ℝ) - 2 * (w : ℝ)) : ℝ) : ℂ)) • ψ := by
  ext x; rw [diagPhaseUnitary_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h0 : ψ.ofLp x = 0
  · simp [h0]
  · rw [intrinsicEnergy_eq_of_numExcited halfHbar (hψ x h0)]

/-- **Exact CC Immunity for Half-Filling CE States**: when `n = 2 * w` and `ψ ∈ ceSubspace n w`,
`diagPhaseUnitary dt (intrinsicEnergy n halfHbar) ψ = ψ`. -/
theorem ccUnitary_apply_of_mem_ceSubspace {n w : ℕ} (hn : n = 2 * w) (halfHbar dt : ℝ)
    {ψ : QubitSpace n} (hψ : ψ ∈ ceSubspace n w) :
    diagPhaseUnitary dt (intrinsicEnergy n halfHbar) ψ = ψ := by
  rw [diagPhaseUnitary_intrinsicEnergy_of_mem_ceSubspace halfHbar dt hψ]
  subst hn
  have hzero : ((halfHbar * (((2 * w : ℕ) : ℝ) - 2 * (w : ℝ)) : ℝ) : ℂ) = 0 := by
    push_cast; simp
  rw [hzero, mul_zero, Complex.exp_zero, one_smul]

end CollectiveCoherent

/-! ### 3. Multi-Qubit Depolarizing Channel and Composite Error Model -/

section DepolarizingAndComposite

/-- Single-qubit depolarizing Kraus scalar coefficients
`(\sqrt{1 - p}, \sqrt{p / 3}, \sqrt{p / 3}, \sqrt{p / 3})`. -/
@[nolint defsWithUnderscore]
noncomputable def depolarizingKrausCoeff (p : ℝ) : Fin 4 → ℂ :=
  fun q ↦ if q = 0 then (Real.sqrt (1 - p) : ℂ) else (Real.sqrt (p / 3) : ℂ)

theorem depolarizingKrausCoeff_def (p : ℝ) (q : Fin 4) : depolarizingKrausCoeff p q =
    if q = 0 then (Real.sqrt (1 - p) : ℂ) else (Real.sqrt (p / 3) : ℂ) := by rfl

@[simp] theorem depolarizingKrausCoeff_zero (p : ℝ) :
    depolarizingKrausCoeff p 0 = (Real.sqrt (1 - p) : ℂ) := by simp [depolarizingKrausCoeff_def]

/-- Evaluation of `depolarizingKrausCoeff` at nonzero indices `q ≠ 0`. -/
theorem depolarizingKrausCoeff_ne_zero (p : ℝ) {q : Fin 4} (hq : q ≠ 0) :
    depolarizingKrausCoeff p q = (Real.sqrt (p / 3) : ℂ) := by simp [depolarizingKrausCoeff_def, hq]

/-- Symplectic `(x, z)`-bit pair for single-qubit Pauli index `q : Fin 4` (`I, X, Y, Z`). -/
@[nolint defsWithUnderscore]
def singlePauliIdx (q : Fin 4) : Bool × Bool :=
  match q with | 0 => (false, false) | 1 => (true, false) | 2 => (true, true) | 3 => (false, true)

theorem singlePauliIdx_def (q : Fin 4) : singlePauliIdx q = match q with
    | 0 => (false, false) | 1 => (true, false) | 2 => (true, true) | 3 => (false, true) := by rfl

@[simp] theorem singlePauliIdx_zero : singlePauliIdx 0 = (false, false) := by rfl
@[simp] theorem singlePauliIdx_one : singlePauliIdx 1 = (true, false) := by rfl
@[simp] theorem singlePauliIdx_two : singlePauliIdx 2 = (true, true) := by rfl
@[simp] theorem singlePauliIdx_three : singlePauliIdx 3 = (false, true) := by rfl

/-- Tensor-product $N$-qubit depolarizing Kraus operator $\bigotimes_{k=0}^{n-1} K_{j_k}$. -/
@[nolint defsWithUnderscore]
noncomputable def depolarizingKrausMat (n : ℕ) (p : ℝ) (j : Fin n → Fin 4) :
    CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  CStarMatrix.ofMatrix ((∏ k : Fin n, depolarizingKrausCoeff p (j k)) •
    pauliNMat 0 (fun k ↦ (singlePauliIdx (j k)).1) (fun k ↦ (singlePauliIdx (j k)).2))

theorem depolarizingKrausMat_def (n : ℕ) (p : ℝ) (j : Fin n → Fin 4) :
    depolarizingKrausMat n p j = CStarMatrix.ofMatrix
      ((∏ k : Fin n, depolarizingKrausCoeff p (j k)) •
        pauliNMat 0 (fun k ↦ (singlePauliIdx (j k)).1) (fun k ↦ (singlePauliIdx (j k)).2)) := by
  rfl

/-- Number of nonzero entries in the multi-index `j : Fin n → Fin 4` (Pauli error weight). -/
@[nolint defsWithUnderscore]
def krausWeight {n : ℕ} (j : Fin n → Fin 4) : ℕ := (Finset.univ.filter fun k ↦ j k ≠ 0).card

theorem krausWeight_def {n : ℕ} (j : Fin n → Fin 4) :
    krausWeight j = (Finset.univ.filter fun k ↦ j k ≠ 0).card := by rfl

/-- `krausWeight j` agrees with `pauliWeight` of the symplectic exponent pair of `j`. -/
theorem krausWeight_eq_pauliWeight {n : ℕ} (j : Fin n → Fin 4) :
    krausWeight j =
      pauliWeight (fun k ↦ (singlePauliIdx (j k)).1) (fun k ↦ (singlePauliIdx (j k)).2) := by
  rw [krausWeight_def, pauliWeight_def]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize j k = q; fin_cases q <;> decide

@[simp] theorem krausWeight_zero (n : ℕ) : krausWeight (fun _ : Fin n ↦ 0) = 0 := by
  simp [krausWeight_def]

@[simp] theorem krausWeight_eq_zero_iff {n : ℕ} (j : Fin n → Fin 4) :
    krausWeight j = 0 ↔ j = fun _ ↦ 0 := by
  rw [krausWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ funext fun k ↦ not_not.mp fun hk ↦ h (Finset.mem_univ k) hk,
    fun h k _ ↦ by simp [h]⟩

private lemma star_depolarizingKrausCoeff_mul_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : Fin 4) : star (depolarizingKrausCoeff p q) * depolarizingKrausCoeff p q =
      if q = 0 then ((1 - p : ℝ) : ℂ) else ((p / 3 : ℝ) : ℂ) := by
  by_cases hq : q = 0
  · subst hq; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
  · rw [depolarizingKrausCoeff_ne_zero p hq, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    simp [hq]

private lemma star_prod_depolarizingKrausCoeff_mul_self {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (j : Fin n → Fin 4) :
    star (∏ k : Fin n, depolarizingKrausCoeff p (j k)) *
        (∏ k : Fin n, depolarizingKrausCoeff p (j k)) =
      ∏ k : Fin n, if j k = 0 then ((1 - p : ℝ) : ℂ) else ((p / 3 : ℝ) : ℂ) := by
  simp_rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib, ← Complex.star_def]
  exact Finset.prod_congr rfl fun k _ ↦ star_depolarizingKrausCoeff_mul_self hp0 hp1 (j k)

/-- **Trace-Preservation Identity for the $N$-Qubit Depolarizing Channel**: for `0 ≤ p ≤ 1`,
the Kraus operators satisfy $\sum_j K_j^\dagger K_j = I$. -/
theorem sum_depolarizingKrausMat_conjTranspose_mul (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ j : Fin n → Fin 4,
        (depolarizingKrausMat n p j).conjTranspose * depolarizingKrausMat n p j = 1 := by
  let w : Fin 4 → ℂ := fun q ↦ if q = 0 then ((1 - p : ℝ) : ℂ) else ((p / 3 : ℝ) : ℂ)
  have hterm : ∀ j : Fin n → Fin 4,
      (depolarizingKrausMat n p j).conjTranspose * depolarizingKrausMat n p j =
        (∏ k : Fin n, w (j k)) • (1 : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    intro j
    let c := ∏ k : Fin n, depolarizingKrausCoeff p (j k)
    let P := pauliNMat 0 (fun k ↦ (singlePauliIdx (j k)).1) (fun k ↦ (singlePauliIdx (j k)).2)
    have hunit : Pᴴ * P = 1 := Matrix.mem_unitaryGroup_iff'.mp (pauliNMat_mem_unitaryGroup 0 _ _)
    rw [depolarizingKrausMat_def, CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv,
      ← CStarMatrix.star_eq_conjTranspose, ← map_star, ← map_mul]
    rw [show star (c • P) * (c • P) = (∏ k : Fin n, w (j k)) • (1 : Matrix _ _ ℂ) by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, star_prod_depolarizingKrausCoeff_mul_self hp0 hp1 j, hunit],
      map_smul, map_one]
  simp_rw [hterm, ← Finset.sum_smul]
  have hsum : (∑ j : Fin n → Fin 4, ∏ k : Fin n, w (j k)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) q ↦ w q)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [Fin.sum_univ_four]; dsimp only [w]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; push_cast; ring
  rw [hsum, one_smul]

/-- The $N$-qubit depolarizing quantum channel $\mathcal{E}_{\mathrm{P}}$ with error probability
`p ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def depolarizingChannel (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QuantumChannel (Fin n → Bool) (Fin n → Bool) :=
  QuantumChannel.ofSchrodingerKraus (depolarizingKrausMat n p)
    (sum_depolarizingKrausMat_conjTranspose_mul n p hp0 hp1)

theorem depolarizingChannel_apply (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    depolarizingChannel n p hp0 hp1 X = ∑ j : Fin n → Fin 4,
      depolarizingKrausMat n p j * X * (depolarizingKrausMat n p j).conjTranspose := by
  rw [depolarizingChannel, QuantumChannel.ofSchrodingerKraus_apply]

/-- Factorization of a depolarizing Kraus conjugation term `K_j X K_j†` into its weight-dependent
probability `(1 - p) ^ (n - wt(j)) * (p / 3) ^ wt(j)` and the unitary Pauli conjugation. -/
theorem depolarizingKrausMat_mul_conjTranspose (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin n → Fin 4) (X : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    depolarizingKrausMat n p j * X * (depolarizingKrausMat n p j).conjTranspose =
      (((1 - p) ^ (n - krausWeight j) * (p / 3) ^ krausWeight j : ℝ) : ℂ) •
        (CStarMatrix.ofMatrix (pauliNMat 0 (fun k ↦ (singlePauliIdx (j k)).1)
              (fun k ↦ (singlePauliIdx (j k)).2)) * X *
          (CStarMatrix.ofMatrix (pauliNMat 0 (fun k ↦ (singlePauliIdx (j k)).1)
              (fun k ↦ (singlePauliIdx (j k)).2))).conjTranspose) := by
  let c := ∏ k : Fin n, depolarizingKrausCoeff p (j k)
  let P := CStarMatrix.ofMatrix
    (pauliNMat 0 (fun k ↦ (singlePauliIdx (j k)).1) (fun k ↦ (singlePauliIdx (j k)).2))
  have hK : depolarizingKrausMat n p j = c • P := rfl
  have hKd : (depolarizingKrausMat n p j).conjTranspose = star c • P.conjTranspose := by
    rw [hK, ← CStarMatrix.star_eq_conjTranspose, star_smul, CStarMatrix.star_eq_conjTranspose]
  rw [hKd, hK, CStarMatrix.smul_mul, CStarMatrix.mul_smul, CStarMatrix.smul_mul, smul_smul]
  congr 1; rw [star_prod_depolarizingKrausCoeff_mul_self hp0 hp1 j]; classical
  let s : Finset (Fin n) := Finset.univ.filter fun k ↦ j k ≠ 0
  have h1 : (∏ k ∈ s, if j k = 0 then ((1 - p : ℝ) : ℂ) else ((p / 3 : ℝ) : ℂ)) =
      ((p / 3 : ℝ) : ℂ) ^ krausWeight j := by
    rw [Finset.prod_congr rfl fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.mem_filter.mp hk).2, Finset.prod_const]; rfl
  have h2 : (∏ k ∈ sᶜ, if j k = 0 then ((1 - p : ℝ) : ℂ) else ((p / 3 : ℝ) : ℂ)) =
      ((1 - p : ℝ) : ℂ) ^ (n - krausWeight j) := by
    have h' : ∀ k ∈ sᶜ, (if j k = 0 then ((1 - p : ℝ) : ℂ) else ((p / 3 : ℝ) : ℂ)) =
        ((1 - p : ℝ) : ℂ) := fun k hk ↦ ite_eq_left_iff.mpr fun hne ↦
      absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩) (Finset.mem_compl.mp hk)
    rw [Finset.prod_congr rfl h', Finset.prod_const, Finset.card_compl, Fintype.card_fin]; rfl
  rw [← Finset.prod_mul_prod_compl s, h1, h2, mul_comm]; push_cast; rfl

/-- Composite error channel $\mathcal{E}_{\mathrm{CC}} \circ \mathcal{E}_{\mathrm{P}}$
combining $N$-qubit depolarizing noise followed by collective coherent evolution. -/
@[nolint defsWithUnderscore]
noncomputable def compositeErrorChannel (n : ℕ) (halfHbar dt p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : QuantumChannel (Fin n → Bool) (Fin n → Bool) :=
  (ccChannel n halfHbar dt).comp (depolarizingChannel n p hp0 hp1)

theorem compositeErrorChannel_def (n : ℕ) (halfHbar dt p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    compositeErrorChannel n halfHbar dt p hp0 hp1 =
      (ccChannel n halfHbar dt).comp (depolarizingChannel n p hp0 hp1) := by rfl

theorem compositeErrorChannel_apply (n : ℕ) (halfHbar dt p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    compositeErrorChannel n halfHbar dt p hp0 hp1 X =
      ccChannel n halfHbar dt (depolarizingChannel n p hp0 hp1 X) := by rfl

/-- Sum-over-Kraus-indices expansion of `compositeErrorChannel`. -/
theorem compositeErrorChannel_apply_eq_sum (n : ℕ) (halfHbar dt p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (X : CStarMatrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    compositeErrorChannel n halfHbar dt p hp0 hp1 X = ∑ j : Fin n → Fin 4,
      ccChannel n halfHbar dt
        (depolarizingKrausMat n p j * X * (depolarizingKrausMat n p j).conjTranspose) := by
  rw [compositeErrorChannel_apply, depolarizingChannel_apply, map_sum]

end DepolarizingAndComposite

/-! ### 4. Composite CC and Single-Qubit Pauli Invariance -/

section CompositePauliInvariance

/-- Action of the CC unitary on a single-qubit `Z_m` error acting on a CE state `ψ`. -/
theorem diagPhaseUnitary_pauliZOp_of_mem_ceSubspace {n w : ℕ} (m : Fin n) (halfHbar dt : ℝ)
    {ψ : QubitSpace n} (hψ : ψ ∈ ceSubspace n w) :
    diagPhaseUnitary dt (intrinsicEnergy n halfHbar) (pauliZOp m ψ) = Complex.exp
      (-Complex.I * (dt : ℂ) * ((halfHbar * ((n : ℝ) - 2 * (w : ℝ)) : ℝ) : ℂ)) •
        pauliZOp m ψ := by
  ext x; rw [diagPhaseUnitary_apply, PiLp.smul_apply, smul_eq_mul, pauliZOp_apply]
  by_cases h0 : ψ.ofLp x = 0
  · simp [h0]
  · rw [intrinsicEnergy_eq_of_numExcited halfHbar (hψ x h0)]

private lemma cexp_intrinsicEnergy_bitFlip {n w : ℕ} (m : Fin n) (halfHbar dt : ℝ)
    {x : Fin n → Bool} (hbf : numExcited (bitFlip m x) = w) :
    let θ : ℝ := halfHbar * dt
    let φ : ℂ := -Complex.I * (dt : ℂ) * ((halfHbar * ((n : ℝ) - 2 * (w : ℝ)) : ℝ) : ℂ)
    Complex.exp (-Complex.I * (dt : ℂ) * (intrinsicEnergy n halfHbar x : ℂ)) = Complex.exp φ *
      if x m then Complex.cos (2 * θ) + Complex.sin (2 * θ) * Complex.I
      else Complex.cos (2 * θ) - Complex.sin (2 * θ) * Complex.I := by
  intro θ φ; cases hxm : x m
  · have hxw : (numExcited x : ℝ) = (w : ℝ) - 1 := by
      have hcast : (w : ℝ) = (numExcited x : ℝ) + 1 := by
        exact_mod_cast (hbf ▸ numExcited_bitFlip_false hxm)
      linarith
    have hEx : -Complex.I * (dt : ℂ) * (intrinsicEnergy n halfHbar x : ℂ) =
        φ + -(((2 * θ : ℝ) : ℂ) * Complex.I) := by
      rw [intrinsicEnergy_eq, hxw]; dsimp only [φ, θ]; push_cast; ring
    rw [hEx, Complex.exp_add, show Complex.exp (-(((2 * θ : ℝ) : ℂ) * Complex.I)) =
        Complex.cos (2 * θ) - Complex.sin (2 * θ) * Complex.I by
      rw [← neg_mul]; simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
        (Complex.cos_sub_sin_I ((2 * θ : ℝ) : ℂ)).symm]
    simp [θ]
  · have hxw : (numExcited x : ℝ) = (w : ℝ) + 1 := by
      exact_mod_cast (hbf ▸ numExcited_bitFlip_true hxm)
    have hEx : -Complex.I * (dt : ℂ) * (intrinsicEnergy n halfHbar x : ℂ) =
        φ + ((2 * θ : ℝ) : ℂ) * Complex.I := by
      rw [intrinsicEnergy_eq, hxw]; dsimp only [φ, θ]; push_cast; ring
    rw [hEx, Complex.exp_add, show Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
        Complex.cos (2 * θ) + Complex.sin (2 * θ) * Complex.I by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_mul_I ((2 * θ : ℝ) : ℂ)]
    simp [θ]

/-- Action of the CC unitary on a single-qubit `X_m` error acting on a CE state `ψ`:
rotates in the `(X_m ψ, Y_m ψ)` plane by angle `2 * halfHbar * dt`. -/
theorem diagPhaseUnitary_pauliXOp_of_mem_ceSubspace {n w : ℕ} (m : Fin n) (halfHbar dt : ℝ)
    {ψ : QubitSpace n} (hψ : ψ ∈ ceSubspace n w) :
    let θ : ℝ := halfHbar * dt
    let φ : ℂ := -Complex.I * (dt : ℂ) * ((halfHbar * ((n : ℝ) - 2 * (w : ℝ)) : ℝ) : ℂ)
    diagPhaseUnitary dt (intrinsicEnergy n halfHbar) (pauliXOp m ψ) = Complex.exp φ •
      (Complex.cos (2 * θ) • pauliXOp m ψ + Complex.sin (2 * θ) • pauliYOp m ψ) := by
  intro θ φ; ext x
  simp only [diagPhaseUnitary_apply, pauliXOp_apply, pauliYOp_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]
  by_cases h0 : ψ.ofLp (bitFlip m x) = 0
  · simp [h0]
  · rw [cexp_intrinsicEnergy_bitFlip m halfHbar dt (hψ (bitFlip m x) h0)]
    cases x m <;> simp [θ, φ] <;> ring

/-- Action of the CC unitary on a single-qubit `Y_m` error acting on a CE state `ψ`:
rotates in the `(X_m ψ, Y_m ψ)` plane by angle `2 * halfHbar * dt`. -/
theorem diagPhaseUnitary_pauliYOp_of_mem_ceSubspace {n w : ℕ} (m : Fin n) (halfHbar dt : ℝ)
    {ψ : QubitSpace n} (hψ : ψ ∈ ceSubspace n w) :
    let θ : ℝ := halfHbar * dt
    let φ : ℂ := -Complex.I * (dt : ℂ) * ((halfHbar * ((n : ℝ) - 2 * (w : ℝ)) : ℝ) : ℂ)
    diagPhaseUnitary dt (intrinsicEnergy n halfHbar) (pauliYOp m ψ) = Complex.exp φ •
      (-Complex.sin (2 * θ) • pauliXOp m ψ + Complex.cos (2 * θ) • pauliYOp m ψ) := by
  intro θ φ; ext x
  simp only [diagPhaseUnitary_apply, pauliYOp_apply, pauliXOp_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]
  by_cases h0 : ψ.ofLp (bitFlip m x) = 0
  · simp [h0]
  · rw [cexp_intrinsicEnergy_bitFlip m halfHbar dt (hψ (bitFlip m x) h0)]
    cases x m <;> simp [θ, φ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma toEuclideanLin_pauliNMat_eq_smul {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.toEuclideanLin (pauliNMat k x z) =
      pauliPhase k • Matrix.toEuclideanLin (pauliNMat 0 x z) := by
  have hmat : pauliNMat k x z = pauliPhase k • pauliNMat 0 x z := by
    ext a b; simp [pauliNMat_def]
  rw [hmat, map_smul]

private lemma toEuclideanLin_pauliNMat_weight_one {n : ℕ} (k : ZMod 4) {x z : Fin n → Bool}
    (hw : pauliWeight x z = 1) :
    ∃ m : Fin n,
      Matrix.toEuclideanLin (pauliNMat k x z) = pauliPhase k • pauliXOp m ∨
        Matrix.toEuclideanLin (pauliNMat k x z) = pauliPhase k • pauliYOp m ∨
        Matrix.toEuclideanLin (pauliNMat k x z) = pauliPhase k • pauliZOp m := by
  obtain ⟨m, hother, hm⟩ := (pauliWeight_eq_one_iff x z).mp hw
  refine ⟨m, ?_⟩; rw [toEuclideanLin_pauliNMat_eq_smul]
  have hz : ∀ f : Fin n → Bool, (∀ j ≠ m, f j = false) → f m = false → f = fun _ ↦ false :=
    fun f ho h0 ↦ funext fun j ↦ if h : j = m then h ▸ h0 else ho j h
  have hu : ∀ f : Fin n → Bool, (∀ j ≠ m, f j = false) → f m = true →
      f = Function.update (fun _ ↦ false) m true := fun f ho h1 ↦
    funext fun j ↦ by by_cases h : j = m <;> simp [h, h1, ho]
  cases hxm : x m <;> cases hzm : z m
  · simp [hxm, hzm] at hm
  · exact Or.inr (Or.inr <| by rw [hz _ (fun j hj ↦ (hother j hj).1) hxm,
      hu _ (fun j hj ↦ (hother j hj).2) hzm, ← coe_pauliNUnitary, ← pauliSiteZ_def,
      toEuclideanLin_pauliSiteZ])
  · exact Or.inl <| by rw [hu _ (fun j hj ↦ (hother j hj).1) hxm,
      hz _ (fun j hj ↦ (hother j hj).2) hzm, ← coe_pauliNUnitary, ← pauliSiteX_def,
      toEuclideanLin_pauliSiteX]
  · exact Or.inr (Or.inl <| by rw [hu _ (fun j hj ↦ (hother j hj).1) hxm,
      hu _ (fun j hj ↦ (hother j hj).2) hzm, ← coe_pauliNUnitary, ← pauliSiteY_def,
      toEuclideanLin_pauliSiteY])

/-- Weight-`1` Pauli invariance under CC evolution: `diagPhaseUnitary ... (U ψ)` lies in
`Submodule.span ℂ {ψ, pauliXOp m ψ, pauliYOp m ψ, pauliZOp m ψ}` for the error site `m`. -/
theorem cc_comp_pauli_weight_one_mem_span {n w : ℕ} (halfHbar dt : ℝ) (k : ZMod 4)
    {x z : Fin n → Bool} (hw : pauliWeight x z = 1) {ψ : QubitSpace n}
    (hψ : ψ ∈ ceSubspace n w) :
    ∃ m : Fin n,
      diagPhaseUnitary dt (intrinsicEnergy n halfHbar) (Matrix.toEuclideanLin (pauliNMat k x z) ψ) ∈
        Submodule.span ℂ ({ψ, pauliXOp m ψ, pauliYOp m ψ, pauliZOp m ψ} : Set (QubitSpace n)) := by
  obtain ⟨m, hU⟩ := toEuclideanLin_pauliNMat_weight_one k hw
  refine ⟨m, ?_⟩
  let S := Submodule.span ℂ ({ψ, pauliXOp m ψ, pauliYOp m ψ, pauliZOp m ψ} : Set (QubitSpace n))
  have hx : pauliXOp m ψ ∈ S := Submodule.subset_span (by simp)
  have hy : pauliYOp m ψ ∈ S := Submodule.subset_span (by simp)
  have hz : pauliZOp m ψ ∈ S := Submodule.subset_span (by simp)
  rcases hU with hU | hU | hU
  · rw [hU, LinearMap.smul_apply, map_smul, diagPhaseUnitary_pauliXOp_of_mem_ceSubspace _ _ _ hψ]
    exact S.smul_mem _ (S.smul_mem _ (S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)))
  · rw [hU, LinearMap.smul_apply, map_smul, diagPhaseUnitary_pauliYOp_of_mem_ceSubspace _ _ _ hψ]
    exact S.smul_mem _ (S.smul_mem _ (S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)))
  · rw [hU, LinearMap.smul_apply, map_smul, diagPhaseUnitary_pauliZOp_of_mem_ceSubspace _ _ _ hψ]
    exact S.smul_mem _ (S.smul_mem _ hz)

/-- **Composite CC + Weight-`≤ 1` Pauli Span Invariance**: for `0 < n`, any Pauli operator `U`
of weight at most `1`, and any CE state `ψ ∈ ceSubspace n w`, `ccUnitary (U ψ)` lies in
`Submodule.span ℂ {ψ, pauliXOp m ψ, pauliYOp m ψ, pauliZOp m ψ}` for some qubit `m : Fin n`. -/
theorem cc_comp_pauli_mem_span {n w : ℕ} (hn : 0 < n) (halfHbar dt : ℝ) (k : ZMod 4)
    {x z : Fin n → Bool} (hw : pauliWeight x z ≤ 1) {ψ : QubitSpace n}
    (hψ : ψ ∈ ceSubspace n w) :
    ∃ m : Fin n,
      diagPhaseUnitary dt (intrinsicEnergy n halfHbar) (Matrix.toEuclideanLin (pauliNMat k x z) ψ) ∈
        Submodule.span ℂ ({ψ, pauliXOp m ψ, pauliYOp m ψ, pauliZOp m ψ} : Set (QubitSpace n)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hw with hw0 | hw1
  · obtain ⟨hx0, hz0⟩ := (pauliWeight_eq_zero_iff x z).mp hw0
    refine ⟨⟨0, hn⟩, ?_⟩
    rw [toEuclideanLin_pauliNMat_eq_smul, hx0, hz0, pauliNMat_zero_false_false,
      Matrix.toLpLin_one 2, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      diagPhaseUnitary_intrinsicEnergy_of_mem_ceSubspace halfHbar dt hψ]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · exact cc_comp_pauli_weight_one_mem_span halfHbar dt k hw1 hψ

private lemma cstarMatrix_conj_pureState {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u : QubitSpace n) : CStarMatrix.ofMatrix A * CStarMatrix.pureState u.ofLp *
      (CStarMatrix.ofMatrix A).conjTranspose =
      CStarMatrix.pureState (Matrix.toEuclideanLin A u).ofLp := by
  ext x y
  change (A * CStarMatrix.ofMatrix.symm (CStarMatrix.pureState u.ofLp) * Aᴴ) x y =
    (A *ᵥ u.ofLp) x * starRingEnd ℂ ((A *ᵥ u.ofLp) y)
  simp only [Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.pureState_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, Complex.star_def]
  change _ = (A *ᵥ u.ofLp) x * starRingEnd ℂ ((A *ᵥ u.ofLp) y)
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [Finset.mul_sum]; simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- On a CE state `ψ ∈ ceSubspace n w` (`0 < n`), each weight-`≤ 1` depolarizing Kraus branch
followed by `ccChannel` outputs a scalar multiple of a pure state `pureState φ.ofLp` with
`φ ∈ Submodule.span ℂ {ψ, pauliXOp m ψ, pauliYOp m ψ, pauliZOp m ψ}`. -/
theorem ccChannel_depolarizingKraus_pureState_mem_span {n w : ℕ} (hn : 0 < n) (halfHbar dt p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {j : Fin n → Fin 4} (hj : krausWeight j ≤ 1)
    {ψ : QubitSpace n} (hψ : ψ ∈ ceSubspace n w) :
    ∃ m : Fin n, ∃ φ : QubitSpace n,
      φ ∈ Submodule.span ℂ
        ({ψ, pauliXOp m ψ, pauliYOp m ψ, pauliZOp m ψ} : Set (QubitSpace n)) ∧
      ccChannel n halfHbar dt (depolarizingKrausMat n p j * CStarMatrix.pureState ψ.ofLp *
          (depolarizingKrausMat n p j).conjTranspose) =
        (((1 - p) ^ (n - krausWeight j) * (p / 3) ^ krausWeight j : ℝ) : ℂ) •
          CStarMatrix.pureState φ.ofLp := by
  let x : Fin n → Bool := fun k ↦ (singlePauliIdx (j k)).1
  let z : Fin n → Bool := fun k ↦ (singlePauliIdx (j k)).2
  obtain ⟨m, hm⟩ := cc_comp_pauli_mem_span hn halfHbar dt 0
    (by rwa [← krausWeight_eq_pauliWeight j] : pauliWeight x z ≤ 1) hψ
  refine ⟨m, diagPhaseUnitary dt (intrinsicEnergy n halfHbar)
    (Matrix.toEuclideanLin (pauliNMat 0 x z) ψ), hm, ?_⟩
  rw [depolarizingKrausMat_mul_conjTranspose n p hp0 hp1 j, map_smul, ccChannel_apply,
    cstarMatrix_conj_pureState (pauliNMat 0 x z) ψ,
    cstarMatrix_conj_pureState (ccUnitaryMat n halfHbar dt), toEuclideanLin_ccUnitaryMat]

/-- Non-vacuity witness on 2 qubits at half-filling (`w = 1`): the maximally entangled singlet-like
CE state `(ket ![false, true] + ket ![true, false]) / √2` defines a genuine CE density matrix
with off-diagonal coherences that is fixed by `ccChannel 2 halfHbar dt`. -/
theorem exists_isCEDensityMatrix_ccChannel_fixed (halfHbar dt : ℝ) :
    ∃ ρ : CStarMatrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ, IsCEDensityMatrix 2 1 ρ ∧
      ρ ![false, true] ![true, false] ≠ 0 ∧ ccChannel 2 halfHbar dt ρ = ρ := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  let c : ℂ := Complex.ofReal r
  let x₁ : Fin 2 → Bool := ![false, true]
  let x₂ : Fin 2 → Bool := ![true, false]
  let ψ : QubitSpace 2 := c • (ket x₁ + ket x₂)
  have hx₁₂ : x₁ ≠ x₂ := by decide
  have hnorm : IsNormalizedState ψ := by
    rw [isNormalizedState_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    have hr2 : r * r = 1 / 2 := by
      dsimp only [r]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
      dsimp only [ψ]
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        inner_ket_left, inner_ket_left, inner_ket_left, inner_ket_left, ket_apply, ket_apply,
        ket_apply, ket_apply]
      simp only [↓reduceIte, hx₁₂, hx₁₂.symm, add_zero, zero_add]
      dsimp only [c]; rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hr2]; norm_num
    rw [hinner]; simp
  have hce : ψ ∈ ceSubspace 2 1 := Submodule.smul_mem _ _ (Submodule.add_mem _
    ((ket_mem_ceSubspace_iff x₁).mpr (by decide)) ((ket_mem_ceSubspace_iff x₂).mpr (by decide)))
  have hρ := isCEDensityMatrix_pureState hnorm hce
  refine ⟨CStarMatrix.pureState ψ.ofLp, hρ, ?_, ccChannel_apply_of_isCEDensityMatrix halfHbar dt hρ⟩
  rw [CStarMatrix.pureState_apply, show ψ.ofLp x₁ = c by simp [ψ, x₁, x₂, hx₁₂],
    show ψ.ofLp x₂ = c by simp [ψ, x₁, x₂, hx₁₂.symm]]
  have hc0 : c ≠ 0 := by dsimp only [c, r]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero hc0 (star_ne_zero.mpr hc0)

end CompositePauliInvariance

end Papers.arxiv_2503_05249
