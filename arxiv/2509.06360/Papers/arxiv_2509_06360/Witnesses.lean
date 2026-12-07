module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Dongkeun Lee, Jeongho Bang,
   Hoon Ryu, Kyunghyun Baek, "Subspace Variational Quantum Simulation: Fidelity Lower Bounds as
   Measures of Training Success", arXiv:2509.06360, https://arxiv.org/abs/2509.06360. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2509_06360.FidelityBounds
public import Papers.arxiv_2509_06360.SdpDuality
public import Papers.arxiv_2509_06360.WarmStartBounds
public import TauCeti.LinearAlgebra.Matrix.Pauli

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Intended-Domain Non-Vacuity Witnesses (2-Qubit Ising Model, Section 5)

This module constructs the concrete two-qubit transverse- and longitudinal-field Ising model from
Section 5.1 (`sec:Ising`, Eq. (15), `N = 2, J = g = h = 1`) on `EuclideanSpace ℂ (Fin 2 × Fin 2)`
together with the target subspace spanned by `{|00⟩, |11⟩}`, and proves joint non-degenerate
intended-domain witnesses for every main result in `arXiv:2509.06360`:

* `witness_prop_lb_m`: Proposition 1 (`prop_lb_m_matrix`) on two-step Ising time evolution.
* `witness_thm_lb`: Theorem 1 (`thm_lb`) on a non-degenerate `d = 2` subspace with distinct
  strictly sub-unit fidelities and complex superposition coefficients.
* `witness_prop_var`: Proposition 2 (`prop_var`) on the 2-qubit Ising model with a two-parameter
  non-identity PQC.
* `witness_thm_var`: Theorem 2 (`thm_var_of_lt_div` and `thm_var`) on the 2-qubit Ising model,
  yielding a strictly positive barren-plateau-free variance lower bound.
-/

public section

namespace Papers.arxiv_2509_06360

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Kronecker

/-! ### Two-qubit Pauli operators and Ising Hamiltonian (Eq. (15)) -/

/-- Single-qubit Pauli-`X` matrix via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Single-qubit Pauli-`Z` matrix via `TauCeti.pauli`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

theorem pauliX_isHermitian : pauliX.IsHermitian :=
  TauCeti.isHermitian_pauli _

theorem pauliZ_isHermitian : pauliZ.IsHermitian :=
  TauCeti.isHermitian_pauli _

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- Two-qubit transverse- and longitudinal-field Ising Hamiltonian from Section 5.1 (Eq. (15),
`N = 2, J = g = h = 1`):
`H = -(X ⊗ X) - (Z ⊗ I + I ⊗ Z) - (X ⊗ I + I ⊗ X)`. -/
def isingHamiltonian2Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  -(pauliX ⊗ₖ pauliX) - (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) -
    (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX)

private theorem kronecker_isHermitian {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have h1 : star (A j₁ i₁) = A i₁ j₁ := by
    have := congr_fun (congr_fun hA.eq i₁) j₁
    simpa [Matrix.conjTranspose_apply] using this
  have h2 : star (B j₂ i₂) = B i₂ j₂ := by
    have := congr_fun (congr_fun hB.eq i₂) j₂
    simpa [Matrix.conjTranspose_apply] using this
  rw [h1, h2, mul_comm]

private theorem kronecker_mul_self {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A * A = 1) (hB : B * B = 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B) = 1 := by
  rw [← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

/-- The 2-qubit Ising Hamiltonian Eq. (15) is Hermitian. -/
theorem isingHamiltonian2Q_isHermitian : isingHamiltonian2Q.IsHermitian := by
  unfold isingHamiltonian2Q
  refine ((kronecker_isHermitian pauliX_isHermitian pauliX_isHermitian).neg.sub ?_).sub ?_
  · exact (kronecker_isHermitian pauliZ_isHermitian Matrix.isHermitian_one).add
      (kronecker_isHermitian Matrix.isHermitian_one pauliZ_isHermitian)
  · exact (kronecker_isHermitian pauliX_isHermitian Matrix.isHermitian_one).add
      (kronecker_isHermitian Matrix.isHermitian_one pauliX_isHermitian)

/-- Computational basis state `|00⟩` in the two-qubit Hilbert space. -/
noncomputable def ket00 : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  EuclideanSpace.single ((0, 0) : Fin 2 × Fin 2) (1 : ℂ)

/-- Computational basis state `|11⟩` in the two-qubit Hilbert space. -/
noncomputable def ket11 : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  EuclideanSpace.single ((1, 1) : Fin 2 × Fin 2) (1 : ℂ)

/-- Equal superposition `|+⟩ = (|00⟩ + |11⟩) / √2` (`main.tex:277`). -/
noncomputable def ketBellPlus : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  superposState ket00 ket11

/-- The three representative training states `{|00⟩, |11⟩, |+⟩}` from Section 5.1. -/
noncomputable def isingInitStates : Fin 3 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  ![ket00, ket11, ketBellPlus]

private theorem norm_euclideanSingle_one (p : Fin 2 × Fin 2) :
    ‖EuclideanSpace.single p (1 : ℂ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single p (1 : ℂ)‖ ^ 2 = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (EuclideanSpace.single p (1 : ℂ))
    rw [EuclideanSpace.inner_single_left] at h
    have hp : (EuclideanSpace.single p (1 : ℂ)).ofLp p = 1 := by
      change (Pi.single (M := fun _ ↦ ℂ) p (1 : ℂ) p) = 1
      simp
    rw [hp, map_one, mul_one] at h
    rw [← Complex.ofReal_inj]
    push_cast
    exact h.symm
  nlinarith [norm_nonneg (EuclideanSpace.single p (1 : ℂ))]

private theorem inner_single_toEuclideanCLM_single
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (p q : Fin 2 × Fin 2) :
    inner ℂ (EuclideanSpace.single p (1 : ℂ))
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) M
        (EuclideanSpace.single q (1 : ℂ))) = M p q := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, Matrix.toEuclideanCLM_apply_apply]
  have hq : ∀ r : Fin 2 × Fin 2, (EuclideanSpace.single q (1 : ℂ)).ofLp r =
      if r = q then 1 else 0 := fun r ↦ by
    change (Pi.single (M := fun _ ↦ ℂ) q (1 : ℂ) r) = _
    simp [Pi.single_apply]
  simp_rw [hq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem norm_ket00 : ‖ket00‖ = 1 :=
  norm_euclideanSingle_one (0, 0)

theorem norm_ket11 : ‖ket11‖ = 1 :=
  norm_euclideanSingle_one (1, 1)

theorem inner_ket00_ket11 : inner ℂ ket00 ket11 = 0 := by
  rw [ket00, ket11, EuclideanSpace.inner_single_left]
  simp

theorem norm_ketBellPlus : ‖ketBellPlus‖ = 1 := by
  rw [ketBellPlus]
  exact norm_superposState norm_ket00 norm_ket11 inner_ket00_ket11

theorem norm_isingInitStates (j : Fin 3) : ‖isingInitStates j‖ = 1 := by
  fin_cases j
  · exact norm_ket00
  · exact norm_ket11
  · exact norm_ketBellPlus

/-- Spectral bounds `2 ≤ maxAbsEigenvalue isingHamiltonian2Q ≤ 5` for the 2-qubit Ising
Hamiltonian Eq. (15). -/
theorem isingHamiltonian2Q_maxAbsEigenvalue_bounds :
    2 ≤ maxAbsEigenvalue isingHamiltonian2Q isingHamiltonian2Q_isHermitian ∧
      maxAbsEigenvalue isingHamiltonian2Q isingHamiltonian2Q_isHermitian ≤ 5 := by
  rw [← opNorm_toEuclideanCLM_eq_maxAbsEigenvalue]
  constructor
  · have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) isingHamiltonian2Q) ket00
    rw [norm_ket00, mul_one] at hle
    have hcomp : ‖Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) isingHamiltonian2Q ket00
        (0, 0)‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) isingHamiltonian2Q ket00‖ :=
      PiLp.norm_apply_le _ (0, 0)
    have hval : Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) isingHamiltonian2Q ket00
        (0, 0) = (-2 : ℂ) := by
      have hin := inner_single_toEuclideanCLM_single isingHamiltonian2Q (0, 0) (0, 0)
      rw [EuclideanSpace.inner_single_left, map_one, one_mul] at hin
      change ((Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) isingHamiltonian2Q)
        (EuclideanSpace.single (0, 0) 1)).ofLp (0, 0) = (-2 : ℂ)
      rw [hin]
      simp [isingHamiltonian2Q, pauliX, pauliZ, TauCeti.pauli_apply]
      ring
    rw [hval, norm_neg, Complex.norm_ofNat] at hcomp
    linarith
  · have hU_norm : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
        A.IsHermitian → B.IsHermitian → A * A = 1 → B * B = 1 →
        ‖Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (A ⊗ₖ B)‖ ≤ 1 := by
      intro A B hA hB hA2 hB2
      have hU : A ⊗ₖ B ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
        (kronecker_isHermitian hA hB).mem_unitaryGroup_of_mul_self (kronecker_mul_self hA2 hB2)
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (A ⊗ₖ B)).mp hU x, one_mul]
    have h1 := hU_norm pauliX pauliX pauliX_isHermitian pauliX_isHermitian
      pauliX_mul_self pauliX_mul_self
    have h2 := hU_norm pauliZ 1 pauliZ_isHermitian Matrix.isHermitian_one
      pauliZ_mul_self (mul_one 1)
    have h3 := hU_norm 1 pauliZ Matrix.isHermitian_one pauliZ_isHermitian
      (mul_one 1) pauliZ_mul_self
    have h4 := hU_norm pauliX 1 pauliX_isHermitian Matrix.isHermitian_one
      pauliX_mul_self (mul_one 1)
    have h5 := hU_norm 1 pauliX Matrix.isHermitian_one pauliX_isHermitian
      (mul_one 1) pauliX_mul_self
    unfold isingHamiltonian2Q
    simp only [map_sub, map_add, map_neg]
    calc ‖-(Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ pauliX)) -
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
              Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ)) -
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
              Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX))‖
        ≤ ‖-(Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ pauliX)) -
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
              Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ))‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
            Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX)‖ :=
          norm_sub_le _ _
      _ ≤ (‖-(Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ pauliX))‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
              Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ)‖) +
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX)‖) :=
          add_le_add (norm_sub_le _ _) (norm_add_le _ _)
      _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ pauliX)‖ +
            (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ +
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ)‖)) +
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX)‖) := by
          rw [norm_neg]
          gcongr
          exact norm_add_le _ _
      _ ≤ (1 + (1 + 1)) + (1 + 1) := by linarith
      _ = 5 := by norm_num

/-! ### Non-degenerate intended-domain witnesses for all 4 main results -/

/-- Joint non-vacuity witness for **Proposition 1** (`prop_lb_m_matrix`) on two-step time
evolution under the 2-qubit Ising Hamiltonian Eq. (15). -/
theorem witness_prop_lb_m :
    let T := timeEvol isingHamiltonian2Q (1 / 10)
    let U : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun k ↦
      timeEvol isingHamiltonian2Q ((k : ℝ) * (1 / 20))
    iterFidelityLB
        (fun j ↦ stateFidelity
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (U j) ket00)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (T * U (j - 1)) ket00)) 2 ≤
      stateFidelity
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (U 2) ket00)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (T ^ 2) ket00) := by
  refine prop_lb_m_matrix
    (T := timeEvol isingHamiltonian2Q (1 / 10))
    (hT := timeEvol_mem_unitaryGroup isingHamiltonian2Q_isHermitian (1 / 10))
    (U := fun k ↦ timeEvol isingHamiltonian2Q ((k : ℝ) * (1 / 20)))
    (hU := fun k ↦ timeEvol_mem_unitaryGroup isingHamiltonian2Q_isHermitian _)
    (hU0 := by simp [timeEvol_zero])
    (ψ := ket00) norm_ket00 2

/-- Joint non-vacuity witness for **Theorem 1** (`thm_lb`) on a non-degenerate `d = 2` subspace
with distinct sub-unit fidelities `F_0 = 9/10`, `F_1 = 17/20`, `F_1⁺ = 4/5` and complex
superposition coefficients `c = (1/√2, i/√2)`. -/
theorem witness_thm_lb :
    let hd : 0 < (2 : ℕ) := by norm_num
    let Fdiag : Fin 2 → ℝ := ![9 / 10, 17 / 20]
    let Fsup : Fin 2 → ℝ := ![0, 4 / 5]
    let c : Fin 2 → ℂ := ![(Real.sqrt 2)⁻¹ • (1 : ℂ), (Real.sqrt 2)⁻¹ • Complex.I]
    let C := objMatrix c
    (Fintype.card (SdpConstraintIdx 2) = 8 ∧
      ahoIterationCost (sdpMatrixDim 2) (sdpConstraintCount 2) ≤ 155 * 2 ^ 7 ∧
      Turing.MultiTapeTM.ComputableInPolyTime solveSdp encSdpSolveInput
        (Turing.MultiTapeTM.encOption
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encRat)) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ inp : SdpSolveInput, ∃ z : List ℚ,
        inp.dim = 2 ∧ 0 ≤ inp.mMax ∧ inp.mMax < 1 ∧ 0 < inp.eps ∧
        solveSdp inp = some z ∧
        IsSdpFeasible hd Fdiag Fsup (hermOfRatList 2 z) ∧
        hermInner (hermOfRatList 2 z) C ≤ sdpPrimalOpt hd Fdiag Fsup C + ε) ∧
    (∃ F₀, IsSdpStrictlyFeasible hd Fdiag Fsup F₀) ∧
    (∃ Fstar yStar,
      IsSdpFeasible hd Fdiag Fsup Fstar ∧
      IsSdpDualFeasible hd C yStar ∧
      hermInner Fstar C = sdpPrimalOpt hd Fdiag Fsup C ∧
      sdpDualObj hd Fdiag Fsup yStar = sdpPrimalOpt hd Fdiag Fsup C ∧
      sdpPrimalOpt hd Fdiag Fsup C = sdpDualOpt hd Fdiag Fsup C) := by
  have hd : 0 < (2 : ℕ) := by norm_num
  let Fdiag : Fin 2 → ℝ := ![9 / 10, 17 / 20]
  let Fsup : Fin 2 → ℝ := ![0, 4 / 5]
  let c : Fin 2 → ℂ := ![(Real.sqrt 2)⁻¹ • (1 : ℂ), (Real.sqrt 2)⁻¹ • Complex.I]
  have hdiag : ∀ α : Fin 2, Fdiag α < 1 := fun α ↦ by fin_cases α <;> norm_num [Fdiag]
  have hsup : ∀ β : Fin 2, β.val ≠ 0 → Fsup β < 1 := fun β hβ ↦ by
    fin_cases β
    · exact absurd rfl hβ
    · norm_num [Fsup]
  exact thm_lb hd hdiag hsup (objMatrix_posSemidef c).isHermitian

/-- Concrete two-parameter non-identity fixed gates for the 2-qubit Ising warm-start witness. -/
def isingWitnessW : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ), pauliX ⊗ₖ pauliX]

/-- Concrete two-parameter Pauli-string generators (`σ_1 = X ⊗ I`, `σ_2 = Z ⊗ Z`). -/
def isingWitnessSigma : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ), pauliZ ⊗ₖ pauliZ]

private theorem isingWitnessW_mem_unitaryGroup (i : Fin 2) :
    isingWitnessW i ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  fin_cases i
  · exact (kronecker_isHermitian pauliZ_isHermitian Matrix.isHermitian_one)
      |>.mem_unitaryGroup_of_mul_self (kronecker_mul_self pauliZ_mul_self (mul_one 1))
  · exact (kronecker_isHermitian pauliX_isHermitian pauliX_isHermitian)
      |>.mem_unitaryGroup_of_mul_self (kronecker_mul_self pauliX_mul_self pauliX_mul_self)

private theorem isingWitnessSigma_isHermitian (i : Fin 2) :
    (isingWitnessSigma i).IsHermitian := by
  fin_cases i
  · exact kronecker_isHermitian pauliX_isHermitian Matrix.isHermitian_one
  · exact kronecker_isHermitian pauliZ_isHermitian pauliZ_isHermitian

private theorem isingWitnessSigma_mul_self (i : Fin 2) :
    isingWitnessSigma i * isingWitnessSigma i = 1 := by
  fin_cases i
  · exact kronecker_mul_self pauliX_mul_self (mul_one 1)
  · exact kronecker_mul_self pauliZ_mul_self pauliZ_mul_self

private theorem isingWitness_sigmaOverlapAvg_zero :
    sigmaOverlapAvg (isingWitnessSigma 0) isingInitStates = 0 := by
  rw [sigmaOverlapAvg_eq_sum_norm_inner_sq (isingWitnessSigma_isHermitian 0)]
  have h0 : inner ℂ ket00
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (isingWitnessSigma 0) ket00) = 0 := by
    rw [ket00, inner_single_toEuclideanCLM_single]
    simp [isingWitnessSigma, pauliX, TauCeti.pauli_apply]
  have h1 : inner ℂ ket11
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (isingWitnessSigma 0) ket11) = 0 := by
    rw [ket11, inner_single_toEuclideanCLM_single]
    simp [isingWitnessSigma, pauliX, TauCeti.pauli_apply]
  have h01 : inner ℂ ket00
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (isingWitnessSigma 0) ket11) = 0 := by
    rw [ket00, ket11, inner_single_toEuclideanCLM_single]
    simp [isingWitnessSigma, pauliX, TauCeti.pauli_apply]
  have h10 : inner ℂ ket11
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (isingWitnessSigma 0) ket00) = 0 := by
    rw [ket00, ket11, inner_single_toEuclideanCLM_single]
    simp [isingWitnessSigma, pauliX, TauCeti.pauli_apply]
  have hp : inner ℂ ketBellPlus
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (isingWitnessSigma 0) ketBellPlus) =
      0 := by
    rw [ketBellPlus, superposState_eq_smul_add]
    simp only [map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, h0, h1, h01, h10, add_zero, mul_zero]
  rw [Fin.sum_univ_three]
  have hs0 : isingInitStates 0 = ket00 := rfl
  have hs1 : isingInitStates 1 = ket11 := rfl
  have hs2 : isingInitStates 2 = ketBellPlus := rfl
  rw [hs0, hs1, hs2, h0, h1, hp]
  norm_num

/-- Joint non-vacuity witness for **Proposition 2** (`prop_var`) on the 2-qubit Ising model
Eq. (15) with `M = 2`, non-zero center `φ̄ = (1/5, 1/7)`, `δt = 1/20`, and `r = 1/4`. -/
theorem witness_prop_var :
    (cPlus (1 / 4) - kPlus (1 / 4) ^ 2) *
        sInf ((fun ξ : ℝ ↦
          (kPlus (1 / 4) ^ 1 * deltaBar isingHamiltonian2Q (1 / 20) isingInitStates
              isingWitnessW isingWitnessSigma (by norm_num) ![1 / 5, 1 / 7] +
            (1 - kPlus (1 / 4) ^ 1) * ξ) ^ 2) '' Set.Icc (-1 : ℝ) 1) ≤
      variance
        (warmStartCost isingHamiltonian2Q (1 / 20) isingInitStates
          isingWitnessW isingWitnessSigma ![1 / 5, 1 / 7])
        (hypercubeUniform ![1 / 5, 1 / 7] (1 / 4)) := by
  exact prop_var (M := 2) (by norm_num) (by norm_num) isingHamiltonian2Q
    isingHamiltonian2Q_isHermitian (1 / 20) isingInitStates norm_isingInitStates
    isingWitnessW isingWitnessSigma isingWitnessW_mem_unitaryGroup
    isingWitnessSigma_isHermitian isingWitnessSigma_mul_self ![1 / 5, 1 / 7]

/-- Joint non-vacuity witness for **Theorem 2** (`thm_var_of_lt_div`) on the 2-qubit Ising model
Eq. (15) (`δt = 1/20`, `r = 1/4`, `r₀ = 1/2`), proving a strictly positive explicit lower bound on
the cost-function variance. -/
theorem witness_thm_var :
    0 < variance
      (warmStartCost isingHamiltonian2Q (1 / 20) isingInitStates
        isingWitnessW isingWitnessSigma ![1 / 5, 1 / 7])
      (hypercubeUniform ![1 / 5, 1 / 7] (1 / 4)) := by
  obtain ⟨hEm_ge, hEm_le⟩ := isingHamiltonian2Q_maxAbsEigenvalue_bounds
  set Em := maxAbsEigenvalue isingHamiltonian2Q isingHamiltonian2Q_isHermitian
  have hEm_pos : 0 < Em := by linarith
  have hT0 : sigmaOverlapAvg (isingWitnessSigma ⟨0, by norm_num⟩) isingInitStates = 0 :=
    isingWitness_sigmaOverlapAvg_zero
  have hδt_lt : (1 / 20 : ℝ) <
      (Real.sqrt (3 - 2 *
        sigmaOverlapAvg (isingWitnessSigma ⟨0, by norm_num⟩) isingInitStates) - 1) /
        (2 * Em) := by
    rw [hT0, mul_zero, sub_zero, lt_div_iff₀ (by linarith)]
    have hsqrt : (3 / 2 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hA_ge : (3 / 8 : ℝ) ≤
      1 - sigmaOverlapAvg (isingWitnessSigma ⟨0, by norm_num⟩) isingInitStates -
        2 * Em * (1 / 20) - 2 * Em ^ 2 * (1 / 20) ^ 2 := by
    rw [hT0]
    nlinarith
  have hr_le : (1 / 4 : ℝ) ^ 2 ≤ (3 * (1 / 2 : ℝ) ^ 2 / ((2 : ℕ) - 1 : ℝ)) *
      ((1 - sigmaOverlapAvg (isingWitnessSigma ⟨0, by norm_num⟩) isingInitStates -
          2 * Em * (1 / 20) - 2 * Em ^ 2 * (1 / 20) ^ 2) /
       (2 - sigmaOverlapAvg (isingWitnessSigma ⟨0, by norm_num⟩) isingInitStates -
          2 * Em * (1 / 20) - 2 * Em ^ 2 * (1 / 20) ^ 2)) := by
    set A := 1 - sigmaOverlapAvg (isingWitnessSigma ⟨0, by norm_num⟩) isingInitStates -
      2 * Em * (1 / 20) - 2 * Em ^ 2 * (1 / 20) ^ 2
    have h1A : 2 - sigmaOverlapAvg (isingWitnessSigma ⟨0, by norm_num⟩) isingInitStates -
        2 * Em * (1 / 20) - 2 * Em ^ 2 * (1 / 20) ^ 2 = 1 + A := by dsimp only [A]; ring
    rw [h1A]
    have hfrac : (3 / 11 : ℝ) ≤ A / (1 + A) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    norm_num
    linarith
  have hbound := thm_var_of_lt_div (M := 2) (by norm_num) (r := 1 / 4) (r₀ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    isingHamiltonian2Q isingHamiltonian2Q_isHermitian hEm_pos (by norm_num)
    isingInitStates norm_isingInitStates
    isingWitnessW isingWitnessSigma isingWitnessW_mem_unitaryGroup
    isingWitnessSigma_isHermitian isingWitnessSigma_mul_self ![1 / 5, 1 / 7] hδt_lt hr_le
  have hpos : 0 < 4 * (1 / 4 : ℝ) ^ 4 / 45 * (1 - 4 * (1 / 4 : ℝ) ^ 2 / 7) *
      (1 - (1 / 2 : ℝ) ^ 2) ^ 2 *
      (1 - sigmaOverlapAvg (isingWitnessSigma ⟨0, by norm_num⟩) isingInitStates -
        2 * Em * (1 / 20) - 2 * Em ^ 2 * (1 / 20) ^ 2) ^ 2 := by
    have hA_sq_pos : 0 < (1 - sigmaOverlapAvg (isingWitnessSigma ⟨0, by norm_num⟩) isingInitStates -
        2 * Em * (1 / 20) - 2 * Em ^ 2 * (1 / 20) ^ 2) ^ 2 := by nlinarith
    have hpre : (0 : ℝ) < 4 * (1 / 4 : ℝ) ^ 4 / 45 * (1 - 4 * (1 / 4 : ℝ) ^ 2 / 7) *
        (1 - (1 / 2 : ℝ) ^ 2) ^ 2 := by norm_num
    exact mul_pos hpre hA_sq_pos
  exact lt_of_lt_of_le hpos hbound

end Papers.arxiv_2509_06360
