module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "High-Order
   Hermite Optimization: Fast and Exact Gradient Computation in Open-Loop Quantum Optimal
   Control using a Discrete Adjoint Approach", arXiv:2505.09857,
   https://arxiv.org/abs/2505.09857, DOI: https://doi.org/10.1016/j.jcp.2026.114697. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2505_09857.QuantumGateFidelity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Single-Qubit Hadamard Control, Analytical Rabi Sensitivities, and Tripartite CNOT3 Benchmarks

Closed-form benchmark models, exact parameter sensitivities, infidelity gradient identities, and
tripartite transmon-resonator gate-design configurations for open-loop quantum optimal control.

## Main declarations
* `hadamardGate`, `hadamardControlHamiltonian`: single-qubit Hadamard gate and driven Pauli-`Z`/`X`
  Hamiltonian, with Hermiticity, unitarity, and unit self-fidelity.
* `rabiHamiltonian`, `rabiBenchmarkOmega`, `rabiPropagator`, `rabiPeriod`: rotating-frame Rabi
  Hamiltonian, Cartesian decomposition, Hermiticity and uniqueness checks for the `i`-scaled
  quadrature, analytical propagator, polar form, exact Schrödinger ODEs, unitarity, periodicity, and
  Pauli-`X`.
* `rabiSensitivityTheta1`, `rabiSensitivityTheta2`, `frobInnerReal`: exact propagator sensitivities
  with respect to `θ₁` and `θ₂`, real Frobenius decomposition, and infidelity derivative formulas.
* `tripartiteEssentialLevels`, `tripartiteGuardLevels`, `tripartiteLevels`,
  `cnot3RotatingDriftHamiltonian`, `rotatingWaveControlHamiltonian`,
  `tripartiteSubsystemGuardWeight`, `tripartiteGuardWeight`, `tripartiteGuardMatrix`,
  `tripartiteCompEmbed`, `cnot3InitialBasis`, `cnot3TargetGate`: 160-level tripartite CNOT3 model,
  rotating-wave Hamiltonians, exponential guard weights, nullity, and isometric target gates.

## Source correspondence
Corresponds to Sections 2.3, 4.1, and 4.2 of `arXiv:2505.09857` (`revised_manuscript.tex`):
* Section 2.3, Figure 1: `hadamardGate`, `hadamardGate_isHermitian`,
  `hadamardGate_conjTranspose_mul_self`, `traceFidelity_hadamardGate_self`,
  `hadamardControlHamiltonian`, `hadamardControlHamiltonian_eq_hamiltonianWithControl`,
  `hadamardControlHamiltonian_isHermitian`.
* Section 4.1, Eqs. (34)–(35): `rabiHamiltonian`, `rabiHamiltonian_isHermitian`,
  `rabiHamiltonian_mul_self`, `rabiHamiltonian_eq_re_im`, `rabiBenchmarkOmega`,
  `norm_rabiBenchmarkOmega`, `rabiBenchmarkOmega_im_ne_zero`,
  `rabiHamiltonian_ne_unscaled_re_im_of_im_ne_zero`, `rabiHamiltonian_benchmark_ne_unscaled`,
  `not_isHermitian_rabiUnscaled_benchmark`, `rabiPropagator`, `rabiPropagator_eq_polar`,
  `rabiPropagator_polar_zero_one`, `rabiPropagator_polar_one_zero`, `rabiPropagator_zero_right`,
  `isSchrodingerGate_rabiPropagator`, `isSchrodingerState_rabiPropagator_mulVec`,
  `rabiPropagator_conjTranspose_mul_self`, `rabiPeriod`, `normSq_rabiPropagator_ground_zero`,
  `normSq_rabiPropagator_ground_one`, `periodic_normSq_rabiPropagator_ground_zero`,
  `periodic_normSq_rabiPropagator_ground_one`, `normSq_rabiPropagator_ground_half_period_one`,
  `normSq_rabiPropagator_ground_period_zero`, `rabiPropagator_half_period_eq_neg_I_smul_pauliX`,
  `traceFidelity_rabiPropagator_pauliX`, `traceInfidelity_rabiPropagator_pauliX`.
* Eqs. (36)–(37), Table 4:
  `rabiSensitivityTheta1`, `rabiSensitivityTheta2`, `hasDerivAt_rabiPropagator_theta1`,
  `hasDerivAt_rabiPropagator_theta2`, `frobInnerReal`, `frobInner_eq_frobInnerReal_re_im`,
  `traceInfidelity_fin_two_eq_frobInnerReal`, `hasDerivAt_traceInfidelity_fin_two`,
  `hasDerivAt_traceInfidelity_rabiPropagator_theta1`,
  `hasDerivAt_traceInfidelity_rabiPropagator_theta2`.
* Section 4.2, Eq. (38), Table 5b, Figure 3: `tripartiteEssentialLevels`,
  `tripartiteGuardLevels`, `tripartiteLevels`, `card_tripartiteBasis`,
  `card_tripartiteEssentialBasis`, `card_tripartiteEssentialSubspace`,
  `card_tripartiteGuardSubspace`, `cnot3RotatingDriftHamiltonian`,
  `cnot3RotatingDriftHamiltonian_eq_diagonal`, `cnot3RotatingDriftHamiltonian_isHermitian`,
  `rotatingWaveControlHamiltonian`, `rotatingWaveControlHamiltonian_isHermitian`,
  `tripartiteSubsystemGuardWeight`, `tripartiteGuardWeight`, `tripartiteGuardMatrix`,
  `tripartiteGuardWeight_nonneg`, `tripartiteGuardMatrix_posSemidef`,
  `tripartiteGuardWeight_eq_zero_iff`, `tripartiteGuardMatrix_mulVec_eq_zero_iff`,
  `tripartiteKet501`, `tripartiteKet713`, `tripartiteGuardWeight_ket501`,
  `tripartiteGuardWeight_ket713`, `tripartiteCompEmbed`, `cnot3InitialBasis`, `cnot3TargetGate`,
  `cnot3InitialBasis_conjTranspose_mul_self`, `cnot3TargetGate_conjTranspose_mul_self`,
  `tripartiteGuardMatrix_mul_cnot3InitialBasis`, `tripartiteGuardMatrix_mul_cnot3TargetGate`. -/

public section
noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2505_09857

/-! ### 1. Single-qubit Hadamard gate and driven Pauli control Hamiltonian -/
section HadamardExample
/-- Single-qubit Hadamard gate `(1 / √2) [1, 1; 1, -1]` on `Fin 2`. -/
def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
  if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
/-- Definitional expansion of `hadamardGate`. -/
theorem hadamardGate_def : hadamardGate = Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by rfl
@[simp, grind =] theorem hadamardGate_apply (i j : Fin 2) : hadamardGate i j =
    if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by rfl
/-- The single-qubit Hadamard gate is Hermitian (`hadamardGateᴴ = hadamardGate`). -/
theorem hadamardGate_isHermitian : hadamardGate.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem hadamardGate_conjTranspose : hadamardGateᴴ = hadamardGate :=
  hadamardGate_isHermitian
private lemma inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
/-- The single-qubit Hadamard gate has orthonormal columns (`hadamardGateᴴ * hadamardGate = 1`). -/
theorem hadamardGate_conjTranspose_mul_self : hadamardGateᴴ * hadamardGate = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_self_complex]
@[simp] theorem hadamardGate_mul_self : hadamardGate * hadamardGate = 1 := by
  simpa only [hadamardGate_conjTranspose] using hadamardGate_conjTranspose_mul_self
/-- The Hadamard gate achieves unit trace gate fidelity with itself. -/
theorem traceFidelity_hadamardGate_self : traceFidelity hadamardGate hadamardGate = 1 :=
  traceFidelity_self_eq_one hadamardGate_conjTranspose_mul_self
@[simp] theorem traceInfidelity_hadamardGate_self :
    traceInfidelity hadamardGate hadamardGate = 0 := by
  rw [traceInfidelity_def, traceFidelity_hadamardGate_self, sub_self]
/-- Driven single-qubit Pauli Hamiltonian `H(t) = (ω₀ / 2) σ_z + c(t) σ_x`. -/
def hadamardControlHamiltonian (ω₀ : ℝ) (c : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ω₀ / 2 : ℝ) : ℂ) • (QuantumInformation.pauliZMat.map Complex.ofReal) +
    (c t : ℂ) • (QuantumInformation.pauliXMat.map Complex.ofReal)
/-- Definitional expansion of `hadamardControlHamiltonian`. -/
theorem hadamardControlHamiltonian_def (ω₀ : ℝ) (c : ℝ → ℝ) (t : ℝ) :
    hadamardControlHamiltonian ω₀ c t =
      ((ω₀ / 2 : ℝ) : ℂ) • (QuantumInformation.pauliZMat.map Complex.ofReal) +
        (c t : ℂ) • (QuantumInformation.pauliXMat.map Complex.ofReal) := by rfl
@[simp, grind =] theorem hadamardControlHamiltonian_apply (ω₀ : ℝ) (c : ℝ → ℝ) (t : ℝ)
    (i j : Fin 2) : hadamardControlHamiltonian ω₀ c t i j =
      ((ω₀ / 2 : ℝ) : ℂ) * (QuantumInformation.pauliZMat i j : ℂ) +
        (c t : ℂ) * (QuantumInformation.pauliXMat i j : ℂ) := by
  simp [hadamardControlHamiltonian_def]
/-- `hadamardControlHamiltonian` as `hamiltonianWithControl` with drift `(ω₀ / 2) σ_z`. -/
theorem hadamardControlHamiltonian_eq_hamiltonianWithControl (ω₀ : ℝ) (c : ℝ → ℝ) (t : ℝ) :
    hadamardControlHamiltonian ω₀ c t = hamiltonianWithControl
      (((ω₀ / 2 : ℝ) : ℂ) • (QuantumInformation.pauliZMat.map Complex.ofReal))
      (fun s (pulse : ℝ → ℝ) ↦ (pulse s : ℂ) • (QuantumInformation.pauliXMat.map Complex.ofReal))
      t c := by
  rw [hadamardControlHamiltonian_def, hamiltonianWithControl_def]
/-- `hadamardControlHamiltonian ω₀ c t` is Hermitian for all `ω₀`, `c`, and `t`. -/
theorem hadamardControlHamiltonian_isHermitian (ω₀ : ℝ) (c : ℝ → ℝ) (t : ℝ) :
    (hadamardControlHamiltonian ω₀ c t).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal]
end HadamardExample

/-! ### 2. Rabi oscillator analytical propagator, Cartesian decomposition, and sensitivities -/
section RabiOscillator
private def matrixProjCLM (ι κ : Type*) (i : ι) (j : κ) : Matrix ι κ ℂ →L[ℝ] ℂ :=
  { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_id.matrix_elem i j }
private def matrixOfCLM (ι κ : Type*) : (ι → κ → ℂ) →L[ℝ] Matrix ι κ ℂ :=
  { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_id.matrixOf }
private lemma hasDerivAt_matrix_iff {ι κ : Type*} [Finite ι] [Finite κ] {U : ℝ → Matrix ι κ ℂ}
    {U' : Matrix ι κ ℂ} {t : ℝ} :
    HasDerivAt U U' t ↔ ∀ i j, HasDerivAt (fun s ↦ U s i j) (U' i j) t := by
  cases nonempty_fintype ι; cases nonempty_fintype κ; open scoped Matrix.Norms.Frobenius in
  exact ⟨fun h i j ↦ (matrixProjCLM ι κ i j).hasFDerivAt.comp_hasDerivAt t h, fun h ↦
    (matrixOfCLM ι κ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j)⟩
/-- Rotating-frame two-level Rabi oscillator Hamiltonian `H_c = Ω a + conj(Ω) aᴴ`. -/
def rabiHamiltonian (Ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Ω • quditLowering 2 + star Ω • (quditLowering 2)ᴴ
/-- Definitional expansion of `rabiHamiltonian`. -/
theorem rabiHamiltonian_def (Ω : ℂ) :
    rabiHamiltonian Ω = Ω • quditLowering 2 + star Ω • (quditLowering 2)ᴴ := by rfl
@[simp, grind =] theorem rabiHamiltonian_apply_zero_zero (Ω : ℂ) : rabiHamiltonian Ω 0 0 = 0 := by
  simp [rabiHamiltonian_def]
@[simp, grind =] theorem rabiHamiltonian_apply_zero_one (Ω : ℂ) : rabiHamiltonian Ω 0 1 = Ω := by
  simp [rabiHamiltonian_def]
@[simp, grind =] theorem rabiHamiltonian_apply_one_zero (Ω : ℂ) :
    rabiHamiltonian Ω 1 0 = star Ω := by simp [rabiHamiltonian_def]
@[simp, grind =] theorem rabiHamiltonian_apply_one_one (Ω : ℂ) : rabiHamiltonian Ω 1 1 = 0 := by
  simp [rabiHamiltonian_def]
/-- The Rabi Hamiltonian `rabiHamiltonian Ω` is Hermitian for every `Ω : ℂ`. -/
theorem rabiHamiltonian_isHermitian (Ω : ℂ) : (rabiHamiltonian Ω).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem rabiHamiltonian_conjTranspose (Ω : ℂ) :
    (rabiHamiltonian Ω)ᴴ = rabiHamiltonian Ω := rabiHamiltonian_isHermitian Ω
/-- Squaring `rabiHamiltonian Ω` yields `|Ω|² I₂`. -/
theorem rabiHamiltonian_mul_self (Ω : ℂ) :
    rabiHamiltonian Ω * rabiHamiltonian Ω = (Complex.normSq Ω : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_conj_mul_self]
/-- Cartesian quadrature decomposition `Re(Ω) (a + aᴴ) + i Im(Ω) (a - aᴴ)`. -/
theorem rabiHamiltonian_eq_re_im (Ω : ℂ) :
    rabiHamiltonian Ω = (Ω.re : ℂ) • (quditLowering 2 + (quditLowering 2)ᴴ) +
      (Complex.I * (Ω.im : ℂ)) • (quditLowering 2 - (quditLowering 2)ᴴ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]
/-- Benchmark Rabi frequency `Ω = 0.05 (cos(π / 4) + i sin(π / 4))`. -/
def rabiBenchmarkOmega : ℂ :=
  (0.05 : ℂ) * (Real.cos (Real.pi / 4) + Complex.I * Real.sin (Real.pi / 4))
/-- Definitional expansion of `rabiBenchmarkOmega`. -/
theorem rabiBenchmarkOmega_def : rabiBenchmarkOmega =
    (0.05 : ℂ) * (Real.cos (Real.pi / 4) + Complex.I * Real.sin (Real.pi / 4)) := by rfl
/-- The modulus of `rabiBenchmarkOmega` equals `0.05`. -/
@[simp] theorem norm_rabiBenchmarkOmega : ‖rabiBenchmarkOmega‖ = 0.05 := by
  have hsq : Complex.normSq
      ((Real.cos (Real.pi / 4) : ℂ) + Complex.I * (Real.sin (Real.pi / 4) : ℂ)) = 1 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, Complex.I_im, one_mul, zero_add]
    linear_combination Real.cos_sq_add_sin_sq (Real.pi / 4)
  rw [rabiBenchmarkOmega_def, norm_mul, Complex.norm_def (_ + _), hsq, Real.sqrt_one, mul_one]
  norm_num
/-- The imaginary part of `rabiBenchmarkOmega` is strictly nonzero. -/
theorem rabiBenchmarkOmega_im_ne_zero : rabiBenchmarkOmega.im ≠ 0 := by
  have him : rabiBenchmarkOmega.im = 0.05 * Real.sin (Real.pi / 4) := by
    simp [rabiBenchmarkOmega_def, -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [him, Real.sin_pi_div_four]; positivity
/-- When `Ω.im ≠ 0`, omitting `i` on the `a - aᴴ` quadrature differs from `rabiHamiltonian Ω`. -/
theorem rabiHamiltonian_ne_unscaled_re_im_of_im_ne_zero {Ω : ℂ} (hΩ : Ω.im ≠ 0) :
    rabiHamiltonian Ω ≠ (Ω.re : ℂ) • (quditLowering 2 + (quditLowering 2)ᴴ) +
      (Ω.im : ℂ) • (quditLowering 2 - (quditLowering 2)ᴴ) :=
  fun heq ↦ hΩ (by simpa using congr_arg Complex.im (congr_fun (congr_fun heq 0) 1))
/-- At `Ω = rabiBenchmarkOmega`, `rabiHamiltonian` differs from the `i`-omitted quadrature sum. -/
theorem rabiHamiltonian_benchmark_ne_unscaled : rabiHamiltonian rabiBenchmarkOmega ≠
    (rabiBenchmarkOmega.re : ℂ) • (quditLowering 2 + (quditLowering 2)ᴴ) +
      (rabiBenchmarkOmega.im : ℂ) • (quditLowering 2 - (quditLowering 2)ᴴ) :=
  rabiHamiltonian_ne_unscaled_re_im_of_im_ne_zero rabiBenchmarkOmega_im_ne_zero
/-- When `Ω.im ≠ 0`, `Re(Ω)(a + aᴴ) + Im(Ω)(a - aᴴ)` fails to be Hermitian. -/
theorem not_isHermitian_rabiUnscaled_of_im_ne_zero {Ω : ℂ} (hΩ : Ω.im ≠ 0) :
    ¬ ((Ω.re : ℂ) • (quditLowering 2 + (quditLowering 2)ᴴ) +
        (Ω.im : ℂ) • (quditLowering 2 - (quditLowering 2)ᴴ)).IsHermitian := fun hH ↦ by
  have h01 : -Ω.im = Ω.im := by simpa using congr_arg Complex.re (congr_fun (congr_fun hH.eq 0) 1)
  exact hΩ (by linarith)
/-- At `Ω = rabiBenchmarkOmega`, the `i`-omitted quadrature sum fails to be Hermitian. -/
theorem not_isHermitian_rabiUnscaled_benchmark :
    ¬ ((rabiBenchmarkOmega.re : ℂ) • (quditLowering 2 + (quditLowering 2)ᴴ) +
        (rabiBenchmarkOmega.im : ℂ) • (quditLowering 2 - (quditLowering 2)ᴴ)).IsHermitian :=
  not_isHermitian_rabiUnscaled_of_im_ne_zero rabiBenchmarkOmega_im_ne_zero
/-- Analytical unitary propagator `U(t)` of the two-level Rabi oscillator (`U(0) = I₂`). -/
def rabiPropagator (Ω : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => Real.cos (‖Ω‖ * t) | 0, 1 => -Complex.I * (Ω / ‖Ω‖) * Real.sin (‖Ω‖ * t)
  | 1, 0 => -Complex.I * (star Ω / ‖Ω‖) * Real.sin (‖Ω‖ * t) | 1, 1 => Real.cos (‖Ω‖ * t)
/-- Definitional expansion of `rabiPropagator`. -/
theorem rabiPropagator_def (Ω : ℂ) (t : ℝ) : rabiPropagator Ω t = Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos (‖Ω‖ * t) | 0, 1 => -Complex.I * (Ω / ‖Ω‖) * Real.sin (‖Ω‖ * t)
    | 1, 0 => -Complex.I * (star Ω / ‖Ω‖) * Real.sin (‖Ω‖ * t) | 1, 1 => Real.cos (‖Ω‖ * t) := by
  rfl
@[simp, grind =] theorem rabiPropagator_apply_zero_zero (Ω : ℂ) (t : ℝ) :
    rabiPropagator Ω t 0 0 = Real.cos (‖Ω‖ * t) := by rfl
@[simp, grind =] theorem rabiPropagator_apply_zero_one (Ω : ℂ) (t : ℝ) :
    rabiPropagator Ω t 0 1 = -Complex.I * (Ω / ‖Ω‖) * Real.sin (‖Ω‖ * t) := by rfl
@[simp, grind =] theorem rabiPropagator_apply_one_zero (Ω : ℂ) (t : ℝ) :
    rabiPropagator Ω t 1 0 = -Complex.I * (star Ω / ‖Ω‖) * Real.sin (‖Ω‖ * t) := by rfl
@[simp, grind =] theorem rabiPropagator_apply_one_one (Ω : ℂ) (t : ℝ) :
    rabiPropagator Ω t 1 1 = Real.cos (‖Ω‖ * t) := by rfl
@[simp] theorem rabiPropagator_zero_left (t : ℝ) : rabiPropagator 0 t = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- At initial time `t = 0`, `rabiPropagator Ω 0` is the identity matrix for all `Ω : ℂ`. -/
@[simp] theorem rabiPropagator_zero_right (Ω : ℂ) : rabiPropagator Ω 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Polar `(0, 1)` entry `(sin φ - i cos φ) sin(|Ω| t)` when `Ω = |Ω| (cos φ + i sin φ)`. -/
theorem rabiPropagator_polar_zero_one {Ω : ℂ} {φ : ℝ}
    (hΩ : Ω = (‖Ω‖ : ℂ) * (Real.cos φ + Complex.I * Real.sin φ)) (t : ℝ) :
    rabiPropagator Ω t 0 1 = (Real.sin φ - Complex.I * Real.cos φ) * Real.sin (‖Ω‖ * t) := by
  rcases eq_or_ne Ω 0 with rfl | hne; · simp
  have hnorm : (‖Ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  rw [rabiPropagator_apply_zero_one,
    (congr_arg (· / (‖Ω‖ : ℂ)) hΩ).trans (mul_div_cancel_left₀ _ hnorm)]
  apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
/-- Polar `(1, 0)` entry `-(sin φ + i cos φ) sin(|Ω| t)` when `Ω = |Ω| (cos φ + i sin φ)`. -/
theorem rabiPropagator_polar_one_zero {Ω : ℂ} {φ : ℝ}
    (hΩ : Ω = (‖Ω‖ : ℂ) * (Real.cos φ + Complex.I * Real.sin φ)) (t : ℝ) :
    rabiPropagator Ω t 1 0 = -(Real.sin φ + Complex.I * Real.cos φ) * Real.sin (‖Ω‖ * t) := by
  rcases eq_or_ne Ω 0 with rfl | hne; · simp
  have hnorm : (‖Ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  have hstar : star Ω = (‖Ω‖ : ℂ) * (Real.cos φ - Complex.I * Real.sin φ) :=
    (congr_arg star hΩ).trans (by simp [-Complex.ofReal_cos, -Complex.ofReal_sin, sub_eq_add_neg])
  rw [rabiPropagator_apply_one_zero, hstar, mul_div_cancel_left₀ _ hnorm]
  apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
/-- Full `2 × 2` polar matrix representation of `rabiPropagator` when `Ω = |Ω| (cos φ + i sin φ)`.
-/
theorem rabiPropagator_eq_polar {Ω : ℂ} {φ : ℝ}
    (hΩ : Ω = (‖Ω‖ : ℂ) * (Real.cos φ + Complex.I * Real.sin φ)) (t : ℝ) :
    rabiPropagator Ω t = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos (‖Ω‖ * t) | 1, 1 => Real.cos (‖Ω‖ * t)
      | 0, 1 => (Real.sin φ - Complex.I * Real.cos φ) * Real.sin (‖Ω‖ * t)
      | 1, 0 => -(Real.sin φ + Complex.I * Real.cos φ) * Real.sin (‖Ω‖ * t) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact rabiPropagator_polar_zero_one hΩ t
    | exact rabiPropagator_polar_one_zero hΩ t
private lemma mul_star_div_norm (Ω : ℂ) : Ω * (star Ω / (‖Ω‖ : ℂ)) = (‖Ω‖ : ℂ) := by
  rcases eq_or_ne Ω 0 with rfl | hΩ; · simp
  have hnorm : (‖Ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hΩ)
  rw [← mul_div_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnorm]
private lemma star_mul_div_norm (Ω : ℂ) : star Ω * (Ω / (‖Ω‖ : ℂ)) = (‖Ω‖ : ℂ) := by
  rw [← mul_div_assoc, mul_comm (star Ω) Ω, mul_div_assoc, mul_star_div_norm]
private lemma div_norm_mul_norm (z : ℂ) : (z / (‖z‖ : ℂ)) * (‖z‖ : ℂ) = z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
/-- `rabiPropagator Ω` solves the global gate Schrödinger equation under `rabiHamiltonian Ω`. -/
theorem isSchrodingerGate_rabiPropagator (Ω : ℂ) :
    IsSchrodingerGate (fun _ ↦ rabiHamiltonian Ω) (rabiPropagator Ω) := by
  rw [isSchrodingerGate_iff]; intro t; rw [hasDerivAt_matrix_iff]
  have harg : HasDerivAt (fun s : ℝ ↦ ‖Ω‖ * s) ‖Ω‖ t :=
    ((hasDerivAt_id t).const_mul ‖Ω‖).congr_deriv (mul_one ‖Ω‖)
  have hcos := harg.cos.ofReal_comp; have hsin := harg.sin.ofReal_comp
  have hcS : (star Ω / (‖Ω‖ : ℂ)) * (‖Ω‖ : ℂ) = star Ω := by
    simpa only [norm_star] using div_norm_mul_norm (star Ω)
  intro i j; fin_cases i <;> fin_cases j
  · refine hcos.congr_deriv ?_; simp only [Fin.zero_eta, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, rabiHamiltonian_apply_zero_zero, rabiHamiltonian_apply_zero_one,
      rabiPropagator_apply_one_zero, zero_mul, zero_add, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_neg]
    rw [show (-Complex.I) * (Ω * (-Complex.I * (star Ω / ‖Ω‖) * Real.sin (‖Ω‖ * t))) =
      (Complex.I * Complex.I) * (Ω * (star Ω / ‖Ω‖)) * Real.sin (‖Ω‖ * t) by ring,
      Complex.I_mul_I, mul_star_div_norm]; ring
  · refine (hsin.const_mul (-Complex.I * (Ω / ‖Ω‖))).congr_deriv ?_
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      rabiHamiltonian_apply_zero_zero, rabiHamiltonian_apply_zero_one,
      rabiPropagator_apply_one_one, zero_mul, zero_add, smul_eq_mul, Complex.ofReal_mul]
    rw [show -Complex.I * (Ω / ‖Ω‖) * (Real.cos (‖Ω‖ * t) * ‖Ω‖) =
      -Complex.I * ((Ω / ‖Ω‖) * ‖Ω‖) * Real.cos (‖Ω‖ * t) by ring, div_norm_mul_norm]; ring
  · refine (hsin.const_mul (-Complex.I * (star Ω / ‖Ω‖))).congr_deriv ?_
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      rabiHamiltonian_apply_one_zero, rabiHamiltonian_apply_one_one,
      rabiPropagator_apply_zero_zero, zero_mul, add_zero, smul_eq_mul, Complex.ofReal_mul]
    rw [show -Complex.I * (star Ω / ‖Ω‖) * (Real.cos (‖Ω‖ * t) * ‖Ω‖) =
      -Complex.I * ((star Ω / ‖Ω‖) * ‖Ω‖) * Real.cos (‖Ω‖ * t) by ring, hcS]; ring
  · refine hcos.congr_deriv ?_; simp only [Fin.mk_one, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, rabiHamiltonian_apply_one_zero, rabiHamiltonian_apply_one_one,
      rabiPropagator_apply_zero_one, zero_mul, add_zero, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_neg]
    rw [show (-Complex.I) * (star Ω * (-Complex.I * (Ω / ‖Ω‖) * Real.sin (‖Ω‖ * t))) =
      (Complex.I * Complex.I) * (star Ω * (Ω / ‖Ω‖)) * Real.sin (‖Ω‖ * t) by ring,
      Complex.I_mul_I, star_mul_div_norm]; ring
/-- `t ↦ rabiPropagator Ω t *ᵥ ψ₀` solves the global state Schrödinger equation for every `ψ₀`. -/
theorem isSchrodingerState_rabiPropagator_mulVec (Ω : ℂ) (ψ₀ : Fin 2 → ℂ) :
    IsSchrodingerState (fun _ ↦ rabiHamiltonian Ω) (fun t ↦ rabiPropagator Ω t *ᵥ ψ₀) := by
  rw [isSchrodingerState_iff]; intro t
  have hgate := hasDerivAt_matrix_iff.mp
    ((isSchrodingerGate_iff _ _).mp (isSchrodingerGate_rabiPropagator Ω) t)
  rw [hasDerivAt_pi]; intro i
  have hsum := ((hgate i 0).mul_const (ψ₀ 0)).fun_add ((hgate i 1).mul_const (ψ₀ 1))
  have hfun : (fun s ↦ rabiPropagator Ω s i 0 * ψ₀ 0 + rabiPropagator Ω s i 1 * ψ₀ 1) =
      fun s ↦ (rabiPropagator Ω s *ᵥ ψ₀) i := by ext s; simp [Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  rw [hfun] at hsum; refine hsum.congr_deriv ?_
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul]; ring
/-- `rabiPropagator Ω t` has orthonormal columns (`U(t)ᴴ U(t) = I₂`) for all `Ω : ℂ` and `t : ℝ`. -/
@[simp] theorem rabiPropagator_conjTranspose_mul_self (Ω : ℂ) (t : ℝ) :
    (rabiPropagator Ω t)ᴴ * rabiPropagator Ω t = 1 := by
  rw [conjTranspose_mul_self_eq_of_isSchrodingerGate (isSchrodingerGate_rabiPropagator Ω)
    (fun _ ↦ rabiHamiltonian_isHermitian Ω) t, rabiPropagator_zero_right,
    Matrix.conjTranspose_one, mul_one]
@[simp] theorem rabiPropagator_mul_conjTranspose_self (Ω : ℂ) (t : ℝ) :
    rabiPropagator Ω t * (rabiPropagator Ω t)ᴴ = 1 :=
  mul_eq_one_comm.mpr (rabiPropagator_conjTranspose_mul_self Ω t)
/-- Rabi population-oscillation period `τ = π / |Ω|`. -/
def rabiPeriod (Ω : ℂ) : ℝ := Real.pi / ‖Ω‖
/-- Definitional expansion of `rabiPeriod`. -/
theorem rabiPeriod_def (Ω : ℂ) : rabiPeriod Ω = Real.pi / ‖Ω‖ := by rfl
/-- When `Ω ≠ 0`, the Rabi oscillation period `rabiPeriod Ω` is strictly positive. -/
theorem rabiPeriod_pos {Ω : ℂ} (hΩ : Ω ≠ 0) : 0 < rabiPeriod Ω :=
  div_pos Real.pi_pos (norm_pos_iff.mpr hΩ)
/-- Ground-state population `|(U(t) |0⟩)_0|² = cos²(|Ω| t)` starting from `|0⟩ = ![1, 0]`. -/
theorem normSq_rabiPropagator_ground_zero (Ω : ℂ) (t : ℝ) :
    Complex.normSq ((rabiPropagator Ω t *ᵥ ![1, 0]) 0) = Real.cos (‖Ω‖ * t) ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos, Complex.normSq_ofReal, sq]
/-- Excited-state population `|(U(t) |0⟩)_1|² = sin²(|Ω| t)` starting from `|0⟩ = ![1, 0]`. -/
theorem normSq_rabiPropagator_ground_one (Ω : ℂ) (t : ℝ) :
    Complex.normSq ((rabiPropagator Ω t *ᵥ ![1, 0]) 1) = Real.sin (‖Ω‖ * t) ^ 2 := by
  rcases eq_or_ne Ω 0 with rfl | hΩ; · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, rabiPropagator_apply_one_zero, map_mul,
    map_div₀, Complex.star_def, Complex.normSq_eq_norm_sq, norm_neg, Complex.norm_I,
    Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hΩ)), one_pow, one_mul, one_mul]
/-- For `Ω ≠ 0`, the ground-state population starting from `|0⟩` has period `rabiPeriod Ω`. -/
theorem periodic_normSq_rabiPropagator_ground_zero {Ω : ℂ} (hΩ : Ω ≠ 0) :
    Function.Periodic (fun t ↦ Complex.normSq ((rabiPropagator Ω t *ᵥ ![1, 0]) 0))
      (rabiPeriod Ω) := fun t ↦ by
  dsimp only; rw [normSq_rabiPropagator_ground_zero, normSq_rabiPropagator_ground_zero,
    rabiPeriod_def, mul_add, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hΩ), Real.cos_add_pi, neg_sq]
/-- For `Ω ≠ 0`, the excited-state population starting from `|0⟩` has period `rabiPeriod Ω`. -/
theorem periodic_normSq_rabiPropagator_ground_one {Ω : ℂ} (hΩ : Ω ≠ 0) :
    Function.Periodic (fun t ↦ Complex.normSq ((rabiPropagator Ω t *ᵥ ![1, 0]) 1))
      (rabiPeriod Ω) := fun t ↦ by
  dsimp only; rw [normSq_rabiPropagator_ground_one, normSq_rabiPropagator_ground_one,
    rabiPeriod_def, mul_add, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hΩ), Real.sin_add_pi, neg_sq]
/-- At `rabiPeriod Ω / 2` (`Ω ≠ 0`), the ground-state population starting from `|0⟩` vanishes. -/
theorem normSq_rabiPropagator_ground_half_period_zero {Ω : ℂ} (hΩ : Ω ≠ 0) :
    Complex.normSq ((rabiPropagator Ω (rabiPeriod Ω / 2) *ᵥ ![1, 0]) 0) = 0 := by
  have harg : ‖Ω‖ * (rabiPeriod Ω / 2) = Real.pi / 2 := by
    rw [rabiPeriod_def]; field_simp [norm_ne_zero_iff.mpr hΩ]
  rw [normSq_rabiPropagator_ground_zero, harg, Real.cos_pi_div_two, zero_pow (by norm_num)]
/-- At `rabiPeriod Ω / 2` (`Ω ≠ 0`), the excited-state population starting from `|0⟩` equals `1`. -/
theorem normSq_rabiPropagator_ground_half_period_one {Ω : ℂ} (hΩ : Ω ≠ 0) :
    Complex.normSq ((rabiPropagator Ω (rabiPeriod Ω / 2) *ᵥ ![1, 0]) 1) = 1 := by
  have harg : ‖Ω‖ * (rabiPeriod Ω / 2) = Real.pi / 2 := by
    rw [rabiPeriod_def]; field_simp [norm_ne_zero_iff.mpr hΩ]
  rw [normSq_rabiPropagator_ground_one, harg, Real.sin_pi_div_two, one_pow]
/-- At `rabiPeriod Ω` (`Ω ≠ 0`), the ground-state population starting from `|0⟩` returns to `1`. -/
theorem normSq_rabiPropagator_ground_period_zero {Ω : ℂ} (hΩ : Ω ≠ 0) :
    Complex.normSq ((rabiPropagator Ω (rabiPeriod Ω) *ᵥ ![1, 0]) 0) = 1 := by
  simpa using periodic_normSq_rabiPropagator_ground_zero hΩ 0
/-- At `rabiPeriod Ω` (`Ω ≠ 0`), the excited-state population starting from `|0⟩` returns to `0`. -/
theorem normSq_rabiPropagator_ground_period_one {Ω : ℂ} (hΩ : Ω ≠ 0) :
    Complex.normSq ((rabiPropagator Ω (rabiPeriod Ω) *ᵥ ![1, 0]) 1) = 0 := by
  simpa using periodic_normSq_rabiPropagator_ground_one hΩ 0
/-- A real drive `Ω = θ₁ > 0` for duration `π / (2 θ₁)` yields `(-i) σ_x`. -/
theorem rabiPropagator_half_period_eq_neg_I_smul_pauliX {θ₁ : ℝ} (hθ₁ : 0 < θ₁) :
    rabiPropagator (θ₁ : ℂ) (Real.pi / (2 * θ₁)) =
      (-Complex.I) • (QuantumInformation.pauliXMat.map Complex.ofReal) := by
  have harg : θ₁ * (Real.pi / (2 * θ₁)) = Real.pi / 2 := by field_simp [hθ₁.ne']
  have hθC : (θ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₁.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, abs_of_pos hθ₁, harg, div_self hθC]
/-- A real drive `Ω = θ₁ > 0` of duration `π / (2 θ₁)` achieves unit fidelity with Pauli-`X`. -/
theorem traceFidelity_rabiPropagator_pauliX {θ₁ : ℝ} (hθ₁ : 0 < θ₁) :
    traceFidelity (rabiPropagator (θ₁ : ℂ) (Real.pi / (2 * θ₁)))
      (QuantumInformation.pauliXMat.map Complex.ofReal) = 1 := by
  rw [rabiPropagator_half_period_eq_neg_I_smul_pauliX hθ₁, traceFidelity_def, frobInner_def]
  norm_num [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two, Complex.normSq_apply]
/-- A real drive `Ω = θ₁ > 0` of duration `π / (2 θ₁)` achieves zero infidelity with Pauli-`X`. -/
theorem traceInfidelity_rabiPropagator_pauliX {θ₁ : ℝ} (hθ₁ : 0 < θ₁) :
    traceInfidelity (rabiPropagator (θ₁ : ℂ) (Real.pi / (2 * θ₁)))
      (QuantumInformation.pauliXMat.map Complex.ofReal) = 0 := by
  rw [traceInfidelity_def, traceFidelity_rabiPropagator_pauliX hθ₁, sub_self]
/-- Exact sensitivity matrix `∂U(t)/∂θ₁` of `rabiPropagator (θ₁ + i θ₂) t` with respect to `θ₁`. -/
def rabiSensitivityTheta1 (θ₁ θ₂ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let Ω : ℂ := (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)
  let s : ℂ := Real.sin (‖Ω‖ * t); let c : ℂ := Real.cos (‖Ω‖ * t)
  let d : ℂ := -(((θ₁ * t / ‖Ω‖ : ℝ) : ℂ) * s)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d | 1, 1 => d
    | 0, 1 => (-1 / ((θ₁ : ℂ) - Complex.I * (θ₂ : ℂ))) *
        (((θ₂ / ‖Ω‖ : ℝ) : ℂ) * s + Complex.I * (θ₁ : ℂ) * (t : ℂ) * c)
    | 1, 0 => (1 / Ω) * (((θ₂ / ‖Ω‖ : ℝ) : ℂ) * s - Complex.I * (θ₁ : ℂ) * (t : ℂ) * c)
/-- Definitional expansion of `rabiSensitivityTheta1`. -/
theorem rabiSensitivityTheta1_def (θ₁ θ₂ t : ℝ) : rabiSensitivityTheta1 θ₁ θ₂ t =
    let Ω : ℂ := (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)
    let s : ℂ := Real.sin (‖Ω‖ * t); let c : ℂ := Real.cos (‖Ω‖ * t)
    let d : ℂ := -(((θ₁ * t / ‖Ω‖ : ℝ) : ℂ) * s)
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => d | 1, 1 => d
      | 0, 1 => (-1 / ((θ₁ : ℂ) - Complex.I * (θ₂ : ℂ))) *
          (((θ₂ / ‖Ω‖ : ℝ) : ℂ) * s + Complex.I * (θ₁ : ℂ) * (t : ℂ) * c)
      | 1, 0 => (1 / Ω) * (((θ₂ / ‖Ω‖ : ℝ) : ℂ) * s - Complex.I * (θ₁ : ℂ) * (t : ℂ) * c) := by rfl
@[simp, grind =] theorem rabiSensitivityTheta1_apply (θ₁ θ₂ t : ℝ) (i j : Fin 2) :
    rabiSensitivityTheta1 θ₁ θ₂ t i j = let Ω : ℂ := (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)
      let s : ℂ := Real.sin (‖Ω‖ * t); let c : ℂ := Real.cos (‖Ω‖ * t)
      let d : ℂ := -(((θ₁ * t / ‖Ω‖ : ℝ) : ℂ) * s)
      match i, j with
      | 0, 0 => d | 1, 1 => d
      | 0, 1 => (-1 / ((θ₁ : ℂ) - Complex.I * (θ₂ : ℂ))) *
          (((θ₂ / ‖Ω‖ : ℝ) : ℂ) * s + Complex.I * (θ₁ : ℂ) * (t : ℂ) * c)
      | 1, 0 => (1 / Ω) * (((θ₂ / ‖Ω‖ : ℝ) : ℂ) * s - Complex.I * (θ₁ : ℂ) * (t : ℂ) * c) := by rfl
/-- Exact sensitivity matrix `∂U(t)/∂θ₂` of `rabiPropagator (θ₁ + i θ₂) t` with respect to `θ₂`. -/
def rabiSensitivityTheta2 (θ₁ θ₂ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let Ω : ℂ := (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)
  let s : ℂ := Real.sin (‖Ω‖ * t); let c : ℂ := Real.cos (‖Ω‖ * t)
  let d : ℂ := -(((θ₂ * t / ‖Ω‖ : ℝ) : ℂ) * s)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d | 1, 1 => d
    | 0, 1 => (1 / ((θ₂ : ℂ) + Complex.I * (θ₁ : ℂ))) *
        ((θ₂ : ℂ) * (t : ℂ) * c + (Complex.I * (θ₁ : ℂ) / (‖Ω‖ : ℂ)) * s)
    | 1, 0 => (-1 / Ω) * (((θ₁ / ‖Ω‖ : ℝ) : ℂ) * s + Complex.I * (θ₂ : ℂ) * (t : ℂ) * c)
/-- Definitional expansion of `rabiSensitivityTheta2`. -/
theorem rabiSensitivityTheta2_def (θ₁ θ₂ t : ℝ) : rabiSensitivityTheta2 θ₁ θ₂ t =
    let Ω : ℂ := (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)
    let s : ℂ := Real.sin (‖Ω‖ * t); let c : ℂ := Real.cos (‖Ω‖ * t)
    let d : ℂ := -(((θ₂ * t / ‖Ω‖ : ℝ) : ℂ) * s)
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => d | 1, 1 => d
      | 0, 1 => (1 / ((θ₂ : ℂ) + Complex.I * (θ₁ : ℂ))) *
          ((θ₂ : ℂ) * (t : ℂ) * c + (Complex.I * (θ₁ : ℂ) / (‖Ω‖ : ℂ)) * s)
      | 1, 0 => (-1 / Ω) * (((θ₁ / ‖Ω‖ : ℝ) : ℂ) * s + Complex.I * (θ₂ : ℂ) * (t : ℂ) * c) := by rfl
@[simp, grind =] theorem rabiSensitivityTheta2_apply (θ₁ θ₂ t : ℝ) (i j : Fin 2) :
    rabiSensitivityTheta2 θ₁ θ₂ t i j = let Ω : ℂ := (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)
      let s : ℂ := Real.sin (‖Ω‖ * t); let c : ℂ := Real.cos (‖Ω‖ * t)
      let d : ℂ := -(((θ₂ * t / ‖Ω‖ : ℝ) : ℂ) * s)
      match i, j with
      | 0, 0 => d | 1, 1 => d
      | 0, 1 => (1 / ((θ₂ : ℂ) + Complex.I * (θ₁ : ℂ))) *
          ((θ₂ : ℂ) * (t : ℂ) * c + (Complex.I * (θ₁ : ℂ) / (‖Ω‖ : ℂ)) * s)
      | 1, 0 => (-1 / Ω) * (((θ₁ / ‖Ω‖ : ℝ) : ℂ) * s + Complex.I * (θ₂ : ℂ) * (t : ℂ) * c) := by rfl
private lemma norm_re_add_I_mul_im (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def]; congr 1; simp [Complex.normSq_apply, sq]
private lemma norm_sq_re_add_I_mul_im (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_re_add_I_mul_im, Real.sq_sqrt (by positivity)]
private lemma hasDerivAt_norm_re_add_I_mul_im_left {θ₁ θ₂ : ℝ}
    (hΩ : (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖(s : ℂ) + Complex.I * (θ₂ : ℂ)‖)
      (θ₁ / ‖(θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)‖) θ₁ := by
  have hpos : 0 < θ₁ ^ 2 + θ₂ ^ 2 := by
    rw [← norm_sq_re_add_I_mul_im]; exact pow_pos (norm_pos_iff.mpr hΩ) 2
  have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 2 + θ₂ ^ 2) (2 * θ₁) θ₁ := by
    simpa using ((hasDerivAt_pow 2 θ₁).add_const (θ₂ ^ 2))
  have hfun : (fun y : ℝ ↦ Real.sqrt (y ^ 2 + θ₂ ^ 2)) =
      fun s : ℝ ↦ ‖(s : ℂ) + Complex.I * (θ₂ : ℂ)‖ :=
    funext fun s ↦ (norm_re_add_I_mul_im s θ₂).symm
  have hsqrt := hpoly.sqrt hpos.ne'; rw [hfun] at hsqrt; refine hsqrt.congr_deriv ?_
  rw [← norm_re_add_I_mul_im θ₁ θ₂]; field_simp [norm_ne_zero_iff.mpr hΩ]
private lemma hasDerivAt_norm_re_add_I_mul_im_right {θ₁ θ₂ : ℝ}
    (hΩ : (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖(θ₁ : ℂ) + Complex.I * (s : ℂ)‖)
      (θ₂ / ‖(θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)‖) θ₂ := by
  have hswap : ∀ s : ℝ, ‖(θ₁ : ℂ) + Complex.I * (s : ℂ)‖ = ‖(s : ℂ) + Complex.I * (θ₁ : ℂ)‖ :=
    fun s ↦ by rw [norm_re_add_I_mul_im, norm_re_add_I_mul_im, add_comm]
  have hΩ' : (θ₂ : ℂ) + Complex.I * (θ₁ : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, ← hswap θ₂, norm_ne_zero_iff]; exact hΩ
  simpa only [← hswap] using hasDerivAt_norm_re_add_I_mul_im_left hΩ'
private lemma hasDerivAt_rabiPropagator_comp {Ωf : ℝ → ℂ} {Ω' : ℂ} {θ c : ℝ} (t : ℝ)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hΩ_d : HasDerivAt Ωf Ω' θ)
    (hnorm_d : HasDerivAt (fun s ↦ ‖Ωf s‖) (c / ‖Ωf θ‖) θ) (hΩ : Ωf θ ≠ 0)
    (h00 : -(((c * t / ‖Ωf θ‖ : ℝ) : ℂ) * Real.sin (‖Ωf θ‖ * t)) = M 0 0)
    (h01 : -Complex.I * ((Ω' * (‖Ωf θ‖ : ℂ) - Ωf θ * ((c / ‖Ωf θ‖ : ℝ) : ℂ)) / (‖Ωf θ‖ : ℂ) ^ 2) *
        Real.sin (‖Ωf θ‖ * t) + -Complex.I * (Ωf θ / (‖Ωf θ‖ : ℂ)) *
        (((c * t / ‖Ωf θ‖ : ℝ) : ℂ) * Real.cos (‖Ωf θ‖ * t)) = M 0 1)
    (h10 : -Complex.I * ((star Ω' * (‖Ωf θ‖ : ℂ) - star (Ωf θ) * ((c / ‖Ωf θ‖ : ℝ) : ℂ)) /
        (‖Ωf θ‖ : ℂ) ^ 2) * Real.sin (‖Ωf θ‖ * t) + -Complex.I * (star (Ωf θ) / (‖Ωf θ‖ : ℂ)) *
        (((c * t / ‖Ωf θ‖ : ℝ) : ℂ) * Real.cos (‖Ωf θ‖ * t)) = M 1 0)
    (h11 : -(((c * t / ‖Ωf θ‖ : ℝ) : ℂ) * Real.sin (‖Ωf θ‖ * t)) = M 1 1) :
    HasDerivAt (fun s ↦ rabiPropagator (Ωf s) t) M θ := by
  have hr : (‖Ωf θ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hΩ)
  have harg_d := (hnorm_d.mul_const t).congr_deriv (div_mul_eq_mul_div c ‖Ωf θ‖ t)
  have hcos_d : HasDerivAt (fun s ↦ (Real.cos (‖Ωf s‖ * t) : ℂ))
      (-(((c * t / ‖Ωf θ‖ : ℝ) : ℂ) * Real.sin (‖Ωf θ‖ * t))) θ :=
    harg_d.cos.ofReal_comp.congr_deriv (by simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring)
  have hsin_d : HasDerivAt (fun s ↦ (Real.sin (‖Ωf s‖ * t) : ℂ))
      (((c * t / ‖Ωf θ‖ : ℝ) : ℂ) * Real.cos (‖Ωf θ‖ * t)) θ :=
    harg_d.sin.ofReal_comp.congr_deriv (by simp only [Complex.ofReal_mul]; ring)
  rw [hasDerivAt_matrix_iff]; intro i j; fin_cases i <;> fin_cases j
  · exact hcos_d.congr_deriv h00
  · exact (((hΩ_d.div hnorm_d.ofReal_comp hr).const_mul (-Complex.I)).mul hsin_d).congr_deriv h01
  · exact (((hΩ_d.star.div hnorm_d.ofReal_comp hr).const_mul (-Complex.I)).mul hsin_d).congr_deriv
      h10
  · exact hcos_d.congr_deriv h11
/-- Exact scalar derivative of `s ↦ rabiPropagator (s + i θ₂) t` at `θ₁` when `θ₁ + i θ₂ ≠ 0`. -/
theorem hasDerivAt_rabiPropagator_theta1 {θ₁ θ₂ : ℝ}
    (hΩ : (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rabiPropagator ((s : ℂ) + Complex.I * (θ₂ : ℂ)) t)
      (rabiSensitivityTheta1 θ₁ θ₂ t) θ₁ := by
  set r : ℝ := ‖(θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)‖ with hr_def
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hΩ)
  have hsq : r ^ 2 = θ₁ ^ 2 + θ₂ ^ 2 := norm_sq_re_add_I_mul_im θ₁ θ₂
  have hconj : star ((θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)) = (θ₁ : ℂ) - Complex.I * (θ₂ : ℂ) := by
    simp [sub_eq_add_neg]
  have hconj_ne : (θ₁ : ℂ) - Complex.I * (θ₂ : ℂ) ≠ 0 := hconj ▸ star_ne_zero.mpr hΩ
  have hΩ_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + Complex.I * (θ₂ : ℂ)) 1 θ₁ :=
    (hasDerivAt_id θ₁).ofReal_comp.add_const (Complex.I * (θ₂ : ℂ))
  refine hasDerivAt_rabiPropagator_comp t hΩ_d (hasDerivAt_norm_re_add_I_mul_im_left hΩ) hΩ
    rfl ?_ ?_ rfl
  · simp only [rabiSensitivityTheta1_apply, ← hr_def]
    set S := Real.sin (r * t); set C := Real.cos (r * t); clear_value S C r
    push_cast; field_simp [hr, hconj_ne]; apply Complex.ext <;> simp [← Complex.ofReal_pow] <;>
      grind
  · simp only [rabiSensitivityTheta1_apply, ← hr_def, star_one, hconj]
    set S := Real.sin (r * t); set C := Real.cos (r * t); clear_value S C r
    push_cast; field_simp [hr, hΩ]; apply Complex.ext <;> simp [← Complex.ofReal_pow] <;> grind
/-- Exact scalar derivative of `s ↦ rabiPropagator (θ₁ + i s) t` at `θ₂` when `θ₁ + i θ₂ ≠ 0`. -/
theorem hasDerivAt_rabiPropagator_theta2 {θ₁ θ₂ : ℝ}
    (hΩ : (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rabiPropagator ((θ₁ : ℂ) + Complex.I * (s : ℂ)) t)
      (rabiSensitivityTheta2 θ₁ θ₂ t) θ₂ := by
  set r : ℝ := ‖(θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)‖ with hr_def
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hΩ)
  have hsq : r ^ 2 = θ₁ ^ 2 + θ₂ ^ 2 := norm_sq_re_add_I_mul_im θ₁ θ₂
  have hconj : star ((θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)) = (θ₁ : ℂ) - Complex.I * (θ₂ : ℂ) := by
    simp [sub_eq_add_neg]
  have hiΩ_ne : (θ₂ : ℂ) + Complex.I * (θ₁ : ℂ) ≠ 0 := by
    have hfac : (θ₂ : ℂ) + Complex.I * (θ₁ : ℂ) =
        Complex.I * star ((θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)) := by apply Complex.ext <;> simp
    rw [hfac]; exact mul_ne_zero Complex.I_ne_zero (star_ne_zero.mpr hΩ)
  have hΩ_d : HasDerivAt (fun s : ℝ ↦ (θ₁ : ℂ) + Complex.I * (s : ℂ)) Complex.I θ₂ :=
    (((hasDerivAt_id θ₂).ofReal_comp.const_mul Complex.I).const_add (θ₁ : ℂ)).congr_deriv (by simp)
  refine hasDerivAt_rabiPropagator_comp t hΩ_d (hasDerivAt_norm_re_add_I_mul_im_right hΩ) hΩ
    rfl ?_ ?_ rfl
  · simp only [rabiSensitivityTheta2_apply, ← hr_def]
    set S := Real.sin (r * t); set C := Real.cos (r * t); clear_value S C r
    push_cast; field_simp [hr, hiΩ_ne]; apply Complex.ext <;> simp [← Complex.ofReal_pow] <;> grind
  · simp only [rabiSensitivityTheta2_apply, ← hr_def, Complex.star_def, Complex.conj_I, hconj]
    set S := Real.sin (r * t); set C := Real.cos (r * t); clear_value S C r
    push_cast; field_simp [hr, hΩ]; apply Complex.ext <;> simp [← Complex.ofReal_pow] <;> grind
end RabiOscillator

/-! ### 3. Real/imaginary Frobenius decomposition and infidelity derivatives -/
section RealFrobeniusGradient
variable {m n : Type*} [Fintype m] [Fintype n]
/-- Real Frobenius inner product `⟨A, B⟩_F = Tr(Aᵀ B)` on real `m × n` matrices. -/
def frobInnerReal (A B : Matrix m n ℝ) : ℝ := (Aᵀ * B).trace
/-- Definitional expansion of `frobInnerReal`. -/
theorem frobInnerReal_def (A B : Matrix m n ℝ) : frobInnerReal A B = (Aᵀ * B).trace := by rfl
/-- Entrywise expansion `⟨A, B⟩_F = ∑ i, ∑ j, A_{i,j} B_{i,j}` of `frobInnerReal`. -/
theorem frobInnerReal_eq_sum (A B : Matrix m n ℝ) :
    frobInnerReal A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobInnerReal_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]; exact Finset.sum_comm
@[simp] theorem frobInnerReal_zero_left (B : Matrix m n ℝ) : frobInnerReal 0 B = 0 := by
  simp [frobInnerReal_def]
@[simp] theorem frobInnerReal_zero_right (A : Matrix m n ℝ) : frobInnerReal A 0 = 0 := by
  simp [frobInnerReal_def]
theorem frobInnerReal_comm (A B : Matrix m n ℝ) : frobInnerReal A B = frobInnerReal B A := by
  simp only [frobInnerReal_eq_sum, mul_comm]
/-- Decomposition of `Tr(Aᴴ B)` into real Frobenius pairings of real and imaginary parts. -/
theorem frobInner_eq_frobInnerReal_re_im (A B : Matrix m n ℂ) : frobInner A B =
    ((frobInnerReal (A.map Complex.re) (B.map Complex.re) +
      frobInnerReal (A.map Complex.im) (B.map Complex.im) : ℝ) : ℂ) +
    Complex.I * ((frobInnerReal (A.map Complex.re) (B.map Complex.im) -
      frobInnerReal (A.map Complex.im) (B.map Complex.re) : ℝ) : ℂ) := by
  rw [frobInner_eq_sum]; simp only [frobInnerReal_eq_sum, Matrix.map_apply]; apply Complex.ext
  · simp [Finset.sum_add_distrib]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.im_sum, Complex.star_def,
      Complex.conj_re, Complex.conj_im, neg_mul, ← sub_eq_add_neg, Finset.sum_sub_distrib]
/-- Real/imaginary Frobenius expansion of `traceInfidelity U U_target` for `2 × 2` gates (`E = 2`).
-/
theorem traceInfidelity_fin_two_eq_frobInnerReal (U U_target : Matrix (Fin 2) (Fin 2) ℂ) :
    traceInfidelity U U_target = 1 - (1 / 4 : ℝ) *
      ((frobInnerReal (U_target.map Complex.re) (U.map Complex.re) +
        frobInnerReal (U_target.map Complex.im) (U.map Complex.im)) ^ 2 +
      (frobInnerReal (U_target.map Complex.re) (U.map Complex.im) -
        frobInnerReal (U_target.map Complex.im) (U.map Complex.re)) ^ 2) := by
  rw [traceInfidelity_def, traceFidelity_def, ← star_frobInner U_target U,
    Complex.star_def, Complex.normSq_conj, frobInner_eq_frobInnerReal_re_im U_target U]
  have hnorm : ∀ x y : ℝ, Complex.normSq ((x : ℂ) + Complex.I * (y : ℂ)) = x ^ 2 + y ^ 2 := by
    intro x y; simp [Complex.normSq_apply, sq]
  rw [hnorm]; simp only [Fintype.card_fin, Nat.cast_ofNat]; ring
private lemma hasDerivAt_frobInnerReal_map {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U' : Matrix (Fin 2) (Fin 2) ℂ} {θ : ℝ} (hU : HasDerivAt U U' θ) (L : ℂ →L[ℝ] ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt (fun s ↦ frobInnerReal M ((U s).map L)) (frobInnerReal M (U'.map L)) θ := by
  have hentry := hasDerivAt_matrix_iff.mp hU; simp only [frobInnerReal_eq_sum, Matrix.map_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (L.hasFDerivAt.comp_hasDerivAt θ (hentry i j)).const_mul (M i j)
/-- Exact chain-rule derivative of two-level `traceInfidelity (U s) U_target` at `θ`. -/
theorem hasDerivAt_traceInfidelity_fin_two {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U' : Matrix (Fin 2) (Fin 2) ℂ} {θ : ℝ} (hU : HasDerivAt U U' θ)
    (U_target : Matrix (Fin 2) (Fin 2) ℂ) :
    let Ut_re := U_target.map Complex.re; let Ut_im := U_target.map Complex.im
    HasDerivAt (fun s ↦ traceInfidelity (U s) U_target)
      (-(1 / 2 : ℝ) * (frobInnerReal Ut_re ((U θ).map Complex.re) +
          frobInnerReal Ut_im ((U θ).map Complex.im)) *
        (frobInnerReal Ut_re (U'.map Complex.re) + frobInnerReal Ut_im (U'.map Complex.im)) -
      (1 / 2 : ℝ) * (frobInnerReal Ut_re ((U θ).map Complex.im) -
          frobInnerReal Ut_im ((U θ).map Complex.re)) *
        (frobInnerReal Ut_re (U'.map Complex.im) - frobInnerReal Ut_im (U'.map Complex.re))) θ := by
  dsimp only; have hfun : (fun s ↦ traceInfidelity (U s) U_target) = fun s ↦ 1 - (1 / 4 : ℝ) *
      ((frobInnerReal (U_target.map Complex.re) ((U s).map Complex.re) +
        frobInnerReal (U_target.map Complex.im) ((U s).map Complex.im)) ^ 2 +
      (frobInnerReal (U_target.map Complex.re) ((U s).map Complex.im) -
        frobInnerReal (U_target.map Complex.im) ((U s).map Complex.re)) ^ 2) :=
    funext fun s ↦ traceInfidelity_fin_two_eq_frobInnerReal (U s) U_target
  rw [hfun]
  have hA := (hasDerivAt_frobInnerReal_map hU Complex.reCLM (U_target.map Complex.re)).fun_add
    (hasDerivAt_frobInnerReal_map hU Complex.imCLM (U_target.map Complex.im))
  have hB := (hasDerivAt_frobInnerReal_map hU Complex.imCLM (U_target.map Complex.re)).fun_sub
    (hasDerivAt_frobInnerReal_map hU Complex.reCLM (U_target.map Complex.im))
  refine ((hasDerivAt_const θ (1 : ℝ)).sub
    (((hA.pow 2).fun_add (hB.pow 2)).const_mul (1 / 4 : ℝ))).congr_deriv ?_
  have hre : (⇑Complex.reCLM : ℂ → ℝ) = Complex.re := rfl
  have him : (⇑Complex.imCLM : ℂ → ℝ) = Complex.im := rfl; rw [hre, him]; ring
/-- Analytical derivative of `s ↦ traceInfidelity (rabiPropagator (s + i θ₂) T) U_target` at `θ₁`.
-/
theorem hasDerivAt_traceInfidelity_rabiPropagator_theta1 {θ₁ θ₂ : ℝ}
    (hΩ : (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) ≠ 0) (T : ℝ) (U_target : Matrix (Fin 2) (Fin 2) ℂ) :
    let Ut_re := U_target.map Complex.re; let Ut_im := U_target.map Complex.im
    let U_T := rabiPropagator ((θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)) T
    let dU_T := rabiSensitivityTheta1 θ₁ θ₂ T
    HasDerivAt
      (fun s : ℝ ↦ traceInfidelity (rabiPropagator ((s : ℂ) + Complex.I * (θ₂ : ℂ)) T) U_target)
      (-(1 / 2 : ℝ) * (frobInnerReal Ut_re (U_T.map Complex.re) +
          frobInnerReal Ut_im (U_T.map Complex.im)) *
        (frobInnerReal Ut_re (dU_T.map Complex.re) + frobInnerReal Ut_im (dU_T.map Complex.im)) -
      (1 / 2 : ℝ) * (frobInnerReal Ut_re (U_T.map Complex.im) -
          frobInnerReal Ut_im (U_T.map Complex.re)) *
        (frobInnerReal Ut_re (dU_T.map Complex.im) - frobInnerReal Ut_im (dU_T.map Complex.re)))
      θ₁ := hasDerivAt_traceInfidelity_fin_two (hasDerivAt_rabiPropagator_theta1 hΩ T) U_target
/-- Analytical derivative of `s ↦ traceInfidelity (rabiPropagator (θ₁ + i s) T) U_target` at `θ₂`.
-/
theorem hasDerivAt_traceInfidelity_rabiPropagator_theta2 {θ₁ θ₂ : ℝ}
    (hΩ : (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) ≠ 0) (T : ℝ) (U_target : Matrix (Fin 2) (Fin 2) ℂ) :
    let Ut_re := U_target.map Complex.re; let Ut_im := U_target.map Complex.im
    let U_T := rabiPropagator ((θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)) T
    let dU_T := rabiSensitivityTheta2 θ₁ θ₂ T
    HasDerivAt
      (fun s : ℝ ↦ traceInfidelity (rabiPropagator ((θ₁ : ℂ) + Complex.I * (s : ℂ)) T) U_target)
      (-(1 / 2 : ℝ) * (frobInnerReal Ut_re (U_T.map Complex.re) +
          frobInnerReal Ut_im (U_T.map Complex.im)) *
        (frobInnerReal Ut_re (dU_T.map Complex.re) + frobInnerReal Ut_im (dU_T.map Complex.im)) -
      (1 / 2 : ℝ) * (frobInnerReal Ut_re (U_T.map Complex.im) -
          frobInnerReal Ut_im (U_T.map Complex.re)) *
        (frobInnerReal Ut_re (dU_T.map Complex.im) - frobInnerReal Ut_im (dU_T.map Complex.re)))
      θ₂ := hasDerivAt_traceInfidelity_fin_two (hasDerivAt_rabiPropagator_theta2 hΩ T) U_target
end RealFrobeniusGradient

/-! ### 4. Tripartite two-qudit-plus-resonator CNOT3 model and exponential guard weights -/
section TripartiteCNOT3
/-- Essential level counts `![1, 2, 2]` on `Fin 3` (`0` = resonator, `1` = qudit 1, `2` = qudit 2).
-/
def tripartiteEssentialLevels : Fin 3 → ℕ := ![1, 2, 2]
/-- Definitional expansion of `tripartiteEssentialLevels`. -/
theorem tripartiteEssentialLevels_def : tripartiteEssentialLevels = ![1, 2, 2] := by rfl
@[simp, grind =] theorem tripartiteEssentialLevels_zero : tripartiteEssentialLevels 0 = 1 := by rfl
@[simp, grind =] theorem tripartiteEssentialLevels_one : tripartiteEssentialLevels 1 = 2 := by rfl
@[simp, grind =] theorem tripartiteEssentialLevels_two : tripartiteEssentialLevels 2 = 2 := by rfl
/-- Guard level counts `![9, 2, 2]` on `Fin 3` (`0` = resonator, `1` = qudit 1, `2` = qudit 2). -/
def tripartiteGuardLevels : Fin 3 → ℕ := ![9, 2, 2]
/-- Definitional expansion of `tripartiteGuardLevels`. -/
theorem tripartiteGuardLevels_def : tripartiteGuardLevels = ![9, 2, 2] := by rfl
@[simp, grind =] theorem tripartiteGuardLevels_zero : tripartiteGuardLevels 0 = 9 := by rfl
@[simp, grind =] theorem tripartiteGuardLevels_one : tripartiteGuardLevels 1 = 2 := by rfl
@[simp, grind =] theorem tripartiteGuardLevels_two : tripartiteGuardLevels 2 = 2 := by rfl
/-- Total truncated level counts `tripartiteEssentialLevels K + tripartiteGuardLevels K`. -/
def tripartiteLevels : Fin 3 → ℕ := fun K ↦ tripartiteEssentialLevels K + tripartiteGuardLevels K
/-- Definitional expansion of `tripartiteLevels`. -/
theorem tripartiteLevels_def (K : Fin 3) :
    tripartiteLevels K = tripartiteEssentialLevels K + tripartiteGuardLevels K := by rfl
@[simp, grind =] theorem tripartiteLevels_zero : tripartiteLevels 0 = 10 := by rfl
@[simp, grind =] theorem tripartiteLevels_one : tripartiteLevels 1 = 4 := by rfl
@[simp, grind =] theorem tripartiteLevels_two : tripartiteLevels 2 = 4 := by rfl
/-- Total Hilbert-space dimension `10 * 4 * 4 = 160` of the tripartite CNOT3 model. -/
theorem card_tripartiteBasis : Fintype.card (∀ K : Fin 3, Fin (tripartiteLevels K)) = 160 := by
  rw [card_quditBasis, Fin.prod_univ_three]; rfl
/-- Cardinality `1 * 2 * 2 = 4` of the tripartite essential product index type. -/
theorem card_tripartiteEssentialBasis :
    Fintype.card (∀ K : Fin 3, Fin (tripartiteEssentialLevels K)) = 4 := by
  rw [card_quditBasis, Fin.prod_univ_three]; rfl
private def essSubspaceEmbed (τ : ∀ K : Fin 3, Fin (tripartiteEssentialLevels K)) :
    ∀ K : Fin 3, Fin (tripartiteLevels K) :=
  fun K ↦ ⟨(τ K).val, Nat.lt_of_lt_of_le (τ K).isLt (Nat.le_add_right _ _)⟩
private lemma essSubspaceEmbed_injective : Function.Injective essSubspaceEmbed := by
  intro τ₁ τ₂ h; ext K; exact congr_arg (Fin.val : Fin (tripartiteLevels K) → ℕ) (congr_fun h K)
/-- Exactly `4` basis states of `∀ K : Fin 3, Fin (tripartiteLevels K)` lie in the essential
subspace `∀ K, (σ K).val < tripartiteEssentialLevels K`. -/
theorem card_tripartiteEssentialSubspace :
    (Finset.univ.filter (fun σ : ∀ K : Fin 3, Fin (tripartiteLevels K) ↦
      ∀ K, (σ K).val < tripartiteEssentialLevels K)).card = 4 := by
  have himg : Finset.univ.filter (fun σ : ∀ K : Fin 3, Fin (tripartiteLevels K) ↦
        ∀ K, (σ K).val < tripartiteEssentialLevels K) = Finset.univ.image essSubspaceEmbed := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨fun K ↦ ⟨(σ K).val, h K⟩, funext fun K ↦ Fin.ext rfl⟩,
      fun ⟨τ, hτ⟩ K ↦ hτ ▸ (τ K).isLt⟩
  rw [himg, Finset.card_image_of_injective _ essSubspaceEmbed_injective, Finset.card_univ,
    card_tripartiteEssentialBasis]
/-- Guard-subspace dimension `N_G = 156` in the 160-level tripartite space. -/
theorem card_tripartiteGuardSubspace :
    (Finset.univ.filter (fun σ : ∀ K : Fin 3, Fin (tripartiteLevels K) ↦
      ∃ K, tripartiteEssentialLevels K ≤ (σ K).val)).card = 156 := by
  have hcompl : Finset.univ.filter (fun σ : ∀ K : Fin 3, Fin (tripartiteLevels K) ↦
        ∃ K, tripartiteEssentialLevels K ≤ (σ K).val) =
      Finset.univ \ Finset.univ.filter (fun σ : ∀ K : Fin 3, Fin (tripartiteLevels K) ↦
        ∀ K, (σ K).val < tripartiteEssentialLevels K) := by ext σ; simp
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
    card_tripartiteBasis, card_tripartiteEssentialSubspace]
/-- Rotating-frame dispersive drift Hamiltonian (`ω = 0`) for the tripartite CNOT3 model. -/
def cnot3RotatingDriftHamiltonian (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    Matrix (∀ K, Fin (tripartiteLevels K)) (∀ K, Fin (tripartiteLevels K)) ℂ :=
  dispersiveDriftHamiltonian tripartiteLevels 0 ξ ξ_cross
/-- Definitional expansion of `cnot3RotatingDriftHamiltonian`. -/
theorem cnot3RotatingDriftHamiltonian_def (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    cnot3RotatingDriftHamiltonian ξ ξ_cross =
      dispersiveDriftHamiltonian tripartiteLevels 0 ξ ξ_cross := by rfl
/-- Exact diagonal eigenvalue representation of `cnot3RotatingDriftHamiltonian`. -/
theorem cnot3RotatingDriftHamiltonian_eq_diagonal (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    cnot3RotatingDriftHamiltonian ξ ξ_cross =
      Matrix.diagonal fun σ : ∀ K, Fin (tripartiteLevels K) ↦
        ((∑ K : Fin 3, (-(ξ K / 2) * (((σ K).val * ((σ K).val - 1) : ℕ) : ℝ) -
          ∑ p ∈ Finset.univ.filter (fun p ↦ K < p),
            ξ_cross p K * ((σ p).val : ℝ) * ((σ K).val : ℝ)) : ℝ) : ℂ) := by
  rw [cnot3RotatingDriftHamiltonian_def, dispersiveDriftHamiltonian_eq_diagonal]
  congr 1; ext σ; simp [sub_eq_add_neg]
/-- The rotating-frame CNOT3 dispersive drift Hamiltonian is Hermitian. -/
theorem cnot3RotatingDriftHamiltonian_isHermitian (ξ : Fin 3 → ℝ) (ξ_cross : Fin 3 → Fin 3 → ℝ) :
    (cnot3RotatingDriftHamiltonian ξ ξ_cross).IsHermitian :=
  dispersiveDriftHamiltonian_isHermitian tripartiteLevels 0 ξ ξ_cross
/-- Rotating-wave subsystem control Hamiltonian `H_{c,K} = p_K (a_K + a_Kᴴ) + i q_K (a_K - a_Kᴴ)`.
-/
def rotatingWaveControlHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (K : ι)
    (p_pulse q_pulse : ℝ) : Matrix (∀ r, Fin (n r)) (∀ r, Fin (n r)) ℂ :=
  (p_pulse : ℂ) • (subsystemLowering n K + (subsystemLowering n K)ᴴ) +
    (Complex.I * (q_pulse : ℂ)) • (subsystemLowering n K - (subsystemLowering n K)ᴴ)
/-- Definitional expansion of `rotatingWaveControlHamiltonian`. -/
theorem rotatingWaveControlHamiltonian_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
    (K : ι) (p_pulse q_pulse : ℝ) : rotatingWaveControlHamiltonian n K p_pulse q_pulse =
      (p_pulse : ℂ) • (subsystemLowering n K + (subsystemLowering n K)ᴴ) +
        (Complex.I * (q_pulse : ℂ)) • (subsystemLowering n K - (subsystemLowering n K)ᴴ) := by rfl
@[simp, grind =] theorem rotatingWaveControlHamiltonian_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (K : ι) (p_pulse q_pulse : ℝ) (σ τ : ∀ r, Fin (n r)) :
    rotatingWaveControlHamiltonian n K p_pulse q_pulse σ τ =
      (p_pulse : ℂ) * (subsystemLowering n K σ τ + (subsystemLowering n K)ᴴ σ τ) +
        (Complex.I * (q_pulse : ℂ)) *
          (subsystemLowering n K σ τ - (subsystemLowering n K)ᴴ σ τ) := by
  simp only [rotatingWaveControlHamiltonian_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
/-- Lowering/raising operator factorization `(p_K + i q_K) a_K + conj(p_K + i q_K) a_Kᴴ`. -/
theorem rotatingWaveControlHamiltonian_eq_lowering_raising {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (K : ι) (p_pulse q_pulse : ℝ) :
    rotatingWaveControlHamiltonian n K p_pulse q_pulse =
      ((p_pulse : ℂ) + Complex.I * (q_pulse : ℂ)) • subsystemLowering n K +
        star ((p_pulse : ℂ) + Complex.I * (q_pulse : ℂ)) • (subsystemLowering n K)ᴴ := by
  ext σ τ; simp only [rotatingWaveControlHamiltonian_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
/-- `rotatingWaveControlHamiltonian n K p_pulse q_pulse` is Hermitian for all real quadratures. -/
theorem rotatingWaveControlHamiltonian_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (K : ι) (p_pulse q_pulse : ℝ) :
    (rotatingWaveControlHamiltonian n K p_pulse q_pulse).IsHermitian := by
  rw [Matrix.IsHermitian, rotatingWaveControlHamiltonian_eq_lowering_raising,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, star_star, add_comm]
/-- Exponential subsystem guard-leakage weight `w_{G,K}` on subsystem `K : Fin 3`. -/
def tripartiteSubsystemGuardWeight (K : Fin 3) (i_K : Fin (tripartiteLevels K)) : ℝ :=
  if i_K.val < tripartiteEssentialLevels K then 0
  else (0.001 : ℝ) ^ (tripartiteLevels K - i_K.val - 1)
/-- Definitional expansion of `tripartiteSubsystemGuardWeight`. -/
theorem tripartiteSubsystemGuardWeight_def (K : Fin 3) (i_K : Fin (tripartiteLevels K)) :
    tripartiteSubsystemGuardWeight K i_K = if i_K.val < tripartiteEssentialLevels K then 0
      else (0.001 : ℝ) ^ (tripartiteLevels K - i_K.val - 1) := by rfl
/-- Composite guard-penalty weight `w_G = max{w_{G,1}, w_{G,2}, w_{G,R}} / 156` on `|i_R i_2 i_1⟩`.
-/
def tripartiteGuardWeight (σ : ∀ K : Fin 3, Fin (tripartiteLevels K)) : ℝ :=
  max (tripartiteSubsystemGuardWeight 1 (σ 1))
    (max (tripartiteSubsystemGuardWeight 2 (σ 2)) (tripartiteSubsystemGuardWeight 0 (σ 0))) / 156
/-- Definitional expansion of `tripartiteGuardWeight`. -/
theorem tripartiteGuardWeight_def (σ : ∀ K : Fin 3, Fin (tripartiteLevels K)) :
    tripartiteGuardWeight σ = max (tripartiteSubsystemGuardWeight 1 (σ 1))
      (max (tripartiteSubsystemGuardWeight 2 (σ 2))
        (tripartiteSubsystemGuardWeight 0 (σ 0))) / 156 := by rfl
/-- Diagonal guard-penalty weight matrix `W = diag(w_G)` on the 160-level tripartite space. -/
def tripartiteGuardMatrix :
    Matrix (∀ K, Fin (tripartiteLevels K)) (∀ K, Fin (tripartiteLevels K)) ℂ :=
  Matrix.diagonal fun σ ↦ (tripartiteGuardWeight σ : ℂ)
/-- Definitional expansion of `tripartiteGuardMatrix`. -/
theorem tripartiteGuardMatrix_def :
    tripartiteGuardMatrix = Matrix.diagonal fun σ ↦ (tripartiteGuardWeight σ : ℂ) := by rfl
@[simp, grind =] theorem tripartiteGuardMatrix_apply (σ τ : ∀ K, Fin (tripartiteLevels K)) :
    tripartiteGuardMatrix σ τ = if σ = τ then (tripartiteGuardWeight σ : ℂ) else 0 := by
  rw [tripartiteGuardMatrix_def, Matrix.diagonal_apply]
/-- Every subsystem guard weight `tripartiteSubsystemGuardWeight K i_K` is nonnegative. -/
theorem tripartiteSubsystemGuardWeight_nonneg (K : Fin 3) (i_K : Fin (tripartiteLevels K)) :
    0 ≤ tripartiteSubsystemGuardWeight K i_K := by
  rw [tripartiteSubsystemGuardWeight_def]; split_ifs <;> positivity
/-- Every tripartite guard weight `tripartiteGuardWeight σ` is nonnegative. -/
theorem tripartiteGuardWeight_nonneg (σ : ∀ K : Fin 3, Fin (tripartiteLevels K)) :
    0 ≤ tripartiteGuardWeight σ :=
  div_nonneg (le_max_of_le_left (tripartiteSubsystemGuardWeight_nonneg 1 (σ 1))) (by norm_num)
/-- `tripartiteGuardMatrix` is Hermitian. -/
theorem tripartiteGuardMatrix_isHermitian : tripartiteGuardMatrix.IsHermitian := by
  rw [tripartiteGuardMatrix_def]; ext σ τ; by_cases h : σ = τ <;> simp [h, Ne.symm]
/-- `tripartiteGuardMatrix` is positive semidefinite. -/
theorem tripartiteGuardMatrix_posSemidef : tripartiteGuardMatrix.PosSemidef := by
  rw [tripartiteGuardMatrix_def, Matrix.posSemidef_diagonal_iff]
  intro σ; exact_mod_cast tripartiteGuardWeight_nonneg σ
@[simp, grind =] theorem tripartiteSubsystemGuardWeight_eq_zero_iff (K : Fin 3)
    (i_K : Fin (tripartiteLevels K)) :
    tripartiteSubsystemGuardWeight K i_K = 0 ↔ i_K.val < tripartiteEssentialLevels K := by
  rw [tripartiteSubsystemGuardWeight_def]; split_ifs with h
  · simp [h]
  · have hpos : (0 : ℝ) < (0.001 : ℝ) ^ (tripartiteLevels K - i_K.val - 1) := by positivity
    exact ⟨fun hz ↦ absurd hz hpos.ne', fun hlt ↦ absurd hlt h⟩
/-- `tripartiteGuardWeight σ = 0` iff every subsystem index `σ K` lies in its essential levels. -/
@[simp, grind =] theorem tripartiteGuardWeight_eq_zero_iff
    (σ : ∀ K : Fin 3, Fin (tripartiteLevels K)) :
    tripartiteGuardWeight σ = 0 ↔ ∀ K : Fin 3, (σ K).val < tripartiteEssentialLevels K := by
  rw [tripartiteGuardWeight_def, div_eq_zero_iff]
  simp only [(by norm_num : (156 : ℝ) ≠ 0), or_false]
  have h0 := tripartiteSubsystemGuardWeight_nonneg 0 (σ 0)
  have h1 := tripartiteSubsystemGuardWeight_nonneg 1 (σ 1)
  have h2 := tripartiteSubsystemGuardWeight_nonneg 2 (σ 2); refine ⟨fun hm K ↦ ?_, fun h ↦ ?_⟩
  · have hm1 := (le_max_left _ _).trans hm.le; have hm20 := (le_max_right _ _).trans hm.le
    fin_cases K
    · exact (tripartiteSubsystemGuardWeight_eq_zero_iff 0 _).mp
        (le_antisymm ((le_max_right _ _).trans hm20) h0)
    · exact (tripartiteSubsystemGuardWeight_eq_zero_iff 1 _).mp (le_antisymm hm1 h1)
    · exact (tripartiteSubsystemGuardWeight_eq_zero_iff 2 _).mp
        (le_antisymm ((le_max_left _ _).trans hm20) h2)
  · simp [(tripartiteSubsystemGuardWeight_eq_zero_iff _ _).mpr (h _)]
/-- `tripartiteGuardMatrix *ᵥ v = 0` iff `v` vanishes on every guard basis state. -/
theorem tripartiteGuardMatrix_mulVec_eq_zero_iff
    (v : (∀ K : Fin 3, Fin (tripartiteLevels K)) → ℂ) : tripartiteGuardMatrix *ᵥ v = 0 ↔
      ∀ σ, (∃ K, tripartiteEssentialLevels K ≤ (σ K).val) → v σ = 0 := by
  rw [tripartiteGuardMatrix_def, funext_iff]
  simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero,
    tripartiteGuardWeight_eq_zero_iff]
  refine ⟨fun h σ ⟨K, hK⟩ ↦ (h σ).resolve_left fun hall ↦ Nat.not_lt.mpr hK (hall K), fun h σ ↦ ?_⟩
  by_cases hall : ∀ K : Fin 3, (σ K).val < tripartiteEssentialLevels K
  · exact Or.inl hall
  · push Not at hall; exact Or.inr (h σ hall)
/-- Benchmark tripartite state `|501⟩` (`i_R = 5`, `i_2 = 0`, `i_1 = 1`; `0`=R, `1`=Q1, `2`=Q2). -/
def tripartiteKet501 : ∀ K : Fin 3, Fin (tripartiteLevels K)
  | 0 => ⟨5, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩
/-- Definitional expansion of `tripartiteKet501`. -/
theorem tripartiteKet501_def (K : Fin 3) : tripartiteKet501 K =
    (match K with | 0 => ⟨5, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩) := by rfl
@[simp, grind =] theorem tripartiteKet501_zero : (tripartiteKet501 0).val = 5 := by rfl
@[simp, grind =] theorem tripartiteKet501_one : (tripartiteKet501 1).val = 1 := by rfl
@[simp, grind =] theorem tripartiteKet501_two : (tripartiteKet501 2).val = 0 := by rfl
/-- Benchmark tripartite state `|713⟩` (`i_R = 7`, `i_2 = 1`, `i_1 = 3`; `0`=R, `1`=Q1, `2`=Q2). -/
def tripartiteKet713 : ∀ K : Fin 3, Fin (tripartiteLevels K)
  | 0 => ⟨7, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨1, by decide⟩
/-- Definitional expansion of `tripartiteKet713`. -/
theorem tripartiteKet713_def (K : Fin 3) : tripartiteKet713 K =
    (match K with | 0 => ⟨7, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨1, by decide⟩) := by rfl
@[simp, grind =] theorem tripartiteKet713_zero : (tripartiteKet713 0).val = 7 := by rfl
@[simp, grind =] theorem tripartiteKet713_one : (tripartiteKet713 1).val = 3 := by rfl
@[simp, grind =] theorem tripartiteKet713_two : (tripartiteKet713 2).val = 1 := by rfl
/-- For `|501⟩`, `w_G = 0.001^4 / 156` (`w_{G,R} = 0.001^4`, `w_{G,1} = 0`, `w_{G,2} = 0`). -/
theorem tripartiteGuardWeight_ket501 :
    tripartiteGuardWeight tripartiteKet501 = (0.001 : ℝ) ^ 4 / 156 := by
  rw [tripartiteGuardWeight_def, tripartiteSubsystemGuardWeight_def,
    tripartiteSubsystemGuardWeight_def, tripartiteSubsystemGuardWeight_def]; norm_num
/-- For `|713⟩`, `w_G = 1 / 156` (`w_{G,R} = 0.001^2`, `w_{G,1} = 1`, `w_{G,2} = 0`). -/
theorem tripartiteGuardWeight_ket713 : tripartiteGuardWeight tripartiteKet713 = 1 / 156 := by
  rw [tripartiteGuardWeight_def, tripartiteSubsystemGuardWeight_def,
    tripartiteSubsystemGuardWeight_def, tripartiteSubsystemGuardWeight_def]; norm_num
/-- Embedding of `{|000⟩, |001⟩, |010⟩, |011⟩}` (ordered `|i_R i_2 i_1⟩`) into the 160-level
tripartite space (`0` = resonator, `1` = qudit 1, `2` = qudit 2). -/
def tripartiteCompEmbed (j : Fin 4) : ∀ K : Fin 3, Fin (tripartiteLevels K)
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨j.val % 2, by change j.val % 2 < 4; omega⟩
  | 2 => ⟨j.val / 2, by change j.val / 2 < 4; omega⟩
/-- Definitional expansion of `tripartiteCompEmbed`. -/
theorem tripartiteCompEmbed_def (j : Fin 4) (K : Fin 3) : tripartiteCompEmbed j K = match K with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨j.val % 2, by change j.val % 2 < 4; omega⟩
    | 2 => ⟨j.val / 2, by change j.val / 2 < 4; omega⟩ := by rfl
@[simp, grind =] theorem tripartiteCompEmbed_zero (j : Fin 4) :
    (tripartiteCompEmbed j 0).val = 0 := by rfl
@[simp, grind =] theorem tripartiteCompEmbed_one (j : Fin 4) :
    (tripartiteCompEmbed j 1).val = j.val % 2 := by rfl
@[simp, grind =] theorem tripartiteCompEmbed_two (j : Fin 4) :
    (tripartiteCompEmbed j 2).val = j.val / 2 := by rfl
/-- `tripartiteCompEmbed` is injective on `Fin 4`. -/
theorem tripartiteCompEmbed_injective : Function.Injective tripartiteCompEmbed := fun i j h ↦ by
  have h1 : i.val % 2 = j.val % 2 := congr_arg Fin.val (congr_fun h 1)
  have h2 : i.val / 2 = j.val / 2 := congr_arg Fin.val (congr_fun h 2); exact Fin.ext (by omega)
/-- Every computational-basis state `tripartiteCompEmbed j` lies in the essential levels. -/
theorem tripartiteCompEmbed_lt_essential (j : Fin 4) (K : Fin 3) :
    (tripartiteCompEmbed j K).val < tripartiteEssentialLevels K := by
  fin_cases j <;> fin_cases K <;> decide
/-- Initial `160 × 4` computational-basis matrix `U₀` with columns `|000⟩, |001⟩, |010⟩, |011⟩`. -/
def cnot3InitialBasis : Matrix (∀ K, Fin (tripartiteLevels K)) (Fin 4) ℂ :=
  Matrix.of fun σ j ↦ if σ = tripartiteCompEmbed j then 1 else 0
/-- Definitional expansion of `cnot3InitialBasis`. -/
theorem cnot3InitialBasis_def : cnot3InitialBasis =
    Matrix.of fun σ j ↦ if σ = tripartiteCompEmbed j then 1 else 0 := by rfl
@[simp, grind =] theorem cnot3InitialBasis_apply (σ : ∀ K, Fin (tripartiteLevels K)) (j : Fin 4) :
    cnot3InitialBasis σ j = if σ = tripartiteCompEmbed j then 1 else 0 := by rfl
/-- Target `160 × 4` CNOT3 gate matrix `U_target` with columns `|000⟩, |001⟩, |011⟩, |010⟩`. -/
def cnot3TargetGate : Matrix (∀ K, Fin (tripartiteLevels K)) (Fin 4) ℂ :=
  Matrix.of fun σ j ↦ if σ = tripartiteCompEmbed (Equiv.swap 2 3 j) then 1 else 0
/-- Definitional expansion of `cnot3TargetGate`. -/
theorem cnot3TargetGate_def : cnot3TargetGate =
    Matrix.of fun σ j ↦ if σ = tripartiteCompEmbed (Equiv.swap 2 3 j) then 1 else 0 := by rfl
@[simp, grind =] theorem cnot3TargetGate_apply (σ : ∀ K, Fin (tripartiteLevels K)) (j : Fin 4) :
    cnot3TargetGate σ j = if σ = tripartiteCompEmbed (Equiv.swap 2 3 j) then 1 else 0 := by rfl
private lemma basisEmbed_conjTranspose_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] {f : κ → ι} (hf : Function.Injective f) :
    (Matrix.of fun σ j ↦ if σ = f j then (1 : ℂ) else 0)ᴴ *
      (Matrix.of fun σ j ↦ if σ = f j then (1 : ℂ) else 0) = 1 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single (f i)]; · simp [hf.eq_iff]
  · intro σ _ hσ; simp [hσ]
  · intro habs; exact absurd (Finset.mem_univ (f i)) habs
private lemma guardMatrix_mul_basisEmbed {f : Fin 4 → ∀ K, Fin (tripartiteLevels K)}
    (hf : ∀ j K, (f j K).val < tripartiteEssentialLevels K) :
    tripartiteGuardMatrix * Matrix.of (fun σ j ↦ if σ = f j then (1 : ℂ) else 0) = 0 := by
  rw [tripartiteGuardMatrix_def]; ext σ j
  simp only [Matrix.diagonal_mul, Matrix.of_apply, Matrix.zero_apply]; split_ifs with h
  · subst h; simp [(tripartiteGuardWeight_eq_zero_iff _).mpr (hf j)]
  · simp
/-- `cnot3InitialBasis` has orthonormal columns (`U₀ᴴ U₀ = I₄`). -/
@[simp] theorem cnot3InitialBasis_conjTranspose_mul_self :
    cnot3InitialBasisᴴ * cnot3InitialBasis = 1 :=
  basisEmbed_conjTranspose_mul_self tripartiteCompEmbed_injective
/-- `cnot3TargetGate` has orthonormal columns (`U_targetᴴ U_target = I₄`). -/
@[simp] theorem cnot3TargetGate_conjTranspose_mul_self : cnot3TargetGateᴴ * cnot3TargetGate = 1 :=
  basisEmbed_conjTranspose_mul_self (tripartiteCompEmbed_injective.comp (Equiv.injective _))
/-- `cnot3InitialBasis` lies in the kernel of `tripartiteGuardMatrix` (`W U₀ = 0`). -/
@[simp] theorem tripartiteGuardMatrix_mul_cnot3InitialBasis :
    tripartiteGuardMatrix * cnot3InitialBasis = 0 :=
  guardMatrix_mul_basisEmbed tripartiteCompEmbed_lt_essential
/-- `cnot3TargetGate` lies in the kernel of `tripartiteGuardMatrix` (`W U_target = 0`). -/
@[simp] theorem tripartiteGuardMatrix_mul_cnot3TargetGate :
    tripartiteGuardMatrix * cnot3TargetGate = 0 :=
  guardMatrix_mul_basisEmbed fun j ↦ tripartiteCompEmbed_lt_essential (Equiv.swap 2 3 j)
end TripartiteCNOT3

end Papers.arxiv_2505_09857
