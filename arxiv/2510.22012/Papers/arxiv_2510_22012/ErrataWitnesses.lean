module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Boldeanu, Mircea Neagu, "Lagrange
   and Hamilton geometries applied to a dynamical sistem governing COVID-19 disease",
   arXiv:2510.22012, https://arxiv.org/abs/2510.22012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22012.JacobiAndHamilton
public import Papers.arxiv_2510_22012.LagrangeGeometry

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Cross-Bundle Duality, Intended-Domain Non-Vacuity, and Errata Witnesses

Establishes the matrix-level Hamiltonian--Lagrangian duality bridges between
`LagrangeGeometry` and `JacobiAndHamilton`, verifies joint non-vacuity of all main results on
strictly positive epidemiologically admissible COVID-19 parameters and compartment states, and
proves compiling intended-domain counterexamples for every statement discrepancy documented in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2510_22012.prop6_hamiltonianDTorsion_eq_neg_two_smul_lagrangeDTorsionMatrix`,
  `Papers.arxiv_2510_22012.covidJacobian_eq_half_hamiltonConn_sub_covidLagrangeConn`:
  Direct matrix-level bridges linking the explicit Lagrangian and Hamiltonian structures.
- `Papers.arxiv_2510_22012.partialDeriv_covidLagrangeConn_zero_five_five`:
  Exact derivative `∂N¹₆ / ∂R = B S / N³` on `{x | totalPop x ≠ 0}`.
- `Papers.arxiv_2510_22012.intended_domain_nonvacuity`:
  Joint non-degeneracy and non-vacuity witness on `(sampleCovidRates, sampleState, sampleDFE)`.
- `Papers.arxiv_2510_22012.erratum_semispray_factor_half`,
  `Papers.arxiv_2510_22012.erratum_jacobian_six_signs`,
  `Papers.arxiv_2510_22012.erratum_prop1_lagrangeConn_three_signs`,
  `Papers.arxiv_2510_22012.erratum_prop2_dTorsion_index_and_sign`,
  `Papers.arxiv_2510_22012.erratum_prop3_yangMills_missing_N23`,
  `Papers.arxiv_2510_22012.erratum_kcc_deviation_matrix_formula`,
  `Papers.arxiv_2510_22012.erratum_prop5_hamiltonConn_four_signs`:
  Compiling intended-domain counterexamples corresponding to `README.md#formalization-notes`.

## Source correspondence

- `COVID_v2.tex` (`arXiv:2510.22012v1`, where `proposition` and
  `remark` share the `theorem` counter so Remark 4 at L346 precedes Propositions 5 and 6):
  - Section 2, L141: `erratum_semispray_factor_half`.
  - Section 2, L168, L171, L181, L184, L187, L197: `erratum_jacobian_six_signs`.
  - Section 2, Proposition 1 (L239, L251, L263): `erratum_prop1_lagrangeConn_three_signs`.
  - Section 2, Proposition 2 (L278, L288, L296): `erratum_prop2_dTorsion_index_and_sign`.
  - Section 2, Proposition 3 (L308–311) & Section 4 (L467–470):
    `erratum_prop3_yangMills_missing_N23`.
  - Section 2, KCC deviation curvature (L320): `erratum_kcc_deviation_matrix_formula`.
  - Section 3, Proposition 5 (L404, L417, L420, L432): `erratum_prop5_hamiltonConn_four_signs`.
  - Section 3, Proposition 6 (L458):
    `prop6_hamiltonianDTorsion_eq_neg_two_smul_lagrangeDTorsionMatrix`.
-/

public section

open Matrix Set PaperLib
open scoped ContDiff Topology

namespace Papers.arxiv_2510_22012

/-! ### 1. Matrix-Level Lagrangian--Hamiltonian Duality Bridges -/

/-- **Matrix-Level Hamiltonian--Lagrangian `d`-Torsion Bridge.** At every state `x` with
`totalPop x ≠ 0`, each Hamiltonian Cartan `d`-torsion matrix equals `-2` times the skew-symmetric
Lagrangian Cartan `d`-torsion matrix `covidLagrangeDTorsionMatrix p x k`. -/
theorem prop6_hamiltonianDTorsion_eq_neg_two_smul_lagrangeDTorsionMatrix (p : CovidRates)
    {x : EuclideanSpace ℝ (Fin 6)} (hN : totalPop x ≠ 0) (q : EuclideanSpace ℝ (Fin 6))
    (k : Fin 6) :
    LagrangeHamilton.hamiltonianDTorsion
        (LagrangeHamilton.hamiltonianNonlinearConn
          (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField p))) x q k =
      (-2 : ℝ) • covidLagrangeDTorsionMatrix p x k := by
  ext i j
  rw [prop6_hamiltonianDTorsion_eq_neg_two_mul_lagrangianDTorsion p hN q k i j,
    Matrix.smul_apply, smul_eq_mul, covidLagrangeDTorsionMatrix_apply]

/-- Decomposition `J = (1 / 2) N_H - N_L` expressing the explicit COVID-19 Jacobian matrix in terms
of the explicit Hamiltonian and Lagrangian nonlinear connection matrices. -/
theorem covidJacobian_eq_half_hamiltonConn_sub_covidLagrangeConn (p : CovidRates)
    (x : EuclideanSpace ℝ (Fin 6)) :
    covidJacobian p x = (1 / 2 : ℝ) • covidHamiltonConn p x - covidLagrangeConn p x := by
  rw [covidHamiltonConn_eq_add_transpose, covidLagrangeConn_eq_neg_half_skew]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

/-! ### 2. Exact Derivative of `N¹₆` with Respect to `R` and Non-Vacuity Witness -/

private noncomputable def coordCLM (i : Fin 6) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def totalPopCLM : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  ∑ i : Fin 6, coordCLM i

private theorem totalPopCLM_apply (x : EuclideanSpace ℝ (Fin 6)) :
    totalPopCLM x = totalPop x := by
  simp [totalPopCLM, coordCLM, totalPop_apply]

private noncomputable def infectionForceCLM (p : CovidRates) : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  p.betaS • coordCLM 2 + p.betaA • coordCLM 3 + p.betaH • coordCLM 4

private theorem infectionForceCLM_apply (p : CovidRates) (x : EuclideanSpace ℝ (Fin 6)) :
    infectionForceCLM p x = infectionForce p x := by
  simp [infectionForceCLM, coordCLM, infectionForce_apply]

/-- Exact partial derivative `∂N¹₆ / ∂R = B(x) S / N(x)³` of the `(0, 5)` entry of
`covidLagrangeConn p` with respect to the recovered compartment `x 5 = R`. -/
theorem partialDeriv_covidLagrangeConn_zero_five_five (p : CovidRates)
    {x : EuclideanSpace ℝ (Fin 6)} (hN : totalPop x ≠ 0) :
    FinslerGeometry.partialDeriv (fun z ↦ covidLagrangeConn p z 0 5) x 5 =
      infectionForce p x * x 0 / totalPop x ^ 3 := by
  have hfun : (fun z ↦ covidLagrangeConn p z 0 5) =
      fun z ↦ -(1 / 2 : ℝ) * (infectionForce p z * (totalPop z ^ 2)⁻¹ * z 0) := by
    ext z
    simp only [covidLagrangeConn_apply, div_eq_mul_inv]
  have hB : HasFDerivAt (infectionForce p) (infectionForceCLM p) x := by
    rw [show infectionForce p = fun z ↦ infectionForceCLM p z from
      funext fun z ↦ (infectionForceCLM_apply p z).symm]
    exact (infectionForceCLM p).hasFDerivAt
  have hN' : HasFDerivAt totalPop totalPopCLM x := by
    rw [show totalPop = fun z ↦ totalPopCLM z from funext fun z ↦ (totalPopCLM_apply z).symm]
    exact totalPopCLM.hasFDerivAt
  have hNsq : HasFDerivAt (fun z ↦ totalPop z ^ 2)
      (((2 : ℕ) • totalPop x ^ (2 - 1)) • totalPopCLM) x :=
    hN'.pow 2
  have hNsq_ne : totalPop x ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hinv : HasFDerivAt (fun z ↦ (totalPop z ^ 2)⁻¹)
      (-((totalPop x ^ 2) ^ 2)⁻¹ • (((2 : ℕ) • totalPop x ^ (2 - 1)) • totalPopCLM)) x := by
    simpa only [Function.comp_def] using (hasDerivAt_inv hNsq_ne).comp_hasFDerivAt x hNsq
  have hS : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 0) (coordCLM 0) x :=
    (coordCLM 0).hasFDerivAt
  have hd := ((hB.fun_mul hinv).fun_mul hS).const_mul (-(1 / 2 : ℝ))
  rw [hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
  have hB5 : infectionForceCLM p (EuclideanSpace.single 5 (1 : ℝ)) = 0 := by
    simp [infectionForceCLM, coordCLM, EuclideanSpace.single]
  have hN5 : totalPopCLM (EuclideanSpace.single 5 (1 : ℝ)) = 1 := by
    rw [totalPopCLM_apply, totalPop_apply]
    simp [EuclideanSpace.single]
  have hS5 : coordCLM 0 (EuclideanSpace.single 5 (1 : ℝ)) = 0 := by
    simp [coordCLM, EuclideanSpace.single]
  simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hB5, hN5, hS5]
  field_simp [hN]
  ring

private theorem infectionForce_sample :
    infectionForce sampleCovidRates sampleState = 21 / 8 := by
  simp only [infectionForce_apply, sampleCovidRates_betaS, sampleCovidRates_betaA,
    sampleCovidRates_betaH, sampleState_apply, Matrix.cons_val]
  norm_num

private theorem sampleState_zero : sampleState 0 = 10 := by
  simp [sampleState_apply]

private theorem partialDeriv_sample_zero_five_five :
    FinslerGeometry.partialDeriv (fun z ↦ covidLagrangeConn sampleCovidRates z 0 5)
        sampleState 5 = 21 / 6400 := by
  rw [partialDeriv_covidLagrangeConn_zero_five_five sampleCovidRates totalPop_sampleState_ne_zero,
    infectionForce_sample, sampleState_zero, totalPop_sampleState]
  norm_num

/-- **Intended-Domain Joint Non-Vacuity.** On the strictly positive epidemiologically admissible
rates `sampleCovidRates` and strictly positive compartment state `sampleState` (together with the
positive-population disease-free equilibrium `sampleDFE`), all geometric objects are simultaneously
well-defined and non-degenerate: `N ≠ 0`, `N_H ≠ 0`, `EYM > 0`, `R_5 ≠ 0`, `R_H,5 ≠ 0`, and the
disease-free equilibrium `sampleDFE` is provably Jacobi unstable. -/
theorem intended_domain_nonvacuity :
    IsEpidemiological sampleCovidRates ∧
      (∀ i : Fin 6, 0 < sampleState i) ∧
      totalPop sampleState ≠ 0 ∧
      covidLagrangeConn sampleCovidRates sampleState ≠ 0 ∧
      covidHamiltonConn sampleCovidRates sampleState ≠ 0 ∧
      0 < LagrangeHamilton.yangMillsEnergy
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates))))
        sampleState 0 ∧
      covidLagrangeDTorsionMatrix sampleCovidRates sampleState 5 ≠ 0 ∧
      LagrangeHamilton.hamiltonianDTorsion
        (LagrangeHamilton.hamiltonianNonlinearConn
          (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField sampleCovidRates)))
        sampleState 0 5 ≠ 0 ∧
      (totalPop sampleDFE ≠ 0 ∧ covidVectorField sampleCovidRates sampleDFE = 0 ∧
        ¬ LagrangeHamilton.IsJacobiStableAt
          (LagrangeHamilton.kccDeviationMatrix
            (LagrangeHamilton.lagrangianSemispray
              (LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates)))
            (LagrangeHamilton.lagrangianNonlinearConn
              (LagrangeHamilton.lagrangianSemispray
                (LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates)))))
          sampleDFE 0) := by
  have hEpi := isEpidemiological_sampleCovidRates
  have hN := totalPop_sampleState_ne_zero
  have hNL : covidLagrangeConn sampleCovidRates sampleState ≠ 0 := by
    intro h0
    have h45 := congrFun (congrFun h0 4) 5
    simp only [covidLagrangeConn_apply, Matrix.zero_apply, sampleCovidRates_gammaH] at h45
    norm_num at h45
  have hR5 : covidLagrangeDTorsionMatrix sampleCovidRates sampleState 5 ≠ 0 := by
    intro h0
    have h05 := congrFun (congrFun h0 0) 5
    rw [prop2_lagrangianDTorsion_eq_partialDeriv sampleCovidRates hN 5, Matrix.of_apply,
      partialDeriv_sample_zero_five_five, Matrix.zero_apply] at h05
    norm_num at h05
  have hHR5 : LagrangeHamilton.hamiltonianDTorsion
      (LagrangeHamilton.hamiltonianNonlinearConn
        (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField sampleCovidRates)))
      sampleState 0 5 ≠ 0 := by
    rw [prop6_hamiltonianDTorsion_eq_neg_two_smul_lagrangeDTorsionMatrix sampleCovidRates hN 0 5]
    intro h0
    have h05 := congrFun (congrFun h0 0) 5
    rw [Matrix.smul_apply, smul_eq_mul,
      prop2_lagrangianDTorsion_eq_partialDeriv sampleCovidRates hN 5, Matrix.of_apply,
      partialDeriv_sample_zero_five_five, Matrix.zero_apply] at h05
    norm_num at h05
  refine ⟨hEpi, sampleState_pos, hN, hNL,
    covidHamiltonConn_ne_zero_of_isEpidemiological hEpi sampleState,
    covidYangMillsEnergy_pos_of_isEpidemiological hEpi hN 0, hR5, hHR5,
    totalPop_sampleDFE_ne_zero, covidVectorField_sampleDFE sampleCovidRates,
    not_isJacobiStableAt_diseaseFree sampleCovidRates totalPop_sampleDFE_ne_zero
      (by simp [sampleDFE_apply]) (by simp [sampleDFE_apply])
      (by simp [sampleDFE_apply]) (by simp [sampleDFE_apply])⟩

/-! ### 3. Compiling Counterexamples (`README.md#formalization-notes`) -/

/-- **Semispray Coefficient Counterexample (`1/2` vs `1/4`).** On `sampleCovidRates` and
`sampleState` with zero velocity, `(1 / 2) * (∑ j, ∂²L/(∂xʲ ∂y⁰) yʲ - ∂L/∂x⁰)` equals twice the
true nonzero semispray component `G⁰`, hence strictly disagrees with `lagrangianSemispray`. -/
theorem erratum_semispray_factor_half :
    let L := LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates)
    (1 / 2 : ℝ) *
        (∑ j : Fin 6,
          LagrangeHamilton.mixedPartial L sampleState 0 j 0 * (0 : EuclideanSpace ℝ (Fin 6)) j -
          LagrangeHamilton.posPartial L sampleState 0 0) ≠
      LagrangeHamilton.lagrangianSemispray L sampleState 0 0 := by
  intro L hEq
  have htwice : (1 / 2 : ℝ) *
      (∑ j : Fin 6,
        LagrangeHamilton.mixedPartial L sampleState 0 j 0 * (0 : EuclideanSpace ℝ (Fin 6)) j -
        LagrangeHamilton.posPartial L sampleState 0 0) =
      2 * LagrangeHamilton.lagrangianSemispray L sampleState 0 0 := by
    rw [LagrangeHamilton.lagrangianSemispray_apply]
    ring
  have hzero : LagrangeHamilton.lagrangianSemispray L sampleState 0 0 = 0 := by linarith
  rw [covidSemispray_eq sampleCovidRates totalPop_sampleState_ne_zero 0 0] at hzero
  simp only [Fin.sum_univ_six, PiLp.zero_apply, mul_zero, add_zero, zero_add,
    covidJacobian_apply, covidVectorField_zero, covidVectorField_one, covidVectorField_two,
    covidVectorField_three, covidVectorField_four, covidVectorField_five,
    infectionForce_sample, totalPop_sampleState, sampleState_apply, sampleCovidRates_sigma,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hzero
  norm_num at hzero

/-- **Jacobian Sign Counterexample (Rows 1 and 2).** On `sampleCovidRates` and `sampleState`,
all six entries `J₁₁, J₁₂, J₁₆, J₂₁, J₂₂, J₂₆` of the actual Fréchet Jacobian strictly disagree
with the formulas that invert the sign of `(B / N²) * S`. -/
theorem erratum_jacobian_six_signs :
    let J := FinslerGeometry.jacobianMatrix (covidVectorField sampleCovidRates) sampleState
    let B := infectionForce sampleCovidRates sampleState
    let N := totalPop sampleState
    let S := sampleState 0
    J 0 0 ≠ -(B / N ^ 2) * S - B / N ∧
      J 0 1 ≠ -(B / N ^ 2) * S ∧
      J 0 5 ≠ -(B / N ^ 2) * S ∧
      J 1 0 ≠ B / N ^ 2 * S + B / N ∧
      J 1 1 ≠ B / N ^ 2 * S - sampleCovidRates.sigma ∧
      J 1 5 ≠ B / N ^ 2 * S := by
  dsimp only
  rw [jacobianMatrix_covidVectorField sampleCovidRates totalPop_sampleState_ne_zero]
  simp only [covidJacobian_apply, infectionForce_sample, totalPop_sampleState, sampleState_zero,
    sampleCovidRates_sigma]
  norm_num

/-- **Lagrangian Nonlinear Connection Sign Counterexample (`N¹₂, N¹₆, N²₆`).** On
`sampleCovidRates` and `sampleState`, the canonical Lagrangian nonlinear connection strictly
disagrees with the formulas that invert the `(B / N²) * S` signs in `N¹₂`, `N¹₆`, and `N²₆`. -/
theorem erratum_prop1_lagrangeConn_three_signs :
    let NL := LagrangeHamilton.lagrangianNonlinearConn
      (LagrangeHamilton.lagrangianSemispray
        (LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates)))
      sampleState 0
    let B := infectionForce sampleCovidRates sampleState
    let N := totalPop sampleState
    let S := sampleState 0
    NL 0 1 ≠ B / N ^ 2 * S + (1 / 2 : ℝ) * (B / N) ∧
      NL 0 5 ≠ (1 / 2 : ℝ) * (B / N ^ 2 * S) ∧
      NL 1 5 ≠ -(1 / 2 : ℝ) * (B / N ^ 2 * S) := by
  dsimp only
  rw [prop1_lagrangianNonlinearConn sampleCovidRates totalPop_sampleState_ne_zero 0]
  simp only [covidLagrangeConn_apply, infectionForce_sample, totalPop_sampleState,
    sampleState_zero]
  norm_num

/-- **Lagrangian Cartan `d`-Torsion Index and Sign Counterexample.** On `sampleCovidRates` and
`sampleState` at `k = 5`:
1. The matrix `M₅(i, j) = Rⁱ_{j,5}` with `(i, j)` varying is not skew-symmetric
   (`M₅(5, 0) ≠ -M₅(0, 5)`) and does not equal `∂N/∂x⁵` (`M₅(0, 5) = 0 ≠ ∂N¹₆/∂R`).
2. The contravariant-slice skew-symmetric matrix `(R⁵_{i,j})_{i,j}` equals `-∂N/∂x⁵` rather than
   `+∂N/∂x⁵` (`R⁵_{0,5} ≠ ∂N¹₆/∂R`). -/
theorem erratum_prop2_dTorsion_index_and_sign :
    let N_X := LagrangeHamilton.lagrangianNonlinearConn
      (LagrangeHamilton.lagrangianSemispray
        (LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates)))
    let dN05 := FinslerGeometry.partialDeriv (fun z ↦ covidLagrangeConn sampleCovidRates z 0 5)
      sampleState 5
    LagrangeHamilton.lagrangianDTorsion N_X sampleState 0 5 0 5 ≠
        -LagrangeHamilton.lagrangianDTorsion N_X sampleState 0 0 5 5 ∧
      LagrangeHamilton.lagrangianDTorsion N_X sampleState 0 0 5 5 ≠ dN05 ∧
      LagrangeHamilton.lagrangianDTorsion N_X sampleState 0 5 0 5 ≠ dN05 := by
  have hN := totalPop_sampleState_ne_zero
  have h055 : LagrangeHamilton.lagrangianDTorsion
      (LagrangeHamilton.lagrangianNonlinearConn
        (LagrangeHamilton.lagrangianSemispray
          (LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates))))
      sampleState 0 0 5 5 = 0 :=
    LagrangeHamilton.lagrangianDTorsion_self _ _ _ 0 5
  have h505 : LagrangeHamilton.lagrangianDTorsion
      (LagrangeHamilton.lagrangianNonlinearConn
        (LagrangeHamilton.lagrangianSemispray
          (LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates))))
      sampleState 0 5 0 5 = -(21 / 6400 : ℝ) := by
    rw [prop2_lagrangianDTorsion_cyclic sampleCovidRates hN 0 5 0 5,
      partialDeriv_sample_zero_five_five]
  dsimp only
  rw [h055, h505, partialDeriv_sample_zero_five_five]
  norm_num

/-- **Yang--Mills Energy Missing `(N²₃)²` Counterexample.** On `sampleCovidRates` and `sampleState`,
`N²₃ = covidLagrangeConn sampleCovidRates sampleState 1 2` is nonzero (`-27 / 640`), so the true
Lagrangian Yang--Mills energy strictly exceeds the 12-term sum omitting `(N²₃)²`. -/
theorem erratum_prop3_yangMills_missing_N23 :
    let NL := covidLagrangeConn sampleCovidRates sampleState
    let sum12 :=
      NL 0 1 ^ 2 + NL 0 2 ^ 2 + NL 0 3 ^ 2 + NL 0 4 ^ 2 + NL 0 5 ^ 2 +
        NL 1 3 ^ 2 + NL 1 4 ^ 2 + NL 1 5 ^ 2 +
        NL 2 4 ^ 2 + NL 2 5 ^ 2 + NL 3 5 ^ 2 + NL 4 5 ^ 2
    NL 1 2 ≠ 0 ∧
      sum12 < LagrangeHamilton.yangMillsEnergy
        (LagrangeHamilton.lagrangianNonlinearConn
          (LagrangeHamilton.lagrangianSemispray
            (LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates))))
        sampleState 0 := by
  have hN := totalPop_sampleState_ne_zero
  have h12 : covidLagrangeConn sampleCovidRates sampleState 1 2 = -(27 / 640 : ℝ) := by
    simp only [covidLagrangeConn_apply, infectionForce_sample, totalPop_sampleState,
      sampleState_zero, sampleCovidRates_betaS, sampleCovidRates_asympFrac,
      sampleCovidRates_sigma]
    norm_num
  dsimp only
  refine ⟨by rw [h12]; norm_num, ?_⟩
  rw [prop3_yangMillsEnergy sampleCovidRates hN 0]
  have hsq : 0 < covidLagrangeConn sampleCovidRates sampleState 1 2 ^ 2 := by
    rw [h12]; norm_num
  linarith

/-- **KCC Deviation Curvature Formula Counterexample.** For the matrix
`P_lit(x, y) := (∑ k, ∂_k N(x) yᵏ) + (δE/δx)`:
1. At `(sampleDFE, 0)`, `P_lit` equals `-P_KCC` with strictly negative trace, whereas `P_KCC` has
   strictly positive trace, so `P_lit sampleDFE 0 ≠ P_KCC sampleDFE 0`.
2. At `(sampleState, e₅)`, `(P_lit + P_KCC) 0 5 = 21 / 6400 ≠ 0`, so `P_lit` does not even equal
   `-P_KCC` in general. -/
theorem erratum_kcc_deviation_matrix_formula :
    let G := LagrangeHamilton.lagrangianSemispray
      (LagrangeHamilton.leastSquaresLagrangian (covidVectorField sampleCovidRates))
    let N_X := LagrangeHamilton.lagrangianNonlinearConn G
    let P_KCC := LagrangeHamilton.kccDeviationMatrix G N_X
    let E_mat := LagrangeHamilton.kccHorizDerivMatrix N_X (LagrangeHamilton.kccFirstInvariant G N_X)
    let P_lit : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ :=
      fun x y ↦ Matrix.of fun i j ↦
        ∑ k : Fin 6,
          FinslerGeometry.partialDeriv (fun z ↦ covidLagrangeConn sampleCovidRates z i j) x k *
            y k +
          E_mat x y i j
    P_lit sampleDFE 0 ≠ P_KCC sampleDFE 0 ∧
      P_lit sampleState (EuclideanSpace.single 5 (1 : ℝ)) ≠
        -P_KCC sampleState (EuclideanSpace.single 5 (1 : ℝ)) := by
  intro G N_X P_KCC E_mat P_lit
  have hDFE := totalPop_sampleDFE_ne_zero
  have hSt := totalPop_sampleState_ne_zero
  constructor
  · intro hEq
    have htrEq : Matrix.trace (P_lit sampleDFE 0) = Matrix.trace (P_KCC sampleDFE 0) :=
      congrArg Matrix.trace hEq
    have hlit : P_lit sampleDFE 0 = -P_KCC sampleDFE 0 := by
      ext i j
      simp only [P_lit, Matrix.of_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add, Matrix.neg_apply]
      have hkcc := covidKccDeviationMatrix_eq sampleCovidRates hDFE 0 i j
      simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub] at hkcc
      change E_mat sampleDFE 0 i j = -P_KCC sampleDFE 0 i j
      linarith
    rw [hlit, Matrix.trace_neg] at htrEq
    have htr0 : Matrix.trace (P_KCC sampleDFE 0) = 0 := by linarith
    have htrPos : 0 < Matrix.trace (P_KCC sampleDFE 0) := by
      rw [trace_covidKccDeviationMatrix_diseaseFree sampleCovidRates hDFE
        (by simp [sampleDFE_apply]) (by simp [sampleDFE_apply])
        (by simp [sampleDFE_apply]) (by simp [sampleDFE_apply])]
      have hterm : 0 < covidHamiltonConn sampleCovidRates sampleDFE 3 3 ^ 2 := by
        simp only [covidHamiltonConn_apply, sampleCovidRates_gammaA]
        norm_num
      have hinner : covidHamiltonConn sampleCovidRates sampleDFE 3 3 ^ 2 ≤
          ∑ j : Fin 6, covidHamiltonConn sampleCovidRates sampleDFE 3 j ^ 2 :=
        Finset.single_le_sum
          (f := fun j : Fin 6 ↦ covidHamiltonConn sampleCovidRates sampleDFE 3 j ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (3 : Fin 6))
      have houter : (∑ j : Fin 6, covidHamiltonConn sampleCovidRates sampleDFE 3 j ^ 2) ≤
          ∑ i : Fin 6, ∑ j : Fin 6, covidHamiltonConn sampleCovidRates sampleDFE i j ^ 2 :=
        Finset.single_le_sum
          (f := fun i : Fin 6 ↦ ∑ j : Fin 6, covidHamiltonConn sampleCovidRates sampleDFE i j ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ (3 : Fin 6))
      linarith
    linarith
  · intro hEq
    have h05 := congrFun (congrFun hEq 0) 5
    have hs5 : (EuclideanSpace.single 5 (1 : ℝ) : EuclideanSpace ℝ (Fin 6)) 5 = 1 := by
      simp [EuclideanSpace.single]
    have hsk : ∀ k : Fin 6, k ≠ 5 →
        (EuclideanSpace.single 5 (1 : ℝ) : EuclideanSpace ℝ (Fin 6)) k = 0 := fun k hk ↦ by
      simp [EuclideanSpace.single, hk]
    have hsingle : ∀ k : Fin 6,
        FinslerGeometry.partialDeriv (fun z ↦ covidLagrangeConn sampleCovidRates z 0 5)
            sampleState k * (EuclideanSpace.single 5 (1 : ℝ)) k =
          if k = 5 then 21 / 6400 else 0 := by
      intro k
      by_cases hk : k = 5
      · subst hk
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), partialDeriv_sample_zero_five_five,
          hs5, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), hsk k hk, mul_zero]
    have hsum1 : ∑ k : Fin 6,
        FinslerGeometry.partialDeriv (fun z ↦ covidLagrangeConn sampleCovidRates z 0 5)
          sampleState k * (EuclideanSpace.single 5 (1 : ℝ)) k = 21 / 6400 := by
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsum2 : ∑ k : Fin 6,
        LagrangeHamilton.lagrangianDTorsion N_X sampleState
          (EuclideanSpace.single 5 (1 : ℝ)) 0 5 k * (EuclideanSpace.single 5 (1 : ℝ)) k = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = 5
      · subst hk
        rw [LagrangeHamilton.lagrangianDTorsion_self, zero_mul]
      · rw [hsk k hk, mul_zero]
    have hlit05 : P_lit sampleState (EuclideanSpace.single 5 (1 : ℝ)) 0 5 =
        21 / 6400 + E_mat sampleState (EuclideanSpace.single 5 (1 : ℝ)) 0 5 := by
      simp only [P_lit, Matrix.of_apply, hsum1]
    have hkcc05 : P_KCC sampleState (EuclideanSpace.single 5 (1 : ℝ)) 0 5 =
        -E_mat sampleState (EuclideanSpace.single 5 (1 : ℝ)) 0 5 := by
      have hk := covidKccDeviationMatrix_eq sampleCovidRates hSt
        (EuclideanSpace.single 5 (1 : ℝ)) 0 5
      change P_KCC sampleState (EuclideanSpace.single 5 (1 : ℝ)) 0 5 =
        (∑ k : Fin 6, LagrangeHamilton.lagrangianDTorsion N_X sampleState
          (EuclideanSpace.single 5 (1 : ℝ)) 0 5 k * (EuclideanSpace.single 5 (1 : ℝ)) k) -
        E_mat sampleState (EuclideanSpace.single 5 (1 : ℝ)) 0 5 at hk
      rw [hsum2, zero_sub] at hk
      exact hk
    rw [hlit05, Matrix.neg_apply, hkcc05] at h05
    linarith

/-- **Hamiltonian Nonlinear Connection Sign Counterexample (`N₁₁, N₁₆, N₂₂, N₂₆`).** On
`sampleCovidRates` and `sampleState`, the canonical Hamiltonian nonlinear connection strictly
disagrees with the formulas that invert the `(B / N²) * S` signs in `N₁₁`, `N₁₆`, `N₂₂`, and
`N₂₆`. -/
theorem erratum_prop5_hamiltonConn_four_signs :
    let NH := LagrangeHamilton.hamiltonianNonlinearConn
      (LagrangeHamilton.leastSquaresHamiltonian (covidVectorField sampleCovidRates))
      sampleState 0
    let B := infectionForce sampleCovidRates sampleState
    let N := totalPop sampleState
    let S := sampleState 0
    NH 0 0 ≠ -2 * (B / N ^ 2) * S - 2 * (B / N) ∧
      NH 0 5 ≠ -(B / N ^ 2) * S ∧
      NH 1 1 ≠ 2 * (B / N ^ 2 * S - sampleCovidRates.sigma) ∧
      NH 1 5 ≠ B / N ^ 2 * S := by
  dsimp only
  rw [prop5_hamiltonianNonlinearConn sampleCovidRates totalPop_sampleState_ne_zero 0]
  simp only [covidHamiltonConn_apply, infectionForce_sample, totalPop_sampleState,
    sampleState_zero, sampleCovidRates_sigma]
  norm_num

end Papers.arxiv_2510_22012
