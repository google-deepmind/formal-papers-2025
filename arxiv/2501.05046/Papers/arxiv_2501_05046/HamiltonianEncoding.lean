module

/- Source paper attribution (adapted work):
Title: Quantum-Assisted Space Logistics Mission Planning
Authors: Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, Hao Chen
Source: arXiv:2501.05046 (v1), https://arxiv.org/abs/2501.05046v1, DOI: 10.2514/6.2025-1107
Copyright: Copyright (c) 2025 Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert,
Wesley Dyk, Hao Chen
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Optimization.SimplexPolynomial.Basic
public import Papers.arxiv_2501_05046.Formulation

import Mathlib.Tactic.Positivity

/-!
# Entropy Quantum Computing Polynomials and MCNF Penalty Hamiltonians

This module formalizes (under standard Lean axioms) the Dirac-3 entropy quantum computing (EQC)
quintic polynomial optimization model, multi-time-bin discrete variable encodings, QUBO-to-simplex
reductions, the time-expanded multi-commodity network flow (MCNF) quadratic penalty Hamiltonian,
and the hardware parameter and reporting analyses from *Quantum-Assisted Space Logistics Mission
Planning* by Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, and Hao Chen
(`arXiv:2501.05046v1`).

Specifically, this file establishes:

1. **Dirac-3 quintic objective and simplex ground states**: five-body coefficient bundles
   `DiracQuinticCoeffs`, coordinate polynomial energy `diracQuinticEnergy`, exact bridge
   `diracQuinticEnergy_eq_evalPolyUpTo` to `Optimization.SimplexPolynomial.evalPolyUpTo`,
   permutation symmetrization `symmetrizeDiracQuintic` with diagonal evaluation invariance
   `diracQuinticEnergy_symmetrizeDiracQuintic`, simplex degree-5 homogenization
   `evalTensorForm_homogenize_diracQuintic`, continuity, and Weierstrass ground-state existence
   `exists_diracQuintic_groundState` on `scaledSimplex ι R`.
2. **Multi-time-bin discrete encodings and QUBO-to-Dirac-3 embedding**: weighted photon time-bin
   decoder `multiBinDecode`, exact reservoir-bin simplex embedding
   `exists_scaledSimplex_multiBin_encoding` via `photonLift` (specializing to unary and binary
   `2^b` encodings), and symmetric quadratic-to-quintic simplex lift `quboToDiracQuintic` with
   exact objective preservation `diracQuinticEnergy_quboToDiracQuintic`.
3. **MCNF quadratic penalty Hamiltonian and exact ground-state equivalence**: squared residual
   penalties `flowBalancePenalty`, `capacitySlackPenalty`, and `mcnfConstraintPenalty`, full
   penalized Hamiltonian `mcnfHamiltonian`, exact integer slack-feasibility equivalence
   `isMCNFFeasible_iff_exists_slack`, unit integral violation gap
   `one_le_mcnfConstraintPenalty_of_ne_zero`, exact penalty ground-state equivalence
   `isMCNFGroundState_iff_isMCNFOptimal` for penalty weights `objectiveCost net vehicles₀ < α`,
   unconditional ground-state existence `exists_isMCNFGroundState`, and concrete intended-domain
   instantiation on `twoHopNetwork`.
4. **Device configuration parameters and quantitative discrepancy analyses**: Table 3 device
   parameters `diracQuantumFluctuationCoeff` and `diracRelaxationSchedule`, decibel dynamic-range
   factor-of-10 comparison `bare_log10_200_ne_db`, and finite-set variable-partition arithmetic
   `reported_decision_plus_slack_eq`, `reported_decision_plus_slack_ne_116`, and
   `not_exists_disjoint_partition_89_29_of_card_116`.

## Main declarations

- `Papers.arxiv_2501_05046.DiracQuinticCoeffs`,
  `Papers.arxiv_2501_05046.DiracQuinticCoeffs.toPolyCoeffs`,
  `Papers.arxiv_2501_05046.DiracQuinticCoeffs.IsFullySymmetric`,
  `Papers.arxiv_2501_05046.diracQuinticEnergy`,
  `Papers.arxiv_2501_05046.diracQuinticEnergy_eq_evalPolyUpTo`,
  `Papers.arxiv_2501_05046.symmetrizeDiracQuintic`,
  `Papers.arxiv_2501_05046.isFullySymmetric_symmetrizeDiracQuintic`,
  `Papers.arxiv_2501_05046.diracQuinticEnergy_symmetrizeDiracQuintic`,
  `Papers.arxiv_2501_05046.continuous_diracQuinticEnergy`,
  `Papers.arxiv_2501_05046.exists_diracQuintic_groundState`: Dirac-3 quintic energy and
  simplex ground states.
- `Papers.arxiv_2501_05046.multiBinDecode`,
  `Papers.arxiv_2501_05046.exists_scaledSimplex_multiBin_encoding`,
  `Papers.arxiv_2501_05046.multiBinDecode_unary_photonLift`,
  `Papers.arxiv_2501_05046.exists_scaledSimplex_binary_multiBin_encoding`,
  `Papers.arxiv_2501_05046.quboToDiracQuintic`,
  `Papers.arxiv_2501_05046.isFullySymmetric_quboToDiracQuintic`,
  `Papers.arxiv_2501_05046.diracQuinticEnergy_quboToDiracQuintic`: multi-bin discrete variable
  encoding and QUBO-to-Dirac-3 simplex embedding.
- `Papers.arxiv_2501_05046.flowBalancePenalty`,
  `Papers.arxiv_2501_05046.capacitySlackPenalty`,
  `Papers.arxiv_2501_05046.mcnfConstraintPenalty`,
  `Papers.arxiv_2501_05046.mcnfHamiltonian`,
  `Papers.arxiv_2501_05046.IsIntegrallyScaled`,
  `Papers.arxiv_2501_05046.IsNonnegSlack`,
  `Papers.arxiv_2501_05046.isMCNFFeasible_iff_exists_slack`,
  `Papers.arxiv_2501_05046.one_le_mcnfConstraintPenalty_of_ne_zero`,
  `Papers.arxiv_2501_05046.IsMCNFGroundState`,
  `Papers.arxiv_2501_05046.isMCNFGroundState_iff_isMCNFOptimal_of_gap`,
  `Papers.arxiv_2501_05046.isMCNFGroundState_iff_isMCNFOptimal`,
  `Papers.arxiv_2501_05046.exists_isMCNFGroundState`,
  `Papers.arxiv_2501_05046.isIntegrallyScaled_twoHop`,
  `Papers.arxiv_2501_05046.isMCNFGroundState_twoHop_of_six_lt`,
  `Papers.arxiv_2501_05046.exists_not_isMCNFGroundState_of_arcCost_lt_alpha`: MCNF penalty
  Hamiltonian and exact ground-state theory.
- `Papers.arxiv_2501_05046.diracQuantumFluctuationCoeff`,
  `Papers.arxiv_2501_05046.diracRelaxationSchedule`,
  `Papers.arxiv_2501_05046.sq_diracQuantumFluctuationCoeff`,
  `Papers.arxiv_2501_05046.bare_log10_200_ne_db`,
  `Papers.arxiv_2501_05046.reported_decision_plus_slack_eq`,
  `Papers.arxiv_2501_05046.reported_decision_plus_slack_ne_116`,
  `Papers.arxiv_2501_05046.not_exists_disjoint_partition_89_29_of_card_116`: device parameters
  and Section IV.B discrepancy analyses.

## Source correspondence

- **Dirac-3 quintic objective and simplex domain (`main.tex`,
  Section III.B, Equation (5), lines 147–156)**:
  `DiracQuinticCoeffs`, `DiracQuinticCoeffs.IsFullySymmetric`, `diracQuinticEnergy`,
  `diracQuinticEnergy_eq_evalPolyUpTo`, `symmetrizeDiracQuintic`, and
  `exists_diracQuintic_groundState`.
- **Multi-time-bin discrete variable encoding (`main.tex`,
  Section III.B, line 157)**: `multiBinDecode`, `exists_scaledSimplex_multiBin_encoding`,
  `multiBinDecode_unary_photonLift`, `exists_scaledSimplex_binary_multiBin_encoding`, and
  `quboToDiracQuintic`.
- **MCNF quadratic penalty Hamiltonian (`quantumresults.tex`,
  Section IV.B, Equation (7), lines 1–6)**:
  `flowBalancePenalty`, `capacitySlackPenalty`, `mcnfConstraintPenalty`, `mcnfHamiltonian`,
  `isMCNFFeasible_iff_exists_slack`, `one_le_mcnfConstraintPenalty_of_ne_zero`,
  `IsMCNFGroundState`, `isMCNFGroundState_iff_isMCNFOptimal_of_gap`,
  `isMCNFGroundState_iff_isMCNFOptimal`, and `exists_isMCNFGroundState`.
- **Device configuration parameters (`quantumresults.tex`, Table 3, lines 10–22)**:
  `diracQuantumFluctuationCoeff`, `diracRelaxationSchedule`, `diracQuantumFluctuationCoeff_pos`,
  `diracQuantumFluctuationCoeff_lt_one`, and `sq_diracQuantumFluctuationCoeff`.
- **Dynamic-range decibel formula and variable-count reporting
  (`quantumresults.tex`, Section IV.B, line 5)**:
  `bare_log10_200_ne_db`, `reported_decision_plus_slack_eq`, `reported_decision_plus_slack_ne_116`,
  and `not_exists_disjoint_partition_89_29_of_card_116`.

## Formalization Notes

- **Decibel dynamic-range factor of 10 (`quantumresults.tex`, Section IV.B, line 5)**:
  Line 5 illustrates the decibel conversion for a magnitude ratio of $200$ by writing
  $\log_{10} 200 \approx 23\,\mathrm{dB}$. The bare base-10 logarithm satisfies
  $\log_{10} 200 < 7 / 3$, whereas the decibel definition $10 \log_{10}(200)$ exceeds $23$
  (`bare_log10_200_ne_db`, `bare_log10_200_ne_dynamicRangeDb`).
- **Decision-plus-slack variable count (`quantumresults.tex`, Section IV.B, line 5)**:
  Line 5 states that $H(x, z)$ has $116$ variables consisting of $89$ decision variables and $29$
  slack variables, whereas $89 + 29 = 118 \neq 116$; no set of cardinality $116$ admits a disjoint
  decomposition into subsets of cardinalities $89$ and $29$ (`reported_decision_plus_slack_eq`,
  `reported_decision_plus_slack_ne_116`, `not_exists_disjoint_partition_89_29_of_card_116`).
- **Penalty-multiplier threshold in Equation (7) (`quantumresults.tex`, Section IV.B, lines 3–5)**:
  Lines 4–5 describe $\alpha$ informally as chosen so positive penalties exceed objective function
  coefficients. Choosing $\alpha$ strictly above all arc objective coefficients (even under
  integral scaling where every nonzero penalty satisfies $\alpha P_2 > c_{ij}$) is insufficient
  for ground-state equivalence (`exists_not_isMCNFGroundState_of_arcCost_lt_alpha`). Exact
  ground-state equivalence holds over an arbitrary positive violation gap $\delta > 0$ when
  $\mathcal{J}(z_0) / \delta < \alpha$ (`isMCNFGroundState_iff_isMCNFOptimal_of_gap`),
  specializing at $\delta = 1$ under integral scaling (`one_le_mcnfConstraintPenalty_of_ne_zero`,
  `isMCNFGroundState_iff_isMCNFOptimal`).
-/

public section

open Optimization.SimplexPolynomial

namespace Papers.arxiv_2501_05046

/-! ### 1. Dirac-3 Quintic Polynomial Objective and Simplex Ground States -/

/-- Real interaction coefficient tensors up to fifth order for the Dirac-3 entropy quantum
computing polynomial objective
`E(x) = ∑ C_i x_i + ∑ J_{ij} x_i x_j + ∑ T_{ijk} x_i x_j x_k + ∑ Q_{ijkl} x_i x_j x_k x_l +
∑ P_{ijklm} x_i x_j x_k x_l x_m`. -/
@[ext]
structure DiracQuinticCoeffs (ι : Type*) where
  /-- First-order linear interaction coefficients `C_i`. -/
  linear : ι → ℝ
  /-- Second-order two-body interaction tensor `J_{ij}`. -/
  twoBody : (Fin 2 → ι) → ℝ
  /-- Third-order three-body interaction tensor `T_{ijk}`. -/
  threeBody : (Fin 3 → ι) → ℝ
  /-- Fourth-order four-body interaction tensor `Q_{ijkl}`. -/
  fourBody : (Fin 4 → ι) → ℝ
  /-- Fifth-order five-body interaction tensor `P_{ijklm}`. -/
  fiveBody : (Fin 5 → ι) → ℝ

/-- Zero quintic coefficient bundle with all interaction tensors identically zero. -/
instance instZeroDiracQuinticCoeffs {ι : Type*} : Zero (DiracQuinticCoeffs ι) :=
  ⟨{ linear := 0, twoBody := 0, threeBody := 0, fourBody := 0, fiveBody := 0 }⟩

/-- Default `DiracQuinticCoeffs` bundle is `0`. -/
instance instInhabitedDiracQuinticCoeffs {ι : Type*} :
    Inhabited (DiracQuinticCoeffs ι) := ⟨0⟩

@[simp, grind =] theorem zero_linear {ι : Type*} : (0 : DiracQuinticCoeffs ι).linear = 0 := rfl
@[simp, grind =] theorem zero_twoBody {ι : Type*} : (0 : DiracQuinticCoeffs ι).twoBody = 0 := rfl
@[simp, grind =] theorem zero_threeBody {ι : Type*} :
    (0 : DiracQuinticCoeffs ι).threeBody = 0 := rfl
@[simp, grind =] theorem zero_fourBody {ι : Type*} : (0 : DiracQuinticCoeffs ι).fourBody = 0 := rfl
@[simp, grind =] theorem zero_fiveBody {ι : Type*} : (0 : DiracQuinticCoeffs ι).fiveBody = 0 := rfl

section QuinticCoeffs

variable {ι : Type*}

/-- Indexed family of order-`(m.1 + 1)` interaction tensors (`m : Fin 5`) extracted from a
`DiracQuinticCoeffs` bundle for `evalPolyUpTo`. -/
@[expose] def DiracQuinticCoeffs.toPolyCoeffs (C : DiracQuinticCoeffs ι) :
    ∀ m : Fin 5, (Fin (m.1 + 1) → ι) → ℝ
  | ⟨0, _⟩ => fun idx ↦ C.linear (idx 0)
  | ⟨1, _⟩ => C.twoBody
  | ⟨2, _⟩ => C.threeBody
  | ⟨3, _⟩ => C.fourBody
  | ⟨4, _⟩ => C.fiveBody

theorem toPolyCoeffs_def (C : DiracQuinticCoeffs ι) :
    C.toPolyCoeffs = fun m ↦ match m with
      | ⟨0, _⟩ => fun idx ↦ C.linear (idx 0)
      | ⟨1, _⟩ => C.twoBody
      | ⟨2, _⟩ => C.threeBody
      | ⟨3, _⟩ => C.fourBody
      | ⟨4, _⟩ => C.fiveBody := rfl

@[simp, grind =] theorem toPolyCoeffs_zero (C : DiracQuinticCoeffs ι) :
    C.toPolyCoeffs 0 = fun idx ↦ C.linear (idx 0) := rfl
@[simp, grind =] theorem toPolyCoeffs_one (C : DiracQuinticCoeffs ι) :
    C.toPolyCoeffs 1 = C.twoBody := rfl
@[simp, grind =] theorem toPolyCoeffs_two (C : DiracQuinticCoeffs ι) :
    C.toPolyCoeffs 2 = C.threeBody := rfl
@[simp, grind =] theorem toPolyCoeffs_three (C : DiracQuinticCoeffs ι) :
    C.toPolyCoeffs 3 = C.fourBody := rfl
@[simp, grind =] theorem toPolyCoeffs_four (C : DiracQuinticCoeffs ι) :
    C.toPolyCoeffs 4 = C.fiveBody := rfl

/-- Full index-permutation symmetry across the two-body through five-body interaction tensors of a
`DiracQuinticCoeffs` bundle. -/
@[expose] def DiracQuinticCoeffs.IsFullySymmetric (C : DiracQuinticCoeffs ι) : Prop :=
  IsSymmTensor C.twoBody ∧ IsSymmTensor C.threeBody ∧
    IsSymmTensor C.fourBody ∧ IsSymmTensor C.fiveBody

theorem isFullySymmetric_def (C : DiracQuinticCoeffs ι) :
    C.IsFullySymmetric = (IsSymmTensor C.twoBody ∧ IsSymmTensor C.threeBody ∧
      IsSymmTensor C.fourBody ∧ IsSymmTensor C.fiveBody) := rfl

@[grind =] theorem isFullySymmetric_iff (C : DiracQuinticCoeffs ι) :
    C.IsFullySymmetric ↔ IsSymmTensor C.twoBody ∧ IsSymmTensor C.threeBody ∧
      IsSymmTensor C.fourBody ∧ IsSymmTensor C.fiveBody := Iff.rfl

/-- The zero quintic coefficient bundle is fully symmetric. -/
theorem isFullySymmetric_zero : (0 : DiracQuinticCoeffs ι).IsFullySymmetric :=
  ⟨isSymmTensor_zero, isSymmTensor_zero, isSymmTensor_zero, isSymmTensor_zero⟩

/-- Every tensor order `m : Fin 5` of a fully symmetric `DiracQuinticCoeffs` bundle satisfies
`IsSymmTensor`. -/
theorem DiracQuinticCoeffs.IsFullySymmetric.isSymmTensor_toPolyCoeffs {C : DiracQuinticCoeffs ι}
    (hC : C.IsFullySymmetric) (m : Fin 5) : IsSymmTensor (C.toPolyCoeffs m) := by
  rw [isFullySymmetric_iff] at hC
  rcases m with ⟨_ | _ | _ | _ | _ | n, hm⟩
  · change IsSymmTensor (C.toPolyCoeffs 0)
    rw [toPolyCoeffs_zero, isSymmTensor_iff]
    intro σ idx
    have h0 : σ 0 = 0 := Fin.ext (by simp)
    simp [h0]
  · exact hC.1
  · exact hC.2.1
  · exact hC.2.2.1
  · exact hC.2.2.2
  · omega

/-- Canonical factorial symmetrization of the two-body through five-body interaction tensors of a
`DiracQuinticCoeffs` bundle. -/
@[expose] noncomputable def symmetrizeDiracQuintic (C : DiracQuinticCoeffs ι) :
    DiracQuinticCoeffs ι where
  linear := C.linear
  twoBody := symmetrizeTensor C.twoBody
  threeBody := symmetrizeTensor C.threeBody
  fourBody := symmetrizeTensor C.fourBody
  fiveBody := symmetrizeTensor C.fiveBody

theorem symmetrizeDiracQuintic_def (C : DiracQuinticCoeffs ι) :
    symmetrizeDiracQuintic C =
      { linear := C.linear, twoBody := symmetrizeTensor C.twoBody,
        threeBody := symmetrizeTensor C.threeBody, fourBody := symmetrizeTensor C.fourBody,
        fiveBody := symmetrizeTensor C.fiveBody } := rfl

@[simp, grind =] theorem symmetrizeDiracQuintic_linear (C : DiracQuinticCoeffs ι) :
    (symmetrizeDiracQuintic C).linear = C.linear := rfl
@[simp, grind =] theorem symmetrizeDiracQuintic_twoBody (C : DiracQuinticCoeffs ι) :
    (symmetrizeDiracQuintic C).twoBody = symmetrizeTensor C.twoBody := rfl
@[simp, grind =] theorem symmetrizeDiracQuintic_threeBody (C : DiracQuinticCoeffs ι) :
    (symmetrizeDiracQuintic C).threeBody = symmetrizeTensor C.threeBody := rfl
@[simp, grind =] theorem symmetrizeDiracQuintic_fourBody (C : DiracQuinticCoeffs ι) :
    (symmetrizeDiracQuintic C).fourBody = symmetrizeTensor C.fourBody := rfl
@[simp, grind =] theorem symmetrizeDiracQuintic_fiveBody (C : DiracQuinticCoeffs ι) :
    (symmetrizeDiracQuintic C).fiveBody = symmetrizeTensor C.fiveBody := rfl

/-- `symmetrizeDiracQuintic C` is always fully symmetric. -/
theorem isFullySymmetric_symmetrizeDiracQuintic (C : DiracQuinticCoeffs ι) :
    (symmetrizeDiracQuintic C).IsFullySymmetric :=
  ⟨isSymmTensor_symmetrizeTensor C.twoBody, isSymmTensor_symmetrizeTensor C.threeBody,
    isSymmTensor_symmetrizeTensor C.fourBody, isSymmTensor_symmetrizeTensor C.fiveBody⟩

/-- `symmetrizeDiracQuintic` fixes every quintic coefficient bundle that is already fully
symmetric. -/
theorem DiracQuinticCoeffs.IsFullySymmetric.symmetrizeDiracQuintic_eq {C : DiracQuinticCoeffs ι}
    (hC : C.IsFullySymmetric) : symmetrizeDiracQuintic C = C := by
  rw [isFullySymmetric_iff] at hC
  rw [symmetrizeDiracQuintic_def, hC.1.symmetrizeTensor_eq, hC.2.1.symmetrizeTensor_eq,
    hC.2.2.1.symmetrizeTensor_eq, hC.2.2.2.symmetrizeTensor_eq]

end QuinticCoeffs

section QuinticEnergy

variable {ι : Type*} [Fintype ι]

/-- Dirac-3 quintic polynomial objective energy
`E(x) = ∑_i C_i x_i + ∑_{i,j} J_{ij} x_i x_j + ∑_{i,j,k} T_{ijk} x_i x_j x_k +
∑_{i,j,k,l} Q_{ijkl} x_i x_j x_k x_l + ∑_{i,j,k,l,m} P_{ijklm} x_i x_j x_k x_l x_m`. -/
@[expose] def diracQuinticEnergy (C : DiracQuinticCoeffs ι) (x : ι → ℝ) : ℝ :=
  (∑ i, C.linear i * x i) +
    (∑ i, ∑ j, C.twoBody ![i, j] * (x i * x j)) +
    (∑ i, ∑ j, ∑ k, C.threeBody ![i, j, k] * (x i * x j * x k)) +
    (∑ i, ∑ j, ∑ k, ∑ l, C.fourBody ![i, j, k, l] * (x i * x j * x k * x l)) +
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, C.fiveBody ![i, j, k, l, m] * (x i * x j * x k * x l * x m))

theorem diracQuinticEnergy_def (C : DiracQuinticCoeffs ι) (x : ι → ℝ) :
    diracQuinticEnergy C x =
      (∑ i, C.linear i * x i) + (∑ i, ∑ j, C.twoBody ![i, j] * (x i * x j)) +
        (∑ i, ∑ j, ∑ k, C.threeBody ![i, j, k] * (x i * x j * x k)) +
        (∑ i, ∑ j, ∑ k, ∑ l, C.fourBody ![i, j, k, l] * (x i * x j * x k * x l)) +
        (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, C.fiveBody ![i, j, k, l, m] *
          (x i * x j * x k * x l * x m)) := rfl

@[simp, grind =] theorem diracQuinticEnergy_apply (C : DiracQuinticCoeffs ι) (x : ι → ℝ) :
    diracQuinticEnergy C x =
      (∑ i, C.linear i * x i) + (∑ i, ∑ j, C.twoBody ![i, j] * (x i * x j)) +
        (∑ i, ∑ j, ∑ k, C.threeBody ![i, j, k] * (x i * x j * x k)) +
        (∑ i, ∑ j, ∑ k, ∑ l, C.fourBody ![i, j, k, l] * (x i * x j * x k * x l)) +
        (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, C.fiveBody ![i, j, k, l, m] *
          (x i * x j * x k * x l * x m)) := rfl

/-- Evaluating the zero coefficient bundle yields zero energy everywhere. -/
theorem diracQuinticEnergy_zero_coeffs (x : ι → ℝ) :
    diracQuinticEnergy (0 : DiracQuinticCoeffs ι) x = 0 := by
  simp [diracQuinticEnergy_apply, zero_linear, zero_twoBody, zero_threeBody, zero_fourBody,
    zero_fiveBody]

/-- Evaluating any quintic coefficient bundle at the zero vector yields zero energy. -/
theorem diracQuinticEnergy_zero (C : DiracQuinticCoeffs ι) :
    diracQuinticEnergy C 0 = 0 := by
  rw [diracQuinticEnergy_apply C]
  simp

private lemma evalTensorForm_zero_order (T : (Fin 0 → ι) → ℝ) (x : ι → ℝ) :
    evalTensorForm T x = T ![] := by
  rw [evalTensorForm_def, Finset.univ_unique]
  have hdefault : (default : Fin 0 → ι) = ![] := Subsingleton.elim _ _
  simp [hdefault]

private lemma evalTensorForm_cons {r : ℕ} (T : (Fin (r + 1) → ι) → ℝ) (x : ι → ℝ) :
    evalTensorForm T x =
      ∑ i : ι, evalTensorForm (fun tail ↦ T (Matrix.vecCons i tail) * x i) x := by
  rw [evalTensorForm_def]
  let e : (ι × (Fin r → ι)) ≃ (Fin (r + 1) → ι) := Fin.consEquiv fun _ : Fin (r + 1) ↦ ι
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalTensorForm_def]
  refine Finset.sum_congr rfl fun tail _ ↦ ?_
  have hcons : e (i, tail) = Matrix.vecCons i tail := by ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
  rw [hcons, Fin.prod_univ_succ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- Exact equivalence between the coordinate sum `diracQuinticEnergy C x` and the degree-5 tensor
polynomial evaluation `evalPolyUpTo C.toPolyCoeffs x`. -/
theorem diracQuinticEnergy_eq_evalPolyUpTo (C : DiracQuinticCoeffs ι) (x : ι → ℝ) :
    diracQuinticEnergy C x = evalPolyUpTo C.toPolyCoeffs x := by
  rw [evalPolyUpTo_def]
  have hsum5 : (∑ m : Fin 5, evalTensorForm (C.toPolyCoeffs m) x) =
      evalTensorForm (C.toPolyCoeffs 0) x + evalTensorForm (C.toPolyCoeffs 1) x +
        evalTensorForm (C.toPolyCoeffs 2) x + evalTensorForm (C.toPolyCoeffs 3) x +
        evalTensorForm (C.toPolyCoeffs 4) x := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change evalTensorForm (C.toPolyCoeffs 0) x + (evalTensorForm (C.toPolyCoeffs 1) x +
      (evalTensorForm (C.toPolyCoeffs 2) x + (evalTensorForm (C.toPolyCoeffs 3) x +
        evalTensorForm (C.toPolyCoeffs 4) x))) = _
    ring
  have h0 : evalTensorForm (C.toPolyCoeffs 0) x = ∑ i, C.linear i * x i := by
    rw [toPolyCoeffs_zero, evalTensorForm_cons]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalTensorForm_zero_order]; rfl
  have h1 : evalTensorForm (C.toPolyCoeffs 1) x = ∑ i, ∑ j, C.twoBody ![i, j] * (x i * x j) := by
    rw [toPolyCoeffs_one, evalTensorForm_cons]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalTensorForm_zero_order]; ring
  have h2 : evalTensorForm (C.toPolyCoeffs 2) x =
      ∑ i, ∑ j, ∑ k, C.threeBody ![i, j, k] * (x i * x j * x k) := by
    rw [toPolyCoeffs_two, evalTensorForm_cons]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalTensorForm_zero_order]; ring
  have h3 : evalTensorForm (C.toPolyCoeffs 3) x =
      ∑ i, ∑ j, ∑ k, ∑ l, C.fourBody ![i, j, k, l] * (x i * x j * x k * x l) := by
    rw [toPolyCoeffs_three, evalTensorForm_cons]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [evalTensorForm_zero_order]; ring
  have h4 : evalTensorForm (C.toPolyCoeffs 4) x =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, C.fiveBody ![i, j, k, l, m] * (x i * x j * x k * x l * x m) := by
    rw [toPolyCoeffs_four, evalTensorForm_cons]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [evalTensorForm_cons]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [evalTensorForm_zero_order]; ring
  rw [diracQuinticEnergy_def, hsum5, h0, h1, h2, h3, h4]

/-- Symmetrizing the interaction tensors of `C` leaves `diracQuinticEnergy` identically unchanged
for every mode vector `x : ι → ℝ`. -/
theorem diracQuinticEnergy_symmetrizeDiracQuintic (C : DiracQuinticCoeffs ι) (x : ι → ℝ) :
    diracQuinticEnergy (symmetrizeDiracQuintic C) x = diracQuinticEnergy C x := by
  rw [diracQuinticEnergy_eq_evalPolyUpTo, diracQuinticEnergy_eq_evalPolyUpTo,
    evalPolyUpTo_def, evalPolyUpTo_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  fin_cases m
  · rfl
  · exact evalTensorForm_symmetrizeTensor C.twoBody x
  · exact evalTensorForm_symmetrizeTensor C.threeBody x
  · exact evalTensorForm_symmetrizeTensor C.fourBody x
  · exact evalTensorForm_symmetrizeTensor C.fiveBody x

/-- On `scaledSimplex ι R` with `R ≠ 0`, `diracQuinticEnergy C x` coincides with the homogeneous
fifth-order symmetric tensor form `homogenizePolyUpTo R C.toPolyCoeffs`. -/
theorem evalTensorForm_homogenize_diracQuintic {R : ℝ} (hR : R ≠ 0) (C : DiracQuinticCoeffs ι)
    {x : ι → ℝ} (hx : x ∈ scaledSimplex ι R) :
    evalTensorForm (homogenizePolyUpTo R C.toPolyCoeffs) x = diracQuinticEnergy C x := by
  rw [diracQuinticEnergy_eq_evalPolyUpTo, evalTensorForm_homogenizePolyUpTo hR C.toPolyCoeffs hx]

/-- Every Dirac-3 quintic energy function `diracQuinticEnergy C` is continuous on `ι → ℝ`. -/
theorem continuous_diracQuinticEnergy (C : DiracQuinticCoeffs ι) :
    Continuous (diracQuinticEnergy C) := by
  rw [funext (diracQuinticEnergy_eq_evalPolyUpTo C)]
  exact continuous_evalPolyUpTo C.toPolyCoeffs

/-- Existence of a global ground state for `diracQuinticEnergy C` on the photon-number simplex
`scaledSimplex ι R` whenever `ι` is nonempty and `0 ≤ R`. -/
theorem exists_diracQuintic_groundState [Nonempty ι] {R : ℝ} (hR : 0 ≤ R)
    (C : DiracQuinticCoeffs ι) :
    ∃ x ∈ scaledSimplex ι R, IsMinOn (diracQuinticEnergy C) (scaledSimplex ι R) x :=
  exists_isMinOn_scaledSimplex hR (continuous_diracQuinticEnergy C).continuousOn

end QuinticEnergy

/-! ### 2. Multi-Time-Bin Discrete Variable Encoding and QUBO-to-Dirac-3 Embedding -/

section MultiBinEncoding

/-- Weighted multi-time-bin variable decoder mapping photon time-bin occupations `bins : V × B → ℝ`
with bin weights `levelWeight : B → ℝ` to decoded decision-variable values `V → ℝ`. -/
@[expose] def multiBinDecode {V B : Type*} [Fintype B] (levelWeight : B → ℝ)
    (bins : V × B → ℝ) (v : V) : ℝ := ∑ b : B, levelWeight b * bins (v, b)

theorem multiBinDecode_def {V B : Type*} [Fintype B] (levelWeight : B → ℝ) (bins : V × B → ℝ) :
    multiBinDecode levelWeight bins = fun v ↦ ∑ b : B, levelWeight b * bins (v, b) := rfl

@[simp, grind =] theorem multiBinDecode_apply {V B : Type*} [Fintype B] (levelWeight : B → ℝ)
    (bins : V × B → ℝ) (v : V) :
    multiBinDecode levelWeight bins v = ∑ b : B, levelWeight b * bins (v, b) := rfl

/-- Zero time-bin occupations decode to `0` at every variable. -/
@[simp] theorem multiBinDecode_zero {V B : Type*} [Fintype B] (levelWeight : B → ℝ) :
    multiBinDecode levelWeight (0 : V × B → ℝ) = 0 := by ext v; simp

/-- `multiBinDecode` is additive in the time-bin occupation vector. -/
theorem multiBinDecode_add {V B : Type*} [Fintype B] (levelWeight : B → ℝ)
    (bins₁ bins₂ : V × B → ℝ) :
    multiBinDecode levelWeight (bins₁ + bins₂) =
      multiBinDecode levelWeight bins₁ + multiBinDecode levelWeight bins₂ := by
  ext v; simp [mul_add, Finset.sum_add_distrib]

/-- Lifting integer time-bin occupations `n : V × B → ℕ` via `photonLift R` produces a feasible
state in `scaledSimplex ((V × B) ⊕ Unit) R` if and only if `∑ p, (n p : ℝ) ≤ R`. -/
theorem photonLift_multiBin_mem_scaledSimplex_iff {V B : Type*} [Fintype V] [Fintype B]
    {R : ℝ} {n : V × B → ℕ} :
    photonLift R n ∈ scaledSimplex ((V × B) ⊕ Unit) R ↔ ∑ p : V × B, (n p : ℝ) ≤ R :=
  photonLift_mem_scaledSimplex_iff

/-- Decoding the primary `(V × B)` photon modes of `photonLift R n` recovers the exact weighted
integer time-bin expansion `∑ b : B, levelWeight b * (n (v, b) : ℝ)`. -/
theorem multiBinDecode_photonDecode_photonLift {V B : Type*} [Fintype V] [Fintype B]
    (levelWeight : B → ℝ) (R : ℝ) (n : V × B → ℕ) (v : V) :
    multiBinDecode levelWeight (photonDecode (photonLift R n)) v =
      ∑ b : B, levelWeight b * (n (v, b) : ℝ) := by simp

/-- Reservoir-bin simplex embedding of multi-time-bin discrete variables: any natural occupation
profile `n : V × B → ℕ` with `∑ p, (n p : ℝ) ≤ R` embeds into
`scaledSimplex ((V × B) ⊕ Unit) R` via `photonLift R n` and decodes to
`∑ b, levelWeight b * (n (v, b) : ℝ)` at every variable `v : V`. -/
theorem exists_scaledSimplex_multiBin_encoding {V B : Type*} [Fintype V] [Fintype B]
    (levelWeight : B → ℝ) {R : ℝ} {n : V × B → ℕ} (hn : ∑ p : V × B, (n p : ℝ) ≤ R) :
    ∃ p ∈ scaledSimplex ((V × B) ⊕ Unit) R,
      ∀ v : V, multiBinDecode levelWeight (photonDecode p) v =
        ∑ b : B, levelWeight b * (n (v, b) : ℝ) :=
  ⟨photonLift R n, photonLift_mem_scaledSimplex_iff.mpr hn,
    multiBinDecode_photonDecode_photonLift levelWeight R n⟩

/-- Unary level-weight specialization (`levelWeight = 1`): `photonLift R n` decodes at variable `v`
to the total integer photon count `∑ b : B, n (v, b)`. -/
theorem multiBinDecode_unary_photonLift {V B : Type*} [Fintype V] [Fintype B]
    (R : ℝ) (n : V × B → ℕ) (v : V) :
    multiBinDecode (fun _ : B ↦ (1 : ℝ)) (photonDecode (photonLift R n)) v =
      ((∑ b : B, n (v, b) : ℕ) : ℝ) := by simp

/-- Binary `2^b` level-weight specialization on `B = Fin m`, matching
`Optimization.Qubo.binaryAncillaVal` at each variable `v : V`. -/
theorem multiBinDecode_two_pow_eq_binaryAncillaVal {V : Type*} {m : ℕ}
    (bins : V × Fin m → ℝ) (v : V) :
    multiBinDecode (fun b : Fin m ↦ (2 : ℝ) ^ (b : ℕ)) bins v =
      Optimization.Qubo.binaryAncillaVal (fun b ↦ bins (v, b)) := by
  rw [multiBinDecode_apply, Optimization.Qubo.binaryAncillaVal_def]

/-- Binary `2^b` multi-time-bin simplex encoding: any natural vector `y : V → ℕ` bounded by
`y v < 2 ^ m` embeds into `scaledSimplex ((V × Fin m) ⊕ Unit) R` whenever `(Fintype.card V * m : ℝ)
≤ R`, with exact binary decoding `multiBinDecode (2^b) (photonDecode p) v = (y v : ℝ)`. -/
theorem exists_scaledSimplex_binary_multiBin_encoding {V : Type*} [Fintype V] {m : ℕ} {R : ℝ}
    {y : V → ℕ} (hy : ∀ v : V, y v < 2 ^ m) (hR : ((Fintype.card V * m : ℕ) : ℝ) ≤ R) :
    ∃ p ∈ scaledSimplex ((V × Fin m) ⊕ Unit) R,
      ∀ v : V, multiBinDecode (fun b : Fin m ↦ (2 : ℝ) ^ (b : ℕ)) (photonDecode p) v =
        (y v : ℝ) := by
  let n : V × Fin m → ℕ := fun q ↦ if (y q.1).testBit q.2.1 then 1 else 0
  have hn_le : ∑ q : V × Fin m, (n q : ℝ) ≤ R := by
    have h1 : (∑ q : V × Fin m, (n q : ℝ)) ≤ ∑ _ : V × Fin m, (1 : ℝ) :=
      Finset.sum_le_sum fun q _ ↦ by dsimp only [n]; split_ifs <;> norm_num
    exact (by simpa [Fintype.card_prod] using h1 : _ ≤ ((Fintype.card V * m : ℕ) : ℝ)).trans hR
  refine ⟨photonLift R n, photonLift_mem_scaledSimplex_iff.mpr hn_le, fun v ↦ ?_⟩
  rw [multiBinDecode_two_pow_eq_binaryAncillaVal]
  have hanc : (fun b : Fin m ↦ photonDecode (photonLift R n) (v, b)) =
      Optimization.Qubo.binaryAncillaOfNat m (y v) := by
    ext b
    rw [photonDecode_apply, photonLift_inl, Optimization.Qubo.binaryAncillaOfNat_apply]
    dsimp only [n]; split_ifs <;> norm_num
  rw [hanc, Optimization.Qubo.binaryAncillaVal_binaryAncillaOfNat (hy v)]

end MultiBinEncoding

section QuboEmbedding

variable {ι : Type*}

/-- Canonical embedding of a quadratic objective `quboObj A b c₀` into symmetric Dirac-3 quintic
coefficients at photon-number sum scale `R`, absorbing the constant offset `c₀` into the linear
term via `c₀ / R` and symmetrizing `A` on `twoBody`. -/
@[expose] noncomputable def quboToDiracQuintic (R : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) (c₀ : ℝ) :
    DiracQuinticCoeffs ι where
  linear i := b i + c₀ / R
  twoBody idx := (A (idx 0) (idx 1) + A (idx 1) (idx 0)) / 2
  threeBody := 0
  fourBody := 0
  fiveBody := 0

theorem quboToDiracQuintic_def (R : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) (c₀ : ℝ) :
    quboToDiracQuintic R A b c₀ =
      { linear := fun i ↦ b i + c₀ / R
        twoBody := fun idx ↦ (A (idx 0) (idx 1) + A (idx 1) (idx 0)) / 2
        threeBody := 0, fourBody := 0, fiveBody := 0 } := rfl

@[simp, grind =] theorem quboToDiracQuintic_linear (R : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (c₀ : ℝ) (i : ι) : (quboToDiracQuintic R A b c₀).linear i = b i + c₀ / R := rfl
@[simp, grind =] theorem quboToDiracQuintic_twoBody (R : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (c₀ : ℝ) (idx : Fin 2 → ι) :
    (quboToDiracQuintic R A b c₀).twoBody idx = (A (idx 0) (idx 1) + A (idx 1) (idx 0)) / 2 := rfl
@[simp, grind =] theorem quboToDiracQuintic_threeBody (R : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (c₀ : ℝ) : (quboToDiracQuintic R A b c₀).threeBody = 0 := rfl
@[simp, grind =] theorem quboToDiracQuintic_fourBody (R : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (c₀ : ℝ) : (quboToDiracQuintic R A b c₀).fourBody = 0 := rfl
@[simp, grind =] theorem quboToDiracQuintic_fiveBody (R : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (c₀ : ℝ) : (quboToDiracQuintic R A b c₀).fiveBody = 0 := rfl

/-- `quboToDiracQuintic R A b c₀` is always a fully symmetric Dirac-3 quintic coefficient bundle. -/
theorem isFullySymmetric_quboToDiracQuintic (R : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) (c₀ : ℝ) :
    (quboToDiracQuintic R A b c₀).IsFullySymmetric := by
  refine ⟨?_, isSymmTensor_zero, isSymmTensor_zero, isSymmTensor_zero⟩
  rw [isSymmTensor_iff]
  intro σ idx
  have hne : (σ 0).1 ≠ (σ 1).1 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (σ.injective (Fin.ext h))
  have hcases : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    have h0 := (σ 0).2; have h1 := (σ 1).2; omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, add_comm]

/-- On `scaledSimplex ι R` with `R ≠ 0`, `diracQuinticEnergy (quboToDiracQuintic R A b c₀)`
coincides identically with `Optimization.Qubo.quboObj A b c₀`. -/
theorem diracQuinticEnergy_quboToDiracQuintic [Fintype ι] {R : ℝ} (hR : R ≠ 0)
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (c₀ : ℝ) {x : ι → ℝ} (hx : x ∈ scaledSimplex ι R) :
    diracQuinticEnergy (quboToDiracQuintic R A b c₀) x = Optimization.Qubo.quboObj A b c₀ x := by
  rw [diracQuinticEnergy_def, Optimization.Qubo.quboObj_eq_sum]
  simp only [quboToDiracQuintic_linear, quboToDiracQuintic_twoBody, quboToDiracQuintic_threeBody,
    quboToDiracQuintic_fourBody, quboToDiracQuintic_fiveBody, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : ∑ i : ι, x i = R := sum_eq_of_mem_scaledSimplex hx
  have hlin : (∑ i : ι, (b i + c₀ / R) * x i) = (∑ i : ι, b i * x i) + c₀ := by
    calc (∑ i : ι, (b i + c₀ / R) * x i)
        = (∑ i : ι, b i * x i) + (c₀ / R) * ∑ i : ι, x i := by
          simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ i : ι, b i * x i) + c₀ := by rw [hsum, div_mul_cancel₀ c₀ hR]
  have hswap : (∑ i : ι, ∑ j : ι, A j i * x i * x j) = ∑ i : ι, ∑ j : ι, A i j * x i * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : (∑ i : ι, ∑ j : ι, (A i j + A j i) / 2 * (x i * x j)) =
      ∑ i : ι, ∑ j : ι, A i j * x i * x j := by
    have hsplit : (∑ i : ι, ∑ j : ι, (A i j + A j i) / 2 * (x i * x j)) =
        (1 / 2) * (∑ i : ι, ∑ j : ι, A i j * x i * x j) +
          (1 / 2) * (∑ i : ι, ∑ j : ι, A j i * x i * x j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hswap]; ring
  linarith

/-- Sharpness of `R ≠ 0` in `diracQuinticEnergy_quboToDiracQuintic`: at `R = 0`, the unique point
`0 ∈ scaledSimplex ι 0` has `diracQuinticEnergy _ 0 = 0`, whereas `quboObj A b c₀ 0 = c₀ ≠ 0`. -/
theorem diracQuinticEnergy_quboToDiracQuintic_zero_ne [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    (0 : ι → ℝ) ∈ scaledSimplex ι 0 ∧
      diracQuinticEnergy (quboToDiracQuintic 0 A b c₀) 0 ≠
        Optimization.Qubo.quboObj A b c₀ 0 := by
  refine ⟨by rw [scaledSimplex_zero_eq_singleton]; exact Set.mem_singleton 0, ?_⟩
  rw [diracQuinticEnergy_zero, Optimization.Qubo.quboObj_zero]; exact hc₀.symm

end QuboEmbedding

/-! ### 3. MCNF Quadratic Penalty Hamiltonian and Exact Ground-State Equivalence -/

section CapacityPenalty

variable {N K : Type*} [Fintype K] {T : ℕ}

/-- Quadratic vehicle-capacity slack penalty summing squared capacity-slack residuals across all
time steps `t : Fin T` and directed routes `e ∈ net.arcs`. -/
@[expose] def capacitySlackPenalty (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) : ℝ :=
  ∑ t : Fin T, ∑ e ∈ net.arcs,
    (arcCargoLoad net flow t e + (slack t e : ℝ) - (vehicles t e : ℝ) * net.vehicleCap) ^ 2

theorem capacitySlackPenalty_def (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (vehicles slack : Fin T → N × N → ℤ) :
    capacitySlackPenalty net flow vehicles slack =
      ∑ t : Fin T, ∑ e ∈ net.arcs,
        (arcCargoLoad net flow t e + (slack t e : ℝ) -
          (vehicles t e : ℝ) * net.vehicleCap) ^ 2 := rfl

@[simp, grind =] theorem capacitySlackPenalty_apply (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    capacitySlackPenalty net flow vehicles slack =
      ∑ t : Fin T, ∑ e ∈ net.arcs,
        (arcCargoLoad net flow t e + (slack t e : ℝ) -
          (vehicles t e : ℝ) * net.vehicleCap) ^ 2 := rfl

/-- `capacitySlackPenalty` is always nonnegative. -/
theorem capacitySlackPenalty_nonneg (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (vehicles slack : Fin T → N × N → ℤ) : 0 ≤ capacitySlackPenalty net flow vehicles slack := by
  rw [capacitySlackPenalty_def net]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `capacitySlackPenalty` vanishes if and only if the slack equality
`arcCargoLoad net flow t e + slack t e = vehicles t e * net.vehicleCap` holds on `net.arcs`. -/
theorem capacitySlackPenalty_eq_zero_iff (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    capacitySlackPenalty net flow vehicles slack = 0 ↔
      ∀ (t : Fin T), ∀ e ∈ net.arcs,
        arcCargoLoad net flow t e + (slack t e : ℝ) = (vehicles t e : ℝ) * net.vehicleCap := by
  rw [capacitySlackPenalty_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h t e he ↦ ?_, fun h t _ ↦ Finset.sum_eq_zero fun e he ↦ ?_⟩
  · have ht := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h t (Finset.mem_univ t)) e he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  · rw [sub_eq_zero.mpr (h t e he)]; ring

end CapacityPenalty

section ScalingAndSlackDefs

variable {N K : Type*} {T : ℕ}

/-- Integrality condition on network capacity, commodity load sizes, and nodal supply/demand
profiles ensuring all MCNF constraint residuals take integer values. -/
@[expose] def IsIntegrallyScaled (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) : Prop :=
  (∃ W : ℤ, net.vehicleCap = (W : ℝ)) ∧
    (∀ k : K, ∃ L : ℤ, net.loadSize k = (L : ℝ)) ∧
    (∀ (k : K) (t : Fin T) (i : N), ∃ b : ℤ, d k t i = (b : ℝ))

theorem isIntegrallyScaled_def (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) :
    IsIntegrallyScaled net d =
      ((∃ W : ℤ, net.vehicleCap = (W : ℝ)) ∧ (∀ k : K, ∃ L : ℤ, net.loadSize k = (L : ℝ)) ∧
        (∀ (k : K) (t : Fin T) (i : N), ∃ b : ℤ, d k t i = (b : ℝ))) := rfl

@[grind =] theorem isIntegrallyScaled_iff (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) :
    IsIntegrallyScaled net d ↔
      (∃ W : ℤ, net.vehicleCap = (W : ℝ)) ∧ (∀ k : K, ∃ L : ℤ, net.loadSize k = (L : ℝ)) ∧
        (∀ (k : K) (t : Fin T) (i : N), ∃ b : ℤ, d k t i = (b : ℝ)) := Iff.rfl

/-- Nonnegativity of integer capacity-slack variables along all directed routes in `arcs`. -/
@[expose] def IsNonnegSlack (arcs : Finset (N × N)) (slack : Fin T → N × N → ℤ) : Prop :=
  ∀ (t : Fin T), ∀ e ∈ arcs, 0 ≤ slack t e

theorem isNonnegSlack_def (arcs : Finset (N × N)) (slack : Fin T → N × N → ℤ) :
    IsNonnegSlack arcs slack = ∀ (t : Fin T), ∀ e ∈ arcs, 0 ≤ slack t e := rfl

@[grind =] theorem isNonnegSlack_iff (arcs : Finset (N × N)) (slack : Fin T → N × N → ℤ) :
    IsNonnegSlack arcs slack ↔ ∀ (t : Fin T), ∀ e ∈ arcs, 0 ≤ slack t e := Iff.rfl

/-- The identically zero integer slack schedule satisfies `IsNonnegSlack`. -/
theorem isNonnegSlack_zero (arcs : Finset (N × N)) :
    IsNonnegSlack arcs (0 : Fin T → N × N → ℤ) := fun _ _ _ ↦ le_rfl

end ScalingAndSlackDefs

section FullPenaltyHamiltonian

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] {T : ℕ}

/-- Quadratic nodal flow-conservation penalty summing squared flow-balance residuals across all
commodities `k : K`, time steps `t : Fin T`, and depots `i : N`. -/
@[expose] def flowBalancePenalty (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) : ℝ :=
  ∑ k : K, ∑ t : Fin T, ∑ i : N,
    (outflowLoad net flow k t i - delayedInflowLoad net flow k t i - d k t i) ^ 2

theorem flowBalancePenalty_def (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) :
    flowBalancePenalty net d flow =
      ∑ k : K, ∑ t : Fin T, ∑ i : N,
        (outflowLoad net flow k t i - delayedInflowLoad net flow k t i - d k t i) ^ 2 := rfl

@[simp, grind =] theorem flowBalancePenalty_apply (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (flow : K → Fin T → N × N → ℤ) :
    flowBalancePenalty net d flow =
      ∑ k : K, ∑ t : Fin T, ∑ i : N,
        (outflowLoad net flow k t i - delayedInflowLoad net flow k t i - d k t i) ^ 2 := rfl

/-- Total quadratic MCNF constraint penalty `P_2 = flowBalancePenalty + capacitySlackPenalty`. -/
@[expose] def mcnfConstraintPenalty (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) : ℝ :=
  flowBalancePenalty net d flow + capacitySlackPenalty net flow vehicles slack

theorem mcnfConstraintPenalty_def (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    mcnfConstraintPenalty net d flow vehicles slack =
      flowBalancePenalty net d flow + capacitySlackPenalty net flow vehicles slack := rfl

@[simp, grind =] theorem mcnfConstraintPenalty_apply (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (flow : K → Fin T → N × N → ℤ)
    (vehicles slack : Fin T → N × N → ℤ) :
    mcnfConstraintPenalty net d flow vehicles slack =
      flowBalancePenalty net d flow + capacitySlackPenalty net flow vehicles slack := rfl

/-- Quadratic penalty Hamiltonian `H(x, z) = P_1(x, z) + α P_2(x, z)` combining the MCNF vehicle
transportation cost `objectiveCost net vehicles` with penalty multiplier `α` times
`mcnfConstraintPenalty`. -/
@[expose] def mcnfHamiltonian (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) : ℝ :=
  objectiveCost net vehicles + α * mcnfConstraintPenalty net d flow vehicles slack

theorem mcnfHamiltonian_def (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    mcnfHamiltonian net d α flow vehicles slack =
      objectiveCost net vehicles + α * mcnfConstraintPenalty net d flow vehicles slack := rfl

@[simp, grind =] theorem mcnfHamiltonian_apply (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (α : ℝ) (flow : K → Fin T → N × N → ℤ)
    (vehicles slack : Fin T → N × N → ℤ) :
    mcnfHamiltonian net d α flow vehicles slack =
      objectiveCost net vehicles + α * mcnfConstraintPenalty net d flow vehicles slack := rfl

/-- `flowBalancePenalty` is always nonnegative. -/
theorem flowBalancePenalty_nonneg (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) : 0 ≤ flowBalancePenalty net d flow := by
  rw [flowBalancePenalty_def net]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _

/-- `mcnfConstraintPenalty` is always nonnegative. -/
theorem mcnfConstraintPenalty_nonneg (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    0 ≤ mcnfConstraintPenalty net d flow vehicles slack :=
  add_nonneg (flowBalancePenalty_nonneg net d flow)
    (capacitySlackPenalty_nonneg net flow vehicles slack)

/-- `flowBalancePenalty` vanishes if and only if `IsFlowConserved net d flow` holds. -/
theorem flowBalancePenalty_eq_zero_iff (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) :
    flowBalancePenalty net d flow = 0 ↔ IsFlowConserved net d flow := by
  rw [flowBalancePenalty_def, isFlowConserved_iff, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h k t i ↦ ?_, fun h k _ ↦ Finset.sum_eq_zero fun t _ ↦
    Finset.sum_eq_zero fun i _ ↦ ?_⟩
  · have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp (h k (Finset.mem_univ k)) t (Finset.mem_univ t)
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hk i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  · rw [sub_eq_zero.mpr (h k t i)]; ring

/-- `mcnfConstraintPenalty` vanishes if and only if nodal flow conservation holds everywhere and
the capacity-slack equality holds along every route in `net.arcs`. -/
theorem mcnfConstraintPenalty_eq_zero_iff (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    mcnfConstraintPenalty net d flow vehicles slack = 0 ↔
      IsFlowConserved net d flow ∧
        ∀ (t : Fin T), ∀ e ∈ net.arcs,
          arcCargoLoad net flow t e + (slack t e : ℝ) = (vehicles t e : ℝ) * net.vehicleCap := by
  rw [mcnfConstraintPenalty_def, add_eq_zero_iff_of_nonneg (flowBalancePenalty_nonneg net d flow)
    (capacitySlackPenalty_nonneg net flow vehicles slack), flowBalancePenalty_eq_zero_iff,
    capacitySlackPenalty_eq_zero_iff]

/-- Whenever `mcnfConstraintPenalty` vanishes, `mcnfHamiltonian` reduces to `objectiveCost`. -/
theorem mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} (α : ℝ) {flow : K → Fin T → N × N → ℤ}
    {vehicles slack : Fin T → N × N → ℤ}
    (hPen : mcnfConstraintPenalty net d flow vehicles slack = 0) :
    mcnfHamiltonian net d α flow vehicles slack = objectiveCost net vehicles := by
  rw [mcnfHamiltonian_def, hPen, mul_zero, add_zero]

/-- For `0 ≤ α`, `objectiveCost net vehicles ≤ mcnfHamiltonian net d α flow vehicles slack`. -/
theorem objectiveCost_le_mcnfHamiltonian_of_nonneg (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) {α : ℝ} (hα : 0 ≤ α) (flow : K → Fin T → N × N → ℤ)
    (vehicles slack : Fin T → N × N → ℤ) :
    objectiveCost net vehicles ≤ mcnfHamiltonian net d α flow vehicles slack := by
  rw [mcnfHamiltonian_def]
  exact le_add_of_nonneg_right
    (mul_nonneg hα (mcnfConstraintPenalty_nonneg net d flow vehicles slack))

/-- Exact slack-feasibility equivalence: under integral vehicle capacity and commodity load sizes,
`(flow, vehicles)` is MCNF-feasible if and only if it is nonnegative and admits a nonnegative
integer slack schedule `slack` on `net.arcs` with zero `mcnfConstraintPenalty`. -/
theorem isMCNFFeasible_iff_exists_slack {net : LogisticsNetwork N K} {d : K → Fin T → N → ℝ}
    {flow : K → Fin T → N × N → ℤ} {vehicles : Fin T → N × N → ℤ}
    (hW : ∃ W : ℤ, net.vehicleCap = (W : ℝ)) (hL : ∀ k : K, ∃ L : ℤ, net.loadSize k = (L : ℝ)) :
    IsMCNFFeasible net d flow vehicles ↔
      IsNonnegSchedule net flow vehicles ∧
        ∃ slack : Fin T → N × N → ℤ,
          (∀ t, ∀ e ∈ net.arcs, 0 ≤ slack t e) ∧
            mcnfConstraintPenalty net d flow vehicles slack = 0 := by
  rw [isMCNFFeasible_iff]
  constructor
  · rintro ⟨hCons, hCap, hNonneg⟩
    obtain ⟨W, hW_eq⟩ := hW
    choose L hL_eq using hL
    let slack : Fin T → N × N → ℤ := fun t e ↦ vehicles t e * W - ∑ k : K, flow k t e * L k
    have hcargo : ∀ (t : Fin T) (e : N × N),
        arcCargoLoad net flow t e = ((∑ k : K, flow k t e * L k : ℤ) : ℝ) := fun t e ↦ by
      rw [arcCargoLoad_def, Int.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hL_eq k, Int.cast_mul]
    refine ⟨hNonneg, slack, fun t e he ↦ ?_, ?_⟩
    · have hle := (isCapacityFeasible_iff net flow vehicles).mp hCap t e he
      rw [hcargo t e, hW_eq, ← Int.cast_mul] at hle
      have hle_int := Int.cast_le.mp hle
      dsimp only [slack]; omega
    · rw [mcnfConstraintPenalty_eq_zero_iff]
      refine ⟨hCons, fun t e _ ↦ ?_⟩
      rw [hcargo t e, hW_eq]; dsimp only [slack]; push_cast; ring
  · rintro ⟨hNonneg, slack, hSlack, hPen⟩
    obtain ⟨hCons, hCapEq⟩ := (mcnfConstraintPenalty_eq_zero_iff net d flow vehicles slack).mp hPen
    refine ⟨hCons, (isCapacityFeasible_iff net flow vehicles).mpr fun t e he ↦ ?_, hNonneg⟩
    have hsl : (0 : ℝ) ≤ (slack t e : ℝ) := Int.cast_nonneg (hSlack t e he)
    linarith [hCapEq t e he]

private lemma one_le_sum_sq_of_int_val {α : Type*} {s : Finset α} {f : α → ℝ}
    (hint : ∀ a ∈ s, ∃ m : ℤ, f a = (m : ℝ)) (hne : ∑ a ∈ s, f a ^ 2 ≠ 0) :
    1 ≤ ∑ a ∈ s, f a ^ 2 := by
  obtain ⟨a₀, ha₀, hfa₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨m, hm⟩ := hint a₀ ha₀
  have hm0 : m ≠ 0 := fun h0 ↦ hfa₀ (by simp [hm, h0])
  have hm_sq : (1 : ℤ) ≤ m ^ 2 := by
    have habs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    nlinarith [sq_abs m]
  have hr₀ : (1 : ℝ) ≤ f a₀ ^ 2 := by rw [hm]; exact_mod_cast hm_sq
  exact hr₀.trans (Finset.single_le_sum (fun a _ ↦ sq_nonneg (f a)) ha₀)

/-- Integral penalty violation gap: under `IsIntegrallyScaled net d`, every nonzero value of
`mcnfConstraintPenalty` is at least `1`. -/
theorem one_le_mcnfConstraintPenalty_of_ne_zero {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {flow : K → Fin T → N × N → ℤ}
    {vehicles slack : Fin T → N × N → ℤ} (hInt : IsIntegrallyScaled net d)
    (hne : mcnfConstraintPenalty net d flow vehicles slack ≠ 0) :
    1 ≤ mcnfConstraintPenalty net d flow vehicles slack := by
  obtain ⟨⟨W, hW⟩, hL_all, hb_all⟩ := (isIntegrallyScaled_iff net d).mp hInt
  choose L hL using hL_all
  choose b hb using hb_all
  rw [mcnfConstraintPenalty_def] at hne ⊢
  by_cases hfb : flowBalancePenalty net d flow ≠ 0
  · rw [flowBalancePenalty_def] at hfb
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfb
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk₀
    have hge1 : 1 ≤ ∑ i : N,
        (outflowLoad net flow k₀ t₀ i - delayedInflowLoad net flow k₀ t₀ i - d k₀ t₀ i) ^ 2 := by
      refine one_le_sum_sq_of_int_val (fun i _ ↦ ?_) ht₀
      refine ⟨(∑ e ∈ net.arcs.filter (fun e ↦ e.1 = i), flow k₀ t₀ e * L k₀) -
        (∑ e ∈ net.arcs.filter (fun e ↦ e.2 = i),
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 + net.transitTime e = t₀.1),
            flow k₀ s e * L k₀) - b k₀ t₀ i, ?_⟩
      rw [outflowLoad_def, delayedInflowLoad_def, hb k₀ t₀ i]; push_cast; simp_rw [hL k₀]
    have ht_le := Finset.single_le_sum (f := fun t : Fin T ↦ ∑ i : N,
      (outflowLoad net flow k₀ t i - delayedInflowLoad net flow k₀ t i - d k₀ t i) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t₀)
    have hk_le := Finset.single_le_sum (f := fun k : K ↦ ∑ t : Fin T, ∑ i : N,
      (outflowLoad net flow k t i - delayedInflowLoad net flow k t i - d k t i) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k₀)
    rw [flowBalancePenalty_def]
    linarith [hge1.trans (ht_le.trans hk_le), capacitySlackPenalty_nonneg net flow vehicles slack]
  · push Not at hfb
    have hcs : capacitySlackPenalty net flow vehicles slack ≠ 0 := fun h0 ↦
      hne (by rw [hfb, h0, add_zero])
    rw [capacitySlackPenalty_def] at hcs
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcs
    have hge1 : 1 ≤ ∑ e ∈ net.arcs,
        (arcCargoLoad net flow t₀ e + (slack t₀ e : ℝ) -
          (vehicles t₀ e : ℝ) * net.vehicleCap) ^ 2 := by
      refine one_le_sum_sq_of_int_val (fun e _ ↦ ?_) ht₀
      refine ⟨(∑ k : K, flow k t₀ e * L k) + slack t₀ e - vehicles t₀ e * W, ?_⟩
      rw [arcCargoLoad_def, hW]; push_cast; congr 2
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hL k]
    have ht_le := Finset.single_le_sum (f := fun t : Fin T ↦ ∑ e ∈ net.arcs,
      (arcCargoLoad net flow t e + (slack t e : ℝ) - (vehicles t e : ℝ) * net.vehicleCap) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t₀)
    rw [capacitySlackPenalty_def]
    linarith [hge1.trans ht_le, flowBalancePenalty_nonneg net d flow]

/-- Exact penalty feasibility under an arbitrary positive constraint-violation gap `δ > 0`:
if `B / δ < α` (with `0 ≤ B`), any nonnegative schedule whose `mcnfHamiltonian` does not exceed `B`
satisfies `mcnfConstraintPenalty = 0`. -/
theorem mcnfConstraintPenalty_eq_zero_of_mcnfHamiltonian_le_of_gap {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {B δ α : ℝ} {flow : K → Fin T → N × N → ℤ}
    {vehicles slack : Fin T → N × N → ℤ} (hδ : 0 < δ)
    (hGap : ∀ f v s, IsNonnegSchedule net f v → IsNonnegSlack net.arcs s →
      mcnfConstraintPenalty net d f v s ≠ 0 → δ ≤ mcnfConstraintPenalty net d f v s)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e) (hB : 0 ≤ B) (hα : B / δ < α)
    (hNonneg : IsNonnegSchedule net flow vehicles)
    (hSlack : IsNonnegSlack net.arcs slack)
    (hLe : mcnfHamiltonian net d α flow vehicles slack ≤ B) :
    mcnfConstraintPenalty net d flow vehicles slack = 0 := by
  by_contra hne
  have hBdiv : 0 ≤ B / δ := div_nonneg hB hδ.le
  have hα_pos : 0 < α := lt_of_le_of_lt hBdiv hα
  have hgap : δ ≤ mcnfConstraintPenalty net d flow vehicles slack :=
    hGap flow vehicles slack hNonneg hSlack hne
  have hδα : B < α * δ := (div_lt_iff₀ hδ).mp hα
  have hpen : α * δ ≤ α * mcnfConstraintPenalty net d flow vehicles slack :=
    mul_le_mul_of_nonneg_left hgap hα_pos.le
  have hobj : 0 ≤ objectiveCost net vehicles :=
    objectiveCost_nonneg net vehicles hCost ((isNonnegSchedule_iff net flow vehicles).mp hNonneg).2
  rw [mcnfHamiltonian_def] at hLe
  linarith

/-- Exact penalty feasibility: under integral scaling, nonnegative route costs, and penalty weight
`B < α` (with `0 ≤ B`), any nonnegative schedule whose `mcnfHamiltonian` does not exceed `B`
satisfies `mcnfConstraintPenalty = 0`. -/
theorem mcnfConstraintPenalty_eq_zero_of_mcnfHamiltonian_le {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {B α : ℝ} {flow : K → Fin T → N × N → ℤ}
    {vehicles slack : Fin T → N × N → ℤ} (hInt : IsIntegrallyScaled net d)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e) (hB : 0 ≤ B) (hα : B < α)
    (hNonneg : IsNonnegSchedule net flow vehicles)
    (hLe : mcnfHamiltonian net d α flow vehicles slack ≤ B) :
    mcnfConstraintPenalty net d flow vehicles slack = 0 := by
  by_contra hne
  have hα_pos : 0 < α := lt_of_le_of_lt hB hα
  have hgap : 1 ≤ mcnfConstraintPenalty net d flow vehicles slack :=
    one_le_mcnfConstraintPenalty_of_ne_zero hInt hne
  have hpen : α ≤ α * mcnfConstraintPenalty net d flow vehicles slack := by nlinarith
  have hobj : 0 ≤ objectiveCost net vehicles :=
    objectiveCost_nonneg net vehicles hCost ((isNonnegSchedule_iff net flow vehicles).mp hNonneg).2
  rw [mcnfHamiltonian_def] at hLe
  linarith

/-- Ground-state optimality of a nonnegative schedule `(flow, vehicles, slack)` for
`mcnfHamiltonian net d α` over all nonnegative integer flow, vehicle, and slack schedules. -/
@[expose] def IsMCNFGroundState (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) : Prop :=
  IsNonnegSchedule net flow vehicles ∧ IsNonnegSlack net.arcs slack ∧
    ∀ (flow' : K → Fin T → N × N → ℤ) (vehicles' slack' : Fin T → N × N → ℤ),
      IsNonnegSchedule net flow' vehicles' → IsNonnegSlack net.arcs slack' →
        mcnfHamiltonian net d α flow vehicles slack ≤
          mcnfHamiltonian net d α flow' vehicles' slack'

theorem isMCNFGroundState_def (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    IsMCNFGroundState net d α flow vehicles slack =
      (IsNonnegSchedule net flow vehicles ∧ IsNonnegSlack net.arcs slack ∧
        ∀ (flow' : K → Fin T → N × N → ℤ) (vehicles' slack' : Fin T → N × N → ℤ),
          IsNonnegSchedule net flow' vehicles' → IsNonnegSlack net.arcs slack' →
            mcnfHamiltonian net d α flow vehicles slack ≤
              mcnfHamiltonian net d α flow' vehicles' slack') := rfl

@[grind =] theorem isMCNFGroundState_iff (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (α : ℝ) (flow : K → Fin T → N × N → ℤ)
    (vehicles slack : Fin T → N × N → ℤ) :
    IsMCNFGroundState net d α flow vehicles slack ↔
      IsNonnegSchedule net flow vehicles ∧ IsNonnegSlack net.arcs slack ∧
        ∀ (flow' : K → Fin T → N × N → ℤ) (vehicles' slack' : Fin T → N × N → ℤ),
          IsNonnegSchedule net flow' vehicles' → IsNonnegSlack net.arcs slack' →
            mcnfHamiltonian net d α flow vehicles slack ≤
              mcnfHamiltonian net d α flow' vehicles' slack' := Iff.rfl

/-- Any two ground states of `mcnfHamiltonian net d α` have equal Hamiltonian energy. -/
theorem IsMCNFGroundState.mcnfHamiltonian_eq {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {α : ℝ} {f₁ f₂ : K → Fin T → N × N → ℤ}
    {v₁ s₁ v₂ s₂ : Fin T → N × N → ℤ} (h₁ : IsMCNFGroundState net d α f₁ v₁ s₁)
    (h₂ : IsMCNFGroundState net d α f₂ v₂ s₂) :
    mcnfHamiltonian net d α f₁ v₁ s₁ = mcnfHamiltonian net d α f₂ v₂ s₂ :=
  le_antisymm (h₁.2.2 f₂ v₂ s₂ h₂.1 h₂.2.1) (h₂.2.2 f₁ v₁ s₁ h₁.1 h₁.2.1)

/-- General exact ground-state equivalence theorem over an arbitrary positive constraint-violation
gap `δ > 0`: under integral capacity and load sizes, nonnegative route costs on `net.arcs`, and
penalty multiplier `objectiveCost net vehicles₀ / δ < α` for a feasible reference schedule
`(flow₀, vehicles₀)`, ground states of `mcnfHamiltonian net d α` coincide with MCNF-optimal
schedules paired with nonnegative slack achieving zero constraint penalty. -/
theorem isMCNFGroundState_iff_isMCNFOptimal_of_gap {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {δ α : ℝ} {flow₀ : K → Fin T → N × N → ℤ}
    {vehicles₀ : Fin T → N × N → ℤ}
    (hW : ∃ W : ℤ, net.vehicleCap = (W : ℝ)) (hL : ∀ k : K, ∃ L : ℤ, net.loadSize k = (L : ℝ))
    (hδ : 0 < δ)
    (hGap : ∀ f v s, IsNonnegSchedule net f v → IsNonnegSlack net.arcs s →
      mcnfConstraintPenalty net d f v s ≠ 0 → δ ≤ mcnfConstraintPenalty net d f v s)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e)
    (hFeas₀ : IsMCNFFeasible net d flow₀ vehicles₀) (hα : objectiveCost net vehicles₀ / δ < α)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    IsMCNFGroundState net d α flow vehicles slack ↔
      IsMCNFOptimal net d flow vehicles ∧ IsNonnegSlack net.arcs slack ∧
        mcnfConstraintPenalty net d flow vehicles slack = 0 := by
  obtain ⟨hNonneg₀, slack₀, hSlack₀, hPen₀⟩ :=
    (isMCNFFeasible_iff_exists_slack hW hL).mp hFeas₀
  have hB_nonneg : 0 ≤ objectiveCost net vehicles₀ :=
    objectiveCost_nonneg net vehicles₀ hCost
      ((isNonnegSchedule_iff net flow₀ vehicles₀).mp hNonneg₀).2
  constructor
  · rintro ⟨hNonneg, hSlack, hMin⟩
    have hLe₀ : mcnfHamiltonian net d α flow vehicles slack ≤ objectiveCost net vehicles₀ := by
      have h := hMin flow₀ vehicles₀ slack₀ hNonneg₀
        ((isNonnegSlack_iff net.arcs slack₀).mpr hSlack₀)
      rwa [mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero α hPen₀] at h
    have hPen : mcnfConstraintPenalty net d flow vehicles slack = 0 :=
      mcnfConstraintPenalty_eq_zero_of_mcnfHamiltonian_le_of_gap hδ hGap hCost hB_nonneg hα
        hNonneg hSlack hLe₀
    have hFeas : IsMCNFFeasible net d flow vehicles :=
      (isMCNFFeasible_iff_exists_slack hW hL).mpr
        ⟨hNonneg, slack, (isNonnegSlack_iff net.arcs slack).mp hSlack, hPen⟩
    refine ⟨(isMCNFOptimal_iff net d flow vehicles).mpr ⟨hFeas, fun flow' vehicles' hFeas' ↦ ?_⟩,
      hSlack, hPen⟩
    obtain ⟨hNonneg', slack', hSlack', hPen'⟩ :=
      (isMCNFFeasible_iff_exists_slack hW hL).mp hFeas'
    have h := hMin flow' vehicles' slack' hNonneg'
      ((isNonnegSlack_iff net.arcs slack').mpr hSlack')
    rwa [mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero α hPen,
      mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero α hPen'] at h
  · rintro ⟨hOpt, hSlack, hPen⟩
    obtain ⟨hFeas, hOptLe⟩ := (isMCNFOptimal_iff net d flow vehicles).mp hOpt
    obtain ⟨_, _, hNonneg⟩ := (isMCNFFeasible_iff net d flow vehicles).mp hFeas
    refine ⟨hNonneg, hSlack, fun flow' vehicles' slack' hNonneg' hSlack' ↦ ?_⟩
    rw [mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero α hPen]
    by_cases hPen' : mcnfConstraintPenalty net d flow' vehicles' slack' = 0
    · rw [mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero α hPen']
      exact hOptLe flow' vehicles' ((isMCNFFeasible_iff_exists_slack hW hL).mpr
        ⟨hNonneg', slack', (isNonnegSlack_iff net.arcs slack').mp hSlack', hPen'⟩)
    · have hGt₀ : objectiveCost net vehicles₀ <
          mcnfHamiltonian net d α flow' vehicles' slack' := by
        by_contra hNotGt; push Not at hNotGt
        exact hPen' (mcnfConstraintPenalty_eq_zero_of_mcnfHamiltonian_le_of_gap hδ hGap
          hCost hB_nonneg hα hNonneg' hSlack' hNotGt)
      exact (hOptLe flow₀ vehicles₀ hFeas₀).trans hGt₀.le

/-- Exact ground-state equivalence theorem: under integral scaling, nonnegative route costs on
`net.arcs`, and penalty multiplier `objectiveCost net vehicles₀ < α` for a feasible reference
schedule `(flow₀, vehicles₀)`, ground states of `mcnfHamiltonian net d α` coincide with
MCNF-optimal schedules paired with nonnegative slack achieving zero constraint penalty. -/
theorem isMCNFGroundState_iff_isMCNFOptimal {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {α : ℝ} {flow₀ : K → Fin T → N × N → ℤ}
    {vehicles₀ : Fin T → N × N → ℤ} (hInt : IsIntegrallyScaled net d)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e)
    (hFeas₀ : IsMCNFFeasible net d flow₀ vehicles₀) (hα : objectiveCost net vehicles₀ < α)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    IsMCNFGroundState net d α flow vehicles slack ↔
      IsMCNFOptimal net d flow vehicles ∧ IsNonnegSlack net.arcs slack ∧
        mcnfConstraintPenalty net d flow vehicles slack = 0 := by
  obtain ⟨hW, hL, _⟩ := (isIntegrallyScaled_iff net d).mp hInt
  exact isMCNFGroundState_iff_isMCNFOptimal_of_gap hW hL zero_lt_one
    (fun _ _ _ _ _ hne ↦ one_le_mcnfConstraintPenalty_of_ne_zero hInt hne)
    hCost hFeas₀ (by rwa [div_one]) flow vehicles slack

/-- Unconditional ground-state existence for `mcnfHamiltonian net d α` under an arbitrary positive
constraint-violation gap `δ > 0`. -/
theorem exists_isMCNFGroundState_of_gap {net : LogisticsNetwork N K} {d : K → Fin T → N → ℝ}
    {δ α : ℝ} {flow₀ : K → Fin T → N × N → ℤ} {vehicles₀ : Fin T → N × N → ℤ}
    (hW : ∃ W : ℤ, net.vehicleCap = (W : ℝ)) (hL : ∀ k : K, ∃ L : ℤ, net.loadSize k = (L : ℝ))
    (hδ : 0 < δ)
    (hGap : ∀ f v s, IsNonnegSchedule net f v → IsNonnegSlack net.arcs s →
      mcnfConstraintPenalty net d f v s ≠ 0 → δ ≤ mcnfConstraintPenalty net d f v s)
    (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e)
    (hFeas₀ : IsMCNFFeasible net d flow₀ vehicles₀) (hα : objectiveCost net vehicles₀ / δ < α) :
    ∃ flow vehicles slack, IsMCNFGroundState net d α flow vehicles slack := by
  obtain ⟨flow, vehicles, hOpt⟩ := exists_isMCNFOptimal net d hCost ⟨flow₀, vehicles₀, hFeas₀⟩
  obtain ⟨hFeas, _⟩ := (isMCNFOptimal_iff net d flow vehicles).mp hOpt
  obtain ⟨_, slack, hSlack, hPen⟩ := (isMCNFFeasible_iff_exists_slack hW hL).mp hFeas
  exact ⟨flow, vehicles, slack,
    (isMCNFGroundState_iff_isMCNFOptimal_of_gap hW hL hδ hGap hCost hFeas₀ hα
      flow vehicles slack).mpr
      ⟨hOpt, (isNonnegSlack_iff net.arcs slack).mpr hSlack, hPen⟩⟩

/-- Unconditional ground-state existence for `mcnfHamiltonian net d α` under integral scaling,
nonnegative route costs, a feasible reference schedule `(flow₀, vehicles₀)`, and
`objectiveCost net vehicles₀ < α`. -/
theorem exists_isMCNFGroundState {net : LogisticsNetwork N K} {d : K → Fin T → N → ℝ} {α : ℝ}
    {flow₀ : K → Fin T → N × N → ℤ} {vehicles₀ : Fin T → N × N → ℤ}
    (hInt : IsIntegrallyScaled net d) (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e)
    (hFeas₀ : IsMCNFFeasible net d flow₀ vehicles₀) (hα : objectiveCost net vehicles₀ < α) :
    ∃ flow vehicles slack, IsMCNFGroundState net d α flow vehicles slack :=
  exists_isMCNFGroundState_of_gap hInt.1 hInt.2.1 zero_lt_one
    (fun _ _ _ _ _ hne ↦ one_le_mcnfConstraintPenalty_of_ne_zero hInt hne)
    hCost hFeas₀ (by rwa [div_one])

end FullPenaltyHamiltonian

/-! ### 4. Concrete Non-Vacuity and Penalty-Threshold Sharpness on `twoHopNetwork` -/

section TwoHopHamiltonianWitness

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ t : Fin 3, P t
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- The multi-depot, multi-commodity delayed benchmark `(twoHopNetwork, twoHopDemand)` satisfies
`IsIntegrallyScaled`. -/
theorem isIntegrallyScaled_twoHop : IsIntegrallyScaled twoHopNetwork twoHopDemand := by
  have hCap : ∃ W : ℤ, twoHopNetwork.vehicleCap = (W : ℝ) := by
    have hc : twoHopNetwork.vehicleCap = 30 := rfl
    exact ⟨30, by rw [hc]; norm_num⟩
  have hLoad : ∀ k : Fin 2, ∃ L : ℤ, twoHopNetwork.loadSize k = (L : ℝ) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hl : twoHopNetwork.loadSize 0 = 10 := rfl; exact ⟨10, by rw [hl]; norm_num⟩
    · have hl : twoHopNetwork.loadSize 1 = 20 := rfl; exact ⟨20, by rw [hl]; norm_num⟩
  refine ⟨hCap, hLoad, fun k t i ↦ ?_⟩
  obtain ⟨L, hLk⟩ := hLoad k
  have hd : twoHopDemand k t i =
      unitSupplyDemand (fun _ s j ↦ if s = 0 ∧ j = 0 then .origin
        else if s = 2 ∧ j = 2 then .destination else .intermediate)
          twoHopNetwork.loadSize k t i := rfl
  refine ⟨roleSign (if t = 0 ∧ i = 0 then .origin
      else if t = 2 ∧ i = 2 then .destination else .intermediate) * L, ?_⟩
  rw [hd, unitSupplyDemand_def, hLk, Int.cast_mul]

/-- Every route in `twoHopNetwork.arcs` has nonnegative traversal cost. -/
theorem arcCost_twoHop_nonneg : ∀ e ∈ twoHopNetwork.arcs, 0 ≤ twoHopNetwork.arcCost e := by
  have harcs : twoHopNetwork.arcs = {(0, 1), (1, 2)} := rfl
  intro e he; rw [harcs] at he
  rcases Finset.mem_insert.mp he with rfl | he'
  · have hc : twoHopNetwork.arcCost (0, 1) = 4 := rfl; rw [hc]; norm_num
  · rcases Finset.mem_singleton.mp he' with rfl
    have hc : twoHopNetwork.arcCost (1, 2) = 2 := rfl; rw [hc]; norm_num

private lemma twoHop_cap_eq (t : Fin 3) (e : Fin 3 × Fin 3) (f0 f1 v : ℤ)
    (hf0 : twoHopFlow 0 t e = f0) (hf1 : twoHopFlow 1 t e = f1) (hv : twoHopVehicles t e = v)
    (hsum : f0 * 10 + f1 * 20 = v * 30) :
    arcCargoLoad twoHopNetwork twoHopFlow t e +
      ((0 : Fin 3 → Fin 3 × Fin 3 → ℤ) t e : ℝ) =
      (twoHopVehicles t e : ℝ) * twoHopNetwork.vehicleCap := by
  have hW : twoHopNetwork.vehicleCap = 30 := rfl
  have hL0 : twoHopNetwork.loadSize 0 = 10 := rfl
  have hL1 : twoHopNetwork.loadSize 1 = 20 := rfl
  rw [arcCargoLoad_def, Fin.sum_univ_two, hL0, hL1, hW, hf0, hf1, hv]
  have hcast : (f0 : ℝ) * 10 + (f1 : ℝ) * 20 = (v : ℝ) * 30 := by exact_mod_cast hsum
  simpa using hcast

/-- `(twoHopFlow, twoHopVehicles)` achieves exact capacity tightness (`slack = 0`) with zero
`mcnfConstraintPenalty` on `twoHopNetwork`. -/
theorem mcnfConstraintPenalty_twoHop_zero :
    mcnfConstraintPenalty twoHopNetwork twoHopDemand twoHopFlow twoHopVehicles 0 = 0 := by
  obtain ⟨hFeas, _⟩ := (isMCNFOptimal_iff _ _ _ _).mp isMCNFOptimal_twoHop.1
  obtain ⟨hCons, _, _⟩ := (isMCNFFeasible_iff _ _ _ _).mp hFeas
  rw [mcnfConstraintPenalty_eq_zero_iff]
  refine ⟨hCons, forall_fin_three ?_ ?_ ?_⟩ <;> intro e he
  · have harcs : twoHopNetwork.arcs = {(0, 1), (1, 2)} := rfl; rw [harcs] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact twoHop_cap_eq 0 (0, 1) 1 1 1 rfl rfl rfl rfl
    · rcases Finset.mem_singleton.mp he' with rfl
      exact twoHop_cap_eq 0 (1, 2) 0 0 0 rfl rfl rfl rfl
  · have harcs : twoHopNetwork.arcs = {(0, 1), (1, 2)} := rfl; rw [harcs] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact twoHop_cap_eq 1 (0, 1) 0 0 0 rfl rfl rfl rfl
    · rcases Finset.mem_singleton.mp he' with rfl
      exact twoHop_cap_eq 1 (1, 2) 1 1 1 rfl rfl rfl rfl
  · have harcs : twoHopNetwork.arcs = {(0, 1), (1, 2)} := rfl; rw [harcs] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact twoHop_cap_eq 2 (0, 1) 0 0 0 rfl rfl rfl rfl
    · rcases Finset.mem_singleton.mp he' with rfl
      exact twoHop_cap_eq 2 (1, 2) 0 0 0 rfl rfl rfl rfl

/-- Concrete intended-domain specialization of `isMCNFGroundState_iff_isMCNFOptimal` on
`twoHopNetwork` for every penalty multiplier `6 < α`: `(twoHopFlow, twoHopVehicles, 0)` is a
ground state of `mcnfHamiltonian` with energy `6`, and ground states characterize MCNF optima. -/
theorem isMCNFGroundState_twoHop_of_six_lt {α : ℝ} (hα : 6 < α) :
    IsMCNFGroundState twoHopNetwork twoHopDemand α twoHopFlow twoHopVehicles 0 ∧
      mcnfHamiltonian twoHopNetwork twoHopDemand α twoHopFlow twoHopVehicles 0 = 6 ∧
      ∀ flow vehicles slack,
        IsMCNFGroundState twoHopNetwork twoHopDemand α flow vehicles slack ↔
          IsMCNFOptimal twoHopNetwork twoHopDemand flow vehicles ∧
            IsNonnegSlack twoHopNetwork.arcs slack ∧
            mcnfConstraintPenalty twoHopNetwork twoHopDemand flow vehicles slack = 0 := by
  obtain ⟨hOpt, hObj⟩ := isMCNFOptimal_twoHop
  obtain ⟨hFeas, _⟩ := (isMCNFOptimal_iff _ _ _ _).mp hOpt
  have hα' : objectiveCost twoHopNetwork twoHopVehicles < α := by rwa [hObj]
  have hIff := fun flow vehicles slack ↦
    isMCNFGroundState_iff_isMCNFOptimal isIntegrallyScaled_twoHop arcCost_twoHop_nonneg hFeas hα'
      flow vehicles slack
  have hGS : IsMCNFGroundState twoHopNetwork twoHopDemand α twoHopFlow twoHopVehicles 0 :=
    (hIff twoHopFlow twoHopVehicles 0).mpr
      ⟨hOpt, isNonnegSlack_zero twoHopNetwork.arcs, mcnfConstraintPenalty_twoHop_zero⟩
  have hEnergy : mcnfHamiltonian twoHopNetwork twoHopDemand α twoHopFlow twoHopVehicles 0 = 6 := by
    rw [mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero α mcnfConstraintPenalty_twoHop_zero, hObj]
  exact ⟨hGS, hEnergy, hIff⟩

/-- Necessity of a sufficiently positive penalty multiplier on `twoHopNetwork`: when
`α * mcnfConstraintPenalty twoHopNetwork twoHopDemand 0 0 0 < 6` (for instance `α ≤ 0`), the
optimal feasible schedule `(twoHopFlow, twoHopVehicles, 0)` is strictly beaten in energy by the
infeasible zero schedule `(0, 0, 0)` and is therefore not a ground state. -/
theorem not_isMCNFGroundState_twoHop_of_lt {α : ℝ}
    (hα : α * mcnfConstraintPenalty twoHopNetwork twoHopDemand 0 0 0 < 6) :
    ¬ IsMCNFGroundState twoHopNetwork twoHopDemand α twoHopFlow twoHopVehicles 0 := by
  intro hGS
  have hNonneg0 : IsNonnegSchedule twoHopNetwork
      (0 : Fin 2 → Fin 3 → Fin 3 × Fin 3 → ℤ) (0 : Fin 3 → Fin 3 × Fin 3 → ℤ) :=
    (isNonnegSchedule_iff _ _ _).mpr ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩
  have hLe := hGS.2.2 0 0 0 hNonneg0 (isNonnegSlack_zero twoHopNetwork.arcs)
  rw [mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero α mcnfConstraintPenalty_twoHop_zero,
    isMCNFOptimal_twoHop.2, mcnfHamiltonian_def, objectiveCost_zero, zero_add] at hLe
  linarith

end TwoHopHamiltonianWitness

section InformalAlphaCounterexample

private def threeHopUnitNet : LogisticsNetwork (Fin 4) Unit where
  arcs := {(0, 1), (1, 2), (2, 3)}
  arcCost _ := 2
  transitTime _ := 1
  vehicleCap := 1
  loadSize _ := 1

private def threeHopDemand (_ : Unit) (t i : Fin 4) : ℝ :=
  if t = 0 ∧ i = 0 then 1 else if t = 3 ∧ i = 3 then -1 else 0

private def threeHopFlow (_ : Unit) (t : Fin 4) (e : Fin 4 × Fin 4) : ℤ :=
  if (t = 0 ∧ e = (0, 1)) ∨ (t = 1 ∧ e = (1, 2)) ∨ (t = 2 ∧ e = (2, 3)) then 1 else 0

private lemma isIntegrallyScaled_threeHop :
    IsIntegrallyScaled threeHopUnitNet threeHopDemand := by
  refine ⟨⟨1, by simp [threeHopUnitNet]⟩, fun _ ↦ ⟨1, by simp [threeHopUnitNet]⟩,
    fun _ t i ↦ ?_⟩
  dsimp only [threeHopDemand]
  split_ifs <;> [exact ⟨1, by norm_num⟩; exact ⟨-1, by norm_num⟩; exact ⟨0, by norm_num⟩]

private lemma isMCNFOptimal_threeHop :
    IsMCNFOptimal threeHopUnitNet threeHopDemand threeHopFlow (threeHopFlow ()) ∧
      objectiveCost threeHopUnitNet (threeHopFlow ()) = 6 := by
  have harcs : threeHopUnitNet.arcs = {(0, 1), (1, 2), (2, 3)} := rfl
  have hsum : ∀ f : Fin 4 × Fin 4 → ℝ,
      ∑ e ∈ threeHopUnitNet.arcs, f e = f (0, 1) + f (1, 2) + f (2, 3) := fun f ↦ by
    rw [harcs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; ring
  have hObj : objectiveCost threeHopUnitNet (threeHopFlow ()) = 6 := by
    rw [objectiveCost_def, Fin.sum_univ_four]
    simp_rw [hsum]
    norm_num [threeHopUnitNet, threeHopFlow]
  have hCons : IsFlowConserved threeHopUnitNet threeHopDemand threeHopFlow := by
    rw [isFlowConserved_iff]
    intro ⟨⟩ t i
    rw [outflowLoad_apply, delayedInflowLoad_apply, harcs]
    simp_rw [Finset.sum_filter]
    fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_four, threeHopUnitNet, threeHopDemand, threeHopFlow]
  have hFeas : IsMCNFFeasible threeHopUnitNet threeHopDemand threeHopFlow (threeHopFlow ()) := by
    refine ⟨hCons, (isCapacityFeasible_iff _ _ _).mpr fun t e he ↦ ?_,
      (isNonnegSchedule_iff _ _ _).mpr ⟨fun _ t e _ ↦ ?_, fun t e _ ↦ ?_⟩⟩
    · rw [harcs] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · fin_cases t <;> norm_num [threeHopUnitNet, threeHopFlow]
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · fin_cases t <;> norm_num [threeHopUnitNet, threeHopFlow]
        · rcases Finset.mem_singleton.mp he'' with rfl
          fin_cases t <;> norm_num [threeHopUnitNet, threeHopFlow]
    · dsimp only [threeHopFlow]; split_ifs <;> omega
    · dsimp only [threeHopFlow]; split_ifs <;> omega
  refine ⟨(isMCNFOptimal_iff _ _ _ _).mpr ⟨hFeas, fun f' v' hFeas' ↦ ?_⟩, hObj⟩
  obtain ⟨hCons', hCap', hNonneg'⟩ := (isMCNFFeasible_iff _ _ _ _).mp hFeas'
  have hc0 := hCons' () 0 0
  have hc1 := hCons' () 1 1
  have hc2 := hCons' () 2 2
  have h01 : (1 : ℝ) ≤ (f' () 0 (0, 1) : ℝ) := by
    have hout : outflowLoad threeHopUnitNet f' () 0 0 = (f' () 0 (0, 1) : ℝ) := by
      rw [outflowLoad_apply, harcs, Finset.sum_filter]
      simp [threeHopUnitNet]
    have hin : delayedInflowLoad threeHopUnitNet f' () 0 0 = 0 :=
      delayedInflowLoad_eq_zero_of_lt threeHopUnitNet f' () 0 0 fun _ _ _ ↦ by
        simp [threeHopUnitNet]
    have hd0 : threeHopDemand () 0 0 = 1 := rfl
    linarith
  have h12 : (1 : ℝ) ≤ (f' () 1 (1, 2) : ℝ) := by
    have hout : outflowLoad threeHopUnitNet f' () 1 1 = (f' () 1 (1, 2) : ℝ) := by
      rw [outflowLoad_apply, harcs, Finset.sum_filter]
      simp [threeHopUnitNet]
    have hin : delayedInflowLoad threeHopUnitNet f' () 1 1 = (f' () 0 (0, 1) : ℝ) := by
      rw [delayedInflowLoad_eq_of_transitTime_eq threeHopUnitNet f' () 1 1
        (fun _ _ _ ↦ rfl) (by decide)]
      rw [harcs, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      simp [threeHopUnitNet]
    have hd1 : threeHopDemand () 1 1 = 0 := rfl
    linarith
  have h23 : (1 : ℝ) ≤ (f' () 2 (2, 3) : ℝ) := by
    have hout : outflowLoad threeHopUnitNet f' () 2 2 = (f' () 2 (2, 3) : ℝ) := by
      rw [outflowLoad_apply, harcs, Finset.sum_filter]
      simp [threeHopUnitNet]
    have hin : delayedInflowLoad threeHopUnitNet f' () 2 2 = (f' () 1 (1, 2) : ℝ) := by
      rw [delayedInflowLoad_eq_of_transitTime_eq threeHopUnitNet f' () 2 2
        (fun _ _ _ ↦ rfl) (by decide)]
      rw [harcs, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      simp [threeHopUnitNet]
    have hd2 : threeHopDemand () 2 2 = 0 := rfl
    linarith
  have hv01 : (1 : ℝ) ≤ (v' 0 (0, 1) : ℝ) := by
    have h := hCap' 0 (0, 1) (by rw [harcs]; decide)
    simp only [arcCargoLoad_apply, Fintype.sum_unique, threeHopUnitNet, mul_one] at h
    have h' : (f' () 0 (0, 1) : ℝ) ≤ (v' 0 (0, 1) : ℝ) := by exact_mod_cast h
    linarith
  have hv12 : (1 : ℝ) ≤ (v' 1 (1, 2) : ℝ) := by
    have h := hCap' 1 (1, 2) (by rw [harcs]; decide)
    simp only [arcCargoLoad_apply, Fintype.sum_unique, threeHopUnitNet, mul_one] at h
    have h' : (f' () 1 (1, 2) : ℝ) ≤ (v' 1 (1, 2) : ℝ) := by exact_mod_cast h
    linarith
  have hv23 : (1 : ℝ) ≤ (v' 2 (2, 3) : ℝ) := by
    have h := hCap' 2 (2, 3) (by rw [harcs]; decide)
    simp only [arcCargoLoad_apply, Fintype.sum_unique, threeHopUnitNet, mul_one] at h
    have h' : (f' () 2 (2, 3) : ℝ) ≤ (v' 2 (2, 3) : ℝ) := by exact_mod_cast h
    linarith
  have hnn : ∀ t : Fin 4, ∀ e ∈ threeHopUnitNet.arcs, (0 : ℝ) ≤ (v' t e : ℝ) :=
    fun t e he ↦ Int.cast_nonneg (hNonneg'.2 t e he)
  rw [hObj, objectiveCost_def, Fin.sum_univ_four]
  simp_rw [hsum]
  have hn0 := hnn 0 (1, 2) (by rw [harcs]; decide)
  have hn1 := hnn 0 (2, 3) (by rw [harcs]; decide)
  have hn2 := hnn 1 (0, 1) (by rw [harcs]; decide)
  have hn3 := hnn 1 (2, 3) (by rw [harcs]; decide)
  have hn4 := hnn 2 (0, 1) (by rw [harcs]; decide)
  have hn5 := hnn 2 (1, 2) (by rw [harcs]; decide)
  have hn6 := hnn 3 (0, 1) (by rw [harcs]; decide)
  have hn7 := hnn 3 (1, 2) (by rw [harcs]; decide)
  have hn8 := hnn 3 (2, 3) (by rw [harcs]; decide)
  simp only [threeHopUnitNet]
  linarith

/-- Insufficiency of the informal per-coefficient penalty threshold: even under
`IsIntegrallyScaled`, strictly positive route costs, and choosing `α` so every positive constraint
penalty strictly exceeds every arc objective coefficient (`∀ e ∈ net.arcs, net.arcCost e < α`,
hence `net.arcCost e < α * mcnfConstraintPenalty ...` whenever `mcnfConstraintPenalty ≠ 0`), an
MCNF-optimal schedule can fail to be a ground state of `mcnfHamiltonian`. -/
theorem exists_not_isMCNFGroundState_of_arcCost_lt_alpha :
    ∃ (net : LogisticsNetwork (Fin 4) Unit) (d : Unit → Fin 4 → Fin 4 → ℝ) (α : ℝ)
      (flow : Unit → Fin 4 → Fin 4 × Fin 4 → ℤ) (vehicles slack : Fin 4 → Fin 4 × Fin 4 → ℤ),
      IsIntegrallyScaled net d ∧ (∀ e ∈ net.arcs, 0 < net.arcCost e) ∧
        (∀ e ∈ net.arcs, net.arcCost e < α) ∧
        (∀ f v s, mcnfConstraintPenalty net d f v s ≠ 0 →
          ∀ e ∈ net.arcs, net.arcCost e < α * mcnfConstraintPenalty net d f v s) ∧
        IsMCNFOptimal net d flow vehicles ∧ IsNonnegSlack net.arcs slack ∧
        mcnfConstraintPenalty net d flow vehicles slack = 0 ∧
        ¬ IsMCNFGroundState net d α flow vehicles slack := by
  have hPenOpt :
      mcnfConstraintPenalty threeHopUnitNet threeHopDemand threeHopFlow
        (threeHopFlow ()) 0 = 0 := by
    rw [mcnfConstraintPenalty_eq_zero_iff]
    refine ⟨(isMCNFFeasible_iff _ _ _ _).mp isMCNFOptimal_threeHop.1.1 |>.1, fun t e he ↦ ?_⟩
    have harcs : threeHopUnitNet.arcs = {(0, 1), (1, 2), (2, 3)} := rfl
    rw [harcs] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · fin_cases t <;> simp [threeHopUnitNet, threeHopFlow]
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · fin_cases t <;> simp [threeHopUnitNet, threeHopFlow]
      · rcases Finset.mem_singleton.mp he'' with rfl
        fin_cases t <;> simp [threeHopUnitNet, threeHopFlow]
  refine ⟨threeHopUnitNet, threeHopDemand, 5 / 2, threeHopFlow, threeHopFlow (), 0,
    isIntegrallyScaled_threeHop, fun _ _ ↦ by norm_num [threeHopUnitNet],
    fun _ _ ↦ by norm_num [threeHopUnitNet], fun f v s hne e he ↦ ?_,
    isMCNFOptimal_threeHop.1, isNonnegSlack_zero threeHopUnitNet.arcs, hPenOpt, ?_⟩
  · have h1 := one_le_mcnfConstraintPenalty_of_ne_zero isIntegrallyScaled_threeHop hne
    have hc : threeHopUnitNet.arcCost e = 2 := rfl
    nlinarith
  · intro hGS
    have hNonneg0 : IsNonnegSchedule threeHopUnitNet
        (0 : Unit → Fin 4 → Fin 4 × Fin 4 → ℤ) (0 : Fin 4 → Fin 4 × Fin 4 → ℤ) :=
      (isNonnegSchedule_iff _ _ _).mpr ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩
    have hLe := hGS.2.2 0 0 0 hNonneg0 (isNonnegSlack_zero threeHopUnitNet.arcs)
    have hPen0 : mcnfConstraintPenalty threeHopUnitNet threeHopDemand 0 0 0 = 2 := by
      have harcs : threeHopUnitNet.arcs = {(0, 1), (1, 2), (2, 3)} := rfl
      rw [mcnfConstraintPenalty_def, flowBalancePenalty_def, capacitySlackPenalty_def,
        Fintype.sum_unique, Fin.sum_univ_four]
      simp only [harcs, Fin.sum_univ_four]
      simp [threeHopUnitNet, threeHopDemand]
      norm_num
    rw [mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero (5 / 2) hPenOpt,
      isMCNFOptimal_threeHop.2, mcnfHamiltonian_def, objectiveCost_zero, zero_add, hPen0] at hLe
    norm_num at hLe

end InformalAlphaCounterexample

/-! ### 5. Table 3 Device Parameters and Section IV.B Discrepancy Analyses -/

/-- Dirac-3 quantum fluctuation coefficient `1 / √7` reported in Table 3. -/
@[expose] noncomputable def diracQuantumFluctuationCoeff : ℝ := 1 / Real.sqrt 7

theorem diracQuantumFluctuationCoeff_def : diracQuantumFluctuationCoeff = 1 / Real.sqrt 7 := rfl

/-- Dirac-3 relaxation schedule index `2` reported in Table 3. -/
@[expose] def diracRelaxationSchedule : ℕ := 2

theorem diracRelaxationSchedule_def : diracRelaxationSchedule = 2 := rfl

/-- `diracQuantumFluctuationCoeff` is strictly positive. -/
theorem diracQuantumFluctuationCoeff_pos : 0 < diracQuantumFluctuationCoeff := by
  rw [diracQuantumFluctuationCoeff_def]; positivity

/-- The square of `diracQuantumFluctuationCoeff` equals `1 / 7`. -/
theorem sq_diracQuantumFluctuationCoeff : diracQuantumFluctuationCoeff ^ 2 = 1 / 7 := by
  rw [diracQuantumFluctuationCoeff_def, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

/-- `diracQuantumFluctuationCoeff` is strictly less than `1`. -/
theorem diracQuantumFluctuationCoeff_lt_one : diracQuantumFluctuationCoeff < 1 := by
  nlinarith [diracQuantumFluctuationCoeff_pos, sq_diracQuantumFluctuationCoeff]

/-- Decibel scale discrepancy for magnitude ratio `200`: the bare base-10 logarithm satisfies
`Real.logb 10 200 < 7 / 3`, whereas the decibel dynamic range `dynamicRangeDb {1, 200} =
10 * Real.logb 10 200` exceeds `23`. -/
theorem bare_log10_200_ne_db :
    Real.logb 10 200 < 7 / 3 ∧ 23 < dynamicRangeDb {1, 200} :=
  ⟨logb_ten_twoHundred_bounds.2, dynamicRangeDb_pair_one_twoHundred.1⟩

/-- Therefore `Real.logb 10 200` differs strictly from `dynamicRangeDb {1, 200}`. -/
theorem bare_log10_200_ne_dynamicRangeDb :
    Real.logb 10 200 ≠ dynamicRangeDb {1, 200} := by
  linarith [bare_log10_200_ne_db.1, bare_log10_200_ne_db.2]

/-- The reported counts of `89` decision variables and `29` slack variables sum to `118`. -/
theorem reported_decision_plus_slack_eq : 89 + 29 = 118 := rfl

/-- The sum `89 + 29` differs from the reported total of `116` variables. -/
theorem reported_decision_plus_slack_ne_116 : 89 + 29 ≠ 116 := by decide

/-- No finite set `V` of cardinality `116` admits a disjoint decomposition `D ∪ S = V` with
`D.card = 89` and `S.card = 29`. -/
theorem not_exists_disjoint_partition_89_29_of_card_116 {α : Type*} [DecidableEq α] {V : Finset α}
    (hV : V.card = 116) :
    ¬ ∃ D S : Finset α, Disjoint D S ∧ D ∪ S = V ∧ D.card = 89 ∧ S.card = 29 := by
  rintro ⟨D, S, hDisj, hUnion, hD, hS⟩
  have hcard : (D ∪ S).card = D.card + S.card := Finset.card_union_of_disjoint hDisj
  rw [hUnion, hV, hD, hS] at hcard; omega

end Papers.arxiv_2501_05046
