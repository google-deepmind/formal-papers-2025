module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Shi, Bin Wang, Kai Liu, "A novel
   semi-analytical multiple invariants-preserving integrator for conservative PDEs",
   arXiv:2504.01307, https://arxiv.org/abs/2504.01307. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2504_01307.FourierSpectralBasis
public import Papers.arxiv_2504_01307.KdVSemiAnalytical

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Full Spectral Discretization of the KdV Multi-Invariant Projection Integrator

Formalizes Section 4.2 of Wei Shi, Bin Wang, and Kai Liu (`arXiv:2504.01307`):
the `(2N+1)`-mode truncated KdV invariants (mass, momentum, energy), the `(2N+1) × 3` discrete
variational gradient matrix `G_{2N+1}`, the orthogonal projection matrix
`P_{2N+1} = G_{2N+1} (G_{2N+1}ᵀ G_{2N+1})⁻¹ G_{2N+1}ᵀ`, Theorem 4.1 establishing simultaneous
exact preservation of all three
truncated invariants, the consistency analysis of the printed `α` factor in eqs. (32) and (36)
(Errata 2B), and a non-vacuity rank-3 Gram invertibility witness on Problem 4.1 parameters
(`α = -1`, `ν = -1`, `l = 40`, `N = 2`).

## Main declarations

* `truncatedKdVMass`, `truncatedKdVMomentum`, `truncatedKdVEnergy`: `(2N+1)`-mode truncated KdV
  invariants (eqs. (38)–(40)) and their identifications with `kdvMass`, `kdvMomentum`, `kdvEnergy`,
  `Real.sqrt (2 * l) * c 0`, and `‖c‖ ^ 2`.
* `truncatedMassDiscreteGrad`, `truncatedMomentumDiscreteGrad`, `truncatedEnergyDiscreteGrad`,
  `truncatedGradMatrix`: discrete variational gradient columns and `(2N+1) × 3` matrix `G_{2N+1}`
  (eq. (33)) satisfying exact discrete gradient difference identities.
* `truncatedProjMatrix`, `isUnit_det_gram_of_linearIndependent_cols`: orthogonal projection matrix
  `P_{2N+1} = G (Gᵀ G)⁻¹ Gᵀ` (eq. (37)), symmetry, idempotence, `P G = G`, `Gᵀ (1 - P) = 0`, and
  orthogonality of `(1 - P) *ᵥ w` to every column of `G`.
* `IsTruncatedProjectionStep`, `IsPrintedTruncatedProjectionStep`,
  `IsTruncatedProjectionStep.invariants_eq`, `isTruncatedProjectionStep_invariants_eq_initial`,
  `IsPrintedTruncatedProjectionStep.invariants_eq`: Theorem 4.1 simultaneous conservation of
  truncated mass, momentum,
  and energy.
* `exactTruncatedPredictor_id`, `printedTruncatedPredictor_id`,
  `printedTruncatedPredictor_id_ne_zero`, `printedTruncatedPredictor_id_problem41_ne_zero`:
  Errata 2B analysis of the extraneous `α` factor in printed eqs. (32) and (36).
* `problem41WitnessCoords`, `linearIndependent_problem41WitnessGradMatrix_cols`,
  `isUnit_det_problem41WitnessGram`: explicit rank-3 Gram invertibility witness for Problem 4.1
  (`α = -1`, `ν = -1`, `l = 40`, `N = 2`).

## Source correspondence

* Section 4.2 (`\label{Sec:spectralexpansion}`, lines 586–657), eqs. (32)–(40),
  Theorem 4.1, and Problem 4.1.

## Formalization Notes

* Section 4.2, eqs. (32) and (36) (`\label{projmethod12}`, line 588 and
  `\label{truncatedprojmethod12}`, line 623 of `arXiv:2504.01307v2`) print an extraneous scalar
  factor `α` in front of `∫_{-l}^l ω(x) ψ_h(ω(x)ᵀ u^k) dx` inside the predictor increment
  (in addition to the extraneous step-size factor `h` / `Δt` outside `I - P`). At `ψ_h = id`, the
  exact coordinate predictor `spectralAnalysis l N (id (spectralSynthesis l N c)) - c` vanishes
  identically, whereas the printed predictor
  `α • spectralAnalysis l N (id (spectralSynthesis l N c)) - c` equals `(α - 1) • c` and is
  nonzero whenever `α ≠ 1` and `c ≠ 0` (including `α = -1` in Problem 4.1).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Interval Matrix

namespace Papers.arxiv_2504_01307

/-! ### 1. Truncated KdV Invariants (Section 4.2, eqs. (38)–(40)) -/

section TruncatedKdVInvariants

/-- `(2N+1)`-mode truncated KdV mass `M_{2N+1} = ∫_{-l}^l ω_{2N+1}(x)ᵀ c dx` (eq. (38)). -/
noncomputable def truncatedKdVMass (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) : ℝ :=
  ∫ x in -l..l, spectralSynthesis l N c x

/-- Unfolding identity for `truncatedKdVMass`. -/
theorem truncatedKdVMass_def (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVMass l N c = ∫ x in -l..l, spectralSynthesis l N c x := by
  unfold truncatedKdVMass; rfl

/-- Evaluation identity for `truncatedKdVMass`. -/
@[simp, grind =]
theorem truncatedKdVMass_apply (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVMass l N c = ∫ x in -l..l, spectralSynthesis l N c x := by
  unfold truncatedKdVMass; rfl

/-- Identification of `truncatedKdVMass l N c` with `kdvMass l (spectralSynthesis l N c)`. -/
theorem truncatedKdVMass_eq_kdvMass (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVMass l N c = kdvMass l (spectralSynthesis l N c) := by
  rw [truncatedKdVMass_def, kdvMass_def]

/-- Exact mode-zero formula `M_{2N+1} = √(2l) c_0` for `truncatedKdVMass`. -/
theorem truncatedKdVMass_eq_sqrt_mul_zero (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVMass l N c = Real.sqrt (2 * l) * c 0 := by
  have hl : 0 < l := Fact.out
  have hinner : ⟪spectralSynthesis l N c, spectralBasis l 0⟫_ℝ = c 0 := by
    rw [inner_spectralSynthesis_left, PiLp.inner_apply, Finset.sum_eq_single (0 : Fin (2 * N + 1))
      (fun j _ hj ↦ by
        rw [spectralAnalysis_apply, spectralCoeff_def, inner_spectralBasis,
          ite_eq_right (fun h0 : (0 : ℕ) = j.1 ↦ hj (Fin.ext h0.symm)), inner_zero_right])
      (fun h ↦ (h (Finset.mem_univ 0)).elim)]
    rw [spectralAnalysis_apply, spectralCoeff_def, inner_spectralBasis]
    simp
  have hsqrt : Real.sqrt (2 * l) * Real.sqrt (1 / (2 * l)) = 1 := by
    rw [← Real.sqrt_mul (by positivity), mul_one_div_cancel (by positivity), Real.sqrt_one]
  rw [SmoothPeriodic.inner_apply] at hinner
  simp_rw [spectralBasis_zero_apply] at hinner
  rw [truncatedKdVMass_def, ← mul_one (∫ x in -l..l, spectralSynthesis l N c x), ← hsqrt,
    show (∫ x in -l..l, spectralSynthesis l N c x) *
      (Real.sqrt (2 * l) * Real.sqrt (1 / (2 * l))) =
      Real.sqrt (2 * l) *
        ((∫ x in -l..l, spectralSynthesis l N c x) * Real.sqrt (1 / (2 * l))) by ring,
    ← intervalIntegral.integral_mul_const, hinner]

/-- `(2N+1)`-mode truncated KdV momentum `K_{2N+1} = ∫_{-l}^l (ω_{2N+1}(x)ᵀ c)^2 dx` (eq. (39)). -/
noncomputable def truncatedKdVMomentum (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) : ℝ :=
  ∫ x in -l..l, (spectralSynthesis l N c x) ^ 2

/-- Unfolding identity for `truncatedKdVMomentum`. -/
theorem truncatedKdVMomentum_def (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVMomentum l N c = ∫ x in -l..l, (spectralSynthesis l N c x) ^ 2 := by
  unfold truncatedKdVMomentum; rfl

/-- Evaluation identity for `truncatedKdVMomentum`. -/
@[simp, grind =]
theorem truncatedKdVMomentum_apply (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVMomentum l N c = ∫ x in -l..l, (spectralSynthesis l N c x) ^ 2 := by
  unfold truncatedKdVMomentum; rfl

/-- Identification of `truncatedKdVMomentum l N c` with
`2 * kdvMomentum l (spectralSynthesis l N c)`. -/
theorem truncatedKdVMomentum_eq_two_mul_kdvMomentum (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVMomentum l N c = 2 * kdvMomentum l (spectralSynthesis l N c) := by
  rw [truncatedKdVMomentum_def, kdvMomentum_def]; ring

/-- Parseval norm-squared formula `K_{2N+1} = ‖c‖^2` for `truncatedKdVMomentum`. -/
theorem truncatedKdVMomentum_eq_norm_sq (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVMomentum l N c = ‖c‖ ^ 2 := by
  rw [truncatedKdVMomentum_eq_two_mul_kdvMomentum, kdvMomentum_eq_half_norm_sq,
    spectralSynthesis_norm]; ring

/-- `(2N+1)`-mode truncated KdV energy (eq. (40)):
`H_{2N+1} = ∫_{-l}^l ((α/6) (ω_{2N+1}(x)ᵀ c)^3 - (ν/2) (ω_{2N+1}(x)ᵀ D_{2N+1}ᵀ c)^2) dx`. -/
noncomputable def truncatedKdVEnergy (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) : ℝ :=
  ∫ x in -l..l,
    ((α / 6) * (spectralSynthesis l N c x) ^ 3 -
      (ν / 2) *
        (spectralSynthesis l N (Matrix.toEuclideanLin (spectralDiffMatrix l N)ᵀ c) x) ^ 2)

/-- Unfolding identity for `truncatedKdVEnergy`. -/
theorem truncatedKdVEnergy_def (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVEnergy l α ν N c =
      ∫ x in -l..l,
        ((α / 6) * (spectralSynthesis l N c x) ^ 3 -
          (ν / 2) *
            (spectralSynthesis l N (Matrix.toEuclideanLin (spectralDiffMatrix l N)ᵀ c) x) ^ 2) := by
  unfold truncatedKdVEnergy; rfl

/-- Evaluation identity for `truncatedKdVEnergy`. -/
@[simp, grind =]
theorem truncatedKdVEnergy_apply (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVEnergy l α ν N c =
      ∫ x in -l..l,
        ((α / 6) * (spectralSynthesis l N c x) ^ 3 -
          (ν / 2) *
            (spectralSynthesis l N (Matrix.toEuclideanLin (spectralDiffMatrix l N)ᵀ c) x) ^ 2) := by
  unfold truncatedKdVEnergy; rfl

/-- Identification of `truncatedKdVEnergy l α ν N c` with
`kdvEnergy l α ν (spectralSynthesis l N c)`. -/
theorem truncatedKdVEnergy_eq_kdvEnergy (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedKdVEnergy l α ν N c = kdvEnergy l α ν (spectralSynthesis l N c) := by
  rw [truncatedKdVEnergy_def, kdvEnergy_def, ← spatialDeriv_spectralSynthesis l N c]

end TruncatedKdVInvariants

/-! ### 2. Discrete Variational Gradient Columns and Matrix `G_{2N+1}` (eqs. (33)–(37)) -/

section TruncatedDiscreteGradients

/-- First column `e_1 = (1, 0, ..., 0)ᵀ` of `G_{2N+1}`, corresponding to truncated mass
(Section 4.2, eq. (33)). -/
def truncatedMassDiscreteGrad (N : ℕ) : EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  WithLp.toLp 2 (Pi.single 0 1)

/-- Unfolding identity for `truncatedMassDiscreteGrad`. -/
theorem truncatedMassDiscreteGrad_def (N : ℕ) :
    truncatedMassDiscreteGrad N = WithLp.toLp 2 (Pi.single 0 1) := by
  unfold truncatedMassDiscreteGrad; rfl

/-- Coordinate evaluation of `truncatedMassDiscreteGrad`. -/
@[simp, grind =]
theorem truncatedMassDiscreteGrad_apply (N : ℕ) (i : Fin (2 * N + 1)) :
    truncatedMassDiscreteGrad N i = if i = 0 then 1 else 0 := by
  simp [truncatedMassDiscreteGrad_def]

/-- Exact discrete gradient difference identity for truncated KdV mass. -/
theorem inner_truncatedMassDiscreteGrad_sub (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    Real.sqrt (2 * l) * ⟪truncatedMassDiscreteGrad N, cNext - cCurr⟫_ℝ =
      truncatedKdVMass l N cNext - truncatedKdVMass l N cCurr := by
  have hinner : ⟪truncatedMassDiscreteGrad N, cNext - cCurr⟫_ℝ = cNext 0 - cCurr 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin (2 * N + 1))
      (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ 0)).elim)]
    simp
  rw [hinner, truncatedKdVMass_eq_sqrt_mul_zero, truncatedKdVMass_eq_sqrt_mul_zero]; ring

/-- Second column `(cNext + cCurr) / 2` of `G_{2N+1}`, corresponding to truncated momentum
(Section 4.2, eq. (33)). -/
noncomputable def truncatedMomentumDiscreteGrad {N : ℕ}
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  (1 / 2 : ℝ) • (cNext + cCurr)

/-- Unfolding identity for `truncatedMomentumDiscreteGrad`. -/
theorem truncatedMomentumDiscreteGrad_def {N : ℕ}
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedMomentumDiscreteGrad cNext cCurr = (1 / 2 : ℝ) • (cNext + cCurr) := by
  unfold truncatedMomentumDiscreteGrad; rfl

/-- Coordinate evaluation of `truncatedMomentumDiscreteGrad`. -/
@[simp, grind =]
theorem truncatedMomentumDiscreteGrad_apply {N : ℕ}
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) (i : Fin (2 * N + 1)) :
    truncatedMomentumDiscreteGrad cNext cCurr i = (1 / 2 : ℝ) * (cNext i + cCurr i) := by
  unfold truncatedMomentumDiscreteGrad; rfl

/-- Exact discrete gradient difference identity for truncated KdV momentum. -/
theorem inner_truncatedMomentumDiscreteGrad_sub (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    2 * ⟪truncatedMomentumDiscreteGrad cNext cCurr, cNext - cCurr⟫_ℝ =
      truncatedKdVMomentum l N cNext - truncatedKdVMomentum l N cCurr := by
  rw [truncatedMomentumDiscreteGrad_def, real_inner_smul_left, inner_add_left, inner_sub_right,
    inner_sub_right, real_inner_comm cCurr cNext, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, truncatedKdVMomentum_eq_norm_sq,
    truncatedKdVMomentum_eq_norm_sq]
  ring

/-- Third column of `G_{2N+1}`, corresponding to the AVF discrete variational derivative of
truncated KdV energy (Section 4.2, eq. (33)). -/
noncomputable def truncatedEnergyDiscreteGrad (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  (α / 6) •
      spectralAnalysis l N
        (spectralSynthesis l N cNext ^ 2 +
          spectralSynthesis l N cNext * spectralSynthesis l N cCurr +
          spectralSynthesis l N cCurr ^ 2) +
    (ν / 2) • Matrix.toEuclideanLin ((spectralDiffMatrix l N ^ 2)ᵀ) (cNext + cCurr)

/-- Unfolding identity for `truncatedEnergyDiscreteGrad`. -/
theorem truncatedEnergyDiscreteGrad_def (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedEnergyDiscreteGrad l α ν N cNext cCurr =
      (α / 6) •
          spectralAnalysis l N
            (spectralSynthesis l N cNext ^ 2 +
              spectralSynthesis l N cNext * spectralSynthesis l N cCurr +
              spectralSynthesis l N cCurr ^ 2) +
        (ν / 2) • Matrix.toEuclideanLin ((spectralDiffMatrix l N ^ 2)ᵀ) (cNext + cCurr) := by
  unfold truncatedEnergyDiscreteGrad; rfl

/-- Coordinate evaluation of `truncatedEnergyDiscreteGrad`. -/
@[simp, grind =]
theorem truncatedEnergyDiscreteGrad_apply (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) (i : Fin (2 * N + 1)) :
    truncatedEnergyDiscreteGrad l α ν N cNext cCurr i =
      (α / 6) *
          spectralCoeff
            (spectralSynthesis l N cNext ^ 2 +
              spectralSynthesis l N cNext * spectralSynthesis l N cCurr +
              spectralSynthesis l N cCurr ^ 2) i.1 +
        (ν / 2) * Matrix.toEuclideanLin ((spectralDiffMatrix l N ^ 2)ᵀ) (cNext + cCurr) i := by
  rw [truncatedEnergyDiscreteGrad_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spectralAnalysis_apply]

/-- Identification of `truncatedEnergyDiscreteGrad l α ν N cNext cCurr` with the spectral
analysis of `kdvEnergyAVFDVD α ν (spectralSynthesis l N cNext) (spectralSynthesis l N cCurr)`. -/
theorem truncatedEnergyDiscreteGrad_eq_spectralAnalysis_kdvEnergyAVFDVD
    (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedEnergyDiscreteGrad l α ν N cNext cCurr =
      spectralAnalysis l N
        (kdvEnergyAVFDVD α ν (spectralSynthesis l N cNext) (spectralSynthesis l N cCurr)) := by
  symm
  rw [kdvEnergyAVFDVD_def, map_add, map_smul, map_smul, map_add,
    iteratedSpatialDeriv_spectralSynthesis, iteratedSpatialDeriv_spectralSynthesis,
    ← map_add (spectralSynthesis l N), ← map_add (Matrix.toEuclideanLin _),
    spectralAnalysis_spectralSynthesis, ← Matrix.transpose_pow,
    ← map_add (spectralAnalysis l N), truncatedEnergyDiscreteGrad_def]

/-- Exact discrete gradient difference identity for truncated KdV energy. -/
theorem inner_truncatedEnergyDiscreteGrad_sub (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ⟪truncatedEnergyDiscreteGrad l α ν N cNext cCurr, cNext - cCurr⟫_ℝ =
      truncatedKdVEnergy l α ν N cNext - truncatedKdVEnergy l α ν N cCurr := by
  rw [truncatedEnergyDiscreteGrad_eq_spectralAnalysis_kdvEnergyAVFDVD,
    ← inner_spectralSynthesis_right, map_sub, truncatedKdVEnergy_eq_kdvEnergy,
    truncatedKdVEnergy_eq_kdvEnergy,
    (isDiscreteVariationalDeriv_iff.mp (isDiscreteVariationalDeriv_kdvEnergyAVFDVD α ν)).1]

/-- `(2N+1) × 3` discrete variational gradient matrix `G_{2N+1}(cNext, cCurr)` whose columns are
`truncatedMassDiscreteGrad`, `truncatedMomentumDiscreteGrad`, and
`truncatedEnergyDiscreteGrad` (Section 4.2, eq. (37)). -/
noncomputable def truncatedGradMatrix (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    Matrix (Fin (2 * N + 1)) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match j with
    | 0 => truncatedMassDiscreteGrad N i
    | 1 => truncatedMomentumDiscreteGrad cNext cCurr i
    | 2 => truncatedEnergyDiscreteGrad l α ν N cNext cCurr i

/-- Unfolding identity for `truncatedGradMatrix`. -/
theorem truncatedGradMatrix_def (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    truncatedGradMatrix l α ν N cNext cCurr =
      Matrix.of fun i j ↦
        match j with
        | 0 => truncatedMassDiscreteGrad N i
        | 1 => truncatedMomentumDiscreteGrad cNext cCurr i
        | 2 => truncatedEnergyDiscreteGrad l α ν N cNext cCurr i := by
  unfold truncatedGradMatrix; rfl

/-- Entry evaluation of `truncatedGradMatrix`. -/
@[simp, grind =]
theorem truncatedGradMatrix_apply (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1)))
    (i : Fin (2 * N + 1)) (j : Fin 3) :
    truncatedGradMatrix l α ν N cNext cCurr i j =
      match j with
      | 0 => truncatedMassDiscreteGrad N i
      | 1 => truncatedMomentumDiscreteGrad cNext cCurr i
      | 2 => truncatedEnergyDiscreteGrad l α ν N cNext cCurr i := by
  unfold truncatedGradMatrix; rfl

/-- Column `0` of `truncatedGradMatrix` as an element of `EuclideanSpace ℝ (Fin (2 * N + 1))`. -/
theorem truncatedGradMatrix_col_zero (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    WithLp.toLp 2 (fun i ↦ truncatedGradMatrix l α ν N cNext cCurr i 0) =
      truncatedMassDiscreteGrad N := by
  ext i; rfl

/-- Column `1` of `truncatedGradMatrix` as an element of `EuclideanSpace ℝ (Fin (2 * N + 1))`. -/
theorem truncatedGradMatrix_col_one (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    WithLp.toLp 2 (fun i ↦ truncatedGradMatrix l α ν N cNext cCurr i 1) =
      truncatedMomentumDiscreteGrad cNext cCurr := by
  ext i; rfl

/-- Column `2` of `truncatedGradMatrix` as an element of `EuclideanSpace ℝ (Fin (2 * N + 1))`. -/
theorem truncatedGradMatrix_col_two (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (cNext cCurr : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    WithLp.toLp 2 (fun i ↦ truncatedGradMatrix l α ν N cNext cCurr i 2) =
      truncatedEnergyDiscreteGrad l α ν N cNext cCurr := by
  ext i; rfl

end TruncatedDiscreteGradients

/-! ### 3. Orthogonal Projection Matrix `P_{2N+1} = G (Gᵀ G)⁻¹ Gᵀ` (eqs. (34)–(37)) -/

section TruncatedProjectionMatrix

/-- Orthogonal projection matrix `P = G (Gᵀ G)⁻¹ Gᵀ` onto the column space of
`G : Matrix (Fin m) (Fin k) ℝ` (Section 4.2, eqs. (34) and (37)). -/
noncomputable def truncatedProjMatrix {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  G * (Gᵀ * G)⁻¹ * Gᵀ

/-- Unfolding identity for `truncatedProjMatrix`. -/
theorem truncatedProjMatrix_def {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ) :
    truncatedProjMatrix G = G * (Gᵀ * G)⁻¹ * Gᵀ := by
  unfold truncatedProjMatrix; rfl

/-- Entry evaluation of `truncatedProjMatrix`. -/
@[simp, grind =]
theorem truncatedProjMatrix_apply {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ)
    (i j : Fin m) :
    truncatedProjMatrix G i j = (G * (Gᵀ * G)⁻¹ * Gᵀ) i j := by
  unfold truncatedProjMatrix; rfl

/-- Symmetry `(truncatedProjMatrix G)ᵀ = truncatedProjMatrix G`. -/
theorem truncatedProjMatrix_transpose {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ) :
    (truncatedProjMatrix G)ᵀ = truncatedProjMatrix G := by
  rw [truncatedProjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Reproducing identity `truncatedProjMatrix G * G = G` when `Gᵀ * G` is invertible. -/
theorem truncatedProjMatrix_mul_self {m k : ℕ} {G : Matrix (Fin m) (Fin k) ℝ}
    (hG : IsUnit (Gᵀ * G).det) :
    truncatedProjMatrix G * G = G := by
  rw [truncatedProjMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]

/-- Idempotence `truncatedProjMatrix G * truncatedProjMatrix G = truncatedProjMatrix G` when
`Gᵀ * G` is invertible. -/
theorem truncatedProjMatrix_idempotent {m k : ℕ} {G : Matrix (Fin m) (Fin k) ℝ}
    (hG : IsUnit (Gᵀ * G).det) :
    truncatedProjMatrix G * truncatedProjMatrix G = truncatedProjMatrix G := by
  calc truncatedProjMatrix G * truncatedProjMatrix G
      = (truncatedProjMatrix G * G) * (Gᵀ * G)⁻¹ * Gᵀ := by
          simp only [truncatedProjMatrix_def, Matrix.mul_assoc]
    _ = truncatedProjMatrix G := by
          rw [truncatedProjMatrix_mul_self hG, truncatedProjMatrix_def]

/-- Annihilation identity `Gᵀ * (1 - truncatedProjMatrix G) = 0` when `Gᵀ * G` is invertible. -/
theorem transpose_mul_one_sub_truncatedProjMatrix {m k : ℕ} {G : Matrix (Fin m) (Fin k) ℝ}
    (hG : IsUnit (Gᵀ * G).det) :
    Gᵀ * (1 - truncatedProjMatrix G) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, truncatedProjMatrix_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_mul, sub_self]

/-- Orthogonality of `(1 - truncatedProjMatrix G) *ᵥ w` to every column `j` of `G` when
`Gᵀ * G` is invertible. -/
theorem dotProduct_col_one_sub_truncatedProjMatrix_mulVec {m k : ℕ}
    {G : Matrix (Fin m) (Fin k) ℝ} (hG : IsUnit (Gᵀ * G).det)
    (j : Fin k) (w : Fin m → ℝ) :
    dotProduct (fun i ↦ G i j) ((1 - truncatedProjMatrix G) *ᵥ w) = 0 := by
  have h0 : (Gᵀ * (1 - truncatedProjMatrix G)) *ᵥ w = 0 := by
    rw [transpose_mul_one_sub_truncatedProjMatrix hG, Matrix.zero_mulVec]
  have hj := congr_fun h0 j
  rwa [← Matrix.mulVec_mulVec, Matrix.mulVec, Pi.zero_apply] at hj

/-- Euclidean inner-product orthogonality of `Matrix.toEuclideanLin (1 - truncatedProjMatrix G) w`
to every column `j` of `G` when `Gᵀ * G` is invertible. -/
theorem inner_col_one_sub_truncatedProjMatrix {m k : ℕ}
    {G : Matrix (Fin m) (Fin k) ℝ} (hG : IsUnit (Gᵀ * G).det)
    (j : Fin k) (w : EuclideanSpace ℝ (Fin m)) :
    ⟪WithLp.toLp 2 (fun i ↦ G i j),
      Matrix.toEuclideanLin (1 - truncatedProjMatrix G) w⟫_ℝ = 0 := by
  have hdot := dotProduct_col_one_sub_truncatedProjMatrix_mulVec hG j w.ofLp
  have hlin (i : Fin m) :
      (Matrix.toEuclideanLin (1 - truncatedProjMatrix G) w).ofLp i =
        ((1 - truncatedProjMatrix G) *ᵥ w.ofLp) i := rfl
  rw [PiLp.inner_apply]
  simp_rw [hlin]
  unfold dotProduct at hdot
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hdot

/-- Linear independence of the columns of `G : Matrix (Fin m) (Fin k) ℝ` implies invertibility
`IsUnit (Gᵀ * G).det` of the `k × k` Gram matrix `Gᵀ * G`. -/
theorem isUnit_det_gram_of_linearIndependent_cols {m k : ℕ}
    {G : Matrix (Fin m) (Fin k) ℝ}
    (hlin : LinearIndependent ℝ (fun j : Fin k ↦ fun i : Fin m ↦ G i j)) :
    IsUnit (Gᵀ * G).det := by
  have hinj : Function.Injective (Matrix.mulVecLin (Gᵀ * G)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hdot : dotProduct (G *ᵥ v) (G *ᵥ v) = 0 := by
      calc dotProduct (G *ᵥ v) (G *ᵥ v)
          = dotProduct ((G *ᵥ v) ᵥ* G) v := Matrix.dotProduct_mulVec (G *ᵥ v) G v
        _ = dotProduct (Gᵀ *ᵥ (G *ᵥ v)) v := by rw [Matrix.mulVec_transpose]
        _ = dotProduct ((Gᵀ * G) *ᵥ v) v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, zero_dotProduct]
    have hsum : ∑ i : Fin m, (G *ᵥ v) i ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hsum
    have hGv : ∑ j : Fin k, v j • (fun i : Fin m ↦ G i j) = 0 := by
      ext i
      have hi : (G *ᵥ v) i = 0 := sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i))
      simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hi
    exact funext (Fintype.linearIndependent_iff.mp hlin v hGv)
  have hsurj : Function.Surjective (Matrix.mulVecLin (Gᵀ * G)) :=
    LinearMap.injective_iff_surjective.mp hinj
  let B : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j ↦ (Function.surjInv hsurj (Pi.single j 1)) i
  have hright : (Gᵀ * G) * B = 1 := by
    ext i j
    have hcol : Matrix.mulVecLin (Gᵀ * G) (Function.surjInv hsurj (Pi.single j 1)) =
        Pi.single j 1 :=
      Function.surjInv_eq hsurj (Pi.single j 1)
    have hij := congr_fun hcol i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
      Pi.single_apply, eq_comm] using hij
  exact Matrix.isUnit_det_of_right_inverse hright

end TruncatedProjectionMatrix

/-! ### 4. Truncated Projection RK Integrator & Theorem 4.1 -/

section TruncatedProjectionIntegrator

/-- Single step of the exact `(2N+1)`-mode truncated coordinate projection integrator driven by
an underlying one-step map `ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l`. -/
noncomputable def IsTruncatedProjectionStep (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (h : ℝ)
    (cCurr cNext : EuclideanSpace ℝ (Fin (2 * N + 1))) : Prop :=
  cNext = cCurr +
    Matrix.toEuclideanLin
      (1 - truncatedProjMatrix (truncatedGradMatrix l α ν N cNext cCurr))
      (spectralAnalysis l N (ψ h (spectralSynthesis l N cCurr)) - cCurr)

/-- Unfolding identity for `IsTruncatedProjectionStep`. -/
theorem isTruncatedProjectionStep_def (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (h : ℝ)
    (cCurr cNext : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    IsTruncatedProjectionStep l α ν N ψ h cCurr cNext =
      (cNext = cCurr +
        Matrix.toEuclideanLin
          (1 - truncatedProjMatrix (truncatedGradMatrix l α ν N cNext cCurr))
          (spectralAnalysis l N (ψ h (spectralSynthesis l N cCurr)) - cCurr)) := by
  unfold IsTruncatedProjectionStep; rfl

/-- Characterization of `IsTruncatedProjectionStep`. -/
@[simp, grind =]
theorem isTruncatedProjectionStep_iff {l α ν : ℝ} [Fact (0 < l)] {N : ℕ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {h : ℝ}
    {cCurr cNext : EuclideanSpace ℝ (Fin (2 * N + 1))} :
    IsTruncatedProjectionStep l α ν N ψ h cCurr cNext ↔
      cNext = cCurr +
        Matrix.toEuclideanLin
          (1 - truncatedProjMatrix (truncatedGradMatrix l α ν N cNext cCurr))
          (spectralAnalysis l N (ψ h (spectralSynthesis l N cCurr)) - cCurr) := by
  unfold IsTruncatedProjectionStep; rfl

private theorem invariants_eq_of_sub_eq_proj_mul {l α ν : ℝ} [Fact (0 < l)] {N : ℕ}
    {cCurr cNext w : EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hG : IsUnit
      ((truncatedGradMatrix l α ν N cNext cCurr)ᵀ *
        truncatedGradMatrix l α ν N cNext cCurr).det)
    (hsub : cNext - cCurr =
      Matrix.toEuclideanLin
        (1 - truncatedProjMatrix (truncatedGradMatrix l α ν N cNext cCurr)) w) :
    truncatedKdVMass l N cNext = truncatedKdVMass l N cCurr ∧
      truncatedKdVMomentum l N cNext = truncatedKdVMomentum l N cCurr ∧
      truncatedKdVEnergy l α ν N cNext = truncatedKdVEnergy l α ν N cCurr := by
  have hl : 0 < l := Fact.out
  have horth (j : Fin 3) :
      ⟪WithLp.toLp 2 (fun i ↦ truncatedGradMatrix l α ν N cNext cCurr i j),
        cNext - cCurr⟫_ℝ = 0 := by
    rw [hsub]; exact inner_col_one_sub_truncatedProjMatrix hG j w
  have h0 : ⟪truncatedMassDiscreteGrad N, cNext - cCurr⟫_ℝ = 0 := by
    rw [← truncatedGradMatrix_col_zero l α ν N cNext cCurr]; exact horth 0
  have h1 : ⟪truncatedMomentumDiscreteGrad cNext cCurr, cNext - cCurr⟫_ℝ = 0 := by
    rw [← truncatedGradMatrix_col_one l α ν N cNext cCurr]; exact horth 1
  have h2 : ⟪truncatedEnergyDiscreteGrad l α ν N cNext cCurr, cNext - cCurr⟫_ℝ = 0 := by
    rw [← truncatedGradMatrix_col_two l α ν N cNext cCurr]; exact horth 2
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · rw [← inner_truncatedMassDiscreteGrad_sub l N cNext cCurr, h0, mul_zero]
  · rw [← inner_truncatedMomentumDiscreteGrad_sub l N cNext cCurr, h1, mul_zero]
  · rw [← inner_truncatedEnergyDiscreteGrad_sub l α ν N cNext cCurr, h2]

/-- Theorem 4.1: exact single-step simultaneous
preservation of truncated mass, momentum, and energy by `IsTruncatedProjectionStep` whenever
`G_{2N+1}ᵀ G_{2N+1}` is invertible. -/
theorem IsTruncatedProjectionStep.invariants_eq {l α ν : ℝ} [Fact (0 < l)] {N : ℕ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {h : ℝ}
    {cCurr cNext : EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hG : IsUnit
      ((truncatedGradMatrix l α ν N cNext cCurr)ᵀ *
        truncatedGradMatrix l α ν N cNext cCurr).det)
    (hstep : IsTruncatedProjectionStep l α ν N ψ h cCurr cNext) :
    truncatedKdVMass l N cNext = truncatedKdVMass l N cCurr ∧
      truncatedKdVMomentum l N cNext = truncatedKdVMomentum l N cCurr ∧
      truncatedKdVEnergy l α ν N cNext = truncatedKdVEnergy l α ν N cCurr :=
  invariants_eq_of_sub_eq_proj_mul hG
    (sub_eq_iff_eq_add'.mpr (isTruncatedProjectionStep_iff.mp hstep))

/-- Exact multi-step simultaneous preservation of truncated mass, momentum, and energy along any
trajectory of `IsTruncatedProjectionStep`. -/
theorem isTruncatedProjectionStep_invariants_eq_initial {l α ν : ℝ} [Fact (0 < l)] {N : ℕ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {hs : ℕ → ℝ}
    {c : ℕ → EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hG : ∀ k : ℕ, IsUnit
      ((truncatedGradMatrix l α ν N (c (k + 1)) (c k))ᵀ *
        truncatedGradMatrix l α ν N (c (k + 1)) (c k)).det)
    (hsteps : ∀ k : ℕ, IsTruncatedProjectionStep l α ν N ψ (hs k) (c k) (c (k + 1)))
    (k : ℕ) :
    truncatedKdVMass l N (c k) = truncatedKdVMass l N (c 0) ∧
      truncatedKdVMomentum l N (c k) = truncatedKdVMomentum l N (c 0) ∧
      truncatedKdVEnergy l α ν N (c k) = truncatedKdVEnergy l α ν N (c 0) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have hk := (hsteps k).invariants_eq (hG k)
    exact ⟨hk.1.trans ih.1, hk.2.1.trans ih.2.1, hk.2.2.trans ih.2.2⟩

/-- Literal printed eq. (36) (`\label{truncatedprojmethod12}`, Section 4.2, line 623) update
containing the printed scalar factor `α` in front of
`spectralAnalysis l N (ψ h (spectralSynthesis l N cCurr))` and step-size factor `h`. -/
noncomputable def IsPrintedTruncatedProjectionStep (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (h : ℝ)
    (cCurr cNext : EuclideanSpace ℝ (Fin (2 * N + 1))) : Prop :=
  cNext = cCurr +
    h • Matrix.toEuclideanLin
      (1 - truncatedProjMatrix (truncatedGradMatrix l α ν N cNext cCurr))
      (α • spectralAnalysis l N (ψ h (spectralSynthesis l N cCurr)) - cCurr)

/-- Unfolding identity for `IsPrintedTruncatedProjectionStep`. -/
theorem isPrintedTruncatedProjectionStep_def (l α ν : ℝ) [Fact (0 < l)] (N : ℕ)
    (ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l) (h : ℝ)
    (cCurr cNext : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    IsPrintedTruncatedProjectionStep l α ν N ψ h cCurr cNext =
      (cNext = cCurr +
        h • Matrix.toEuclideanLin
          (1 - truncatedProjMatrix (truncatedGradMatrix l α ν N cNext cCurr))
          (α • spectralAnalysis l N (ψ h (spectralSynthesis l N cCurr)) - cCurr)) := by
  unfold IsPrintedTruncatedProjectionStep; rfl

/-- Characterization of `IsPrintedTruncatedProjectionStep`. -/
@[simp, grind =]
theorem isPrintedTruncatedProjectionStep_iff {l α ν : ℝ} [Fact (0 < l)] {N : ℕ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {h : ℝ}
    {cCurr cNext : EuclideanSpace ℝ (Fin (2 * N + 1))} :
    IsPrintedTruncatedProjectionStep l α ν N ψ h cCurr cNext ↔
      cNext = cCurr +
        h • Matrix.toEuclideanLin
          (1 - truncatedProjMatrix (truncatedGradMatrix l α ν N cNext cCurr))
          (α • spectralAnalysis l N (ψ h (spectralSynthesis l N cCurr)) - cCurr) := by
  unfold IsPrintedTruncatedProjectionStep; rfl

/-- Exact single-step preservation of truncated mass, momentum, and energy also holds for the
literal printed eq. (36) update whenever `G_{2N+1}ᵀ G_{2N+1}` is invertible. -/
theorem IsPrintedTruncatedProjectionStep.invariants_eq {l α ν : ℝ} [Fact (0 < l)] {N : ℕ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {h : ℝ}
    {cCurr cNext : EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hG : IsUnit
      ((truncatedGradMatrix l α ν N cNext cCurr)ᵀ *
        truncatedGradMatrix l α ν N cNext cCurr).det)
    (hstep : IsPrintedTruncatedProjectionStep l α ν N ψ h cCurr cNext) :
    truncatedKdVMass l N cNext = truncatedKdVMass l N cCurr ∧
      truncatedKdVMomentum l N cNext = truncatedKdVMomentum l N cCurr ∧
      truncatedKdVEnergy l α ν N cNext = truncatedKdVEnergy l α ν N cCurr := by
  have hsub : cNext - cCurr =
      Matrix.toEuclideanLin
        (1 - truncatedProjMatrix (truncatedGradMatrix l α ν N cNext cCurr))
        (h • (α • spectralAnalysis l N (ψ h (spectralSynthesis l N cCurr)) - cCurr)) := by
    rw [sub_eq_iff_eq_add'.mpr (isPrintedTruncatedProjectionStep_iff.mp hstep), map_smul]
  exact invariants_eq_of_sub_eq_proj_mul hG hsub

/-- Exact multi-step preservation of truncated mass, momentum, and energy along any rollout of
`IsPrintedTruncatedProjectionStep`. -/
theorem isPrintedTruncatedProjectionStep_invariants_eq_initial {l α ν : ℝ} [Fact (0 < l)] {N : ℕ}
    {ψ : ℝ → SmoothPeriodic l → SmoothPeriodic l} {hs : ℕ → ℝ}
    {c : ℕ → EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hG : ∀ k : ℕ, IsUnit
      ((truncatedGradMatrix l α ν N (c (k + 1)) (c k))ᵀ *
        truncatedGradMatrix l α ν N (c (k + 1)) (c k)).det)
    (hsteps : ∀ k : ℕ, IsPrintedTruncatedProjectionStep l α ν N ψ (hs k) (c k) (c (k + 1)))
    (k : ℕ) :
    truncatedKdVMass l N (c k) = truncatedKdVMass l N (c 0) ∧
      truncatedKdVMomentum l N (c k) = truncatedKdVMomentum l N (c 0) ∧
      truncatedKdVEnergy l α ν N (c k) = truncatedKdVEnergy l α ν N (c 0) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have hk := (hsteps k).invariants_eq (hG k)
    exact ⟨hk.1.trans ih.1, hk.2.1.trans ih.2.1, hk.2.2.trans ih.2.2⟩

end TruncatedProjectionIntegrator

/-! ### 5. Errata 2B: Extraneous `α` Factor in Printed Eqs. (32) and (36) -/

section PrintedEq36Erratum

/-- At `ψ h = id`, the exact coordinate predictor
`spectralAnalysis l N (id (spectralSynthesis l N c)) - c` vanishes identically. -/
theorem exactTruncatedPredictor_id (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    spectralAnalysis l N (id (spectralSynthesis l N c)) - c = 0 := by
  rw [id_eq, spectralAnalysis_spectralSynthesis, sub_self]

/-- At `ψ h = id`, the printed eq. (36) predictor
`α • spectralAnalysis l N (id (spectralSynthesis l N c)) - c` equals `(α - 1) • c`. -/
theorem printedTruncatedPredictor_id (l α : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    α • spectralAnalysis l N (id (spectralSynthesis l N c)) - c = (α - 1) • c := by
  rw [id_eq, spectralAnalysis_spectralSynthesis]
  module

/-- Whenever `α ≠ 1` and `c ≠ 0`, the printed eq. (36) predictor at `ψ h = id` is nonzero. -/
theorem printedTruncatedPredictor_id_ne_zero (l α : ℝ) [Fact (0 < l)] (N : ℕ)
    {c : EuclideanSpace ℝ (Fin (2 * N + 1))} (hα : α ≠ 1) (hc : c ≠ 0) :
    α • spectralAnalysis l N (id (spectralSynthesis l N c)) - c ≠ 0 := by
  rw [printedTruncatedPredictor_id, smul_ne_zero_iff]
  exact ⟨sub_ne_zero.mpr hα, hc⟩

/-- Specialization to Problem 4.1 (`α = -1`): at `ψ h = id` and `c ≠ 0`, the printed eq. (36)
predictor equals `(-2 : ℝ) • c` and is nonzero. -/
theorem printedTruncatedPredictor_id_problem41_ne_zero (l : ℝ) [Fact (0 < l)] (N : ℕ)
    {c : EuclideanSpace ℝ (Fin (2 * N + 1))} (hc : c ≠ 0) :
    (-1 : ℝ) • spectralAnalysis l N (id (spectralSynthesis l N c)) - c ≠ 0 :=
  printedTruncatedPredictor_id_ne_zero l (-1) N (by norm_num) hc

end PrintedEq36Erratum

/-! ### 6. Non-Vacuity Rank-3 Gram Invertibility Witness on Problem 4.1 Parameters -/

section Problem41Witness

/-- Witness coordinate vector `c = (1, 1, 1, 0, 0) ∈ EuclideanSpace ℝ (Fin (2 * 2 + 1))`
representing `ω_0 + ω_1 + ω_2` for Problem 4.1 (`α = -1`, `ν = -1`, `l = 40`, `N = 2`). -/
def problem41WitnessCoords : EuclideanSpace ℝ (Fin (2 * 2 + 1)) :=
  WithLp.toLp 2 ![1, 1, 1, 0, 0]

/-- Unfolding identity for `problem41WitnessCoords`. -/
theorem problem41WitnessCoords_def :
    problem41WitnessCoords = WithLp.toLp 2 ![1, 1, 1, 0, 0] := by
  unfold problem41WitnessCoords; rfl

/-- Coordinate evaluation of `problem41WitnessCoords`. -/
@[simp, grind =]
theorem problem41WitnessCoords_apply (i : Fin (2 * 2 + 1)) :
    problem41WitnessCoords i = (![1, 1, 1, 0, 0] : Fin 5 → ℝ) i := by
  unfold problem41WitnessCoords; rfl

/-- Spatial synthesis of `problem41WitnessCoords` equals `ω_0 + ω_1 + ω_2` on
`SmoothPeriodic 40`. -/
theorem spectralSynthesis_problem41WitnessCoords (h40 : Fact (0 < (40 : ℝ))) :
    spectralSynthesis 40 2 problem41WitnessCoords =
      spectralBasis 40 0 + spectralBasis 40 1 + spectralBasis 40 2 := by
  have : Fact (0 < (40 : ℝ)) := h40
  rw [spectralSynthesis_apply, Fin.sum_univ_five]
  have hc0 : problem41WitnessCoords 0 = 1 := by simp
  have hc1 : problem41WitnessCoords 1 = 1 := by simp
  have hc2 : problem41WitnessCoords 2 = 1 := by simp
  have hc3 : problem41WitnessCoords 3 = 0 := by simp
  have hc4 : problem41WitnessCoords 4 = 0 := by simp
  have hv0 : ((0 : Fin 5) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  rw [hc0, hc1, hc2, hc3, hc4, hv0, hv1, hv2, hv3, hv4]
  simp only [one_smul, zero_smul, add_zero]

private theorem problem41Witness_sq_eq_linComb (h40 : Fact (0 < (40 : ℝ))) :
    spectralSynthesis 40 2 problem41WitnessCoords ^ 2 =
      ((3 / 80 : ℝ) * Real.sqrt 80) • spectralBasis 40 0 +
        (2 * Real.sqrt (1 / 80)) • spectralBasis 40 1 +
        (2 * Real.sqrt (1 / 80)) • spectralBasis 40 2 +
        (1 / Real.sqrt 40) • spectralBasis 40 3 := by
  have : Fact (0 < (40 : ℝ)) := h40
  rw [spectralSynthesis_problem41WitnessCoords h40]
  ext x
  have hb0 : spectralBasis 40 0 x = Real.sqrt (1 / (2 * 40)) := spectralBasis_zero_apply 40 x
  have hb1 : spectralBasis 40 1 x =
      Real.sqrt (1 / 40) * Real.sin (((0 + 1 : ℕ) : ℝ) * ((x + 40) / 40) * Real.pi) :=
    spectralBasis_two_mul_add_one_apply 40 0 x
  have hb2 : spectralBasis 40 2 x =
      Real.sqrt (1 / 40) * Real.cos (((0 + 1 : ℕ) : ℝ) * ((x + 40) / 40) * Real.pi) :=
    spectralBasis_two_mul_succ_apply 40 0 x
  have hb3 : spectralBasis 40 3 x =
      Real.sqrt (1 / 40) * Real.sin (((1 + 1 : ℕ) : ℝ) * ((x + 40) / 40) * Real.pi) :=
    spectralBasis_two_mul_add_one_apply 40 1 x
  simp only [SmoothPeriodic.add_apply, SmoothPeriodic.pow_apply, SmoothPeriodic.smul_apply]
  rw [hb0, hb1, hb2, hb3]
  set θ : ℝ := ((x + 40) / 40) * Real.pi
  have h1 : ((0 + 1 : ℕ) : ℝ) * ((x + 40) / 40) * Real.pi = θ := by simp [θ]
  have h2 : ((1 + 1 : ℕ) : ℝ) * ((x + 40) / 40) * Real.pi = 2 * θ := by
    push_cast; simp only [θ]; ring
  rw [h1, h2]
  have hsq80 : Real.sqrt (1 / (2 * (40 : ℝ))) ^ 2 = 1 / 80 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hsq40 : Real.sqrt (1 / (40 : ℝ)) ^ 2 = 1 / 40 := Real.sq_sqrt (by norm_num)
  have hsqrt80 : Real.sqrt (1 / (2 * (40 : ℝ))) = 1 / Real.sqrt 80 := by
    rw [show (1 / (2 * (40 : ℝ))) = 1 / 80 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_one]
  have hsqrt40 : Real.sqrt (1 / (40 : ℝ)) = 1 / Real.sqrt 40 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hne80 : Real.sqrt 80 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hne40 : Real.sqrt 40 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    (Real.sqrt (1 / (2 * 40)) + Real.sqrt (1 / 40) * Real.sin θ +
        Real.sqrt (1 / 40) * Real.cos θ) ^ 2
      = Real.sqrt (1 / (2 * 40)) ^ 2 +
          Real.sqrt (1 / 40) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) +
          2 * Real.sqrt (1 / (2 * 40)) * (Real.sqrt (1 / 40) * Real.sin θ) +
          2 * Real.sqrt (1 / (2 * 40)) * (Real.sqrt (1 / 40) * Real.cos θ) +
          Real.sqrt (1 / 40) ^ 2 * (2 * Real.sin θ * Real.cos θ) := by ring
    _ = 1 / 80 + (1 / 40) * 1 +
          2 * Real.sqrt (1 / 80) * (Real.sqrt (1 / 40) * Real.sin θ) +
          2 * Real.sqrt (1 / 80) * (Real.sqrt (1 / 40) * Real.cos θ) +
          (1 / 40) * Real.sin (2 * θ) := by
          rw [hsq80, hsq40, hpyth, hsin2, show (2 : ℝ) * 40 = 80 by norm_num]
    _ = ((3 / 80) * Real.sqrt 80) * Real.sqrt (1 / (2 * 40)) +
          (2 * Real.sqrt (1 / 80)) * (Real.sqrt (1 / 40) * Real.sin θ) +
          (2 * Real.sqrt (1 / 80)) * (Real.sqrt (1 / 40) * Real.cos θ) +
          (1 / Real.sqrt 40) * (Real.sqrt (1 / 40) * Real.sin (2 * θ)) := by
          rw [hsqrt80, hsqrt40]
          field_simp [hne80, hne40]
          ring_nf
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 40)]
          ring

private theorem spectralCoeff_problem41Witness_sq_three (h40 : Fact (0 < (40 : ℝ))) :
    spectralCoeff (spectralSynthesis 40 2 problem41WitnessCoords ^ 2) 3 = 1 / Real.sqrt 40 := by
  have : Fact (0 < (40 : ℝ)) := h40
  rw [problem41Witness_sq_eq_linComb h40, spectralCoeff_add, spectralCoeff_add, spectralCoeff_add,
    spectralCoeff_smul, spectralCoeff_smul, spectralCoeff_smul, spectralCoeff_smul,
    spectralCoeff_def, spectralCoeff_def, spectralCoeff_def, spectralCoeff_def,
    inner_spectralBasis, inner_spectralBasis, inner_spectralBasis, inner_spectralBasis]
  norm_num

private theorem diffMatrix_sq_transpose_problem41_three (h40 : Fact (0 < (40 : ℝ))) :
    Matrix.toEuclideanLin ((spectralDiffMatrix 40 2 ^ 2)ᵀ)
      (problem41WitnessCoords + problem41WitnessCoords) 3 = 0 := by
  have : Fact (0 < (40 : ℝ)) := h40
  change ∑ j : Fin 5, ((spectralDiffMatrix 40 2 ^ 2)ᵀ) 3 j *
    (problem41WitnessCoords + problem41WitnessCoords) j = 0
  rw [Fin.sum_univ_five]
  have hc3 : (problem41WitnessCoords + problem41WitnessCoords) 3 = 0 := by simp
  have hc4 : (problem41WitnessCoords + problem41WitnessCoords) 4 = 0 := by simp
  rw [hc3, hc4, mul_zero, mul_zero, add_zero, add_zero]
  have hcol (j : Fin 5) (hj : j.1 < 3) : ((spectralDiffMatrix 40 2 ^ 2)ᵀ) 3 j = 0 := by
    rw [Matrix.transpose_apply, sq, Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases j <;> simp at hj <;> simp [spectralDiffMatrix_apply]
  rw [hcol 0 (by decide), hcol 1 (by decide), hcol 2 (by decide)]
  ring

/-- Entry `(3, 2)` of the Problem 4.1 discrete gradient matrix equals `-1 / (2 * √40) ≠ 0`. -/
theorem problem41WitnessGradMatrix_entry_three_two (h40 : Fact (0 < (40 : ℝ))) :
    truncatedGradMatrix 40 (-1) (-1) 2 problem41WitnessCoords problem41WitnessCoords 3 2 =
      -1 / (2 * Real.sqrt 40) := by
  have : Fact (0 < (40 : ℝ)) := h40
  rw [truncatedGradMatrix_apply, truncatedEnergyDiscreteGrad_apply,
    diffMatrix_sq_transpose_problem41_three h40, mul_zero, add_zero]
  dsimp only
  have h3 : spectralSynthesis 40 2 problem41WitnessCoords ^ 2 +
      spectralSynthesis 40 2 problem41WitnessCoords *
        spectralSynthesis 40 2 problem41WitnessCoords +
      spectralSynthesis 40 2 problem41WitnessCoords ^ 2 =
      (3 : ℝ) • (spectralSynthesis 40 2 problem41WitnessCoords ^ 2) := by
    ext x
    simp only [SmoothPeriodic.add_apply, SmoothPeriodic.mul_apply, SmoothPeriodic.pow_apply,
      SmoothPeriodic.smul_apply]
    ring
  have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  rw [h3, spectralCoeff_smul, hv3, spectralCoeff_problem41Witness_sq_three h40]
  ring

/-- Non-vacuity rank-3 witness on Problem 4.1 parameters (`α = -1`, `ν = -1`, `l = 40`, `N = 2`):
the 3 columns of `G_{5}` at `c = (1, 1, 1, 0, 0)` are linearly independent over `ℝ` (via the
upper-triangular `3 × 3` submatrix on rows `0, 1, 3` with diagonal `1, 1, -1 / (2 * √40) ≠ 0`). -/
theorem linearIndependent_problem41WitnessGradMatrix_cols (h40 : Fact (0 < (40 : ℝ))) :
    LinearIndependent ℝ
      (fun j : Fin 3 ↦ fun i : Fin (2 * 2 + 1) ↦
        truncatedGradMatrix 40 (-1) (-1) 2 problem41WitnessCoords problem41WitnessCoords i j) := by
  have : Fact (0 < (40 : ℝ)) := h40
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hrow0 := congr_fun ha (0 : Fin (2 * 2 + 1))
  have hrow1 := congr_fun ha (1 : Fin (2 * 2 + 1))
  have hrow3 := congr_fun ha (3 : Fin (2 * 2 + 1))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_three,
    Fin.isValue] at hrow0 hrow1 hrow3
  have hg00 : truncatedGradMatrix 40 (-1) (-1) 2
      problem41WitnessCoords problem41WitnessCoords 0 0 = 1 := by simp
  have hg01 : truncatedGradMatrix 40 (-1) (-1) 2
      problem41WitnessCoords problem41WitnessCoords 0 1 = 1 := by
    simp only [truncatedGradMatrix_apply, truncatedMomentumDiscreteGrad_apply,
      problem41WitnessCoords_apply, Fin.isValue, Matrix.cons_val_zero]; norm_num
  have hg10 : truncatedGradMatrix 40 (-1) (-1) 2
      problem41WitnessCoords problem41WitnessCoords 1 0 = 0 := by simp
  have hg11 : truncatedGradMatrix 40 (-1) (-1) 2
      problem41WitnessCoords problem41WitnessCoords 1 1 = 1 := by
    simp only [truncatedGradMatrix_apply, truncatedMomentumDiscreteGrad_apply,
      problem41WitnessCoords_apply, Fin.isValue, Matrix.cons_val_one]; norm_num
  have hg30 : truncatedGradMatrix 40 (-1) (-1) 2
      problem41WitnessCoords problem41WitnessCoords 3 0 = 0 := by simp
  have hg31 : truncatedGradMatrix 40 (-1) (-1) 2
      problem41WitnessCoords problem41WitnessCoords 3 1 = 0 := by
    simp only [truncatedGradMatrix_apply, truncatedMomentumDiscreteGrad_apply,
      problem41WitnessCoords_apply, Fin.isValue, Matrix.cons_val_three]; norm_num
  have hg32 : truncatedGradMatrix 40 (-1) (-1) 2
      problem41WitnessCoords problem41WitnessCoords 3 2 = -1 / (2 * Real.sqrt 40) :=
    problem41WitnessGradMatrix_entry_three_two h40
  have hg32_ne : (-1 / (2 * Real.sqrt 40) : ℝ) ≠ 0 := by
    have hs : Real.sqrt 40 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    positivity
  rw [hg30, hg31, hg32, mul_zero, mul_zero, zero_add, zero_add] at hrow3
  have ha2 : a 2 = 0 := (mul_eq_zero.mp hrow3).resolve_right hg32_ne
  rw [hg10, hg11, ha2, mul_zero, mul_one, zero_add, zero_mul, add_zero] at hrow1
  have ha1 : a 1 = 0 := hrow1
  rw [hg00, hg01, ha1, ha2, mul_one, zero_mul, zero_mul, add_zero, add_zero] at hrow0
  have ha0 : a 0 = 0 := hrow0
  intro j; fin_cases j <;> assumption

/-- Invertibility `IsUnit (Gᵀ * G).det` of the `3 × 3` Gram matrix `Gᵀ * G` on the Problem 4.1
witness `c = (1, 1, 1, 0, 0)` with `α = -1`, `ν = -1`, `l = 40`, `N = 2`. -/
theorem isUnit_det_problem41WitnessGram (h40 : Fact (0 < (40 : ℝ))) :
    let G := truncatedGradMatrix 40 (-1) (-1) 2 problem41WitnessCoords problem41WitnessCoords
    IsUnit (Gᵀ * G).det :=
  isUnit_det_gram_of_linearIndependent_cols (linearIndependent_problem41WitnessGradMatrix_cols h40)

end Problem41Witness

end Papers.arxiv_2504_01307

end
