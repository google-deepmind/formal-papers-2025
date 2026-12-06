module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Gacsi, Max H. Cohen, Tamas G.
   Molnar, "Activated Backstepping with Control Barrier Functions for the Safe Navigation of
   Automated Vehicles", arXiv:2508.20822 (v1), https://arxiv.org/abs/2508.20822, DOI:
   https://doi.org/10.1109/LCSYS.2025.3577096. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20822.ActivatedBackstepping
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inverted Pendulum Comparative Example

Formalizes Section III.A (`lines 630-767`, `Eq. (29)`–`Eq. (36)`) of Gacsi, Cohen, and
Molnar (`arXiv:2508.20822v1`):

1. **Inverted pendulum dynamics, constraint set, and Assumptions 1–2**
   (`pendulumF`, `pendulumG`, `pendulumY`, `pendulumPsi`, `pendulumConstraintSet`,
   `pendulum_relDegTwo`, `pendulum_singleInt`):
   state `(φ, ω) ∈ ℝ²`, torque input `u ∈ ℝ`, upright safety constraint `|φ| ≤ π/2`
   (`ψ(φ) = π²/4 - φ²`), relative degree two (`L_g y = 0`, `L_g L_f y = 1`), and Assumption 2.
2. **Failure of the High-Order CBF (`Eq. (31)`)** (`pendulumHOCBF`, `pendulumHOCBF_not_cbf`):
   at `φ = 0`, `L_g h = 0` while `L_f h = -2 ω² ≤ -α(α(π²/4))` for large `|ω|`.
3. **Rectified CBF (`Eq. (32)`)** (`pendulumReCBF`, `pendulumReCBF_isCBF`,
   `pendulumReCBF_not_cbf_of_large_eps`):
   valid CBF iff `ε ≤ α(π²/4)`, and fails to be a CBF when `α(π²/4) < ε` with `h(0, 0) ≥ 0`.
4. **Backstepping CBF (`Eq. (34)`)** (`pendulumVirtualControl`,
   `pendulumBacksteppingCBF`, `pendulumBacksteppingCBF_isCBF`,
   `pendulumBacksteppingCBF_safeSet_compact`):
   linear virtual controller `κ(φ) = -K φ` (`2 K ≥ α_c > 0`) yields a valid CBF with a compact
   elliptical safe set.
5. **Activated Backstepping CBF (`Eq. (35)`, `Eq. (36)`)**
   (`pendulumSwitchingFun`, `pendulumABC`, `pendulumABC_isCBF`,
   `pendulumABC_safeSet_not_bounded`, `pendulumABC_eq_psi_of_safe_quadrant`):
   valid CBF with an unbounded safe set whose boundary coincides with `∂C` on the safe quadrants
   `φ (ω + K φ) ≤ 0`, plus concrete numerical parameter instantiations (`α_c = 1, K = 0.75,
   μ_bs = 1.5, μ_abc = 5, ε ∈ {2, 4}`).

## Main declarations

* `Papers.arxiv_2508_20822.pendulumF`, `Papers.arxiv_2508_20822.pendulumG`,
  `Papers.arxiv_2508_20822.pendulumY`, `Papers.arxiv_2508_20822.pendulumPsi`
* `Papers.arxiv_2508_20822.pendulum_relDegTwo`, `Papers.arxiv_2508_20822.pendulum_singleInt`
* `Papers.arxiv_2508_20822.pendulumHOCBF`, `Papers.arxiv_2508_20822.pendulumHOCBF_not_cbf`
* `Papers.arxiv_2508_20822.pendulumReCBF`, `Papers.arxiv_2508_20822.pendulumReCBF_isCBF`,
  `Papers.arxiv_2508_20822.pendulumReCBF_not_cbf_of_large_eps`
* `Papers.arxiv_2508_20822.pendulumBacksteppingCBF`,
  `Papers.arxiv_2508_20822.pendulumBacksteppingCBF_isCBF`,
  `Papers.arxiv_2508_20822.pendulumBacksteppingCBF_safeSet_compact`
* `Papers.arxiv_2508_20822.pendulumABC`, `Papers.arxiv_2508_20822.pendulumABC_isCBF`,
  `Papers.arxiv_2508_20822.pendulumABC_safeSet_not_bounded`,
  `Papers.arxiv_2508_20822.pendulumABC_paper_params_isCBF`

## Source correspondence

* `lcss_cdc_2025.tex` (`arXiv:2508.20822v1`, Section III.A):
  - `Eq. (29)`: `pendulumF`, `pendulumG`, `pendulumY`, `pendulumPsi`,
    `pendulum_relDegTwo`, `pendulum_singleInt`.
  - `Eq. (31)`: `pendulumHOCBF`, `pendulumHOCBF_not_cbf`.
  - `Eq. (32)`: `pendulumReCBF`, `pendulumReCBF_isCBF`,
    `pendulumReCBF_not_cbf_of_large_eps`.
  - `Eq. (34)`: `pendulumVirtualControl`, `pendulumBacksteppingCBF`,
    `pendulumBacksteppingCBF_isCBF`, `pendulumBacksteppingCBF_safeSet_compact`.
  - `Eq. (35)`–`Eq. (36)`:
    `pendulumSwitchingFun`, `pendulumABC`, `pendulumABC_isCBF`,
    `pendulumABC_safeSet_not_bounded`, `pendulumABC_eq_psi_of_safe_quadrant`,
    `pendulumABC_paper_params_isCBF`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2508_20822

section InvertedPendulum

/-! ### Dynamics, Constraint Set, and Assumptions 1–2 -/

/-- State vector `(φ, ω)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def pendulumVec (φ ω : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![φ, ω]

@[simp, grind =]
theorem pendulumVec_zero (φ ω : ℝ) : pendulumVec φ ω 0 = φ := by rfl

@[simp, grind =]
theorem pendulumVec_one (φ ω : ℝ) : pendulumVec φ ω 1 = ω := by rfl

/-- Scalar output/input vector `(s)` in `EuclideanSpace ℝ (Fin 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def pendulumScalar (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![s]

@[simp, grind =]
theorem pendulumScalar_zero (s : ℝ) : pendulumScalar s 0 = s := by rfl

private noncomputable def pendProj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0

private noncomputable def pendProj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1

private noncomputable def pendScalarProj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj (2 : ENNReal) (fun _ : Fin 1 ↦ ℝ) 0

private lemma pendulumVec_eq_smul (φ ω : ℝ) :
    pendulumVec φ ω = φ • pendulumVec 1 0 + ω • pendulumVec 0 1 := by
  ext i
  fin_cases i <;> simp

private lemma hasFDerivAt_pendProj0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) pendProj0 x :=
  pendProj0.hasFDerivAt

private lemma hasFDerivAt_pendProj1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) pendProj1 x :=
  pendProj1.hasFDerivAt

private lemma hasFDerivAt_pendScalarProj (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) pendScalarProj z :=
  pendScalarProj.hasFDerivAt

private lemma hasFDerivAt_pendPsi_coord (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.pi ^ 2 / 4 - z 0 ^ 2)
      ((-2 * x 0) • pendProj0) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ Real.pi ^ 2 / 4 - t ^ 2) (-2 * x 0) (x 0) := by
    refine ((hasDerivAt_pow 2 (x 0)).const_sub (Real.pi ^ 2 / 4)).congr_deriv ?_
    ring
  simpa only [Function.comp_def] using hp.comp_hasFDerivAt x (hasFDerivAt_pendProj0 x)

/-- Drift vector field `f(φ, ω) = (ω, sin φ)` of the inverted pendulum (`Eq. (29)`). -/
@[nolint defsWithUnderscore]
noncomputable def pendulumF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pendulumVec (x 1) (Real.sin (x 0))

theorem pendulumF_def (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumF x = pendulumVec (x 1) (Real.sin (x 0)) := by rfl

/-- Control vector field `g(x) u = (0, u)` of the inverted pendulum (`Eq. (29)`). -/
@[nolint defsWithUnderscore]
noncomputable def pendulumG (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  pendScalarProj.smulRight (pendulumVec 0 1)

@[simp, grind =]
theorem pendulumG_apply (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    pendulumG x u = pendulumVec 0 (u 0) := by
  ext i
  fin_cases i <;> simp [pendulumG, pendScalarProj]

/-- Output `y(φ, ω) = φ` (`line 649`). -/
@[nolint defsWithUnderscore]
noncomputable def pendulumY (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  pendulumScalar (x 0)

theorem pendulumY_def (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumY x = pendulumScalar (x 0) := by rfl

private noncomputable def pendulumYCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  pendProj0.smulRight (pendulumScalar 1)

private lemma pendulumY_eq_clm : pendulumY = fun x ↦ pendulumYCLM x := by
  funext x
  ext i
  fin_cases i
  simp [pendulumY, pendulumYCLM, pendProj0]

/-- Constraint function `ψ(φ) = π² / 4 - φ²` (`line 651`). -/
@[nolint defsWithUnderscore]
noncomputable def pendulumPsi (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.pi ^ 2 / 4 - z 0 ^ 2

theorem pendulumPsi_def (z : EuclideanSpace ℝ (Fin 1)) :
    pendulumPsi z = Real.pi ^ 2 / 4 - z 0 ^ 2 := by rfl

/-- Constraint set `C = {(φ, ω) | 0 ≤ π² / 4 - φ²}` (`line 648`). -/
@[nolint defsWithUnderscore]
noncomputable def pendulumConstraintSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  constraintSet pendulumY pendulumPsi

theorem mem_pendulumConstraintSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ pendulumConstraintSet ↔ -(Real.pi / 2) ≤ x 0 ∧ x 0 ≤ Real.pi / 2 := by
  rw [pendulumConstraintSet, mem_constraintSet_iff, pendulumPsi_def, pendulumY_def,
    pendulumScalar_zero, sub_nonneg]
  have hpi : (Real.pi / 2) ^ 2 = Real.pi ^ 2 / 4 := by ring
  rw [← hpi, sq_le_sq, abs_of_pos Real.pi_div_two_pos]
  exact abs_le

/-- Smoothness (`C^∞`) of `pendulumF`, `pendulumG`, `pendulumY`, and `pendulumPsi`. -/
theorem contDiff_pendulumF : ContDiff ℝ ⊤ pendulumF := by
  have heq : pendulumF = fun x ↦ (pendProj1 x) • pendulumVec 1 0 +
      (Real.sin (pendProj0 x)) • pendulumVec 0 1 := by
    funext x
    rw [pendulumF_def, pendulumVec_eq_smul]
    rfl
  rw [heq]
  exact (pendProj1.contDiff.smul contDiff_const).add
    ((Real.contDiff_sin.comp pendProj0.contDiff).smul contDiff_const)

theorem contDiff_pendulumG : ContDiff ℝ ⊤ pendulumG := contDiff_const

theorem contDiff_pendulumY : ContDiff ℝ ⊤ pendulumY := by
  rw [pendulumY_eq_clm]
  exact pendulumYCLM.contDiff

theorem contDiff_pendulumPsi : ContDiff ℝ ⊤ pendulumPsi := by
  have heq : pendulumPsi = fun z ↦ Real.pi ^ 2 / 4 - (pendScalarProj z) ^ 2 := rfl
  rw [heq]
  exact contDiff_const.sub (pendScalarProj.contDiff.pow 2)

/-- First Lie derivative `dotY pendulumF pendulumY (φ, ω) = (ω)` (`line 654`). -/
theorem pendulum_dotY (x : EuclideanSpace ℝ (Fin 2)) :
    dotY pendulumF pendulumY x = pendulumScalar (x 1) := by
  rw [dotY_def, Dynamics.lieDeriv_def, pendulumY_eq_clm, pendulumYCLM.fderiv]
  ext i
  fin_cases i
  simp [pendulumYCLM, pendProj0, pendulumF]

theorem contDiff_pendulum_dotY : ContDiff ℝ ⊤ (dotY pendulumF pendulumY) := by
  have heq : dotY pendulumF pendulumY = fun x ↦ (pendProj1.smulRight (pendulumScalar 1)) x := by
    funext x
    rw [pendulum_dotY]
    ext i
    fin_cases i
    simp [pendProj1]
  rw [heq]
  exact (pendProj1.smulRight (pendulumScalar 1)).contDiff

/-- `L_g y(x) = 0` (`line 655`). -/
theorem pendulum_fderiv_y_comp_g (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ pendulumY x).comp (pendulumG x) = 0 := by
  rw [pendulumY_eq_clm, pendulumYCLM.fderiv]
  ext u i
  fin_cases i
  simp [pendulumYCLM, pendProj0]

/-- `decouplingMap pendulumF pendulumG pendulumY x = id` (`L_g L_f y(x) = 1`, `line 657`). -/
theorem pendulum_decouplingMap (x : EuclideanSpace ℝ (Fin 2)) :
    decouplingMap pendulumF pendulumG pendulumY x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  let dotYCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    pendProj1.smulRight (pendulumScalar 1)
  have heq : dotY pendulumF pendulumY = fun z ↦ dotYCLM z := by
    funext z
    rw [pendulum_dotY]
    ext i
    fin_cases i
    simp [dotYCLM, pendProj1]
  rw [decouplingMap_def, heq, dotYCLM.fderiv]
  ext u i
  fin_cases i
  simp [dotYCLM, pendProj1]

/-- **Assumption 1** holds globally on `ℝ²` for the inverted pendulum
(`line 657`). -/
theorem pendulum_relDegTwo :
    HasRelDegTwoAssumption pendulumF pendulumG pendulumY univ := by
  rw [hasRelDegTwoAssumption_iff]
  intro x _
  refine ⟨pendulum_fderiv_y_comp_g x, ?_⟩
  rw [decouplingMatrix_rank_eq_iff_surjective, pendulum_decouplingMap]
  exact Function.surjective_id

/-- Derivative of `pendulumPsi` at `z`: `(Dψ(z)) w = -2 * z 0 * w 0` (`line 659`). -/
theorem pendulumPsi_fderiv (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ pendulumPsi z =
      (-2 * z 0) • (PiLp.proj (2 : ENNReal) (fun _ : Fin 1 ↦ ℝ) 0) := by
  have hp : HasDerivAt (fun t : ℝ ↦ Real.pi ^ 2 / 4 - t ^ 2) (-2 * z 0) (z 0) := by
    refine ((hasDerivAt_pow 2 (z 0)).const_sub (Real.pi ^ 2 / 4)).congr_deriv ?_
    ring
  have hcomp : HasFDerivAt pendulumPsi ((-2 * z 0) • pendScalarProj) z := by
    change HasFDerivAt ((fun t : ℝ ↦ Real.pi ^ 2 / 4 - t ^ 2) ∘
      fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) ((-2 * z 0) • pendScalarProj) z
    exact hp.comp_hasFDerivAt z (hasFDerivAt_pendScalarProj z)
  exact hcomp.fderiv

/-- **Assumption 2** holds globally on `ℝ²` for the inverted pendulum
(`line 659`). -/
theorem pendulum_singleInt :
    HasSingleIntAssumption pendulumY pendulumPsi univ := by
  rw [hasSingleIntAssumption_iff]
  intro x _ h0
  have heval := DFunLike.congr_fun h0 (pendulumScalar 1)
  rw [pendulumPsi_fderiv, smul_apply, zero_apply, smul_eq_mul] at heval
  have hφ : x 0 = 0 := by
    have : (-2 * pendulumY x 0) * 1 = 0 := by
      simpa using heval
    simp only [pendulumY_def, pendulumScalar_zero, Fin.isValue] at this
    linarith
  rw [pendulumPsi_def, pendulumY_def, pendulumScalar_zero, hφ]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  positivity [Real.pi_pos]

theorem pendulum_singleInt_output :
    HasSingleIntAssumption (fun z : EuclideanSpace ℝ (Fin 1) ↦ z) pendulumPsi univ := by
  rw [hasSingleIntAssumption_iff]
  intro z _ h0
  have heval := DFunLike.congr_fun h0 (pendulumScalar 1)
  rw [pendulumPsi_fderiv, smul_apply, zero_apply, smul_eq_mul] at heval
  have hz0 : z 0 = 0 := by
    have : (-2 * z 0) * 1 = 0 := by
      simpa using heval
    linarith
  rw [pendulumPsi_def, hz0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  positivity [Real.pi_pos]

/-! ### Failure of the High-Order CBF (`Eq. (31)`) -/

/-- High-order CBF (`Eq. (31)`) for the inverted pendulum. -/
@[nolint defsWithUnderscore]
noncomputable def pendulumHOCBF (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  hocbf pendulumF pendulumY pendulumPsi α x

theorem pendulumHOCBF_eq (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumHOCBF α x = -2 * x 0 * x 1 + α (Real.pi ^ 2 / 4 - x 0 ^ 2) := by
  rw [pendulumHOCBF, hocbf_def, dotPsi_def, pendulumPsi_fderiv, smul_apply, smul_eq_mul,
    pendulum_dotY, pendulumY_def, pendulumScalar_zero, pendulumPsi_def]
  simp

private lemma hasFDerivAt_neg_two_mul_coords (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 0 * z 1)
      ((-2 * x 1) • pendProj0 + (-2 * x 0) • pendProj1) x := by
  have ha : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 0)
      ((-2 : ℝ) • pendProj0) x := (hasFDerivAt_pendProj0 x).const_mul (-2 : ℝ)
  have hmul := ha.mul (hasFDerivAt_pendProj1 x)
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [pendProj0, pendProj1]
  ring

private lemma fderiv_pendulumHOCBF_at_zero {α : ℝ → ℝ}
    (hα_diff : DifferentiableAt ℝ α (Real.pi ^ 2 / 4)) (ω : ℝ) :
    fderiv ℝ (pendulumHOCBF α) (pendulumVec 0 ω) = (-2 * ω) • pendProj0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := pendulumVec 0 ω
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -2 * x 0 * x 1)
      ((-2 * ω) • pendProj0) x₀ := by
    refine (hasFDerivAt_neg_two_mul_coords x₀).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [x₀, pendProj0]
  have hinner : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.pi ^ 2 / 4 - x 0 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x₀ := by
    refine (hasFDerivAt_pendPsi_coord x₀).congr_fderiv ?_
    simp [x₀]
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ α (Real.pi ^ 2 / 4 - x 0 ^ 2))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x₀ := by
    have hα_at : DifferentiableAt ℝ α (Real.pi ^ 2 / 4 - x₀ 0 ^ 2) := by
      simpa [x₀] using hα_diff
    refine (hα_at.hasDerivAt.comp_hasFDerivAt x₀ hinner).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have htot : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -2 * x 0 * x 1 + α (Real.pi ^ 2 / 4 - x 0 ^ 2)) ((-2 * ω) • pendProj0) x₀ :=
    (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have heq : pendulumHOCBF α =
      fun x ↦ -2 * x 0 * x 1 + α (Real.pi ^ 2 / 4 - x 0 ^ 2) := funext (pendulumHOCBF_eq α)
  rw [heq]
  exact htot.fderiv

/-- **Failure of HOCBF (`lines 668-671`)**: for any extended class-$\mathcal{K}$ function `α`
differentiable at `π² / 4`, `pendulumHOCBF α` is NOT a valid CBF on its safe set, because at
`φ = 0` and `ω² ≥ α_h(α(π²/4)) / 2`, `L_g h(0, ω) = 0` while `L_f h(0, ω) = -2 ω² ≤ -α_h(h(0, ω))`.
-/
theorem pendulumHOCBF_not_cbf {α : ℝ → ℝ}
    (hα_diff : DifferentiableAt ℝ α (Real.pi ^ 2 / 4)) (hα_K : Dynamics.IsExtendedClassK α) :
    ¬ IsControlBarrierFunction pendulumF pendulumG (pendulumHOCBF α) := by
  intro hcbf
  obtain ⟨α_h, E_dom, _, hSE, _, hcond⟩ := cbf_lemma.mp hcbf
  let c0 : ℝ := α_h (α (Real.pi ^ 2 / 4))
  let ω : ℝ := Real.sqrt (max 0 c0 + 1)
  let x₀ : EuclideanSpace ℝ (Fin 2) := pendulumVec 0 ω
  have hx₀_val : pendulumHOCBF α x₀ = α (Real.pi ^ 2 / 4) := by
    rw [pendulumHOCBF_eq]
    simp [x₀]
  have hx₀_safe : x₀ ∈ Dynamics.safeSet (pendulumHOCBF α) := by
    rw [Dynamics.mem_safeSet_iff, hx₀_val]
    exact (hα_K.pos_of_pos (by positivity [Real.pi_pos])).le
  have hfd := fderiv_pendulumHOCBF_at_zero hα_diff ω
  have hlg : (fderiv ℝ (pendulumHOCBF α) x₀).comp (pendulumG x₀) = 0 := by
    rw [hfd]
    ext u
    simp [pendProj0]
  have hlt := hcond x₀ (hSE hx₀_safe) hlg
  rw [Dynamics.lieDeriv_def, hfd, smul_apply, smul_eq_mul, hx₀_val] at hlt
  have hω_sq : ω ^ 2 = max 0 c0 + 1 := Real.sq_sqrt (by positivity)
  have hlf : (-2 * ω) * pendProj0 (pendulumF x₀) = -2 * (max 0 c0 + 1) := by
    have hp0 : pendProj0 (pendulumF x₀) = ω := rfl
    rw [hp0]
    nlinarith [hω_sq]
  rw [hlf] at hlt
  have hmax_nonneg : 0 ≤ max 0 c0 := le_max_left 0 c0
  have hc0_le : α_h (α (Real.pi ^ 2 / 4)) ≤ max 0 c0 := le_max_right 0 c0
  linarith

/-! ### Rectified CBF (`Eq. (32)`) -/

/-- Rectified CBF (`Eq. (32)`) with `γ(s) = signedSq (1 / (2 * μ)) s`. -/
@[nolint defsWithUnderscore]
noncomputable def pendulumReCBF (α : ℝ → ℝ) (μ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  recbf pendulumF pendulumY pendulumPsi α (signedSq (1 / (2 * μ))) ε x

theorem pendulumReCBF_eq (α : ℝ → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumReCBF α μ ε x =
      Real.pi ^ 2 / 4 - x 0 ^ 2 -
        (1 / (2 * μ)) * requ (2 * x 0 * x 1 - α (Real.pi ^ 2 / 4 - x 0 ^ 2) + ε) := by
  rw [pendulumReCBF, recbf_def, pendulumPsi_def, pendulumY_def, pendulumScalar_zero]
  have hhoc : hocbf pendulumF pendulumY pendulumPsi α x = pendulumHOCBF α x := rfl
  rw [hhoc, pendulumHOCBF_eq]
  have hneg_sign : -signedSq (1 / (2 * μ))
      (-2 * x 0 * x 1 + α (Real.pi ^ 2 / 4 - x 0 ^ 2) - ε) =
      signedSq (1 / (2 * μ)) (2 * x 0 * x 1 - α (Real.pi ^ 2 / 4 - x 0 ^ 2) + ε) := by
    rw [signedSq_def, signedSq_def]
    have habs : |-2 * x 0 * x 1 + α (Real.pi ^ 2 / 4 - x 0 ^ 2) - ε| =
        |2 * x 0 * x 1 - α (Real.pi ^ 2 / 4 - x 0 ^ 2) + ε| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [habs]
    ring
  rw [hneg_sign, ← rectifiedExtClassK_def,
    rectifiedExtClassK_signedSq (div_nonneg zero_le_one (by linarith))]

/-- **ReCBF validity (`line 683`)**: for `0 < μ`, `0 < ε`, and `ε ≤ α (π² / 4)`, `pendulumReCBF`
is a valid CBF on `univ`. -/
theorem pendulumReCBF_isCBF {α : ℝ → ℝ} {μ ε : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε)
    (hα_K : Dynamics.IsExtendedClassK α) (hα_c1 : ContDiff ℝ 1 α)
    (hthresh : ε ≤ α (Real.pi ^ 2 / 4)) :
    IsControlBarrierFunctionWith pendulumF pendulumG (pendulumReCBF α μ ε) α univ := by
  have hc : 0 < 1 / (2 * μ) := div_pos one_pos (by linarith)
  refine isControlBarrierFunctionWith_recbf isOpen_univ (subset_univ _) hε hα_K hα_c1
    (isExtendedClassK_signedSq hc) (contDiff_signedSq _) (deriv_signedSq_eq_zero_iff hc)
    (contDiff_pendulumY.of_le le_top).contDiffOn
    (contDiff_pendulum_dotY.of_le le_top).contDiffOn
    (contDiff_pendulumPsi.of_le le_top)
    (fun x _ ↦ pendulum_fderiv_y_comp_g x) fun x _ hdot_g ↦ ?_
  have heq_dot : (fun z ↦ dotPsi pendulumPsi (pendulumY z) (dotY pendulumF pendulumY z)) =
      fun z ↦ -2 * z 0 * z 1 := by
    funext z
    rw [dotPsi_def, pendulumPsi_fderiv, smul_apply, smul_eq_mul, pendulum_dotY, pendulumY_def,
      pendulumScalar_zero]
    change (-2 * z 0) * (pendulumScalar (z 1) 0) = -2 * z 0 * z 1
    rw [pendulumScalar_zero]
  rw [heq_dot, (hasFDerivAt_neg_two_mul_coords x).fderiv] at hdot_g
  have heval := DFunLike.congr_fun hdot_g (pendulumScalar 1)
  rw [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_apply, zero_apply] at heval
  have hx0 : x 0 = 0 := by
    have : (-2 * x 1) * 0 + (-2 * x 0) * 1 = 0 := by
      simpa [pendProj0, pendProj1] using heval
    linarith
  have hhoc : hocbf pendulumF pendulumY pendulumPsi α x = pendulumHOCBF α x := rfl
  rw [hhoc, pendulumHOCBF_eq, hx0]
  simpa using hthresh

/-- **ReCBF failure for large `ε` (`line 743`)**: when `α (π² / 4) < ε` and
`0 ≤ pendulumReCBF α μ ε (pendulumVec 0 0)` (which holds in particular for `α_c = 1, μ = 1.5,
ε = 4`), `pendulumReCBF` is NOT a valid CBF on its safe set. -/
theorem pendulumReCBF_not_cbf_of_large_eps {α : ℝ → ℝ} {μ ε : ℝ}
    (hμ : 0 < μ) (hα_c1 : ContDiff ℝ 1 α)
    (hlarge : α (Real.pi ^ 2 / 4) < ε)
    (hsafe0 : 0 ≤ pendulumReCBF α μ ε (pendulumVec 0 0)) :
    ¬ IsControlBarrierFunction pendulumF pendulumG (pendulumReCBF α μ ε) := by
  intro hcbf
  obtain ⟨α_h, E_dom, _, hSE, _, hcond⟩ := cbf_lemma.mp hcbf
  let δ : ℝ := ε - α (Real.pi ^ 2 / 4)
  have hδ : 0 < δ := sub_pos.mpr hlarge
  let h0Val : ℝ := Real.pi ^ 2 / 4 - (1 / (2 * μ)) * δ ^ 2
  let c0 : ℝ := α_h h0Val
  let ω : ℝ := Real.sqrt ((μ / (2 * δ)) * (max 0 c0 + 1))
  let x₀ : EuclideanSpace ℝ (Fin 2) := pendulumVec 0 ω
  have hx₀_val : pendulumReCBF α μ ε x₀ = h0Val := by
    rw [pendulumReCBF_eq α hμ.le]
    have harg : 2 * x₀ 0 * x₀ 1 - α (Real.pi ^ 2 / 4 - x₀ 0 ^ 2) + ε = δ := by
      simp only [x₀, pendulumVec_zero, pendulumVec_one, mul_zero, zero_mul, zero_sub, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, δ]
      ring
    rw [harg, requ_of_pos hδ]
    simp [x₀, h0Val]
  have hx₀_safe : x₀ ∈ Dynamics.safeSet (pendulumReCBF α μ ε) := by
    rw [Dynamics.mem_safeSet_iff, hx₀_val]
    have h0_eq : pendulumReCBF α μ ε (pendulumVec 0 0) = h0Val := by
      rw [pendulumReCBF_eq α hμ.le]
      have harg0 : 2 * (pendulumVec 0 0) 0 * (pendulumVec 0 0) 1 -
          α (Real.pi ^ 2 / 4 - (pendulumVec 0 0) 0 ^ 2) + ε = δ := by
        simp only [pendulumVec_zero, pendulumVec_one, mul_zero, zero_sub, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, δ]
        ring
      rw [harg0, requ_of_pos hδ]
      simp [h0Val]
    rwa [← h0_eq]
  have hrec_eq : pendulumReCBF α μ ε = fun x ↦
      (Real.pi ^ 2 / 4 - x 0 ^ 2) -
        (1 / (2 * μ)) * requ (-(pendulumHOCBF α x - ε)) := by
    funext x
    rw [pendulumReCBF_eq α hμ.le, pendulumHOCBF_eq]
    congr 3
    linarith
  have hf_hoc : HasFDerivAt (pendulumHOCBF α) ((-2 * ω) • pendProj0) x₀ := by
    have hd := fderiv_pendulumHOCBF_at_zero (hα_c1.differentiable one_ne_zero _) ω
    have hdiff_hoc : DifferentiableAt ℝ (pendulumHOCBF α) x₀ := by
      have heq : pendulumHOCBF α =
          fun x ↦ -2 * x 0 * x 1 + α (Real.pi ^ 2 / 4 - x 0 ^ 2) := funext (pendulumHOCBF_eq α)
      rw [heq]
      have h1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ -2 * x 0 * x 1) x₀ :=
        (((hasFDerivAt_pendProj0 x₀).const_mul (-2 : ℝ)).mul
          (hasFDerivAt_pendProj1 x₀)).differentiableAt
      have h2 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
          α (Real.pi ^ 2 / 4 - x 0 ^ 2)) x₀ :=
        (hα_c1.differentiable one_ne_zero _).comp x₀ (hasFDerivAt_pendPsi_coord x₀).differentiableAt
      exact h1.add h2
    rw [← hd]
    exact hdiff_hoc.hasFDerivAt
  have hf_neg : HasFDerivAt (fun x ↦ -(pendulumHOCBF α x - ε)) ((2 * ω) • pendProj0) x₀ := by
    refine (hf_hoc.sub_const ε).neg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have harg_val : -(pendulumHOCBF α x₀ - ε) = δ := by
    rw [pendulumHOCBF_eq]
    simp [x₀, δ]
  have hrequ_at : HasDerivAt requ (2 * δ) (-(pendulumHOCBF α x₀ - ε)) := by
    rw [harg_val]
    simpa [Real.relu_of_nonneg hδ.le] using hasDerivAt_requ δ
  have hcomp_requ : HasFDerivAt (fun x ↦ (1 / (2 * μ)) * requ (-(pendulumHOCBF α x - ε)))
      (((1 / (2 * μ)) * (2 * δ) * (2 * ω)) • pendProj0) x₀ := by
    have hc := (hrequ_at.comp_hasFDerivAt x₀ hf_neg).const_mul (1 / (2 * μ))
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
    ring
  have hpsi_at : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.pi ^ 2 / 4 - x 0 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x₀ := by
    refine (hasFDerivAt_pendPsi_coord x₀).congr_fderiv ?_
    simp [x₀]
  have hrec_at : HasFDerivAt (pendulumReCBF α μ ε)
      ((-((1 / (2 * μ)) * (2 * δ) * (2 * ω))) • pendProj0) x₀ := by
    rw [hrec_eq]
    refine (hpsi_at.sub hcomp_requ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have hlg : (fderiv ℝ (pendulumReCBF α μ ε) x₀).comp (pendulumG x₀) = 0 := by
    rw [hrec_at.fderiv]
    ext u
    simp [pendProj0]
  have hlt := hcond x₀ (hSE hx₀_safe) hlg
  rw [Dynamics.lieDeriv_def, hrec_at.fderiv, smul_apply, smul_eq_mul, hx₀_val] at hlt
  have hp0 : pendProj0 (pendulumF x₀) = ω := rfl
  rw [hp0] at hlt
  have hω_sq : ω ^ 2 = (μ / (2 * δ)) * (max 0 c0 + 1) := Real.sq_sqrt (by positivity)
  have hprod : -((1 / (2 * μ)) * (2 * δ) * (2 * ω)) * ω = -(max 0 c0 + 1) := by
    have h1 : -((1 / (2 * μ)) * (2 * δ) * (2 * ω)) * ω = -((2 * δ) / μ) * ω ^ 2 := by
      field_simp [hμ.ne']
    rw [h1, hω_sq]
    field_simp [hμ.ne', hδ.ne']
  rw [hprod] at hlt
  have hmax_nonneg : 0 ≤ max 0 c0 := le_max_left 0 c0
  have hc0_le : α_h h0Val ≤ max 0 c0 := le_max_right 0 c0
  linarith

/-! ### Backstepping CBF (`Eq. (34)`) -/

/-- Linear virtual controller `κ(φ) = -K φ` (`line 691`). -/
@[nolint defsWithUnderscore]
noncomputable def pendulumVirtualControl (K : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  pendulumScalar (-K * z 0)

theorem pendulumVirtualControl_def (K : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    pendulumVirtualControl K z = pendulumScalar (-K * z 0) := by rfl

theorem contDiff_pendulumVirtualControl (K : ℝ) :
    ContDiff ℝ ⊤ (pendulumVirtualControl K) := by
  have heq : pendulumVirtualControl K =
      fun z ↦ ((-K) • pendScalarProj.smulRight (pendulumScalar 1)) z := by
    funext z
    ext i
    fin_cases i
    simp [pendulumVirtualControl, pendScalarProj]
  rw [heq]
  exact ((-K) • pendScalarProj.smulRight (pendulumScalar 1)).contDiff

/-- Top-dynamics virtual controller condition (`Eq. (19)`, `line 688`) holds on `ℝ²` whenever
`2 K ≥ α_c > 0`. -/
theorem pendulumVirtualControl_topdyn {K α_c : ℝ} (hα : 0 < α_c) (hK : α_c ≤ 2 * K)
    (x : EuclideanSpace ℝ (Fin 2)) :
    -(α_c * pendulumPsi (pendulumY x)) <
      dotPsi pendulumPsi (pendulumY x) (pendulumVirtualControl K (pendulumY x)) := by
  rw [dotPsi_def, pendulumPsi_fderiv, smul_apply, smul_eq_mul, pendulumVirtualControl_def,
    pendulumPsi_def, pendulumY_def, pendulumScalar_zero]
  change (-2 * x 0) * (pendulumScalar (-K * x 0) 0) > -(α_c * (Real.pi ^ 2 / 4 - x 0 ^ 2))
  rw [pendulumScalar_zero]
  have h1 : (-2 * x 0) * (-K * x 0) = (2 * K) * x 0 ^ 2 := by ring
  rw [h1]
  have hpi : 0 < α_c * (Real.pi ^ 2 / 4) := by positivity [Real.pi_pos]
  nlinarith [sq_nonneg (x 0)]

/-- Backstepping CBF (`Eq. (34)`) for the inverted pendulum. -/
@[nolint defsWithUnderscore]
noncomputable def pendulumBacksteppingCBF (K μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  backsteppingCBF pendulumF pendulumY pendulumPsi (pendulumVirtualControl K) μ x

theorem pendulumBacksteppingCBF_eq (K μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumBacksteppingCBF K μ x =
      Real.pi ^ 2 / 4 - x 0 ^ 2 - (1 / (2 * μ)) * (x 1 + K * x 0) ^ 2 := by
  rw [pendulumBacksteppingCBF, backsteppingCBF_def, pendulumPsi_def, pendulumY_def,
    pendulumScalar_zero, pendulum_dotY, pendulumVirtualControl_def, pendulumScalar_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, pendulumScalar_zero]
  ring

/-- **Backstepping CBF validity (`line 691`)**: for `0 < μ` and `2 K ≥ α_c > 0`,
`pendulumBacksteppingCBF K μ` is a valid CBF on `univ`. -/
theorem pendulumBacksteppingCBF_isCBF {K μ α_c : ℝ}
    (hμ : 0 < μ) (hα : 0 < α_c) (hK : α_c ≤ 2 * K) :
    IsControlBarrierFunctionWith pendulumF pendulumG (pendulumBacksteppingCBF K μ)
      (fun r ↦ α_c * r) univ :=
  isControlBarrierFunctionWith_backsteppingCBF isOpen_univ (subset_univ _) hμ
    (continuous_const.mul continuous_id)
    ⟨by simp, fun a b hab ↦ mul_lt_mul_of_pos_left hab hα⟩
    (contDiff_pendulumY.of_le le_top).contDiffOn
    (contDiff_pendulum_dotY.of_le le_top).contDiffOn
    (contDiff_pendulumPsi.of_le le_top)
    ((contDiff_pendulumVirtualControl K).of_le le_top)
    pendulum_relDegTwo
    fun x _ ↦ pendulumVirtualControl_topdyn hα hK x

/-- **Compact elliptical safe set (`line 697`)**: for `0 < μ`, the safe set of
`pendulumBacksteppingCBF K μ` is compact. -/
theorem pendulumBacksteppingCBF_safeSet_compact {K μ : ℝ} (hμ : 0 < μ) :
    IsCompact (Dynamics.safeSet (pendulumBacksteppingCBF K μ)) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (pendulumBacksteppingCBF K μ) := by
      have heq : pendulumBacksteppingCBF K μ =
          fun x ↦ Real.pi ^ 2 / 4 - x 0 ^ 2 - (1 / (2 * μ)) * (x 1 + K * x 0) ^ 2 :=
        funext (pendulumBacksteppingCBF_eq K μ)
      rw [heq]
      fun_prop
    exact isClosed_le continuous_const hcont
  · rw [isBounded_iff_forall_norm_le]
    let R0 : ℝ := Real.pi / 2
    let R1 : ℝ := Real.sqrt (2 * μ * (Real.pi ^ 2 / 4)) + |K| * R0
    refine ⟨R0 + R1, fun x hx ↦ ?_⟩
    have hnonneg := (Dynamics.mem_safeSet_iff _ x).mp hx
    change 0 ≤ pendulumBacksteppingCBF K μ x at hnonneg
    rw [pendulumBacksteppingCBF_eq] at hnonneg
    have hsq_term : 0 ≤ (1 / (2 * μ)) * (x 1 + K * x 0) ^ 2 := by positivity
    have hx0_sq : x 0 ^ 2 ≤ R0 ^ 2 := by
      have : R0 ^ 2 = Real.pi ^ 2 / 4 := by dsimp [R0]; ring
      linarith
    have hx0_abs : |x 0| ≤ R0 := by
      have h := Real.sqrt_le_sqrt hx0_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by dsimp [R0]; positivity [Real.pi_pos])] at h
    have hlin_sq : (x 1 + K * x 0) ^ 2 ≤ 2 * μ * (Real.pi ^ 2 / 4) := by
      have hmul : (2 * μ) * ((1 / (2 * μ)) * (x 1 + K * x 0) ^ 2) = (x 1 + K * x 0) ^ 2 := by
        field_simp [hμ.ne']
      nlinarith [sq_nonneg (x 0)]
    have hlin_abs : |x 1 + K * x 0| ≤ Real.sqrt (2 * μ * (Real.pi ^ 2 / 4)) := by
      have h := Real.sqrt_le_sqrt hlin_sq
      rwa [Real.sqrt_sq_eq_abs] at h
    have hx1_abs : |x 1| ≤ R1 := by
      have htri : |x 1| ≤ |x 1 + K * x 0| + |K * x 0| := by
        calc |x 1| = |(x 1 + K * x 0) - K * x 0| := by ring_nf
          _ ≤ |x 1 + K * x 0| + |K * x 0| := abs_sub _ _
      rw [abs_mul] at htri
      have hk_mul : |K| * |x 0| ≤ |K| * R0 := mul_le_mul_of_nonneg_left hx0_abs (abs_nonneg K)
      dsimp [R1]
      linarith
    have hnorm : ‖x‖ ≤ |x 0| + |x 1| := by
      have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (by positivity)] at h
    linarith

/-! ### Activated Backstepping CBF (`Eq. (35)`, `Eq. (36)`) -/

/-- Switching function `s(φ, ω) = -2 φ (ω + K φ)` (`Eq. (35)`). -/
@[nolint defsWithUnderscore]
noncomputable def pendulumSwitchingFun (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  switchingFun pendulumF pendulumY pendulumPsi (pendulumVirtualControl K) x

theorem pendulumSwitchingFun_eq (K : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumSwitchingFun K x = -2 * x 0 * (x 1 + K * x 0) := by
  rw [pendulumSwitchingFun, switchingFun_def, dotPsi_def, dotPsi_def, pendulumPsi_fderiv,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, PiLp.proj_apply, PiLp.proj_apply,
    pendulum_dotY, pendulumVirtualControl_def, pendulumY_def, pendulumScalar_zero,
    pendulumScalar_zero, pendulumScalar_zero]
  ring

/-- Activated Backstepping CBF (`Eq. (36)`) for the inverted pendulum. -/
@[nolint defsWithUnderscore]
noncomputable def pendulumABC (K μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  activatedBacksteppingCBF pendulumF pendulumY pendulumPsi (pendulumVirtualControl K)
    (signedSq (1 / (2 * μ))) x

theorem pendulumABC_eq (K : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumABC K μ x =
      Real.pi ^ 2 / 4 - x 0 ^ 2 - (1 / (2 * μ)) * requ (2 * x 0 * (x 1 + K * x 0)) := by
  rw [pendulumABC, activatedBacksteppingCBF_def, pendulumPsi_def, pendulumY_def,
    pendulumScalar_zero, rectifiedExtClassK_signedSq (div_nonneg zero_le_one (by linarith))]
  have hsw : -switchingFun pendulumF pendulumY pendulumPsi (pendulumVirtualControl K) x =
      2 * x 0 * (x 1 + K * x 0) := by
    change -pendulumSwitchingFun K x = 2 * x 0 * (x 1 + K * x 0)
    rw [pendulumSwitchingFun_eq]
    ring
  rw [hsw]

/-- **ABC validity (`line 703`, Theorem 2)**: for `0 < μ` and `2 K ≥ α_c > 0`, `pendulumABC K μ`
is a valid CBF on `univ`. -/
theorem pendulumABC_isCBF {K μ α_c : ℝ}
    (hμ : 0 < μ) (hα : 0 < α_c) (hK : α_c ≤ 2 * K) :
    IsControlBarrierFunctionWith pendulumF pendulumG (pendulumABC K μ) (fun r ↦ α_c * r) univ := by
  have hc : 0 < 1 / (2 * μ) := div_pos one_pos (by linarith)
  exact isControlBarrierFunctionWith_activatedBacksteppingCBF isOpen_univ (subset_univ _)
    (continuous_const.mul continuous_id)
    ⟨by simp, fun a b hab ↦ mul_lt_mul_of_pos_left hab hα⟩
    (isExtendedClassK_signedSq hc) (contDiff_signedSq _) (deriv_signedSq_eq_zero_iff hc)
    (contDiff_pendulumY.of_le le_top).contDiffOn
    (contDiff_pendulum_dotY.of_le le_top).contDiffOn
    (contDiff_pendulumPsi.of_le le_top)
    ((contDiff_pendulumVirtualControl K).of_le le_top)
    pendulum_relDegTwo
    fun x _ ↦ pendulumVirtualControl_topdyn hα hK x

/-- **Unboundedness of the ABC safe set (`line 755`)**: `{(0, ω) | ω : ℝ} ⊆ safeSet (pendulumABC)`
so the safe set of `pendulumABC K μ` is unbounded for all `K` and `0 ≤ μ`. -/
theorem pendulumABC_safeSet_not_bounded (K : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ¬ Bornology.IsBounded (Dynamics.safeSet (pendulumABC K μ)) := by
  intro hbnd
  rw [isBounded_iff_forall_norm_le] at hbnd
  obtain ⟨C, hC⟩ := hbnd
  let ω : ℝ := max 0 C + 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := pendulumVec 0 ω
  have hx₀_safe : x₀ ∈ Dynamics.safeSet (pendulumABC K μ) := by
    rw [Dynamics.mem_safeSet_iff, pendulumABC_eq K hμ]
    simp only [x₀, pendulumVec_zero, pendulumVec_one, mul_zero, zero_mul, add_zero,
      requ_of_nonpos le_rfl, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity [Real.pi_pos]
  have hle := hC x₀ hx₀_safe
  have hω_le : ω ≤ ‖x₀‖ := by
    simpa [x₀, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ω)] using
      PiLp.norm_apply_le x₀ 1
  linarith [le_max_right 0 C]

/-- **Boundary coincidence in safe quadrants (`lines 755-758`)**: whenever `0 < μ` and
`φ (ω + K φ) ≤ 0`, `pendulumABC K μ (φ, ω) = ψ(φ)` and `L_g h(φ, ω) = 0`. -/
theorem pendulumABC_eq_psi_of_safe_quadrant {K μ : ℝ} (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin 2)} (hquad : x 0 * (x 1 + K * x 0) ≤ 0) :
    pendulumABC K μ x = pendulumPsi (pendulumY x) ∧
      (fderiv ℝ (pendulumABC K μ) x).comp (pendulumG x) = 0 := by
  have hc : 0 < 1 / (2 * μ) := div_pos one_pos (by linarith)
  have hs : 0 ≤ switchingFun pendulumF pendulumY pendulumPsi (pendulumVirtualControl K) x := by
    change 0 ≤ pendulumSwitchingFun K x
    rw [pendulumSwitchingFun_eq]
    linarith
  refine ⟨activatedBacksteppingCBF_eq_of_nonneg _ _ _ _ (isExtendedClassK_signedSq hc) hs, ?_⟩
  have hchar := activatedBacksteppingCBF_fderiv_comp_g_eq_zero_iff (mem_univ x)
    ((contDiff_pendulumY.of_le le_top).differentiable one_ne_zero x)
    ((contDiff_pendulum_dotY.of_le le_top).differentiable one_ne_zero x)
    (contDiff_pendulumPsi.of_le le_top)
    ((contDiff_pendulumVirtualControl K).of_le le_top |>.differentiable one_ne_zero _)
    (isExtendedClassK_signedSq hc) (contDiff_signedSq _) (deriv_signedSq_eq_zero_iff hc)
    pendulum_relDegTwo
  exact hchar.1.mpr (hchar.2.mpr hs)

/-- Safe-set inclusion for scaled `μ_abc ≥ (3 / 2) * π² * μ_bs` (`Remark 1`). -/
theorem pendulum_safeSet_subset_of_mu_ge (K : ℝ) {μ_bs μ_abc : ℝ}
    (hμ_bs : 0 < μ_bs) (hμ_abc : (3 / 2) * Real.pi ^ 2 * μ_bs ≤ μ_abc) :
    Dynamics.safeSet (pendulumBacksteppingCBF K μ_bs) ⊆
      Dynamics.safeSet (pendulumABC K μ_abc) := by
  have hμ_abc_pos : 0 < μ_abc :=
    lt_of_lt_of_le (by positivity [Real.pi_pos]) hμ_abc
  refine backsteppingCBF_safeSet_subset_activatedBacksteppingCBF _ _ _ _ hμ_bs hμ_abc_pos ?_
  intro x hx
  have hnonneg := (Dynamics.mem_safeSet_iff _ x).mp hx
  change 0 ≤ pendulumBacksteppingCBF K μ_bs x at hnonneg
  rw [pendulumBacksteppingCBF_eq] at hnonneg
  have hsq_term : 0 ≤ (1 / (2 * μ_bs)) * (x 1 + K * x 0) ^ 2 := by positivity
  have hx0_sq : x 0 ^ 2 ≤ Real.pi ^ 2 / 4 := by linarith
  have hnorm_op : ‖fderiv ℝ pendulumPsi (pendulumY x)‖ ≤ 2 * |x 0| := by
    rw [pendulumPsi_fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos two_pos, pendulumY_def, pendulumScalar_zero]
    have hproj_norm : ‖pendScalarProj‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
      intro v
      simpa [pendScalarProj, Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hclm : ‖PiLp.proj (2 : ENNReal) (fun _ : Fin 1 ↦ ℝ) 0‖ = ‖pendScalarProj‖ := rfl
    rw [hclm]
    nlinarith [abs_nonneg (x 0)]
  have hnorm_sq : ‖fderiv ℝ pendulumPsi (pendulumY x)‖ ^ 2 ≤ 4 * x 0 ^ 2 := by
    nlinarith [norm_nonneg (fderiv ℝ pendulumPsi (pendulumY x)), abs_nonneg (x 0), sq_abs (x 0)]
  nlinarith

/-! ### Concrete Numerical Parameter Instantiation (`lines 729-744`) -/

/-- Paper parameters (`α_c = 1, K = 0.75, μ_abc = 5`): `pendulumABC` is a valid CBF. -/
theorem pendulumABC_paper_params_isCBF :
    IsControlBarrierFunctionWith pendulumF pendulumG (pendulumABC (3 / 4) 5)
      (fun r ↦ 1 * r) univ :=
  pendulumABC_isCBF (by norm_num) zero_lt_one (by norm_num)

/-- Paper parameters (`α_c = 1, μ = 1.5, ε = 2`): `pendulumReCBF` is a valid CBF since
`2 ≤ π² / 4` (`π > 3`). -/
theorem pendulumReCBF_paper_params_isCBF :
    IsControlBarrierFunctionWith pendulumF pendulumG
      (pendulumReCBF (fun r ↦ 1 * r) (3 / 2) 2) (fun r ↦ 1 * r) univ := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  exact pendulumReCBF_isCBF (by norm_num) (by norm_num)
    ⟨by simp, fun a b hab ↦ mul_lt_mul_of_pos_left hab zero_lt_one⟩
    (contDiff_const.mul contDiff_id)
    (by nlinarith)

/-- Paper parameters (`α_c = 1, μ = 1.5, ε = 4`): `pendulumReCBF` fails to be a CBF since
`π² / 4 < 4` (`π < 4`). -/
theorem pendulumReCBF_large_eps_not_cbf :
    ¬ IsControlBarrierFunction pendulumF pendulumG
      (pendulumReCBF (fun r ↦ 1 * r) (3 / 2) 4) := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lo : (9 : ℝ) / 4 < Real.pi ^ 2 / 4 := by nlinarith
  have hpi_hi : Real.pi ^ 2 / 4 < 4 := by nlinarith
  refine pendulumReCBF_not_cbf_of_large_eps (by norm_num)
    (contDiff_const.mul contDiff_id) (by simpa using hpi_hi) ?_
  rw [pendulumReCBF_eq _ (by norm_num)]
  have harg : 2 * (pendulumVec 0 0) 0 * (pendulumVec 0 0) 1 -
      1 * (Real.pi ^ 2 / 4 - (pendulumVec 0 0) 0 ^ 2) + 4 = 4 - Real.pi ^ 2 / 4 := by
    simp
    ring
  rw [harg, requ_of_pos (by linarith)]
  simp only [pendulumVec_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, one_div, mul_inv_rev, sub_nonneg]
  nlinarith

end InvertedPendulum

end Papers.arxiv_2508_20822
