module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Tan, Weizhen Wang, Andrea L.
   Bertozzi, Ernest K. Ryu, "STORK: Faster Diffusion And Flow Matching Sampling By Resolving
   Both Stiffness And Structure-Dependence", arXiv:2505.24210 (v2),
   https://arxiv.org/abs/2505.24210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24210.ModelsAndStiffness
public import Papers.arxiv_2505_24210.ROCK4AndErrata

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# STORK Algorithms, Taylor/Divided-Difference Operators, Start-Up Phase, and Errata 4–5

Formalization of first-, second-, and third-order Taylor velocity operators, uniform and
variable-step Newton divided differences, the `v2` single-Euler + AB2 start-up phase
(`startUpEulerStep`, `startUpEulerTraj`) and initial `v1` half-step start-up (`startUpHalfStep`,
`startUpStep1`, `ab2VarStep`), Taylor-virtual-NFE steps (`ButcherTableau.taylorStepNonauto`,
`ButcherTableau.dmNoiseStepNonauto`), STORK-2 / STORK-4 / noise-DM STORK-4 rollouts, and disproofs
for `arXiv:2505.24210v2` (`iclr2026_conference.tex`, plus initial `v1`-only noise-DM/start-up
pseudocode).

## Main declarations
* `taylorVelocity1`, `taylorVelocity2`, `taylorVelocity3`, `fd2Deriv1`, `fd3Deriv1`, `fd3Deriv2`,
  `fd4Deriv1`–`fd4Deriv3`.
* `dd1`, `dd2`, `ddDeriv1`, `ddDeriv2`, `dd3`, `ddDeriv1FourPt`–`ddDeriv3FourPt`,
  `norm_taylorVelocity2_dd_sub_le`, `norm_taylorVelocity3_dd_sub_le`.
* `startUpEulerStep`, `startUpEulerTraj`, `startUpHalfStep`, `startUpStep1`, `ab2VarStep`,
  `startUpTraj`, `norm_startUpTraj_sub_sol_le`.
* `not_threePoint_third_deriv`, `fd3Deriv1_nonuniform_err`, `not_literalAlg1HalfStep_consistent`,
  `not_literalLoop_covers_M_sub_n`, `not_literalAlg5Stage1_eq_repaired`,
  `euler_linear_perturbation_order_one_global`.
* `TaylorOrder`, `ButcherTableau.taylorStepNonauto`, `ButcherTableau.dmNoiseStepNonauto`,
  `rkg2Step_taylor_eq`, `rock4Step_taylor_eq`, `storkExactRollout`, `storkTaylorRollout`,
  `storkNoise4Rollout`.

## Source correspondence (`arXiv:2505.24210v2`, `iclr2026_conference.tex`)
* Section 3.2 (`subsec:taylor_srk`) and Appendix E (`app:alg`): `taylorVelocity1`,
  `taylorVelocity2`, `taylorVelocity3`, `fd3Deriv1`, `fd3Deriv2`, `not_threePoint_third_deriv`
  (relevant to Appendix F `app:proof`).
* Appendix E (`alg:SRK_sampling_2` Algorithm 1, `alg:SRK_sampling_4` Algorithm 2): `TaylorOrder`,
  `startUpEulerStep`, `startUpEulerTraj`, `not_literalLoop_covers_M_sub_n`,
  `ButcherTableau.taylorStepNonauto`, `rkg2Step_taylor_eq`, `rock4Step_taylor_eq`,
  `storkExactRollout`, `storkTaylorRollout`.
* Appendix F (`app:proof`) and Section 3.2 (`thm:STORK_convergence`):
  `fd3Deriv1_nonuniform_err`, `euler_linear_perturbation_order_one_global`.
* Initial `v1`-only pseudocode (condensed to prose in `v2` Appendix E):
  `alg:preprocessing` (`literalAlg1HalfStep`, `not_literalAlg1HalfStep_consistent`,
  `startUpHalfStep`, `startUpStep1`, `ab2VarStep`, `startUpTraj`), `alg:STORK_noise_main`
  (`fd4Deriv1`–`fd4Deriv3`, `storkNoise4Rollout`), and `alg:stork_4_noise_step`
  (`literalAlg5Stage1`, `not_literalAlg5Stage1_eq_repaired`, `ButcherTableau.dmNoiseStepNonauto`).
-/

public section

namespace Papers.arxiv_2505_24210

open NumericalAnalysis

/-! ### Taylor Polynomials and Uniform Forward Finite Differences -/
section AlgebraicOps
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- First-order Taylor velocity polynomial `v₀ + dt • v₁` (`iclr2026_conference.tex:1037`). -/
noncomputable def taylorVelocity1 (v₀ v₁ : E) (dt : ℝ) : E := v₀ + dt • v₁
/-- Definitional unfolding of `taylorVelocity1`. -/
lemma taylorVelocity1_def (v₀ v₁ : E) (dt : ℝ) :
    taylorVelocity1 v₀ v₁ dt = v₀ + dt • v₁ := by rfl
/-- Evaluation formula for `taylorVelocity1`. -/
@[grind =] lemma taylorVelocity1_apply (v₀ v₁ : E) (dt : ℝ) :
    taylorVelocity1 v₀ v₁ dt = v₀ + dt • v₁ := by rfl
/-- Evaluation of `taylorVelocity1` at `dt = 0`. -/
@[simp, grind =] lemma taylorVelocity1_zero (v₀ v₁ : E) :
    taylorVelocity1 v₀ v₁ 0 = v₀ := by simp [taylorVelocity1_apply]
/-- Second-order Taylor velocity `v₀ + dt • v₁ + (dt ^ 2 / 2) • v₂`
(`iclr2026_conference.tex:1038`). -/
noncomputable def taylorVelocity2 (v₀ v₁ v₂ : E) (dt : ℝ) : E := v₀ + dt • v₁ + (dt ^ 2 / 2) • v₂
/-- Definitional unfolding of `taylorVelocity2`. -/
lemma taylorVelocity2_def (v₀ v₁ v₂ : E) (dt : ℝ) :
    taylorVelocity2 v₀ v₁ v₂ dt = v₀ + dt • v₁ + (dt ^ 2 / 2) • v₂ := by rfl
/-- Evaluation formula for `taylorVelocity2`. -/
@[grind =] lemma taylorVelocity2_apply (v₀ v₁ v₂ : E) (dt : ℝ) :
    taylorVelocity2 v₀ v₁ v₂ dt = v₀ + dt • v₁ + (dt ^ 2 / 2) • v₂ := by rfl
/-- Evaluation of `taylorVelocity2` at `dt = 0`. -/
@[simp, grind =] lemma taylorVelocity2_zero (v₀ v₁ v₂ : E) :
    taylorVelocity2 v₀ v₁ v₂ 0 = v₀ := by simp [taylorVelocity2_apply]
/-- Third-order Taylor velocity polynomial
`v₀ + dt • v₁ + (dt ^ 2 / 2) • v₂ + (dt ^ 3 / 6) • v₃` (`iclr2026_conference.tex:1039-1041`). -/
noncomputable def taylorVelocity3 (v₀ v₁ v₂ v₃ : E) (dt : ℝ) : E :=
  v₀ + dt • v₁ + (dt ^ 2 / 2) • v₂ + (dt ^ 3 / 6) • v₃
/-- Definitional unfolding of `taylorVelocity3`. -/
lemma taylorVelocity3_def (v₀ v₁ v₂ v₃ : E) (dt : ℝ) : taylorVelocity3 v₀ v₁ v₂ v₃ dt =
    v₀ + dt • v₁ + (dt ^ 2 / 2) • v₂ + (dt ^ 3 / 6) • v₃ := by rfl
/-- Evaluation formula for `taylorVelocity3`. -/
@[grind =] lemma taylorVelocity3_apply (v₀ v₁ v₂ v₃ : E) (dt : ℝ) : taylorVelocity3 v₀ v₁ v₂ v₃ dt =
    v₀ + dt • v₁ + (dt ^ 2 / 2) • v₂ + (dt ^ 3 / 6) • v₃ := by rfl
/-- Evaluation of `taylorVelocity3` at `dt = 0`. -/
@[simp, grind =] lemma taylorVelocity3_zero (v₀ v₁ v₂ v₃ : E) :
    taylorVelocity3 v₀ v₁ v₂ v₃ 0 = v₀ := by simp [taylorVelocity3_apply]
/-- Two-point uniform forward finite-difference first derivative (`fig:stork_pipeline`). -/
noncomputable def fd2Deriv1 (v₀ v₁ : E) (dt : ℝ) : E := dt⁻¹ • (v₁ - v₀)
/-- Evaluation formula for `fd2Deriv1`. -/
@[simp, grind =] lemma fd2Deriv1_apply (v₀ v₁ : E) (dt : ℝ) :
    fd2Deriv1 v₀ v₁ dt = dt⁻¹ • (v₁ - v₀) := by rfl
/-- 3-point uniform forward finite-difference 1st derivative (`v1` `alg:STORK_noise_main`). -/
noncomputable def fd3Deriv1 (v₀ v₁ v₂ : E) (dt : ℝ) : E :=
  (2 * dt)⁻¹ • ((-3 : ℝ) • v₀ + (4 : ℝ) • v₁ - v₂)
/-- Evaluation formula for `fd3Deriv1`. -/
@[simp, grind =] lemma fd3Deriv1_apply (v₀ v₁ v₂ : E) (dt : ℝ) :
    fd3Deriv1 v₀ v₁ v₂ dt = (2 * dt)⁻¹ • ((-3 : ℝ) • v₀ + (4 : ℝ) • v₁ - v₂) := by rfl
/-- 3-point uniform forward finite-difference 2nd derivative (`v1` `alg:STORK_noise_main`). -/
noncomputable def fd3Deriv2 (v₀ v₁ v₂ : E) (dt : ℝ) : E := (dt ^ 2)⁻¹ • (v₀ - (2 : ℝ) • v₁ + v₂)
/-- Evaluation formula for `fd3Deriv2`. -/
@[simp, grind =] lemma fd3Deriv2_apply (v₀ v₁ v₂ : E) (dt : ℝ) :
    fd3Deriv2 v₀ v₁ v₂ dt = (dt ^ 2)⁻¹ • (v₀ - (2 : ℝ) • v₁ + v₂) := by rfl
/-- 4-point uniform forward finite-difference 1st derivative (`v1` `alg:STORK_noise_main`). -/
noncomputable def fd4Deriv1 (v₀ v₁ v₂ v₃ : E) (h : ℝ) : E :=
  (6 * h)⁻¹ • ((-11 : ℝ) • v₀ + (18 : ℝ) • v₁ - (9 : ℝ) • v₂ + (2 : ℝ) • v₃)
/-- Evaluation formula for `fd4Deriv1`. -/
@[simp, grind =] lemma fd4Deriv1_apply (v₀ v₁ v₂ v₃ : E) (h : ℝ) : fd4Deriv1 v₀ v₁ v₂ v₃ h =
    (6 * h)⁻¹ • ((-11 : ℝ) • v₀ + (18 : ℝ) • v₁ - (9 : ℝ) • v₂ + (2 : ℝ) • v₃) := by rfl
/-- 4-point uniform forward finite-difference 2nd derivative (`v1` `alg:STORK_noise_main`). -/
noncomputable def fd4Deriv2 (v₀ v₁ v₂ v₃ : E) (h : ℝ) : E :=
  (h ^ 2)⁻¹ • ((2 : ℝ) • v₀ - (5 : ℝ) • v₁ + (4 : ℝ) • v₂ - v₃)
/-- Evaluation formula for `fd4Deriv2`. -/
@[simp, grind =] lemma fd4Deriv2_apply (v₀ v₁ v₂ v₃ : E) (h : ℝ) : fd4Deriv2 v₀ v₁ v₂ v₃ h =
    (h ^ 2)⁻¹ • ((2 : ℝ) • v₀ - (5 : ℝ) • v₁ + (4 : ℝ) • v₂ - v₃) := by rfl
/-- 4-point uniform forward finite-difference 3rd derivative (`v1` `alg:STORK_noise_main`). -/
noncomputable def fd4Deriv3 (v₀ v₁ v₂ v₃ : E) (h : ℝ) : E :=
  (h ^ 3)⁻¹ • (-v₀ + (3 : ℝ) • v₁ - (3 : ℝ) • v₂ + v₃)
/-- Evaluation formula for `fd4Deriv3`. -/
@[simp, grind =] lemma fd4Deriv3_apply (v₀ v₁ v₂ v₃ : E) (h : ℝ) :
    fd4Deriv3 v₀ v₁ v₂ v₃ h = (h ^ 3)⁻¹ • (-v₀ + (3 : ℝ) • v₁ - (3 : ℝ) • v₂ + v₃) := by rfl
end AlgebraicOps

/-- **Erratum 4c Disproof (`iclr2026_conference.tex:1056`)**: no 3-point FD formula at nodes
`0, 1, 2` can be exact for the third derivative of all polynomials of degree at most `3`,
witnessed by `X * (X - 1) * (X - 2)`. -/
theorem not_threePoint_third_deriv : ¬ ∃ α₀ α₁ α₂ : ℝ, ∀ p : Polynomial ℝ, p.natDegree ≤ 3 →
    α₀ * p.eval 0 + α₁ * p.eval 1 + α₂ * p.eval 2 = (Polynomial.derivative^[3] p).eval 0 := by
  rintro ⟨α₀, α₁, α₂, h⟩
  let p : Polynomial ℝ := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2)
  have hp : p = Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X ^ 2 +
      Polynomial.C 2 * Polynomial.X := by simp only [p, Polynomial.C_ofNat]; ring
  have hd3 : (Polynomial.derivative^[3] p).eval 0 = 6 := by
    rw [hp, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one]; simp
    norm_num
  have hev := h p (by rw [hp]; compute_degree!)
  simp only [p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, sub_self, mul_zero, zero_mul, add_zero, hd3] at hev; norm_num at hev

/-- **Erratum 5b Disproof (`iclr2026_conference.tex:1056`, `v1` `alg:STORK_noise_main`)**:
applying `fd3Deriv1` with spacing `h₁` to `t ↦ t` on `0, h₁, 3 * h₁` (`h₁ ≠ 0`) gives `1 / 2`,
producing a persistent `O(1)` error `1 / 2` relative to `deriv id 0 = 1`. -/
theorem fd3Deriv1_nonuniform_err {h₁ : ℝ} (hh₁ : h₁ ≠ 0) :
    fd3Deriv1 (0 : ℝ) h₁ (3 * h₁) h₁ = 1 / 2 ∧
      |fd3Deriv1 (0 : ℝ) h₁ (3 * h₁) h₁ - deriv id (0 : ℝ)| = 1 / 2 := by
  have hval : fd3Deriv1 (0 : ℝ) h₁ (3 * h₁) h₁ = 1 / 2 := by
    rw [fd3Deriv1_apply, smul_eq_mul]; field_simp [hh₁]; ring
  exact ⟨hval, by rw [hval, deriv_id]; norm_num⟩

/-! ### Newton Divided Differences (2-, 3-, and 4-Point) and Polynomial Exactness -/
section DividedDifferences
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order Newton divided difference `g[s₀, s₁]`. -/
noncomputable def dd1 (s₀ s₁ : ℝ) (g₀ g₁ : E) : E := (s₁ - s₀)⁻¹ • (g₁ - g₀)
/-- Evaluation formula for `dd1`. -/
@[simp, grind =] lemma dd1_apply (s₀ s₁ : ℝ) (g₀ g₁ : E) :
    dd1 s₀ s₁ g₀ g₁ = (s₁ - s₀)⁻¹ • (g₁ - g₀) := by rfl
/-- On `s₁ = s₀ + dt`, `dd1 = fd2Deriv1`. -/
theorem dd1_uniform (s₀ dt : ℝ) (g₀ g₁ : E) :
    dd1 s₀ (s₀ + dt) g₀ g₁ = fd2Deriv1 g₀ g₁ dt := by
  rw [dd1_apply, fd2Deriv1_apply, add_sub_cancel_left]
/-- Second-order Newton divided difference `g[s₀, s₁, s₂]`. -/
noncomputable def dd2 (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) : E :=
  (s₂ - s₀)⁻¹ • ((s₂ - s₁)⁻¹ • (g₂ - g₁) - (s₁ - s₀)⁻¹ • (g₁ - g₀))
/-- Evaluation formula for `dd2`. -/
@[simp, grind =] lemma dd2_apply (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) : dd2 s₀ s₁ s₂ g₀ g₁ g₂ =
    (s₂ - s₀)⁻¹ • ((s₂ - s₁)⁻¹ • (g₂ - g₁) - (s₁ - s₀)⁻¹ • (g₁ - g₀)) := by rfl
/-- Three-point Newton divided-difference first derivative estimator at `s₀`. -/
noncomputable def ddDeriv1 (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) : E :=
  (s₁ - s₀)⁻¹ • (g₁ - g₀) - (s₁ - s₀) • dd2 s₀ s₁ s₂ g₀ g₁ g₂
/-- Evaluation formula for `ddDeriv1`. -/
@[simp, grind =] lemma ddDeriv1_apply (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) : ddDeriv1 s₀ s₁ s₂ g₀ g₁ g₂ =
    (s₁ - s₀)⁻¹ • (g₁ - g₀) - (s₁ - s₀) • dd2 s₀ s₁ s₂ g₀ g₁ g₂ := by rfl
/-- Three-point Newton divided-difference second derivative estimator at `s₀`. -/
noncomputable def ddDeriv2 (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) : E := (2 : ℝ) • dd2 s₀ s₁ s₂ g₀ g₁ g₂
/-- Evaluation formula for `ddDeriv2`. -/
@[simp, grind =] lemma ddDeriv2_apply (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) :
    ddDeriv2 s₀ s₁ s₂ g₀ g₁ g₂ = (2 : ℝ) • dd2 s₀ s₁ s₂ g₀ g₁ g₂ := by rfl
private lemma dd2_eq_lincomb (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) : dd2 s₀ s₁ s₂ g₀ g₁ g₂ =
    ((s₂ - s₀)⁻¹ * (s₁ - s₀)⁻¹) • g₀ + (-(s₂ - s₀)⁻¹ * ((s₂ - s₁)⁻¹ + (s₁ - s₀)⁻¹)) • g₁ +
      ((s₂ - s₀)⁻¹ * (s₂ - s₁)⁻¹) • g₂ := by rw [dd2_apply]; module
private lemma dd2_uniform (a dt : ℝ) (hdt : dt ≠ 0) (g₀ g₁ g₂ : E) :
    dd2 a (a + dt) (a + 2 * dt) g₀ g₁ g₂ = (2 * dt ^ 2)⁻¹ • (g₀ - (2 : ℝ) • g₁ + g₂) := by
  rw [dd2_apply, show a + dt - a = dt by ring, show a + 2 * dt - (a + dt) = dt by ring,
    show a + 2 * dt - a = 2 * dt by ring, smul_sub, smul_smul, smul_smul,
    show (2 * dt)⁻¹ * dt⁻¹ = (2 * dt ^ 2)⁻¹ by field_simp [hdt]]; module
/-- On `s₁ = s₀ + dt`, `s₂ = s₀ + 2 * dt` (`dt ≠ 0`), `ddDeriv1 = fd3Deriv1`. -/
theorem ddDeriv1_uniform (s₀ dt : ℝ) (hdt : dt ≠ 0) (g₀ g₁ g₂ : E) :
    ddDeriv1 s₀ (s₀ + dt) (s₀ + 2 * dt) g₀ g₁ g₂ = fd3Deriv1 g₀ g₁ g₂ dt := by
  rw [ddDeriv1_apply, dd2_uniform s₀ dt hdt, fd3Deriv1_apply, show s₀ + dt - s₀ = dt by ring,
    smul_smul, show dt * (2 * dt ^ 2)⁻¹ = (2 * dt)⁻¹ by field_simp [hdt],
    show dt⁻¹ = 2 * (2 * dt)⁻¹ by field_simp [hdt]]; module
/-- On `s₁ = s₀ + dt`, `s₂ = s₀ + 2 * dt` (`dt ≠ 0`), `ddDeriv2 = fd3Deriv2`. -/
theorem ddDeriv2_uniform (s₀ dt : ℝ) (hdt : dt ≠ 0) (g₀ g₁ g₂ : E) :
    ddDeriv2 s₀ (s₀ + dt) (s₀ + 2 * dt) g₀ g₁ g₂ = fd3Deriv2 g₀ g₁ g₂ dt := by
  rw [ddDeriv2_apply, dd2_uniform s₀ dt hdt, fd3Deriv2_apply, smul_smul,
    show (2 : ℝ) * (2 * dt ^ 2)⁻¹ = (dt ^ 2)⁻¹ by field_simp [hdt]]

/-- Third-order Newton divided difference `g[s₀, s₁, s₂, s₃]`. -/
noncomputable def dd3 (s₀ s₁ s₂ s₃ : ℝ) (g₀ g₁ g₂ g₃ : E) : E :=
  (s₃ - s₀)⁻¹ • (dd2 s₁ s₂ s₃ g₁ g₂ g₃ - dd2 s₀ s₁ s₂ g₀ g₁ g₂)
/-- Evaluation formula for `dd3`. -/
@[simp, grind =] lemma dd3_apply (s₀ s₁ s₂ s₃ : ℝ) (g₀ g₁ g₂ g₃ : E) : dd3 s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃ =
    (s₃ - s₀)⁻¹ • (dd2 s₁ s₂ s₃ g₁ g₂ g₃ - dd2 s₀ s₁ s₂ g₀ g₁ g₂) := by rfl
/-- Four-point Newton divided-difference first derivative estimator at `s₀`. -/
noncomputable def ddDeriv1FourPt (s₀ s₁ s₂ s₃ : ℝ) (g₀ g₁ g₂ g₃ : E) : E :=
  ddDeriv1 s₀ s₁ s₂ g₀ g₁ g₂ + ((s₁ - s₀) * (s₂ - s₀)) • dd3 s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃
/-- Evaluation formula for `ddDeriv1FourPt`. -/
@[simp, grind =] lemma ddDeriv1FourPt_apply (s₀ s₁ s₂ s₃ : ℝ) (g₀ g₁ g₂ g₃ : E) :
    ddDeriv1FourPt s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃ = ddDeriv1 s₀ s₁ s₂ g₀ g₁ g₂ +
      ((s₁ - s₀) * (s₂ - s₀)) • dd3 s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃ := by rfl
/-- Four-point Newton divided-difference second derivative estimator at `s₀`. -/
noncomputable def ddDeriv2FourPt (s₀ s₁ s₂ s₃ : ℝ) (g₀ g₁ g₂ g₃ : E) : E :=
  ddDeriv2 s₀ s₁ s₂ g₀ g₁ g₂ - (2 * ((s₁ - s₀) + (s₂ - s₀))) • dd3 s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃
/-- Evaluation formula for `ddDeriv2FourPt`. -/
@[simp, grind =] lemma ddDeriv2FourPt_apply (s₀ s₁ s₂ s₃ : ℝ) (g₀ g₁ g₂ g₃ : E) :
    ddDeriv2FourPt s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃ = ddDeriv2 s₀ s₁ s₂ g₀ g₁ g₂ -
      (2 * ((s₁ - s₀) + (s₂ - s₀))) • dd3 s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃ := by rfl
/-- Four-point Newton divided-difference third derivative estimator `6 • g[s₀, s₁, s₂, s₃]`. -/
noncomputable def ddDeriv3FourPt (s₀ s₁ s₂ s₃ : ℝ) (g₀ g₁ g₂ g₃ : E) : E :=
  (6 : ℝ) • dd3 s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃
/-- Evaluation formula for `ddDeriv3FourPt`. -/
@[simp, grind =] lemma ddDeriv3FourPt_apply (s₀ s₁ s₂ s₃ : ℝ) (g₀ g₁ g₂ g₃ : E) :
    ddDeriv3FourPt s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃ = (6 : ℝ) • dd3 s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃ := by rfl
private lemma dd3_uniform (s₀ dt : ℝ) (hdt : dt ≠ 0) (g₀ g₁ g₂ g₃ : E) :
    dd3 s₀ (s₀ + dt) (s₀ + 2 * dt) (s₀ + 3 * dt) g₀ g₁ g₂ g₃ =
      (6 * dt ^ 3)⁻¹ • (-g₀ + (3 : ℝ) • g₁ - (3 : ℝ) • g₂ + g₃) := by
  have h1 := dd2_uniform (s₀ + dt) dt hdt g₁ g₂ g₃
  rw [show s₀ + dt + dt = s₀ + 2 * dt by ring, show s₀ + dt + 2 * dt = s₀ + 3 * dt by ring] at h1
  rw [dd3_apply, h1, dd2_uniform s₀ dt hdt, show s₀ + 3 * dt - s₀ = 3 * dt by ring, smul_sub,
    smul_smul, smul_smul, show (3 * dt)⁻¹ * (2 * dt ^ 2)⁻¹ = (6 * dt ^ 3)⁻¹ by
      field_simp [hdt]; ring]; module
/-- On `s_k = s₀ + k * dt` (`dt ≠ 0`), `ddDeriv1FourPt = fd4Deriv1`. -/
theorem ddDeriv1FourPt_uniform (s₀ dt : ℝ) (hdt : dt ≠ 0) (g₀ g₁ g₂ g₃ : E) :
    ddDeriv1FourPt s₀ (s₀ + dt) (s₀ + 2 * dt) (s₀ + 3 * dt) g₀ g₁ g₂ g₃ =
      fd4Deriv1 g₀ g₁ g₂ g₃ dt := by
  rw [ddDeriv1FourPt_apply, ddDeriv1_uniform s₀ dt hdt, dd3_uniform s₀ dt hdt, fd3Deriv1_apply,
    fd4Deriv1_apply, show (s₀ + dt - s₀) * (s₀ + 2 * dt - s₀) = 2 * dt ^ 2 by ring, smul_smul,
    show (2 * dt)⁻¹ = 3 * (6 * dt)⁻¹ by field_simp [hdt]; ring,
    show 2 * dt ^ 2 * (6 * dt ^ 3)⁻¹ = 2 * (6 * dt)⁻¹ by field_simp [hdt]]; module
/-- On `s_k = s₀ + k * dt` (`dt ≠ 0`), `ddDeriv2FourPt = fd4Deriv2`. -/
theorem ddDeriv2FourPt_uniform (s₀ dt : ℝ) (hdt : dt ≠ 0) (g₀ g₁ g₂ g₃ : E) :
    ddDeriv2FourPt s₀ (s₀ + dt) (s₀ + 2 * dt) (s₀ + 3 * dt) g₀ g₁ g₂ g₃ =
      fd4Deriv2 g₀ g₁ g₂ g₃ dt := by
  rw [ddDeriv2FourPt_apply, ddDeriv2_uniform s₀ dt hdt, dd3_uniform s₀ dt hdt, fd3Deriv2_apply,
    fd4Deriv2_apply, show 2 * (s₀ + dt - s₀ + (s₀ + 2 * dt - s₀)) = 6 * dt by ring, smul_smul,
    show 6 * dt * (6 * dt ^ 3)⁻¹ = (dt ^ 2)⁻¹ by field_simp [hdt]]; module
/-- On `s_k = s₀ + k * dt` (`dt ≠ 0`), `ddDeriv3FourPt = fd4Deriv3`. -/
theorem ddDeriv3FourPt_uniform (s₀ dt : ℝ) (hdt : dt ≠ 0) (g₀ g₁ g₂ g₃ : E) :
    ddDeriv3FourPt s₀ (s₀ + dt) (s₀ + 2 * dt) (s₀ + 3 * dt) g₀ g₁ g₂ g₃ =
      fd4Deriv3 g₀ g₁ g₂ g₃ dt := by
  rw [ddDeriv3FourPt_apply, dd3_uniform s₀ dt hdt, fd4Deriv3_apply, smul_smul,
    show (6 : ℝ) * (6 * dt ^ 3)⁻¹ = (dt ^ 3)⁻¹ by field_simp [hdt]]

private lemma dd1_taylorVelocity3 {x y : ℝ} (hyx : y - x ≠ 0) (s₀ : ℝ) (v₀ v₁ v₂ v₃ : E) :
    (y - x)⁻¹ • (taylorVelocity3 v₀ v₁ v₂ v₃ (y - s₀) - taylorVelocity3 v₀ v₁ v₂ v₃ (x - s₀)) =
      v₁ + (((y - s₀) + (x - s₀)) / 2) • v₂ +
        (((y - s₀) ^ 2 + (y - s₀) * (x - s₀) + (x - s₀) ^ 2) / 6) • v₃ := by
  rw [inv_smul_eq_iff₀ hyx]; simp only [taylorVelocity3_apply]; module
private lemma dd2_taylorVelocity3 {a b c : ℝ} (hba : b - a ≠ 0) (hcb : c - b ≠ 0)
    (hca : c - a ≠ 0) (s₀ : ℝ) (v₀ v₁ v₂ v₃ : E) :
    dd2 a b c (taylorVelocity3 v₀ v₁ v₂ v₃ (a - s₀)) (taylorVelocity3 v₀ v₁ v₂ v₃ (b - s₀))
      (taylorVelocity3 v₀ v₁ v₂ v₃ (c - s₀)) =
      (1 / 2 : ℝ) • v₂ + (((a - s₀) + (b - s₀) + (c - s₀)) / 6) • v₃ := by
  rw [dd2_apply, dd1_taylorVelocity3 hcb, dd1_taylorVelocity3 hba, inv_smul_eq_iff₀ hca]; module

/-- Polynomial exactness of 2-point divided difference on linear functions `taylorVelocity1`. -/
theorem taylorVelocity1_dd_exact {s₀ s₁ : ℝ} (h10 : s₁ - s₀ ≠ 0) (v₀ v₁ : E) (dt : ℝ) :
    let p : ℝ → E := fun t ↦ taylorVelocity1 v₀ v₁ (t - s₀)
    taylorVelocity1 (p s₀) (dd1 s₀ s₁ (p s₀) (p s₁)) dt = p (s₀ + dt) := by
  intro p; have h1 : dd1 s₀ s₁ (p s₀) (p s₁) = v₁ := by
    simp only [p, dd1_apply, taylorVelocity1_apply, sub_self, zero_smul, add_zero,
      add_sub_cancel_left]; exact inv_smul_smul₀ h10 v₁
  rw [h1]; simp [p, taylorVelocity1_apply]

/-- Polynomial exactness of 3-point divided differences on quadratics `taylorVelocity2`. -/
theorem taylorVelocity2_dd_exact {s₀ s₁ s₂ : ℝ} (h10 : s₁ - s₀ ≠ 0) (h21 : s₂ - s₁ ≠ 0)
    (h20 : s₂ - s₀ ≠ 0) (v₀ v₁ v₂ : E) (dt : ℝ) :
    let p : ℝ → E := fun t ↦ taylorVelocity2 v₀ v₁ v₂ (t - s₀)
    taylorVelocity2 (p s₀) (ddDeriv1 s₀ s₁ s₂ (p s₀) (p s₁) (p s₂))
      (ddDeriv2 s₀ s₁ s₂ (p s₀) (p s₁) (p s₂)) dt = p (s₀ + dt) := by
  intro p; have hp3 : ∀ t, p t = taylorVelocity3 v₀ v₁ v₂ 0 (t - s₀) := fun t ↦ by
    simp [p, taylorVelocity2_apply, taylorVelocity3_apply]
  have h1 := dd1_taylorVelocity3 h10 s₀ v₀ v₁ v₂ (0 : E)
  have h2 := dd2_taylorVelocity3 h10 h21 h20 s₀ v₀ v₁ v₂ (0 : E)
  simp only [sub_self, add_zero, zero_add, smul_zero] at h1 h2
  rw [hp3 s₀, hp3 s₁, hp3 s₂, sub_self, ddDeriv1_apply, ddDeriv2_apply, h2, h1]
  simp [p, taylorVelocity2_apply, taylorVelocity3_apply]; module

/-- Polynomial exactness of 4-point divided differences on cubics `taylorVelocity3`. -/
theorem taylorVelocity3_dd_exact {s₀ s₁ s₂ s₃ : ℝ} (h10 : s₁ - s₀ ≠ 0) (h21 : s₂ - s₁ ≠ 0)
    (h20 : s₂ - s₀ ≠ 0) (h32 : s₃ - s₂ ≠ 0) (h31 : s₃ - s₁ ≠ 0) (h30 : s₃ - s₀ ≠ 0)
    (v₀ v₁ v₂ v₃ : E) (dt : ℝ) : let p : ℝ → E := fun t ↦ taylorVelocity3 v₀ v₁ v₂ v₃ (t - s₀)
    taylorVelocity3 (p s₀) (ddDeriv1FourPt s₀ s₁ s₂ s₃ (p s₀) (p s₁) (p s₂) (p s₃))
      (ddDeriv2FourPt s₀ s₁ s₂ s₃ (p s₀) (p s₁) (p s₂) (p s₃))
      (ddDeriv3FourPt s₀ s₁ s₂ s₃ (p s₀) (p s₁) (p s₂) (p s₃)) dt = p (s₀ + dt) := by
  intro p; have h1 := dd1_taylorVelocity3 h10 s₀ v₀ v₁ v₂ v₃
  have h2a := dd2_taylorVelocity3 h10 h21 h20 s₀ v₀ v₁ v₂ v₃
  have h2b := dd2_taylorVelocity3 h21 h32 h31 s₀ v₀ v₁ v₂ v₃
  simp only [sub_self, zero_add, add_zero, mul_zero, zero_pow two_ne_zero] at h1 h2a
  have h3 : dd3 s₀ s₁ s₂ s₃ (p s₀) (p s₁) (p s₂) (p s₃) = (1 / 6 : ℝ) • v₃ := by
    dsimp only [p]; rw [sub_self, dd3_apply, h2b, h2a, inv_smul_eq_iff₀ h30]; module
  rw [ddDeriv1FourPt_apply, ddDeriv2FourPt_apply, ddDeriv3FourPt_apply, h3]; dsimp only [p]
  rw [sub_self, ddDeriv1_apply, ddDeriv2_apply, h1, h2a]; simp [taylorVelocity3_apply]; module
end DividedDifferences

/-! ### Taylor Remainder Bounds on Compact Intervals -/
section TaylorRemainders
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Pointwise in
private lemma norm_sub_taylorWithinEval_le (n : ℕ) {g : ℝ → E} {a b s₀ dt M : ℝ}
    (hg : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g (Set.Icc a b))
    (hs₀ : s₀ ∈ Set.Icc a b) (hdt : s₀ + dt ∈ Set.Icc a b)
    (hbd : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin (n + 1) g (Set.Icc a b) t‖ ≤ M) :
    ‖g (s₀ + dt) - taylorWithinEval g n (Set.Icc a b) s₀ (s₀ + dt)‖ ≤
      M * |dt| ^ (n + 1) / (n.factorial : ℝ) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbd s₀ hs₀)
  rcases lt_trichotomy dt 0 with hneg | rfl | hpos
  · set c : ℝ := -dt; have hc : 0 < c := neg_pos.mpr hneg
    have hab : a < b := by linarith [hs₀.2, hdt.1]
    have hsub : Set.Icc (s₀ - c) s₀ ⊆ Set.Icc a b :=
      fun _ ht ↦ ⟨by linarith [hdt.1, ht.1], by linarith [hs₀.2, ht.2]⟩
    have hmaps : Set.MapsTo (fun z : ℝ ↦ s₀ - z) (Set.Icc 0 c) (Set.Icc a b) :=
      fun _ hz ↦ ⟨by linarith [hdt.1, hz.2], by linarith [hs₀.2, hz.1]⟩
    let gRev : ℝ → E := fun z ↦ g (s₀ - z)
    have hgRev : ContDiffOn ℝ (↑n + 1 : WithTop ℕ∞) gRev (Set.Icc 0 c) :=
      hg.comp (contDiff_const.sub contDiff_id).contDiffOn hmaps
    have hderiv : ∀ k ≤ n + 1, ∀ u ∈ Set.Icc 0 c, iteratedDerivWithin k gRev (Set.Icc 0 c) u =
        (-1 : ℝ) ^ k • iteratedDerivWithin k g (Set.Icc a b) (s₀ - u) := fun k hk u hu ↦ by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
      change (iteratedFDerivWithin ℝ k (fun z ↦ g (s₀ - z)) (Set.Icc 0 c) u) (fun _ ↦ 1) = _
      rw [iteratedFDerivWithin_comp_const_sub (𝕜 := ℝ) (f := g) (s := Set.Icc 0 c) k s₀,
        smul_apply, show s₀ +ᵥ -Set.Icc (0 : ℝ) c = Set.Icc (s₀ - c) s₀ by simp [sub_eq_add_neg],
        iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc (by linarith)) (uniqueDiffOn_Icc hab)
          (hg.of_le (by exact_mod_cast hk)) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        iteratedDerivWithin_eq_iteratedFDerivWithin]
    have hrem := taylor_mean_remainder_bound hgRev ⟨hc.le, le_rfl⟩ fun y hy ↦ by
      rw [hderiv (n + 1) le_rfl y hy, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hbd (s₀ - y) (hmaps hy)
    rw [show taylorWithinEval gRev n (Set.Icc 0 c) 0 c =
        taylorWithinEval g n (Set.Icc a b) s₀ (s₀ + dt) by
      simp only [taylor_within_apply, sub_zero, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hderiv k (Finset.mem_range.mp hk).le 0 ⟨le_rfl, hc.le⟩, sub_zero, smul_smul,
        show dt = -1 * c by simp [c], mul_pow]; congr 1; ring,
      show gRev c = g (s₀ + dt) by simp [gRev, c, sub_neg_eq_add]] at hrem
    simpa [c, sub_zero, abs_of_neg hneg] using hrem
  · simp only [add_zero, abs_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div]
    rw [taylor_within_apply, Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [zero_pow hb])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h)]; simp [iteratedDerivWithin_zero]
  · have hab : a < b := by linarith [hs₀.1, hdt.2]
    have hsub : Set.Icc s₀ (s₀ + dt) ⊆ Set.Icc a b :=
      fun _ ht ↦ ⟨hs₀.1.trans ht.1, ht.2.trans hdt.2⟩
    have hderiv : ∀ k ≤ n + 1, ∀ t ∈ Set.Icc s₀ (s₀ + dt), iteratedDerivWithin k g
        (Set.Icc s₀ (s₀ + dt)) t = iteratedDerivWithin k g (Set.Icc a b) t := fun k hk t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc (by linarith)) (uniqueDiffOn_Icc hab)
          (hg.of_le (by exact_mod_cast hk)) ht]
    have hrem := taylor_mean_remainder_bound
      (by simpa using hg.mono hsub) ⟨by linarith, le_rfl⟩ fun y hy ↦
      (hderiv (n + 1) le_rfl y hy).symm ▸ hbd y (hsub hy)
    rw [show taylorWithinEval g n (Set.Icc s₀ (s₀ + dt)) s₀ (s₀ + dt) =
        taylorWithinEval g n (Set.Icc a b) s₀ (s₀ + dt) by
      simp only [taylor_within_apply]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [hderiv k (Finset.mem_range.mp hk).le s₀ ⟨le_rfl, by linarith⟩]] at hrem
    simpa [add_sub_cancel_left, abs_of_pos hpos] using hrem
/-- Zeroth-order Taylor remainder bound on `[a, b]` for signed displacement `dt`. -/
theorem norm_sub_taylorSum_zero_le {g : ℝ → E} {a b s₀ dt M₁ : ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc a b)) (hs₀ : s₀ ∈ Set.Icc a b) (hdt : s₀ + dt ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, ‖derivWithin g (Set.Icc a b) t‖ ≤ M₁) :
    ‖g (s₀ + dt) - g s₀‖ ≤ M₁ * |dt| := by
  simpa [taylor_within_apply, iteratedDerivWithin_zero] using norm_sub_taylorWithinEval_le 0
    (by simpa using hg) hs₀ hdt fun t ht ↦ by simpa [iteratedDerivWithin_one] using hM t ht
/-- First-order Taylor remainder bound on `[a, b]` for signed displacement `dt`. -/
theorem norm_sub_taylorSum_one_le {g : ℝ → E} {a b s₀ dt M₂ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc a b)) (hs₀ : s₀ ∈ Set.Icc a b) (hdt : s₀ + dt ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 g (Set.Icc a b) t‖ ≤ M₂) :
    ‖g (s₀ + dt) - (g s₀ + dt • derivWithin g (Set.Icc a b) s₀)‖ ≤ M₂ * |dt| ^ 2 := by
  simpa [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one,
    iteratedDerivWithin_zero, iteratedDerivWithin_one] using
    norm_sub_taylorWithinEval_le 1 (by simpa using hg) hs₀ hdt hM
/-- Second-order Taylor remainder bound on `[a, b]` for signed displacement `dt`. -/
theorem norm_sub_taylorSum_two_le {g : ℝ → E} {a b s₀ dt M₃ : ℝ}
    (hg : ContDiffOn ℝ 3 g (Set.Icc a b)) (hs₀ : s₀ ∈ Set.Icc a b) (hdt : s₀ + dt ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 g (Set.Icc a b) t‖ ≤ M₃) :
    ‖g (s₀ + dt) - (g s₀ + dt • derivWithin g (Set.Icc a b) s₀ +
        (dt ^ 2 / 2) • iteratedDerivWithin 2 g (Set.Icc a b) s₀)‖ ≤ M₃ / 2 * |dt| ^ 3 := by
  have h := norm_sub_taylorWithinEval_le 2 (by simpa using hg) hs₀ hdt hM
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.factorial_succ,
    add_sub_cancel_left, smul_smul] at h
  simpa only [one_mul, div_eq_inv_mul, mul_comm, mul_assoc, mul_left_comm, ← add_assoc] using h
/-- Third-order Taylor remainder bound on `[a, b]` for signed displacement `dt`. -/
theorem norm_sub_taylorSum_three_le {g : ℝ → E} {a b s₀ dt M₄ : ℝ}
    (hg : ContDiffOn ℝ 4 g (Set.Icc a b)) (hs₀ : s₀ ∈ Set.Icc a b) (hdt : s₀ + dt ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 4 g (Set.Icc a b) t‖ ≤ M₄) :
    ‖g (s₀ + dt) - taylorVelocity3 (g s₀) (derivWithin g (Set.Icc a b) s₀)
        (iteratedDerivWithin 2 g (Set.Icc a b) s₀)
        (iteratedDerivWithin 3 g (Set.Icc a b) s₀) dt‖ ≤ M₄ / 6 * |dt| ^ 4 := by
  have h := norm_sub_taylorWithinEval_le 3 (by simpa using hg) hs₀ hdt hM
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  norm_num [iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.factorial_succ,
    add_sub_cancel_left, smul_smul] at h
  simpa only [taylorVelocity3_apply, one_mul, div_eq_inv_mul, mul_comm, mul_assoc, mul_left_comm,
    ← add_assoc] using h
end TaylorRemainders

/-! ### Perturbation and Truncation Bounds for Divided-Difference Taylor Operators -/
private lemma taylorVelocity2_dd_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s₀ s₁ s₂ dt : ℝ) (u₀ u₁ u₂ v₀ v₁ v₂ : E) :
    taylorVelocity2 u₀ (ddDeriv1 s₀ s₁ s₂ u₀ u₁ u₂) (ddDeriv2 s₀ s₁ s₂ u₀ u₁ u₂) dt -
      taylorVelocity2 v₀ (ddDeriv1 s₀ s₁ s₂ v₀ v₁ v₂) (ddDeriv2 s₀ s₁ s₂ v₀ v₁ v₂) dt =
    taylorVelocity2 (u₀ - v₀) (ddDeriv1 s₀ s₁ s₂ (u₀ - v₀) (u₁ - v₁) (u₂ - v₂))
      (ddDeriv2 s₀ s₁ s₂ (u₀ - v₀) (u₁ - v₁) (u₂ - v₂)) dt := by
  simp only [taylorVelocity2_apply, ddDeriv1_apply, ddDeriv2_apply, dd2_apply]; module
private lemma taylorVelocity3_dd_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s₀ s₁ s₂ s₃ dt : ℝ) (u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : E) :
    taylorVelocity3 u₀ (ddDeriv1FourPt s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃)
        (ddDeriv2FourPt s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃) (ddDeriv3FourPt s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃) dt -
      taylorVelocity3 v₀ (ddDeriv1FourPt s₀ s₁ s₂ s₃ v₀ v₁ v₂ v₃)
        (ddDeriv2FourPt s₀ s₁ s₂ s₃ v₀ v₁ v₂ v₃) (ddDeriv3FourPt s₀ s₁ s₂ s₃ v₀ v₁ v₂ v₃) dt =
    taylorVelocity3 (u₀ - v₀) (ddDeriv1FourPt s₀ s₁ s₂ s₃ (u₀ - v₀) (u₁ - v₁) (u₂ - v₂) (u₃ - v₃))
      (ddDeriv2FourPt s₀ s₁ s₂ s₃ (u₀ - v₀) (u₁ - v₁) (u₂ - v₂) (u₃ - v₃))
      (ddDeriv3FourPt s₀ s₁ s₂ s₃ (u₀ - v₀) (u₁ - v₁) (u₂ - v₂) (u₃ - v₃)) dt := by
  simp only [taylorVelocity3_apply, ddDeriv1FourPt_apply, ddDeriv2FourPt_apply,
    ddDeriv3FourPt_apply, dd3_apply, ddDeriv1_apply, ddDeriv2_apply, dd2_apply]; module
private lemma taylorVelocity3_dd_eq_two_add_dd3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s₀ s₁ s₂ s₃ dt : ℝ) (u₀ u₁ u₂ u₃ : E) :
    taylorVelocity3 u₀ (ddDeriv1FourPt s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃)
        (ddDeriv2FourPt s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃) (ddDeriv3FourPt s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃) dt =
      taylorVelocity2 u₀ (ddDeriv1 s₀ s₁ s₂ u₀ u₁ u₂) (ddDeriv2 s₀ s₁ s₂ u₀ u₁ u₂) dt +
        (dt * (dt - (s₁ - s₀)) * (dt - (s₂ - s₀))) • dd3 s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃ := by
  simp only [taylorVelocity3_apply, taylorVelocity2_apply, ddDeriv1FourPt_apply,
    ddDeriv2FourPt_apply, ddDeriv3FourPt_apply]; module
section DDBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_inv_smul_sub_le {t d δ : ℝ} {x y : E} (hd : 0 < d) (ht : d ≤ t)
    (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖t⁻¹ • (y - x)‖ ≤ 2 / d * δ := by
  have htp := lt_of_lt_of_le hd ht; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htp]
  exact (mul_le_mul ((inv_le_inv₀ htp hd).mpr ht) ((norm_sub_le _ _).trans (add_le_add hy hx))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)
private lemma norm_dd2_le_of_step {s₀ s₁ s₂ d δ : ℝ} (hd : 0 < d) (h10 : d ≤ s₁ - s₀)
    (h21 : d ≤ s₂ - s₁) {e₀ e₁ e₂ : E} (he₀ : ‖e₀‖ ≤ δ) (he₁ : ‖e₁‖ ≤ δ) (he₂ : ‖e₂‖ ≤ δ) :
    ‖dd2 s₀ s₁ s₂ e₀ e₁ e₂‖ ≤ 2 / d ^ 2 * δ := by
  have h20p : 0 < s₂ - s₀ := by linarith
  rw [dd2_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h20p]
  exact (mul_le_mul ((inv_le_inv₀ h20p (by positivity : 0 < 2 * d)).mpr (by linarith))
    ((norm_sub_le _ _).trans (add_le_add (norm_inv_smul_sub_le hd h21 he₁ he₂)
      (norm_inv_smul_sub_le hd h10 he₀ he₁))) (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp [hd.ne']; ring)
private lemma norm_taylorVelocity2_dd_pert_le {s₀ s₁ s₂ dt r h δ : ℝ} (hr : 0 < r) (hh : 0 < h)
    (h10 : r * h ≤ s₁ - s₀) (h21 : r * h ≤ s₂ - s₁) (hdt : |dt| ≤ h) {e₀ e₁ e₂ : E}
    (he₀ : ‖e₀‖ ≤ δ) (he₁ : ‖e₁‖ ≤ δ) (he₂ : ‖e₂‖ ≤ δ) :
    ‖taylorVelocity2 e₀ (ddDeriv1 s₀ s₁ s₂ e₀ e₁ e₂) (ddDeriv2 s₀ s₁ s₂ e₀ e₁ e₂) dt‖ ≤
      (1 + 6 / r + 2 / r ^ 2) * δ := by
  have hdp := mul_pos hr hh; have h10p := lt_of_lt_of_le hdp h10
  have h20p : 0 < s₂ - s₀ := by linarith
  have hb1 := norm_inv_smul_sub_le hdp h10 he₀ he₁; have hb2 := norm_inv_smul_sub_le hdp h21 he₁ he₂
  have hdd1 : ‖ddDeriv1 s₀ s₁ s₂ e₀ e₁ e₂‖ ≤ 6 / (r * h) * δ := by
    rw [ddDeriv1_apply, dd2_apply, ← smul_assoc, smul_eq_mul]
    have hfrac : |(s₁ - s₀) * (s₂ - s₀)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg h10p.le (inv_nonneg.mpr h20p.le))]
      exact (mul_inv_le_iff₀ h20p).mpr (by linarith)
    have hb3 : ‖((s₁ - s₀) * (s₂ - s₀)⁻¹) •
        ((s₂ - s₁)⁻¹ • (e₂ - e₁) - (s₁ - s₀)⁻¹ • (e₁ - e₀))‖ ≤ 4 / (r * h) * δ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hfrac ((norm_sub_le _ _).trans (add_le_add hb2 hb1)) (norm_nonneg _)
        zero_le_one).trans_eq (by ring)
    exact (norm_sub_le _ _).trans ((add_le_add hb1 hb3).trans_eq (by ring))
  have ht2 : |dt ^ 2 / 2| * ‖ddDeriv2 s₀ s₁ s₂ e₀ e₁ e₂‖ ≤ 2 / r ^ 2 * δ := by
    rw [ddDeriv2_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_pos two_pos, ← sq_abs dt]
    exact (show |dt| ^ 2 / 2 * (2 * ‖dd2 s₀ s₁ s₂ e₀ e₁ e₂‖) = |dt| ^ 2 * ‖dd2 s₀ s₁ s₂ e₀ e₁ e₂‖
      by ring ▸ mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdt 2)
        (norm_dd2_le_of_step hdp h10 h21 he₀ he₁ he₂) (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hh.ne'])
  have ht1 : |dt| * ‖ddDeriv1 s₀ s₁ s₂ e₀ e₁ e₂‖ ≤ 6 / r * δ :=
    (mul_le_mul hdt hdd1 (norm_nonneg _) hh.le).trans_eq (by field_simp [hh.ne'])
  rw [taylorVelocity2_apply]; refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
    le_rfl)).trans ?_; simp only [norm_smul, Real.norm_eq_abs]; linarith
private lemma norm_dd2_zero_le (k : ℕ) {s₀ s₁ s₂ r h D C : ℝ} (hr : 0 < r) (hh : 0 < h)
    (h10 : r * h ≤ s₁ - s₀) (h21 : r * h ≤ s₂ - s₁) (h20 : s₂ - s₀ ≤ D * h) (hC : 0 ≤ C)
    {e₁ e₂ : E} (he₁ : ‖e₁‖ ≤ C * (s₁ - s₀) ^ (k + 2)) (he₂ : ‖e₂‖ ≤ C * (s₂ - s₀) ^ (k + 2)) :
    ‖dd2 s₀ s₁ s₂ 0 e₁ e₂‖ ≤ (2 * D ^ (k + 1) / r) * C * h ^ k := by
  have hdp := mul_pos hr hh; have h10p := lt_of_lt_of_le hdp h10
  have h21p := lt_of_lt_of_le hdp h21; have h20p : 0 < s₂ - s₀ := by linarith
  have hterm : ∀ {d : ℝ} {e : E}, 0 < d → d ≤ D * h → ‖e‖ ≤ C * d ^ (k + 2) →
      ‖(d⁻¹ * (s₂ - s₁)⁻¹) • e‖ ≤ (D ^ (k + 1) / r) * C * h ^ k := fun {d e} hd hdl he ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_comm d⁻¹, mul_assoc]
    have hpow : d⁻¹ * (C * d ^ (k + 2)) ≤ C * (D * h) ^ (k + 1) :=
      (by rw [pow_succ']; field_simp [hd.ne'] : d⁻¹ * (C * d ^ (k + 2)) = C * d ^ (k + 1)) ▸
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdl _) hC
    exact (mul_le_mul ((inv_le_inv₀ h21p hdp).mpr h21) ((mul_le_mul_of_nonneg_left he
      (inv_pos.mpr hd).le).trans hpow) (by positivity) (by positivity)).trans_eq
      (by rw [mul_pow, pow_succ']; field_simp [hr.ne', hh.ne']; rw [pow_succ']; ring)
  rw [show dd2 s₀ s₁ s₂ (0 : E) e₁ e₂ =
      -(((s₁ - s₀)⁻¹ * (s₂ - s₁)⁻¹) • e₁) + ((s₂ - s₀)⁻¹ * (s₂ - s₁)⁻¹) • e₂ by
    rw [dd2_eq_lincomb, smul_zero, zero_add]; refine congrArg₂ (· + ·) ?_ rfl
    rw [← neg_smul]; congr 1; simp only [inv_eq_one_div]
    field_simp [h10p.ne', h21p.ne', h20p.ne']; ring]
  have hna := norm_add_le (-(((s₁ - s₀)⁻¹ * (s₂ - s₁)⁻¹) • e₁))
    (((s₂ - s₀)⁻¹ * (s₂ - s₁)⁻¹) • e₂); rw [norm_neg] at hna
  exact (hna.trans (add_le_add (hterm h10p (by linarith) he₁)
    (hterm h20p h20 he₂))).trans_eq (by ring)
private lemma norm_taylorVelocity2_dd_zero_le (k : ℕ) {s₀ s₁ s₂ dt r h D C : ℝ}
    (hr : 0 < r) (hh : 0 < h) (h10 : r * h ≤ s₁ - s₀) (h21 : r * h ≤ s₂ - s₁)
    (h20 : s₂ - s₀ ≤ D * h) (hdt : |dt| ≤ h) (hC : 0 ≤ C)
    {e₁ e₂ : E} (he₁ : ‖e₁‖ ≤ C * (s₁ - s₀) ^ (k + 2)) (he₂ : ‖e₂‖ ≤ C * (s₂ - s₀) ^ (k + 2)) :
    ‖taylorVelocity2 (0 : E) (ddDeriv1 s₀ s₁ s₂ 0 e₁ e₂) (ddDeriv2 s₀ s₁ s₂ 0 e₁ e₂) dt‖ ≤
      (D ^ (k + 1) + 2 * (1 + D) * D ^ (k + 1) / r) * C * h ^ (k + 2) := by
  have hdp := mul_pos hr hh; have h10p := lt_of_lt_of_le hdp h10; have hD : 0 < D := by nlinarith
  rw [show taylorVelocity2 (0 : E) (ddDeriv1 s₀ s₁ s₂ 0 e₁ e₂) (ddDeriv2 s₀ s₁ s₂ 0 e₁ e₂) dt =
      (dt * (s₁ - s₀)⁻¹) • e₁ + (dt * (dt - (s₁ - s₀))) • dd2 s₀ s₁ s₂ 0 e₁ e₂ by
    simp only [taylorVelocity2_apply, ddDeriv1_apply, ddDeriv2_apply, sub_zero, zero_add]; module]
  have ht1 : ‖(dt * (s₁ - s₀)⁻¹) • e₁‖ ≤ D ^ (k + 1) * C * h ^ (k + 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos h10p, mul_assoc]
    have he1' : (s₁ - s₀)⁻¹ * ‖e₁‖ ≤ C * (s₁ - s₀) ^ (k + 1) :=
      (mul_le_mul_of_nonneg_left he₁ (inv_pos.mpr h10p).le).trans_eq
        (by rw [pow_succ']; field_simp [h10p.ne'])
    exact (mul_le_mul hdt (he1'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h10p.le (by linarith : s₁ - s₀ ≤ D * h) _) hC)) (by positivity)
      hh.le).trans_eq (by rw [mul_pow, pow_succ' h (k + 1)]; ring)
  have hfac : |dt * (dt - (s₁ - s₀))| ≤ (1 + D) * h ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul hdt ((abs_sub _ _).trans (by rw [abs_of_pos h10p]; linarith) :
      |dt - (s₁ - s₀)| ≤ (1 + D) * h) (abs_nonneg _) hh.le).trans_eq (by ring)
  have ht2 : ‖(dt * (dt - (s₁ - s₀))) • dd2 s₀ s₁ s₂ 0 e₁ e₂‖ ≤
      (2 * (1 + D) * D ^ (k + 1) / r) * C * h ^ (k + 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hfac (norm_dd2_zero_le k hr hh h10 h21 h20 hC he₁ he₂) (norm_nonneg _)
      (by positivity)).trans_eq (by rw [show h ^ (k + 2) = h ^ 2 * h ^ k by ring]; ring)
  exact (norm_add_le _ _).trans (by linarith)
/-- Sharp `C^2` perturbation and truncation bound for `taylorVelocity1` on quasi-uniform meshes. -/
theorem norm_taylorVelocity1_dd_sub_le {g : ℝ → E} {a b s₀ s₁ dt r h δ M₂ : ℝ} {g₀' g₁' : E}
    (hr : 0 < r) (hh : 0 < h) (ha : a ≤ s₀) (hb : s₁ ≤ b)
    (h10 : r * h ≤ s₁ - s₀) (h10_le : s₁ - s₀ ≤ h)
    (hdt_mem : s₀ + dt ∈ Set.Icc a b) (hdt : |dt| ≤ h)
    (hg0 : ‖g₀' - g s₀‖ ≤ δ) (hg1 : ‖g₁' - g s₁‖ ≤ δ)
    (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 g (Set.Icc a b) t‖ ≤ M₂) :
    ‖taylorVelocity1 g₀' (dd1 s₀ s₁ g₀' g₁') dt - g (s₀ + dt)‖ ≤
      (1 + 2 / r) * δ + (1 + 1 / r) * M₂ * h ^ 2 := by
  have hdp := mul_pos hr hh; have h10p := lt_of_lt_of_le hdp h10
  have hs₀ : s₀ ∈ Set.Icc a b := ⟨ha, by linarith⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ s₀ hs₀)
  let T₁ : ℝ → E := fun t ↦ taylorVelocity1 (g s₀) (derivWithin g (Set.Icc a b) s₀) (t - s₀)
  have hT_ex : taylorVelocity1 (T₁ s₀) (dd1 s₀ s₁ (T₁ s₀) (T₁ s₁)) dt = T₁ (s₀ + dt) := by
    simpa [T₁] using taylorVelocity1_dd_exact h10p.ne' _ _ dt
  have hT1 : ‖g s₁ - T₁ s₁‖ ≤ M₂ * h ^ 2 := by
    have hr1 := norm_sub_taylorSum_one_le hg hs₀ (dt := s₁ - s₀)
      (by simpa using ⟨by linarith, hb⟩) hM₂
    rw [abs_of_pos h10p, add_sub_cancel] at hr1
    exact hr1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h10p.le h10_le 2) hM₂_nn)
  have hTdt : ‖T₁ (s₀ + dt) - g (s₀ + dt)‖ ≤ M₂ * h ^ 2 := by
    have hr1 := norm_sub_taylorSum_one_le hg hs₀ hdt_mem hM₂; rw [norm_sub_rev] at hr1
    simpa [T₁, taylorVelocity1_apply] using
      hr1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdt 2) hM₂_nn)
  have hfac : |dt * (s₁ - s₀)⁻¹| ≤ 1 / r := by
    rw [abs_mul, abs_inv, abs_of_pos h10p]
    exact (mul_le_mul hdt ((inv_le_inv₀ h10p hdp).mpr h10) (by positivity) hh.le).trans_eq
      (by field_simp [hr.ne', hh.ne'])
  have hpert : ‖taylorVelocity1 (g₀' - g s₀) (dd1 s₀ s₁ (g₀' - g s₀) (g₁' - g s₁)) dt‖ ≤
      (1 + 2 / r) * δ := by
    rw [taylorVelocity1_apply, dd1_apply, smul_smul]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
    have h2δ : ‖g₁' - g s₁ - (g₀' - g s₀)‖ ≤ 2 * δ :=
      (norm_sub_le _ _).trans (by linarith)
    have hmul := (mul_le_mul hfac h2δ (norm_nonneg _) (by positivity)).trans_eq
      (show (1 / r) * (2 * δ) = (2 / r) * δ by ring)
    exact (add_le_add hg0 hmul).trans_eq (by ring)
  have htrunc : ‖taylorVelocity1 (0 : E) (dd1 s₀ s₁ 0 (g s₁ - T₁ s₁)) dt‖ ≤
      (1 / r) * M₂ * h ^ 2 := by
    rw [taylorVelocity1_apply, dd1_apply, zero_add, sub_zero, smul_smul, norm_smul,
      Real.norm_eq_abs]
    exact (mul_le_mul hfac hT1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show taylorVelocity1 g₀' (dd1 s₀ s₁ g₀' g₁') dt - g (s₀ + dt) =
      taylorVelocity1 (g₀' - g s₀) (dd1 s₀ s₁ (g₀' - g s₀) (g₁' - g s₁)) dt +
      taylorVelocity1 (0 : E) (dd1 s₀ s₁ 0 (g s₁ - T₁ s₁)) dt + (T₁ (s₀ + dt) - g (s₀ + dt)) by
    rw [← hT_ex, ← (by simp [T₁] : g s₀ - T₁ s₀ = 0)]
    simp only [taylorVelocity1_apply, dd1_apply]; module]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith
/-- Sharp `C^3` perturbation and truncation bound for `taylorVelocity2` on quasi-uniform meshes. -/
theorem norm_taylorVelocity2_dd_sub_le {g : ℝ → E} {a b s₀ s₁ s₂ dt r h δ M₃ : ℝ} {g₀' g₁' g₂' : E}
    (hr : 0 < r) (hh : 0 < h) (ha : a ≤ s₀) (hb : s₂ ≤ b)
    (h10 : r * h ≤ s₁ - s₀) (h21 : r * h ≤ s₂ - s₁) (h20 : s₂ - s₀ ≤ 2 * h)
    (hdt_mem : s₀ + dt ∈ Set.Icc a b) (hdt : |dt| ≤ h)
    (hg0 : ‖g₀' - g s₀‖ ≤ δ) (hg1 : ‖g₁' - g s₁‖ ≤ δ) (hg2 : ‖g₂' - g s₂‖ ≤ δ)
    (hg : ContDiffOn ℝ 3 g (Set.Icc a b))
    (hM₃ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 g (Set.Icc a b) t‖ ≤ M₃) :
    ‖taylorVelocity2 g₀' (ddDeriv1 s₀ s₁ s₂ g₀' g₁' g₂')
        (ddDeriv2 s₀ s₁ s₂ g₀' g₁' g₂') dt - g (s₀ + dt)‖ ≤
      (1 + 6 / r + 2 / r ^ 2) * δ + (5 / 2 + 12 / r) * M₃ * h ^ 3 := by
  have hdp := mul_pos hr hh; have h10p := lt_of_lt_of_le hdp h10
  have h21p := lt_of_lt_of_le hdp h21; have h20p : 0 < s₂ - s₀ := by linarith
  have hs₀ : s₀ ∈ Set.Icc a b := ⟨ha, by linarith⟩
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ s₀ hs₀)
  let T₂ : ℝ → E := fun t ↦ taylorVelocity2 (g s₀) (derivWithin g (Set.Icc a b) s₀)
    (iteratedDerivWithin 2 g (Set.Icc a b) s₀) (t - s₀)
  have hT_ex : taylorVelocity2 (T₂ s₀) (ddDeriv1 s₀ s₁ s₂ (T₂ s₀) (T₂ s₁) (T₂ s₂))
      (ddDeriv2 s₀ s₁ s₂ (T₂ s₀) (T₂ s₁) (T₂ s₂)) dt = T₂ (s₀ + dt) := by
    simpa [T₂] using taylorVelocity2_dd_exact h10p.ne' h21p.ne' h20p.ne' _ _ _ dt
  have hT_bd : ∀ {u : ℝ}, 0 < u - s₀ → u ∈ Set.Icc a b → ‖g u - T₂ u‖ ≤ (M₃ / 2) * (u - s₀) ^ 3 :=
    fun {u} hu hm ↦ by simpa [T₂, taylorVelocity2_apply, abs_of_pos hu, add_sub_cancel] using
      norm_sub_taylorSum_two_le hg hs₀ (dt := u - s₀) (by simpa using hm) hM₃
  have hTdt : ‖T₂ (s₀ + dt) - g (s₀ + dt)‖ ≤ (M₃ / 2) * h ^ 3 := by
    have hrem := norm_sub_taylorSum_two_le hg hs₀ hdt_mem hM₃; rw [norm_sub_rev] at hrem
    simpa [T₂, taylorVelocity2_apply] using hrem.trans (by gcongr)
  rw [show taylorVelocity2 g₀' (ddDeriv1 s₀ s₁ s₂ g₀' g₁' g₂') (ddDeriv2 s₀ s₁ s₂ g₀' g₁' g₂') dt -
      g (s₀ + dt) = taylorVelocity2 (g₀' - g s₀) (ddDeriv1 s₀ s₁ s₂ (g₀' - g s₀) (g₁' - g s₁)
        (g₂' - g s₂)) (ddDeriv2 s₀ s₁ s₂ (g₀' - g s₀) (g₁' - g s₁) (g₂' - g s₂)) dt +
      taylorVelocity2 (0 : E) (ddDeriv1 s₀ s₁ s₂ 0 (g s₁ - T₂ s₁) (g s₂ - T₂ s₂))
        (ddDeriv2 s₀ s₁ s₂ 0 (g s₁ - T₂ s₁) (g s₂ - T₂ s₂)) dt + (T₂ (s₀ + dt) - g (s₀ + dt)) by
      rw [← hT_ex, ← (by simp [T₂] : g s₀ - T₂ s₀ = 0)]; simp only [← taylorVelocity2_dd_sub]; abel]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith [norm_taylorVelocity2_dd_pert_le hr hh h10 h21 hdt hg0 hg1 hg2,
    norm_taylorVelocity2_dd_zero_le 1 (D := 2) hr hh h10 h21 h20 hdt (by positivity)
      (hT_bd h10p ⟨by linarith, by linarith⟩) (hT_bd h20p ⟨by linarith, hb⟩),
    show (2 ^ (1 + 1) + 2 * (1 + 2) * 2 ^ (1 + 1) / r) * (M₃ / 2) * h ^ (1 + 2) =
      (2 + 12 / r) * M₃ * h ^ 3 by ring]
/-- Sharp `C^4` perturbation and truncation bound for `taylorVelocity3` on quasi-uniform meshes. -/
theorem norm_taylorVelocity3_dd_sub_le {g : ℝ → E} {a b s₀ s₁ s₂ s₃ dt r h δ M₄ : ℝ}
    {g₀' g₁' g₂' g₃' : E} (hr : 0 < r) (hh : 0 < h) (ha : a ≤ s₀) (hb : s₃ ≤ b)
    (h10 : r * h ≤ s₁ - s₀) (h21 : r * h ≤ s₂ - s₁) (h32 : r * h ≤ s₃ - s₂)
    (h30 : s₃ - s₀ ≤ 3 * h) (hdt_mem : s₀ + dt ∈ Set.Icc a b) (hdt : |dt| ≤ h)
    (hg0 : ‖g₀' - g s₀‖ ≤ δ) (hg1 : ‖g₁' - g s₁‖ ≤ δ)
    (hg2 : ‖g₂' - g s₂‖ ≤ δ) (hg3 : ‖g₃' - g s₃‖ ≤ δ) (hg : ContDiffOn ℝ 4 g (Set.Icc a b))
    (hM₄ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 4 g (Set.Icc a b) t‖ ≤ M₄) :
    ‖taylorVelocity3 g₀' (ddDeriv1FourPt s₀ s₁ s₂ s₃ g₀' g₁' g₂' g₃')
        (ddDeriv2FourPt s₀ s₁ s₂ s₃ g₀' g₁' g₂' g₃')
        (ddDeriv3FourPt s₀ s₁ s₂ s₃ g₀' g₁' g₂' g₃') dt - g (s₀ + dt)‖ ≤
      (1 + 6 / r + 2 / r ^ 2 + 22 / r ^ 3) * δ +
        (14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3) * M₄ * h ^ 4 := by
  have hdp := mul_pos hr hh; have h10p := lt_of_lt_of_le hdp h10
  have h21p := lt_of_lt_of_le hdp h21; have h32p := lt_of_lt_of_le hdp h32
  have h20p : 0 < s₂ - s₀ := by linarith
  have h31p : 0 < s₃ - s₁ := by linarith
  have h30p : 0 < s₃ - s₀ := by linarith
  have hs₀ : s₀ ∈ Set.Icc a b := ⟨ha, by linarith⟩
  have hδ := (norm_nonneg _).trans hg0; have hM₄_nn := (norm_nonneg _).trans (hM₄ s₀ hs₀)
  let P₃ : E → E → E → E → E := fun u₀ u₁ u₂ u₃ ↦ taylorVelocity3 u₀
    (ddDeriv1FourPt s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃) (ddDeriv2FourPt s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃)
    (ddDeriv3FourPt s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃) dt
  let T₃ : ℝ → E := fun t ↦ taylorVelocity3 (g s₀) (derivWithin g (Set.Icc a b) s₀)
    (iteratedDerivWithin 2 g (Set.Icc a b) s₀) (iteratedDerivWithin 3 g (Set.Icc a b) s₀) (t - s₀)
  have hT_ex : P₃ (T₃ s₀) (T₃ s₁) (T₃ s₂) (T₃ s₃) = T₃ (s₀ + dt) :=
    taylorVelocity3_dd_exact h10p.ne' h21p.ne' h20p.ne' h32p.ne' h31p.ne' h30p.ne' _ _ _ _ dt
  have hT_bd : ∀ {u : ℝ}, 0 < u - s₀ → u ∈ Set.Icc a b → ‖g u - T₃ u‖ ≤ (M₄ / 6) * (u - s₀) ^ 4 :=
    fun {u} hu hm ↦ by simpa [T₃, abs_of_pos hu, add_sub_cancel] using
      norm_sub_taylorSum_three_le hg hs₀ (dt := u - s₀) (by simpa using hm) hM₄
  have hT1 := hT_bd h10p ⟨by linarith, by linarith⟩
  have hT2 := hT_bd h20p ⟨by linarith, by linarith⟩; have hT3 := hT_bd h30p ⟨by linarith, hb⟩
  have hTdt : ‖T₃ (s₀ + dt) - g (s₀ + dt)‖ ≤ (M₄ / 6) * h ^ 4 := by
    have hrem := norm_sub_taylorSum_three_le hg hs₀ hdt_mem hM₄; rw [norm_sub_rev] at hrem
    simpa [T₃] using hrem.trans (by gcongr)
  have hP₃ : ∀ {u₀ u₁ u₂ u₃ : E} {B₂ B₃ : ℝ},
      ‖taylorVelocity2 u₀ (ddDeriv1 s₀ s₁ s₂ u₀ u₁ u₂) (ddDeriv2 s₀ s₁ s₂ u₀ u₁ u₂) dt‖ ≤ B₂ →
      ‖dd3 s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃‖ ≤ B₃ → ‖P₃ u₀ u₁ u₂ u₃‖ ≤ B₂ + 16 * h ^ 3 * B₃ := by
    intro u₀ u₁ u₂ u₃ B₂ B₃ hB₂ hB₃
    have hfac : |dt * (dt - (s₁ - s₀)) * (dt - (s₂ - s₀))| ≤ 16 * h ^ 3 := by
      rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul hdt ((abs_sub _ _).trans
        (by rw [abs_of_pos h10p]; linarith) : |dt - (s₁ - s₀)| ≤ 4 * h) (abs_nonneg _) hh.le)
        ((abs_sub _ _).trans (by rw [abs_of_pos h20p]; linarith) : |dt - (s₂ - s₀)| ≤ 4 * h)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    dsimp only [P₃]; rw [taylorVelocity3_dd_eq_two_add_dd3]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add hB₂ (mul_le_mul hfac hB₃ (norm_nonneg _) (by positivity))
  have hdd3_bd : ∀ {u₀ u₁ u₂ u₃ : E} {A B : ℝ}, ‖dd2 s₁ s₂ s₃ u₁ u₂ u₃‖ ≤ A →
      ‖dd2 s₀ s₁ s₂ u₀ u₁ u₂‖ ≤ B → 0 ≤ A → 0 ≤ B →
      ‖dd3 s₀ s₁ s₂ s₃ u₀ u₁ u₂ u₃‖ ≤ (3 * (r * h))⁻¹ * (A + B) := fun hA hB _ _ ↦ by
    rw [dd3_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h30p]
    exact mul_le_mul ((inv_le_inv₀ h30p (by positivity)).mpr (by linarith))
      ((norm_sub_le _ _).trans (add_le_add hA hB)) (norm_nonneg _) (by positivity)
  have hpert3 : ‖P₃ (g₀' - g s₀) (g₁' - g s₁) (g₂' - g s₂) (g₃' - g s₃)‖ ≤
      (1 + 6 / r + 2 / r ^ 2 + 22 / r ^ 3) * δ := by
    have h3 : ‖dd3 s₀ s₁ s₂ s₃ (g₀' - g s₀) (g₁' - g s₁) (g₂' - g s₂) (g₃' - g s₃)‖ ≤
        4 / (3 * (r * h) ^ 3) * δ :=
      (hdd3_bd (norm_dd2_le_of_step hdp h21 h32 hg1 hg2 hg3)
        (norm_dd2_le_of_step hdp h10 h21 hg0 hg1 hg2) (by positivity) (by positivity)).trans_eq
        (by field_simp [hr.ne', hh.ne']; ring)
    have h1 := hP₃ (norm_taylorVelocity2_dd_pert_le hr hh h10 h21 hdt hg0 hg1 hg2) h3
    have : (64 / 3 : ℝ) / r ^ 3 * δ ≤ (22 / r ^ 3) * δ := by gcongr; norm_num
    linarith [show 16 * h ^ 3 * (4 / (3 * (r * h) ^ 3) * δ) = (64 / 3) / r ^ 3 * δ by
      field_simp [hr.ne', hh.ne']; ring]
  have htrunc3 : ‖P₃ 0 (g s₁ - T₃ s₁) (g s₂ - T₃ s₂) (g s₃ - T₃ s₃)‖ ≤
      (9 / 2 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3) * M₄ * h ^ 4 := by
    have hpow : ∀ {d : ℝ}, 0 ≤ d → d ≤ 3 * h → (M₄ / 6) * d ^ 4 ≤ (27 / 2) * M₄ * h ^ 4 :=
      fun hd hdle ↦ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdle 4)
        (by positivity)).trans_eq (by ring)
    have ha' := (norm_dd2_zero_le 2 (D := 3) hr hh h10 h21 (by linarith) (by positivity)
      hT1 hT2).trans_eq (by ring : 2 * 3 ^ (2 + 1) / r * (M₄ / 6) * h ^ 2 = 9 / r * M₄ * h ^ 2)
    have hb2 := (norm_dd2_le_of_step hdp h21 h32 (hT1.trans (hpow h10p.le (by linarith)))
      (hT2.trans (hpow h20p.le (by linarith))) (hT3.trans (hpow h30p.le h30))).trans_eq
      (by field_simp [hr.ne', hh.ne'] :
        2 / (r * h) ^ 2 * (27 / 2 * M₄ * h ^ 4) = 27 / r ^ 2 * M₄ * h ^ 2)
    have h3t : ‖dd3 s₀ s₁ s₂ s₃ 0 (g s₁ - T₃ s₁) (g s₂ - T₃ s₂) (g s₃ - T₃ s₃)‖ ≤
        (3 / r ^ 2 + 9 / r ^ 3) * M₄ * h :=
      (hdd3_bd hb2 ha' (by positivity) (by positivity)).trans_eq
        (by field_simp [hr.ne', hh.ne']; ring)
    exact (hP₃ (norm_taylorVelocity2_dd_zero_le 2 (D := 3) hr hh h10 h21 (by linarith) hdt
      (by positivity) hT1 hT2) h3t).trans_eq (by norm_num; ring)
  change ‖P₃ g₀' g₁' g₂' g₃' - g (s₀ + dt)‖ ≤ _; rw [show P₃ g₀' g₁' g₂' g₃' - g (s₀ + dt) =
      P₃ (g₀' - g s₀) (g₁' - g s₁) (g₂' - g s₂) (g₃' - g s₃) +
      P₃ 0 (g s₁ - T₃ s₁) (g s₂ - T₃ s₂) (g s₃ - T₃ s₃) + (T₃ (s₀ + dt) - g (s₀ + dt)) by
      dsimp only [P₃]; rw [← hT_ex, ← (by simp [T₃] : g s₀ - T₃ s₀ = 0)]
      simp only [← taylorVelocity3_dd_sub]; abel]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith [show (14 / 3 : ℝ) * M₄ * h ^ 4 = (9 / 2 + 1 / 6) * M₄ * h ^ 4 by ring]
end DDBounds

/-! ### Start-Up Phase (`Alg 1`) and Errata 4a, 4b, 4d, 5a -/
section StartUpAlg
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Literal `v1` start-up half-step (`v1` `alg:preprocessing`), referencing `xHalf` on the RHS. -/
noncomputable def literalAlg1HalfStep (v : ℝ → E → E) (tM hM : ℝ) (xM xHalf : E) : E :=
  xHalf - ((1 / 2 : ℝ) * hM) • v tM xM
/-- Definitional unfolding of `literalAlg1HalfStep`. -/
lemma literalAlg1HalfStep_def (v : ℝ → E → E) (tM hM : ℝ) (xM xHalf : E) :
    literalAlg1HalfStep v tM hM xM xHalf = xHalf - ((1 / 2 : ℝ) * hM) • v tM xM := by rfl
/-- **Erratum 4a Disproof (`v1` `alg:preprocessing`)**: for `hM ≠ 0` and `v tM xM ≠ 0`,
`xHalf = literalAlg1HalfStep v tM hM xM xHalf` admits no solution. -/
theorem not_literalAlg1HalfStep_consistent (v : ℝ → E → E) {tM hM : ℝ} {xM : E}
    (hh : hM ≠ 0) (hv : v tM xM ≠ 0) :
    ¬ ∃ xHalf : E, xHalf = literalAlg1HalfStep v tM hM xM xHalf := by
  rintro ⟨xHalf, hx⟩
  rw [literalAlg1HalfStep_def, eq_sub_iff_add_eq, add_eq_left, smul_eq_zero] at hx
  exact hx.elim (mul_ne_zero (by norm_num) hh) hv
/-- Repaired `v1` half-step Euler approximation `x_{M - 1/2}` (`v1` `alg:preprocessing`). -/
noncomputable def startUpHalfStep (v : ℝ → E → E) (tM hM : ℝ) (xM : E) : E :=
  xM - ((1 / 2 : ℝ) * hM) • v tM xM
/-- Evaluation formula for `startUpHalfStep`. -/
@[simp, grind =] lemma startUpHalfStep_apply (v : ℝ → E → E) (tM hM : ℝ) (xM : E) :
    startUpHalfStep v tM hM xM = xM - ((1 / 2 : ℝ) * hM) • v tM xM := by rfl
/-- Repaired `v1` first full step `x_{M - 1}` (`v1` `alg:preprocessing`). -/
noncomputable def startUpStep1 (v : ℝ → E → E) (tM hM : ℝ) (xM : E) : E :=
  let xHalf := startUpHalfStep v tM hM xM
  xHalf - ((3 / 4 : ℝ) * hM) • v (tM - (1 / 2 : ℝ) * hM) xHalf + ((1 / 4 : ℝ) * hM) • v tM xM
/-- Evaluation formula for `startUpStep1`. -/
@[simp, grind =] lemma startUpStep1_apply (v : ℝ → E → E) (tM hM : ℝ) (xM : E) :
    startUpStep1 v tM hM xM = startUpHalfStep v tM hM xM -
      ((3 / 4 : ℝ) * hM) • v (tM - (1 / 2 : ℝ) * hM) (startUpHalfStep v tM hM xM) +
      ((1 / 4 : ℝ) * hM) • v tM xM := by rfl
/-- Variable-step two-step Adams--Bashforth backward update (`iclr2026_conference.tex:986`). -/
noncomputable def ab2VarStep (v : ℝ → E → E) (t_prev t_curr h_prev h_curr : ℝ)
    (x_prev x_curr : E) : E :=
  x_curr - (h_curr ^ 2 / (2 * h_prev) + h_curr) • v t_curr x_curr +
    (h_curr ^ 2 / (2 * h_prev)) • v t_prev x_prev
/-- Evaluation formula for `ab2VarStep`. -/
@[simp, grind =] lemma ab2VarStep_apply (v : ℝ → E → E) (t_prev t_curr h_prev h_curr : ℝ)
    (x_prev x_curr : E) : ab2VarStep v t_prev t_curr h_prev h_curr x_prev x_curr =
      x_curr - (h_curr ^ 2 / (2 * h_prev) + h_curr) • v t_curr x_curr +
        (h_curr ^ 2 / (2 * h_prev)) • v t_prev x_prev := by rfl
/-- `startUpStep1` equals `ab2VarStep` from `(tM, xM)` and `(tM - hM / 2, xHalf)` (`hM ≠ 0`). -/
lemma startUpStep1_eq_ab2VarStep (v : ℝ → E → E) (tM : ℝ) {hM : ℝ} (hh : hM ≠ 0) (xM : E) :
    startUpStep1 v tM hM xM = ab2VarStep v tM (tM - (1 / 2 : ℝ) * hM)
      ((1 / 2 : ℝ) * hM) ((1 / 2 : ℝ) * hM) xM (startUpHalfStep v tM hM xM) := by
  rw [startUpStep1_apply, ab2VarStep_apply, show ((1 / 2 : ℝ) * hM) ^ 2 / (2 * ((1 / 2 : ℝ) * hM)) =
      (1 / 4 : ℝ) * hM by field_simp [hh]; ring,
    show (1 / 4 : ℝ) * hM + (1 / 2 : ℝ) * hM = (3 / 4 : ℝ) * hM by ring]
/-- Repaired `v1` half-step start-up trajectory (`v1` `alg:preprocessing`). -/
noncomputable def startUpTraj (v : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E) (i : ℕ) : E :=
  if M ≤ i then xM
  else if i = M - 1 then startUpStep1 v (grid M) (grid M - grid (M - 1)) xM
  else ab2VarStep v (grid (i + 2)) (grid (i + 1)) (grid (i + 2) - grid (i + 1))
    (grid (i + 1) - grid i) (startUpTraj v grid M xM (i + 2)) (startUpTraj v grid M xM (i + 1))
termination_by M - i
decreasing_by all_goals omega
/-- Unfolding `startUpTraj` for `M ≤ i`. -/
@[simp, grind =] lemma startUpTraj_of_le (v : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E)
    {i : ℕ} (hi : M ≤ i) : startUpTraj v grid M xM i = xM := by unfold startUpTraj; simp [hi]
/-- Unfolding `startUpTraj` at index `M - 1` (`1 ≤ M`). -/
lemma startUpTraj_M_sub_one (v : ℝ → E → E) (grid : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (xM : E) :
    startUpTraj v grid M xM (M - 1) = startUpStep1 v (grid M) (grid M - grid (M - 1)) xM := by
  conv_lhs => unfold startUpTraj; rw [ite_eq_right (by omega), ite_eq_left rfl]
/-- Unfolding `startUpTraj` at step `i` with `i + 2 ≤ M`. -/
lemma startUpTraj_step (v : ℝ → E → E) (grid : ℕ → ℝ) {M i : ℕ} (hi : i + 2 ≤ M) (xM : E) :
    startUpTraj v grid M xM i = ab2VarStep v (grid (i + 2)) (grid (i + 1))
      (grid (i + 2) - grid (i + 1)) (grid (i + 1) - grid i)
      (startUpTraj v grid M xM (i + 2)) (startUpTraj v grid M xM (i + 1)) := by
  conv_lhs => unfold startUpTraj; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
/-- Single full backward Euler start-up step `xM - hM • v tM xM` (`v2` Algorithms 1–2). -/
noncomputable def startUpEulerStep (v : ℝ → E → E) (tM hM : ℝ) (xM : E) : E :=
  xM - hM • v tM xM
@[simp, grind =] lemma startUpEulerStep_apply (v : ℝ → E → E) (tM hM : ℝ) (xM : E) :
    startUpEulerStep v tM hM xM = xM - hM • v tM xM := by rfl
/-- `v2` Algorithms 1–2 start-up trajectory: one full Euler step at `M - 1`, then `ab2VarStep`. -/
noncomputable def startUpEulerTraj (v : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E) (i : ℕ) : E :=
  if M ≤ i then xM
  else if i = M - 1 then startUpEulerStep v (grid M) (grid M - grid (M - 1)) xM
  else ab2VarStep v (grid (i + 2)) (grid (i + 1)) (grid (i + 2) - grid (i + 1))
    (grid (i + 1) - grid i) (startUpEulerTraj v grid M xM (i + 2))
    (startUpEulerTraj v grid M xM (i + 1))
termination_by M - i
decreasing_by all_goals omega
@[simp, grind =] lemma startUpEulerTraj_of_le (v : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E)
    {i : ℕ} (hi : M ≤ i) : startUpEulerTraj v grid M xM i = xM := by
  unfold startUpEulerTraj; simp [hi]
lemma startUpEulerTraj_M_sub_one (v : ℝ → E → E) (grid : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (xM : E) :
    startUpEulerTraj v grid M xM (M - 1) =
      startUpEulerStep v (grid M) (grid M - grid (M - 1)) xM := by
  conv_lhs => unfold startUpEulerTraj; rw [ite_eq_right (by omega), ite_eq_left rfl]
lemma startUpEulerTraj_step (v : ℝ → E → E) (grid : ℕ → ℝ) {M i : ℕ} (hi : i + 2 ≤ M) (xM : E) :
    startUpEulerTraj v grid M xM i = ab2VarStep v (grid (i + 2)) (grid (i + 1))
      (grid (i + 2) - grid (i + 1)) (grid (i + 1) - grid i)
      (startUpEulerTraj v grid M xM (i + 2)) (startUpEulerTraj v grid M xM (i + 1)) := by
  conv_lhs => unfold startUpEulerTraj; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
end StartUpAlg

section StartUpBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- `C^3` local truncation and perturbation bound for `ab2VarStep` along an ODE solution `x`. -/
theorem norm_ab2VarStep_sub_sol_le {v : ℝ → E → E} {x : ℝ → E}
    {a b t_prev t_curr h_prev h_curr r h δ_prev δ_curr K M₃ : ℝ} {x_prev x_curr : E}
    (hr : 0 < r) (hh : 0 < h) (ha : a ≤ t_curr - h_curr) (hb : t_prev ≤ b)
    (htprev : t_prev = t_curr + h_prev) (hp_lo : r * h ≤ h_prev) (hp_hi : h_prev ≤ h)
    (hc_nn : 0 ≤ h_curr) (hc_hi : h_curr ≤ h) (hK : 0 ≤ K)
    (hv : ∀ t ∈ Set.Icc a b, ∀ u₁ u₂ : E, ‖v t u₁ - v t u₂‖ ≤ K * ‖u₁ - u₂‖)
    (hx_cd : ContDiffOn ℝ 3 x (Set.Icc a b))
    (hx_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (v t (x t)) (Set.Icc a b) t)
    (hM₃ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 x (Set.Icc a b) t‖ ≤ M₃)
    (hxp : ‖x_prev - x t_prev‖ ≤ δ_prev) (hxc : ‖x_curr - x t_curr‖ ≤ δ_curr) :
    ‖ab2VarStep v t_prev t_curr h_prev h_curr x_prev x_curr - x (t_curr - h_curr)‖ ≤
      (1 + (1 / (2 * r) + 1) * K * h) * δ_curr + (1 / (2 * r)) * K * h * δ_prev + M₃ * h ^ 3 := by
  have hp_pos := lt_of_lt_of_le (mul_pos hr hh) hp_lo; have hab : a < b := by linarith
  have htc : t_curr ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have htp : t_prev ∈ Set.Icc a b := ⟨by linarith, hb⟩
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ t_curr htc)
  have hdv : ∀ t ∈ Set.Icc a b, derivWithin x (Set.Icc a b) t = v t (x t) := fun t ht ↦
    (hx_ode t ht).derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht)
  have hrem_x := norm_sub_taylorSum_two_le hx_cd htc (dt := -h_curr) ⟨by linarith, by linarith⟩ hM₃
  rw [hdv t_curr htc, ← sub_eq_add_neg, neg_smul, ← sub_eq_add_neg, neg_sq, abs_neg,
    abs_of_nonneg hc_nn] at hrem_x
  have hrem_v := norm_sub_taylorSum_one_le (hx_cd.derivWithin (uniqueDiffOn_Icc hab) (by norm_num))
    htc (dt := h_prev) (by simpa [← htprev] using htp) fun t ht ↦ by
      rw [← iteratedDerivWithin_succ']; exact hM₃ t ht
  rw [← htprev, hdv t_prev htp, hdv t_curr htc, ← iteratedDerivWithin_one,
    ← iteratedDerivWithin_succ', abs_of_pos hp_pos] at hrem_v
  set c : ℝ := h_curr ^ 2 / (2 * h_prev); have hc_nn' : 0 ≤ c := by positivity
  have hc_le : c ≤ (1 / (2 * r)) * h :=
    (show c ≤ h ^ 2 / (2 * (r * h)) by dsimp [c]; gcongr).trans_eq (by field_simp [hr.ne', hh.ne'])
  set sExact := ab2VarStep v t_prev t_curr h_prev h_curr (x t_prev) (x t_curr)
  have htr_bd : ‖sExact - x (t_curr - h_curr)‖ ≤ M₃ * h ^ 3 := by
    rw [show sExact - x (t_curr - h_curr) = -(x (t_curr - h_curr) - (x t_curr - h_curr •
        v t_curr (x t_curr) + (h_curr ^ 2 / 2) • iteratedDerivWithin 2 x (Set.Icc a b) t_curr)) +
        c • (v t_prev (x t_prev) - (v t_curr (x t_curr) +
        h_prev • iteratedDerivWithin 2 x (Set.Icc a b) t_curr)) by
      dsimp only [sExact]; rw [ab2VarStep_apply, smul_sub, smul_add, smul_smul,
        show c * h_prev = h_curr ^ 2 / 2 by simp only [c]; field_simp [hp_pos.ne']]; module]
    refine (norm_add_le _ _).trans ?_; rw [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc_nn']
    have hcm : c * (M₃ * h_prev ^ 2) ≤ (M₃ / 2) * h ^ 3 := (show c * (M₃ * h_prev ^ 2) =
        (M₃ / 2) * h_curr ^ 2 * h_prev by simp only [c]; field_simp [hp_pos.ne']).trans_le
      ((by gcongr : (M₃ / 2) * h_curr ^ 2 * h_prev ≤ (M₃ / 2) * h ^ 2 * h).trans_eq (by ring))
    linarith [show M₃ / 2 * h_curr ^ 3 ≤ M₃ / 2 * h ^ 3 by gcongr,
      mul_le_mul_of_nonneg_left hrem_v hc_nn']
  have hpt_bd : ‖ab2VarStep v t_prev t_curr h_prev h_curr x_prev x_curr - sExact‖ ≤
      (1 + (1 / (2 * r) + 1) * K * h) * δ_curr + (1 / (2 * r)) * K * h * δ_prev := by
    rw [show ab2VarStep v t_prev t_curr h_prev h_curr x_prev x_curr - sExact = (x_curr - x t_curr) -
        (c + h_curr) • (v t_curr x_curr - v t_curr (x t_curr)) +
        c • (v t_prev x_prev - v t_prev (x t_prev)) by
      dsimp only [sExact]; rw [ab2VarStep_apply, ab2VarStep_apply]; module]
    refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg hc_nn']
    linarith [mul_le_mul (by linarith : c + h_curr ≤ (1 / (2 * r) + 1) * h)
        ((hv t_curr htc x_curr (x t_curr)).trans (mul_le_mul_of_nonneg_left hxc hK))
        (norm_nonneg _) (by positivity), mul_le_mul hc_le ((hv t_prev htp x_prev (x t_prev)).trans
        (mul_le_mul_of_nonneg_left hxp hK)) (norm_nonneg _) (by positivity)]
  rw [← sub_add_sub_cancel _ sExact _]; exact (norm_add_le _ _).trans (add_le_add hpt_bd htr_bd)
/-- `O(h^2)` accuracy bound for `startUpStep1` along a `C^3` ODE solution on `[a, b]` (`h ≤ 1`). -/
theorem norm_startUpStep1_sub_sol_le {v : ℝ → E → E} {x : ℝ → E} {a b tM hM h K M₂ M₃ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hhM_pos : 0 < hM) (hhM_le : hM ≤ h)
    (ha : a ≤ tM - hM) (hb : tM ≤ b) (hK : 0 ≤ K)
    (hv : ∀ t ∈ Set.Icc a b, ∀ u₁ u₂ : E, ‖v t u₁ - v t u₂‖ ≤ K * ‖u₁ - u₂‖)
    (hx_cd : ContDiffOn ℝ 3 x (Set.Icc a b))
    (hx_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (v t (x t)) (Set.Icc a b) t)
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 x (Set.Icc a b) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 x (Set.Icc a b) t‖ ≤ M₃) :
    ‖startUpStep1 v tM hM (x tM) - x (tM - hM)‖ ≤
      ((1 + (3 / 4 : ℝ) * K) * (M₂ / 4) + M₃ / 8) * h ^ 2 := by
  have hab : a < b := by linarith
  have htM : tM ∈ Set.Icc a b := ⟨by linarith, hb⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ tM htM)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ tM htM)
  have hdv := (hx_ode tM htM).derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt htM)
  have hhalf : ‖startUpHalfStep v tM hM (x tM) - x (tM - (1 / 2 : ℝ) * hM)‖ ≤ (M₂ / 4) * h ^ 2 := by
    have hr := norm_sub_taylorSum_one_le (hx_cd.of_le (by norm_num)) htM
      (dt := -((1 / 2 : ℝ) * hM)) ⟨by linarith, by linarith⟩ hM₂
    rw [norm_sub_rev, hdv, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, abs_neg,
      abs_of_pos (by positivity)] at hr
    exact hr.trans ((by gcongr : M₂ * (1 / 2 * hM) ^ 2 ≤ M₂ * (1 / 2 * h) ^ 2).trans_eq (by ring))
  rw [startUpStep1_eq_ab2VarStep v tM hhM_pos.ne']
  have hab2 := norm_ab2VarStep_sub_sol_le (v := v) (x := x) (a := a) (b := b) (t_prev := tM)
    (t_curr := tM - (1 / 2 : ℝ) * hM) (h_prev := (1 / 2 : ℝ) * hM) (h_curr := (1 / 2 : ℝ) * hM)
    (r := 1) (h := (1 / 2 : ℝ) * hM) (δ_prev := 0) (δ_curr := (M₂ / 4) * h ^ 2)
    (x_prev := x tM) (x_curr := startUpHalfStep v tM hM (x tM)) one_pos (by positivity)
    (by linarith) hb (by ring) (by linarith) le_rfl (by positivity) le_rfl hK hv hx_cd hx_ode
    hM₃ (by simp) hhalf
  rw [show tM - (1 / 2 : ℝ) * hM - (1 / 2 : ℝ) * hM = tM - hM by ring] at hab2
  have hhM1 : hM ≤ 1 := hhM_le.trans hh1; have : hM * hM ^ 2 ≤ h ^ 2 := by nlinarith
  have : (1 / (2 * (1 : ℝ)) + 1) * K * ((1 / 2 : ℝ) * hM) ≤ (3 / 4 : ℝ) * K := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right (by linarith :
    1 + (1 / (2 * (1 : ℝ)) + 1) * K * ((1 / 2 : ℝ) * hM) ≤ 1 + (3 / 4 : ℝ) * K)
    (by positivity : 0 ≤ M₂ / 4 * h ^ 2),
    show M₃ * ((1 / 2 : ℝ) * hM) ^ 3 = (M₃ / 8) * (hM * hM ^ 2) by ring]
/-- `O(h ^ 2)` accuracy of `startUpTraj` at indices `M - k` (`k ≤ 3`, `k ≤ M`) on `[a, b]`. -/
theorem norm_startUpTraj_sub_sol_le {v : ℝ → E → E} {x : ℝ → E} {grid : ℕ → ℝ} {M k : ℕ}
    {a b r h K M₂ M₃ : ℝ} (hk : k ≤ 3) (hkM : k ≤ M) (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1)
    (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h)
    (hK : 0 ≤ K) (hv : ∀ t ∈ Set.Icc a b, ∀ u₁ u₂ : E, ‖v t u₁ - v t u₂‖ ≤ K * ‖u₁ - u₂‖)
    (hx_cd : ContDiffOn ℝ 3 x (Set.Icc a b))
    (hx_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (v t (x t)) (Set.Icc a b) t)
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 x (Set.Icc a b) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 x (Set.Icc a b) t‖ ≤ M₃) :
    let c₁ := (1 + (3 / 4 : ℝ) * K) * (M₂ / 4) + M₃ / 8
    let c₂ := (1 + (1 / (2 * r) + 1) * K) * c₁ + M₃
    let c₃ := (1 + (1 / (2 * r) + 1) * K) * c₂ + (1 / (2 * r)) * K * c₁ + M₃
    ‖startUpTraj v grid M (x (grid M)) (M - k) - x (grid (M - k))‖ ≤ c₃ * h ^ 2 := by
  intro c₁ c₂ c₃
  have hmono : ∀ {i j : ℕ}, i ≤ j → j ≤ M → grid i ≤ grid j := fun {i j} hij hjM ↦ by
    induction hij with | refl => exact le_rfl | @step m _ ih =>
      linarith [ih (by omega), (hgrid m (by omega)).1, mul_pos hr hh]
  have hM_mem : grid M ∈ Set.Icc a b := ⟨ha.trans (hmono (Nat.zero_le M) le_rfl), hb⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ (grid M) hM_mem)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ (grid M) hM_mem)
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₁₂ : c₁ ≤ c₂ := by nlinarith [show 0 ≤ (1 / (2 * r) + 1) * K * c₁ by positivity]
  have hc₂₃ : c₂ ≤ c₃ := by nlinarith [show 0 ≤ (1 / (2 * r) + 1) * K * c₂ +
    (1 / (2 * r)) * K * c₁ by positivity]
  have hk1 : 1 ≤ M → ‖startUpTraj v grid M (x (grid M)) (M - 1) - x (grid (M - 1))‖ ≤
      c₁ * h ^ 2 := fun h1 ↦ by
    rw [startUpTraj_M_sub_one v grid h1]
    have hg := hgrid (M - 1) (by omega); rw [show M - 1 + 1 = M by omega] at hg
    simpa [sub_sub_cancel] using norm_startUpStep1_sub_sol_le hh hh1
      (lt_of_lt_of_le (mul_pos hr hh) hg.1) hg.2
      (by linarith [ha, hmono (Nat.zero_le (M - 1)) (by omega)]) hb hK hv hx_cd hx_ode hM₂ hM₃
  have hab2_step : ∀ {j : ℕ} {d₁ d₂ : ℝ}, j + 2 ≤ M → 0 ≤ d₁ → 0 ≤ d₂ →
      ‖startUpTraj v grid M (x (grid M)) (j + 2) - x (grid (j + 2))‖ ≤ d₂ * h ^ 2 →
      ‖startUpTraj v grid M (x (grid M)) (j + 1) - x (grid (j + 1))‖ ≤ d₁ * h ^ 2 →
      ‖startUpTraj v grid M (x (grid M)) j - x (grid j)‖ ≤
        ((1 + (1 / (2 * r) + 1) * K) * d₁ + (1 / (2 * r)) * K * d₂ + M₃) * h ^ 2 :=
    fun {j d₁ d₂} hj _ _ h2 h1 ↦ by
      rw [startUpTraj_step v grid hj]
      have g1 := hgrid (j + 1) (by omega); have g2 := hgrid j (by omega)
      have ha' : a ≤ grid j := by linarith [ha, hmono (Nat.zero_le j) (by omega)]
      have hab2 := norm_ab2VarStep_sub_sol_le hr hh (t_prev := grid (j + 2))
        (t_curr := grid (j + 1)) (h_prev := grid (j + 2) - grid (j + 1))
        (h_curr := grid (j + 1) - grid j) (by linarith) (hb.trans' (hmono hj le_rfl))
        (by ring) g1.1 g1.2 (lt_of_lt_of_le (mul_pos hr hh) g2.1).le g2.2 hK hv hx_cd
        hx_ode hM₃ h2 h1
      rw [sub_sub_cancel] at hab2; nlinarith [show 0 ≤ ((1 / (2 * r) + 1) * K * d₁ +
        (1 / (2 * r)) * K * d₂ + M₃) * h ^ 2 by positivity]
  have hk2 : 2 ≤ M → ‖startUpTraj v grid M (x (grid M)) (M - 2) - x (grid (M - 2))‖ ≤
      c₂ * h ^ 2 := fun h2 ↦ by
    have h1' := hk1 (by omega); rw [show M - 1 = M - 2 + 1 by omega] at h1'
    simpa [c₂] using hab2_step (j := M - 2) (d₁ := c₁) (d₂ := 0) (by omega) hc₁_nn le_rfl
      (by simp [show M - 2 + 2 = M by omega]) h1'
  interval_cases k
  · rw [Nat.sub_zero, startUpTraj_of_le _ _ _ _ le_rfl, sub_self, norm_zero]; positivity
  · exact (hk1 hkM).trans (mul_le_mul_of_nonneg_right (hc₁₂.trans hc₂₃) (by positivity))
  · exact (hk2 hkM).trans (mul_le_mul_of_nonneg_right hc₂₃ (by positivity))
  · have h1' := hk1 (by omega); have h2' := hk2 (by omega)
    rw [show M - 1 = M - 3 + 2 by omega] at h1'; rw [show M - 2 = M - 3 + 1 by omega] at h2'
    exact hab2_step (j := M - 3) (d₁ := c₂) (d₂ := c₁) (by omega) (hc₁_nn.trans hc₁₂) hc₁_nn h1' h2'
end StartUpBounds

/-- **Erratum 4b Disproof (`iclr2026_conference.tex:989,1014`)**: `Icc 0 (M - n - 1)` omits `M - n`
and hits `0` when `n < M`, whereas `Icc 1 (M - n)` includes `M - n` and excludes `0`. -/
theorem not_literalLoop_covers_M_sub_n {M n : ℕ} (hn : n < M) :
    (M - n) ∉ Finset.Icc 0 (M - n - 1) ∧ 0 ∈ Finset.Icc 0 (M - n - 1) ∧
      (M - n) ∈ Finset.Icc 1 (M - n) ∧ 0 ∉ Finset.Icc 1 (M - n) := by
  simp only [Finset.mem_Icc]; omega
/-- Literal `v1` Alg 5 stage 1 (`v1` `alg:stork_4_noise_step`), omitting the drift/scaling `F`. -/
noncomputable def literalAlg5Stage1 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ₁ h : ℝ) (eps₀ y₀ : E) : E := y₀ - (h * μ₁) • eps₀
/-- Definitional unfolding of `literalAlg5Stage1`. -/
lemma literalAlg5Stage1_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ₁ h : ℝ) (eps₀ y₀ : E) : literalAlg5Stage1 μ₁ h eps₀ y₀ = y₀ - (h * μ₁) • eps₀ := by rfl
/-- **Erratum 4d Disproof (`v1` `alg:stork_4_noise_step`)**: for `μ₁ ≠ 0`, `h ≠ 0`, and
`dmRhs f g σ eps₀ y₀ t₀ ≠ eps₀`, `literalAlg5Stage1` differs from the repaired `F`-stage. -/
theorem not_literalAlg5Stage1_eq_repaired {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g σ : ℝ → ℝ) (μ₁ h t₀ : ℝ) (eps₀ y₀ : E) (hμ : μ₁ ≠ 0) (hh : h ≠ 0)
    (hne : dmRhs f g σ eps₀ y₀ t₀ ≠ eps₀) :
    literalAlg5Stage1 μ₁ h eps₀ y₀ ≠ y₀ - (h * μ₁) • dmRhs f g σ eps₀ y₀ t₀ := by
  rw [literalAlg5Stage1_def]
  exact fun heq ↦ hne ((smul_right_inj (mul_ne_zero hh hμ)).mp (sub_right_inj.mp heq)).symm
/-- **Erratum 5a Disproof (`iclr2026_conference.tex:1054-1058`)**: `O(h)` Euler stage perturbations
give global error `M * h^2 = 1 / M` on `[0, 1]`, refuting `O(h^2)` global convergence. -/
theorem euler_linear_perturbation_order_one_global :
    (∀ (M : ℕ) (h : ℝ), (fun x : ℝ ↦ x + h * (0 + h))^[M] 0 = (M : ℝ) * h ^ 2) ∧
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → let h := (1 : ℝ) / (M : ℝ)
      |(fun x : ℝ ↦ x + h * (0 + h))^[M] 0 - 0| ≤ C * h ^ 2 := by
  have hiter : ∀ (M : ℕ) (h : ℝ), (fun x : ℝ ↦ x + h * (0 + h))^[M] 0 = (M : ℝ) * h ^ 2 :=
    fun M h ↦ by induction M with | zero => simp | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_add, Nat.cast_one]; ring
  refine ⟨hiter, ?_⟩; rintro ⟨C, -, hbd⟩; obtain ⟨M, hM⟩ := exists_nat_gt C
  have hb := hbd (M + 1) (by omega); dsimp only at hb; rw [hiter] at hb
  have hpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  rw [show ((M + 1 : ℕ) : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) ^ 2 - 0 = 1 / ((M + 1 : ℕ) : ℝ) by
    field_simp [hpos.ne']; ring, abs_of_pos (one_div_pos.mpr hpos)] at hb
  have hmul := (mul_le_mul_of_nonneg_right hb (sq_nonneg ((M + 1 : ℕ) : ℝ))).trans_eq
    (by field_simp [hpos.ne'])
  rw [show (1 / ((M + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ 2 = (M : ℝ) + 1 by
    field_simp [hpos.ne']; push_cast; ring] at hmul; linarith

/-! ### Taylor-Virtual-NFE Steps and Backward STORK Rollouts (Algorithms 2–5) -/
section TaylorStepOps
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- One-step update of an `s`-stage explicit Runge–Kutta tableau `T` using `v t₀ y₀` at stage `0`
and Taylor/virtual approximations `vApprox j` at stages `j ≥ 1`. -/
def ButcherTableau.taylorStepNonauto (T : ButcherTableau s) (v : ℝ → E → E)
    (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) : E :=
  y₀ + h • ∑ j : Fin s, T.weights j • (if j.1 = 0 then v t₀ y₀ else vApprox j)
/-- Definitional unfolding of `ButcherTableau.taylorStepNonauto`. -/
lemma ButcherTableau.taylorStepNonauto_def (T : ButcherTableau s) (v : ℝ → E → E)
    (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    ButcherTableau.taylorStepNonauto T v vApprox t₀ h y₀ =
      y₀ + h • ∑ j : Fin s, T.weights j • (if j.1 = 0 then v t₀ y₀ else vApprox j) := by rfl
/-- Evaluation formula for `ButcherTableau.taylorStepNonauto`. -/
@[simp, grind =] lemma ButcherTableau.taylorStepNonauto_apply (T : ButcherTableau s)
    (v : ℝ → E → E) (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    ButcherTableau.taylorStepNonauto T v vApprox t₀ h y₀ =
      y₀ + h • ∑ j : Fin s, T.weights j • (if j.1 = 0 then v t₀ y₀ else vApprox j) := by rfl
private lemma explicit_stage_zero_eq {T : ButcherTableau s} (hExp : T.IsExplicit)
    (hnc : T.IsNodeConsistent) (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) {j : Fin s} (hj : j.1 = 0) :
    T.nodes j = 0 ∧ T.explicitStagesNonauto v t₀ h y₀ j = y₀ := by
  refine ⟨?_, by rw [ButcherTableau.explicitStagesNonauto_apply]; simp [hj]⟩
  rw [(ButcherTableau.isNodeConsistent_iff.mp hnc) j]; exact Finset.sum_eq_zero fun k _ ↦
    (ButcherTableau.isExplicit_iff.mp hExp) j k (Fin.le_def.mpr (by omega))
/-- Explicit noise-DM Runge–Kutta stage recursion (`iclr2026_conference.tex:1044`): uses `ε y₀ t₀`
at stage `0` and `epsApprox j` at stages `j ≥ 1`, evaluating exact stage states inside `dmRhs`. -/
noncomputable def ButcherTableau.dmNoiseStagesNonauto (T : ButcherTableau s) (f g σ : ℝ → ℝ)
    (ε : E → ℝ → E) (epsApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) : Fin s → E
  | i => y₀ + h • ∑ j : Fin s, if j.1 < i.1 then T.matrix i j •
      dmRhs f g σ (if j.1 = 0 then ε y₀ t₀ else epsApprox j)
        (ButcherTableau.dmNoiseStagesNonauto T f g σ ε epsApprox t₀ h y₀ j)
        (t₀ + h * T.nodes j) else 0
termination_by i => i.1
/-- Componentwise evaluation of `ButcherTableau.dmNoiseStagesNonauto`. -/
@[grind =] lemma ButcherTableau.dmNoiseStagesNonauto_apply (T : ButcherTableau s) (f g σ : ℝ → ℝ)
    (ε : E → ℝ → E) (epsApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) (i : Fin s) :
    ButcherTableau.dmNoiseStagesNonauto T f g σ ε epsApprox t₀ h y₀ i = y₀ + h • ∑ j : Fin s,
      if j.1 < i.1 then T.matrix i j • dmRhs f g σ (if j.1 = 0 then ε y₀ t₀ else epsApprox j)
        (ButcherTableau.dmNoiseStagesNonauto T f g σ ε epsApprox t₀ h y₀ j)
        (t₀ + h * T.nodes j) else 0 := by
  conv_lhs => rw [ButcherTableau.dmNoiseStagesNonauto]
/-- Stage `0` of `ButcherTableau.dmNoiseStagesNonauto` equals `y₀`. -/
@[simp, grind =] lemma ButcherTableau.dmNoiseStagesNonauto_zero [NeZero s] (T : ButcherTableau s)
    (f g σ : ℝ → ℝ) (ε : E → ℝ → E) (epsApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    ButcherTableau.dmNoiseStagesNonauto T f g σ ε epsApprox t₀ h y₀ 0 = y₀ := by
  rw [ButcherTableau.dmNoiseStagesNonauto_apply]; simp
/-- Explicit noise-DM Runge–Kutta step (`iclr2026_conference.tex:1044`), pairing `epsApprox`
on stages `j ≥ 1` with `ButcherTableau.dmNoiseStagesNonauto` inside `dmRhs`. -/
noncomputable def ButcherTableau.dmNoiseStepNonauto (T : ButcherTableau s) (f g σ : ℝ → ℝ)
    (ε : E → ℝ → E) (epsApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) : E :=
  y₀ + h • ∑ j : Fin s, T.weights j • dmRhs f g σ (if j.1 = 0 then ε y₀ t₀ else epsApprox j)
    (ButcherTableau.dmNoiseStagesNonauto T f g σ ε epsApprox t₀ h y₀ j) (t₀ + h * T.nodes j)
/-- Evaluation formula for `ButcherTableau.dmNoiseStepNonauto`. -/
@[simp, grind =] lemma ButcherTableau.dmNoiseStepNonauto_apply (T : ButcherTableau s)
    (f g σ : ℝ → ℝ) (ε : E → ℝ → E) (epsApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox t₀ h y₀ = y₀ + h • ∑ j : Fin s,
      T.weights j • dmRhs f g σ (if j.1 = 0 then ε y₀ t₀ else epsApprox j)
        (ButcherTableau.dmNoiseStagesNonauto T f g σ ε epsApprox t₀ h y₀ j)
        (t₀ + h * T.nodes j) := by rfl
end TaylorStepOps

section TaylorStepBounds
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Stage-perturbation bound for `ButcherTableau.taylorStepNonauto` relative to
`T.explicitStepNonauto`: `δ` error on stages `j ≥ 1` gives step error `≤ |h| * weightNorm * δ`. -/
theorem ButcherTableau.norm_taylorStepNonauto_sub_explicitStepNonauto_le {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent) {v : ℝ → E → E} {vApprox : Fin s → E}
    {t₀ h δ : ℝ} {y₀ : E} (hδ : 0 ≤ δ) (hvApprox : ∀ j : Fin s, 0 < j.1 →
      ‖vApprox j - v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h y₀ j)‖ ≤ δ) :
    ‖ButcherTableau.taylorStepNonauto T v vApprox t₀ h y₀ -
        T.explicitStepNonauto v t₀ h y₀‖ ≤ |h| * T.weightNorm * δ := by
  let d : Fin s → E := fun j ↦ (if j.1 = 0 then v t₀ y₀ else vApprox j) -
    v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h y₀ j)
  rw [show ButcherTableau.taylorStepNonauto T v vApprox t₀ h y₀ -
      T.explicitStepNonauto v t₀ h y₀ = h • ∑ j : Fin s, T.weights j • d j by
    rw [ButcherTableau.taylorStepNonauto_apply, ButcherTableau.explicitStepNonauto_eq_add_smul,
      add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (h • ·) (Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm),
    norm_smul, Real.norm_eq_abs]
  have hsum : (∑ j : Fin s, ‖T.weights j • d j‖) ≤ T.weightNorm * δ :=
    (Finset.sum_le_sum (g := fun j ↦ |T.weights j| * δ) fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hj : j.1 = 0
      · obtain ⟨hnd, hst⟩ := explicit_stage_zero_eq hExp hnc v t₀ h y₀ hj
        simpa [d, hj, hnd, hst] using hδ
      · simpa [d, ite_eq_right hj] using hvApprox j (Nat.pos_of_ne_zero hj)).trans_eq
      (by rw [← Finset.sum_mul, ← ButcherTableau.weightNorm_def])
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum) (abs_nonneg _)).trans_eq (by ring)
/-- Stage-amplified perturbation bound for `ButcherTableau.dmNoiseStepNonauto` relative to
`T.explicitStepNonauto (fun t x ↦ dmDrift f g σ ε x t) t₀ h y₀`. -/
theorem ButcherTableau.norm_dmNoiseStepNonauto_sub_explicitStepNonauto_le {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent) {f g σ : ℝ → ℝ} {ε : E → ℝ → E}
    {epsApprox : Fin s → E} {t₀ h h₀ Bf Bσ δ : ℝ} {y₀ : E} (hh : |h| ≤ h₀) (hBf : 0 ≤ Bf)
    (hBσ : 0 ≤ Bσ) (hδ : 0 ≤ δ) (hf_bd : ∀ j : Fin s, |f (t₀ + h * T.nodes j)| ≤ Bf)
    (hgσ_bd : ∀ j : Fin s, |g (t₀ + h * T.nodes j) ^ 2 / (2 * σ (t₀ + h * T.nodes j))| ≤ Bσ)
    (heps : ∀ j : Fin s, 0 < j.1 →
      ‖epsApprox j - ε (T.explicitStagesNonauto (fun t x ↦ dmDrift f g σ ε x t) t₀ h y₀ j)
        (t₀ + h * T.nodes j)‖ ≤ δ) :
    ‖ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox t₀ h y₀ -
        T.explicitStepNonauto (fun t x ↦ dmDrift f g σ ε x t) t₀ h y₀‖ ≤
      (T.weightNorm * Bσ * (1 + h₀ * T.rowSumNorm * Bf) ^ s) * |h| * δ := by
  let v := fun t (x : E) ↦ dmDrift f g σ ε x t; let Ys := T.explicitStagesNonauto v t₀ h y₀
  let Y := ButcherTableau.dmNoiseStagesNonauto T f g σ ε epsApprox t₀ h y₀
  let epsS : Fin s → E := fun j ↦ if j.1 = 0 then ε y₀ t₀ else epsApprox j
  let d : Fin s → E := fun j ↦
    dmRhs f g σ (epsS j) (Y j) (t₀ + h * T.nodes j) - v (t₀ + h * T.nodes j) (Ys j)
  let M : ℝ := 1 + h₀ * T.rowSumNorm * Bf; have hh₀ : 0 ≤ h₀ := (abs_nonneg h).trans hh
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (mul_nonneg (mul_nonneg hh₀ T.rowSumNorm_nonneg) hBf)
  have heps_all : ∀ j : Fin s, ‖epsS j - ε (Ys j) (t₀ + h * T.nodes j)‖ ≤ δ := fun j ↦ by
    by_cases hj : j.1 = 0
    · obtain ⟨hnd, hst⟩ := explicit_stage_zero_eq hExp hnc v t₀ h y₀ hj; dsimp only [epsS, Ys]
      rw [ite_eq_left hj, hnd, hst, mul_zero, add_zero, sub_self, norm_zero]; exact hδ
    · rw [show epsS j = epsApprox j from ite_eq_right hj]; exact heps j (Nat.pos_of_ne_zero hj)
  have hrhs : ∀ j : Fin s, ‖d j‖ ≤ Bf * ‖Y j - Ys j‖ + Bσ * δ := fun j ↦ by
    rw [show d j = f (t₀ + h * T.nodes j) • (Y j - Ys j) + (g (t₀ + h * T.nodes j) ^ 2 /
        (2 * σ (t₀ + h * T.nodes j))) • (epsS j - ε (Ys j) (t₀ + h * T.nodes j)) by
      dsimp only [d, v]; rw [dmRhs_apply, dmDrift_apply]; module]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul (hf_bd j) le_rfl (norm_nonneg _) hBf)
      (mul_le_mul (hgσ_bd j) (heps_all j) (norm_nonneg _) hBσ)
  have hind : ∀ k : ℕ, ∀ i : Fin s, i.1 ≤ k → Bf * ‖Y i - Ys i‖ + Bσ * δ ≤ M ^ i.1 * (Bσ * δ) := by
    intro k; induction k with
    | zero => intro i hi; simp [Y, Ys, Nat.le_zero.mp hi,
        ButcherTableau.dmNoiseStagesNonauto_apply, ButcherTableau.explicitStagesNonauto_apply]
    | succ m ih =>
      intro i hi; rcases eq_or_lt_of_le hi with him | him
      · have hsum_le : ‖Y i - Ys i‖ ≤ h₀ * T.rowSumNorm * (M ^ m * (Bσ * δ)) := by
          rw [show Y i - Ys i = h • ∑ j : Fin s, if j.1 < i.1 then T.matrix i j • d j else 0 by
            dsimp only [Y, Ys]; rw [ButcherTableau.dmNoiseStagesNonauto_apply,
              ButcherTableau.explicitStagesNonauto_apply, add_sub_add_left_eq_sub, ← smul_sub,
              ← Finset.sum_sub_distrib]
            refine congrArg (h • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            by_cases hj : j.1 < i.1; · simp only [hj, ↓reduceIte]; rw [← smul_sub]
            · simp [hj]]
          rw [norm_smul, Real.norm_eq_abs]
          have hsum_d : (∑ j : Fin s, ‖if j.1 < i.1 then T.matrix i j • d j else 0‖) ≤
              T.rowSumNorm * (M ^ m * (Bσ * δ)) :=
            (Finset.sum_le_sum (g := fun j ↦ |T.matrix i j| * (M ^ m * (Bσ * δ))) fun j _ ↦ by
              by_cases hj : j.1 < i.1
              · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
                  ((hrhs j).trans ((ih j (by omega)).trans (mul_le_mul_of_nonneg_right
                    (pow_le_pow_right₀ hM1 (by omega)) (mul_nonneg hBσ hδ)))) (abs_nonneg _)
              · rw [ite_eq_right hj, norm_zero]; positivity).trans <| by
                rw [← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i) (by positivity)
          exact (mul_le_mul hh ((norm_sum_le _ _).trans hsum_d) (norm_nonneg _) hh₀).trans_eq
            (by ring)
        exact (add_le_add (mul_le_mul_of_nonneg_left hsum_le hBf) (le_mul_of_one_le_left
          (mul_nonneg hBσ hδ) (one_le_pow₀ hM1 : 1 ≤ M ^ m))).trans_eq
          (by rw [him]; dsimp only [M]; rw [pow_succ']; ring)
      · exact ih i (Nat.lt_succ_iff.mp him)
  rw [show ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox t₀ h y₀ -
      T.explicitStepNonauto v t₀ h y₀ = h • ∑ j : Fin s, T.weights j • d j by
    rw [ButcherTableau.dmNoiseStepNonauto_apply, ButcherTableau.explicitStepNonauto_eq_add_smul,
      add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (h • ·) (Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm)]
  rw [norm_smul, Real.norm_eq_abs]
  have hsum_w : (∑ j : Fin s, ‖T.weights j • d j‖) ≤ T.weightNorm * (M ^ s * (Bσ * δ)) :=
    (Finset.sum_le_sum (g := fun j ↦ |T.weights j| * (M ^ s * (Bσ * δ))) fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((hrhs j).trans
        ((hind j.1 j le_rfl).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 j.2.le)
          (mul_nonneg hBσ hδ)))) (abs_nonneg _)).trans_eq
      (by rw [← Finset.sum_mul, ← ButcherTableau.weightNorm_def])
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum_w)
    (abs_nonneg _)).trans_eq (by ring)
end TaylorStepBounds

/-! ### Stage-by-Stage Equivalence for STORK-2 and Repaired STORK-4 -/
section TaylorStageEquiv
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Three-term RKG2 stage recursion (`iclr2026_conference.tex:990-994`, Alg. 1) using `v t₀ y₀`
at stage `0` and virtual/Taylor evaluations `vApprox` at stages `j ≥ 1`. -/
noncomputable def rkg2TaylorStages (s : ℕ) (v : ℝ → E → E) (vApprox : Fin s → E)
    (t₀ h : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | 1 => y₀ + (h * rkg2MuTilde s 1) • v t₀ y₀
  | j + 2 => rkg2Mu (j + 2) • rkg2TaylorStages s v vApprox t₀ h y₀ (j + 1) +
      rkg2Nu (j + 2) • rkg2TaylorStages s v vApprox t₀ h y₀ j +
      (1 - rkg2Mu (j + 2) - rkg2Nu (j + 2)) • y₀ +
      (h * rkg2MuTilde s (j + 2)) • (if hj : j + 1 < s then vApprox ⟨j + 1, hj⟩ else 0) +
      (h * rkg2GammaTilde s (j + 2)) • v t₀ y₀
/-- Stage `0` of `rkg2TaylorStages` equals `y₀`. -/
@[simp, grind =] lemma rkg2TaylorStages_zero (s : ℕ) (v : ℝ → E → E) (vApprox : Fin s → E)
    (t₀ h : ℝ) (y₀ : E) : rkg2TaylorStages s v vApprox t₀ h y₀ 0 = y₀ := by rfl
/-- Stage `1` of `rkg2TaylorStages`. -/
@[simp, grind =] lemma rkg2TaylorStages_one (s : ℕ) (v : ℝ → E → E) (vApprox : Fin s → E)
    (t₀ h : ℝ) (y₀ : E) :
    rkg2TaylorStages s v vApprox t₀ h y₀ 1 = y₀ + (h * rkg2MuTilde s 1) • v t₀ y₀ := by rfl
/-- Recursive step `j + 2` of `rkg2TaylorStages`. -/
lemma rkg2TaylorStages_add_two (s : ℕ) (v : ℝ → E → E) (vApprox : Fin s → E)
    (t₀ h : ℝ) (y₀ : E) (j : ℕ) :
    rkg2TaylorStages s v vApprox t₀ h y₀ (j + 2) =
      rkg2Mu (j + 2) • rkg2TaylorStages s v vApprox t₀ h y₀ (j + 1) +
        rkg2Nu (j + 2) • rkg2TaylorStages s v vApprox t₀ h y₀ j +
        (1 - rkg2Mu (j + 2) - rkg2Nu (j + 2)) • y₀ +
        (h * rkg2MuTilde s (j + 2)) • (if hj : j + 1 < s then vApprox ⟨j + 1, hj⟩ else 0) +
        (h * rkg2GammaTilde s (j + 2)) • v t₀ y₀ := by rfl
/-- One-step update `Y_s` of the Algorithm 2 Taylor-virtual-NFE RKG2 recursion. -/
noncomputable def rkg2TaylorStep (s : ℕ) (v : ℝ → E → E) (vApprox : Fin s → E)
    (t₀ h : ℝ) (y₀ : E) : E := rkg2TaylorStages s v vApprox t₀ h y₀ s
/-- Definitional unfolding of `rkg2TaylorStep`. -/
lemma rkg2TaylorStep_def (s : ℕ) (v : ℝ → E → E) (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    rkg2TaylorStep s v vApprox t₀ h y₀ = rkg2TaylorStages s v vApprox t₀ h y₀ s := by rfl
private lemma rkg2Node_strictMono {s : ℕ} (hs : 2 ≤ s) : StrictMono (rkg2Node s) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_; have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hden : (0 : ℝ) < ((s : ℝ) - 1) * ((s : ℝ) + 4) := by nlinarith
  rcases j with _ | _ | k
  · rw [rkg2Node_zero, rkg2Node_one, rkg2MuTilde_one]; exact mul_pos (by norm_num) (rkg2W1_pos hs)
  · rw [rkg2Node_one, rkg2MuTilde_one, rkg2W1_def, rkg2Node_of_two_le s (by omega),
      mul_comm ((s : ℝ) + 4)]; norm_num; linarith [div_pos (by norm_num : (0 : ℝ) < 6) hden]
  · rw [rkg2Node_of_two_le s (by omega), rkg2Node_of_two_le s (by omega)]
    exact div_lt_div_of_pos_right (by push_cast; nlinarith) hden
/-- Exact equivalence between `ButcherTableau.taylorStepNonauto (rkg2Tableau s)` and the
three-term Algorithm 2 recursion `rkg2TaylorStep s`. -/
theorem rkg2Step_taylor_eq (s : ℕ) (v : ℝ → E → E) (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    ButcherTableau.taylorStepNonauto (rkg2Tableau s) v vApprox t₀ h y₀ =
      rkg2TaylorStep s v vApprox t₀ h y₀ := by
  rcases Nat.lt_trichotomy s 1 with hs0 | rfl | hs2
  · obtain rfl : s = 0 := by omega
    simp [ButcherTableau.taylorStepNonauto_apply, rkg2TaylorStep_def]
  · let f : ℝ → E → E := fun _ _ ↦ v t₀ y₀
    rw [show ButcherTableau.taylorStepNonauto (rkg2Tableau 1) v vApprox t₀ h y₀ =
        (rkg2Tableau 1).explicitStepNonauto f t₀ h y₀ by
      simp [ButcherTableau.taylorStepNonauto_apply,
        ButcherTableau.explicitStepNonauto_eq_add_smul, f]]
    rw [rkg2Tableau_explicitStepNonauto_eq_rkg2Step]
    simp [rkg2Step_def, rkg2Stages_one, rkg2TaylorStep_def, rkg2TaylorStages_one, f]
  · by_cases hh : h = 0
    · subst hh; have h0 : ∀ j : ℕ, rkg2TaylorStages s v vApprox t₀ 0 y₀ j = y₀ := fun j ↦ by
        induction j using Nat.twoStepInduction with
        | zero => rfl | one => simp
        | more _ i0 i1 => simp [rkg2TaylorStages_add_two, i0, i1]; module
      rw [ButcherTableau.taylorStepNonauto_apply, zero_smul, add_zero, rkg2TaylorStep_def, h0]
    · let f : ℝ → E → E := fun t _ ↦ ∑ k : Fin s,
        if t = t₀ + h * rkg2Node s k.1 then (if k.1 = 0 then v t₀ y₀ else vApprox k) else 0
      have hinj : Function.Injective (fun k : Fin s ↦ t₀ + h * rkg2Node s k.1) := fun _ _ hab ↦
        Fin.ext ((rkg2Node_strictMono hs2).injective (mul_left_cancel₀ hh (add_left_cancel hab)))
      have hf : ∀ (k : Fin s) (x : E),
          f (t₀ + h * rkg2Node s k.1) x = if k.1 = 0 then v t₀ y₀ else vApprox k := fun k _ ↦ by
        dsimp only [f]; rw [Finset.sum_eq_single k (fun _ _ hjk ↦ ite_eq_right fun heq ↦
          hjk (hinj heq.symm)) (fun hm ↦ absurd (Finset.mem_univ k) hm), ite_eq_left rfl]
      have hf0 : f t₀ y₀ = v t₀ y₀ := by simpa [rkg2Node_zero] using hf ⟨0, by omega⟩ y₀
      have hst : ∀ j ≤ s, rkg2TaylorStages s v vApprox t₀ h y₀ j = rkg2Stages s f t₀ h y₀ j := by
        intro j; induction j using Nat.twoStepInduction with
        | zero => intro _; simp | one => intro _; simp [hf0]
        | more m ih0 ih1 =>
          intro hm; have hfm := hf ⟨m + 1, by omega⟩ (rkg2Stages s f t₀ h y₀ (m + 1))
          simp only [show (m + 1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hfm
          rw [rkg2TaylorStages_add_two, rkg2Stages_add_two, ih1 (by omega), ih0 (by omega),
            hf0, hfm, dite_eq_left (by omega)]
      rw [show ButcherTableau.taylorStepNonauto (rkg2Tableau s) v vApprox t₀ h y₀ =
          (rkg2Tableau s).explicitStepNonauto f t₀ h y₀ by
        rw [ButcherTableau.taylorStepNonauto_apply, ButcherTableau.explicitStepNonauto_eq_add_smul]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [rkg2Tableau_nodes_apply, hf j ((rkg2Tableau s).explicitStagesNonauto f t₀ h y₀ j)],
        rkg2Tableau_explicitStepNonauto_eq_rkg2Step, rkg2Step_def, rkg2TaylorStep_def, hst s le_rfl]
private def stageEval (s : ℕ) (v : ℝ → E → E) (vApprox : Fin s → E) (t₀ : ℝ) (y₀ : E)
    (k : ℕ) : E := if k = 0 then v t₀ y₀ else if hk : k < s then vApprox ⟨k, hk⟩ else 0
/-- Repaired Chebyshev 3-term recursion (`iclr2026_conference.tex:1018-1022`, `κ_j = -1 - ν_j`)
using `v t₀ y₀` at stage `0` and virtual/Taylor evaluations `vApprox` at stages `j ≥ 1`. -/
noncomputable def rock4ChebTaylorStages (s : ℕ) (μ ν : ℕ → ℝ) (v : ℝ → E → E)
    (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | 1 => y₀ + (h * μ 1) • v t₀ y₀
  | j + 2 => (h * μ (j + 2)) • (if hj : j + 1 < s then vApprox ⟨j + 1, hj⟩ else 0) -
      ν (j + 2) • rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ (j + 1) -
      (-1 - ν (j + 2)) • rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ j
/-- Stage `0` of `rock4ChebTaylorStages` equals `y₀`. -/
@[simp, grind =] lemma rock4ChebTaylorStages_zero (s : ℕ) (μ ν : ℕ → ℝ) (v : ℝ → E → E)
    (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ 0 = y₀ := by rfl
/-- Stage `1` of `rock4ChebTaylorStages`. -/
@[simp, grind =] lemma rock4ChebTaylorStages_one (s : ℕ) (μ ν : ℕ → ℝ) (v : ℝ → E → E)
    (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ 1 = y₀ + (h * μ 1) • v t₀ y₀ := by rfl
/-- Recursive step `j + 2` of `rock4ChebTaylorStages`. -/
lemma rock4ChebTaylorStages_add_two (s : ℕ) (μ ν : ℕ → ℝ) (v : ℝ → E → E)
    (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) (j : ℕ) :
    rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ (j + 2) =
      (h * μ (j + 2)) • (if hj : j + 1 < s then vApprox ⟨j + 1, hj⟩ else 0) -
        ν (j + 2) • rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ (j + 1) -
        (-1 - ν (j + 2)) • rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ j := by rfl
/-- Repaired `s`-stage ROCK4 Taylor step (`iclr2026_conference.tex:571-578,940-945`): advances
`s - 4` Chebyshev stages and finishes with `bFin`, or falls back to `rkg2TaylorStep`. -/
noncomputable def rock4TaylorStep (s : ℕ) (μ ν : ℕ → ℝ) (bFin : Fin 4 → ℝ) (v : ℝ → E → E)
    (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) : E :=
  if _hs : s < 5 then rkg2TaylorStep s v vApprox t₀ h y₀
  else rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ (s - 4) +
    h • ∑ l : Fin 4, bFin l • vApprox ⟨s - 4 + l.1, by omega⟩
/-- Simplification of `rock4TaylorStep` when `s < 5`. -/
lemma rock4TaylorStep_of_lt_five {s : ℕ} (hs : s < 5) (μ ν : ℕ → ℝ) (bFin : Fin 4 → ℝ)
    (v : ℝ → E → E) (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    rock4TaylorStep s μ ν bFin v vApprox t₀ h y₀ = rkg2TaylorStep s v vApprox t₀ h y₀ := by
  rw [rock4TaylorStep, dite_eq_left hs]
/-- Unfolding of `rock4TaylorStep` when `5 ≤ s`. -/
lemma rock4TaylorStep_of_five_le {s : ℕ} (hs : 5 ≤ s) (μ ν : ℕ → ℝ) (bFin : Fin 4 → ℝ)
    (v : ℝ → E → E) (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    rock4TaylorStep s μ ν bFin v vApprox t₀ h y₀ =
      rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ (s - 4) +
        h • ∑ l : Fin 4, bFin l • vApprox ⟨s - 4 + l.1, by omega⟩ := by
  rw [rock4TaylorStep, dite_eq_right (by omega)]
private lemma rock4ChebTaylorStages_eq_sum_matrixRaw (s : ℕ) (μ ν : ℕ → ℝ) (v : ℝ → E → E)
    (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) (j : ℕ) :
    rock4ChebTaylorStages s μ ν v vApprox t₀ h y₀ j = y₀ + h • ∑ k ∈ Finset.range j,
      rock4ChebMatrixRaw μ ν j k • stageEval s v vApprox t₀ y₀ k := by
  let f := stageEval s v vApprox t₀ y₀; induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [rock4ChebMatrixRaw_one, stageEval, smul_smul]
  | more m ih0 ih1 =>
    rw [rock4ChebTaylorStages_add_two, ih1, ih0]
    have hS2 : ∑ k ∈ Finset.range (m + 1), rock4ChebMatrixRaw μ ν (m + 2) k • f k =
        (-ν (m + 2)) • ∑ k ∈ Finset.range (m + 1), rock4ChebMatrixRaw μ ν (m + 1) k • f k -
        (-1 - ν (m + 2)) • ∑ k ∈ Finset.range m, rock4ChebMatrixRaw μ ν m k • f k := by
      rw [show (-1 - ν (m + 2)) • ∑ k ∈ Finset.range m, rock4ChebMatrixRaw μ ν m k • f k =
          ∑ k ∈ Finset.range (m + 1), ((-1 - ν (m + 2)) * rock4ChebMatrixRaw μ ν m k) • f k by
        rw [Finset.sum_range_succ, rock4ChebMatrixRaw_eq_zero_of_le μ ν m m le_rfl, mul_zero,
          zero_smul, add_zero, Finset.smul_sum]; simp_rw [smul_smul],
        Finset.smul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 := Finset.mem_range.mp hk; rw [rock4ChebMatrixRaw_add_two, ite_eq_left (by omega),
        ite_eq_right (by omega), sub_smul, smul_smul]
    conv_rhs =>
      rw [Finset.sum_range_succ, rock4ChebMatrixRaw_add_two, ite_eq_left (by omega),
        ite_eq_left rfl]
      change y₀ + h • (∑ k ∈ Finset.range (m + 1), rock4ChebMatrixRaw μ ν (m + 2) k • f k +
        μ (m + 2) • f (m + 1)); rw [hS2]
    simp only [f, stageEval, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      smul_add, smul_sub, smul_smul, neg_smul, mul_comm h]; module
/-- Exact equivalence between `ButcherTableau.taylorStepNonauto (rock4Tableau s ...)` and the
repaired three-term finishing update `rock4TaylorStep s`. -/
theorem rock4Step_taylor_eq (s : ℕ) (μ ν : ℕ → ℝ) (aFin : Fin 4 → Fin 4 → ℝ)
    (bFin cFin : Fin 4 → ℝ) (v : ℝ → E → E) (vApprox : Fin s → E) (t₀ h : ℝ) (y₀ : E) :
    ButcherTableau.taylorStepNonauto (rock4Tableau s μ ν aFin bFin cFin) v vApprox t₀ h y₀ =
      rock4TaylorStep s μ ν bFin v vApprox t₀ h y₀ := by
  by_cases hs : s < 5
  · rw [rock4Tableau_of_lt_five hs, rock4TaylorStep_of_lt_five hs, rkg2Step_taylor_eq]
  · have hs5 : 5 ≤ s := by omega
    let g : ℕ → E := fun k ↦ if hk : k < s then (rock4Tableau s μ ν aFin bFin cFin).weights
      ⟨k, hk⟩ • (if k = 0 then v t₀ y₀ else vApprox ⟨k, hk⟩) else 0
    rw [rock4TaylorStep_of_five_le hs5, rock4ChebTaylorStages_eq_sum_matrixRaw,
      ButcherTableau.taylorStepNonauto_apply, add_assoc, ← smul_add]; congr 2
    rw [show (∑ j : Fin s, (rock4Tableau s μ ν aFin bFin cFin).weights j •
        (if j.1 = 0 then v t₀ y₀ else vApprox j)) = ∑ k ∈ Finset.range s, g k by
      rw [← Fin.sum_univ_eq_sum_range g s]; exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2],
      show Finset.range s = Finset.range ((s - 4) + 4) from congrArg _ (by omega),
      Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range (fun l ↦ g (s - 4 + l)) 4]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k hk ↦ ?_) (Finset.sum_congr rfl fun l _ ↦ ?_)
    · have hk' := Finset.mem_range.mp hk; have hks : k < s := by omega
      simp only [g, hks, ↓reduceDIte, rock4Tableau_weights_of_five_le hs5, hk', ↓reduceIte]
      by_cases hk0 : k = 0 <;> simp [stageEval, hk0, hks]
    · have hks : s - 4 + l.1 < s := by omega
      have hfin : (⟨s - 4 + l.1 - (s - 4), by omega⟩ : Fin 4) = l := Fin.ext (by simp)
      simp only [g, hks, ↓reduceDIte, rock4Tableau_weights_of_five_le hs5,
        show ¬(s - 4 + l.1 < s - 4) by omega, ↓reduceIte, show s - 4 + l.1 ≠ 0 by omega, hfin]
end TaylorStageEquiv

/-- Taylor expansion order `n ∈ {1, 2, 3}` (`v2` Algorithms 1–2, `iclr2026_conference.tex:980`). -/
inductive TaylorOrder : Type | one | two | three deriving DecidableEq, Repr
/-- Numeric Taylor expansion order (`1`, `2`, or `3`). -/
def TaylorOrder.toNat : TaylorOrder → ℕ | .one => 1 | .two => 2 | .three => 3
/-- Minimum `ContDiff` order required on the ODE vector field for `O(h^2)` STORK convergence. -/
def TaylorOrder.minContDiff : TaylorOrder → ℕ | .one => 3 | .two => 3 | .three => 4
@[simp] lemma TaylorOrder.toNat_one : TaylorOrder.one.toNat = 1 := by rfl
@[simp] lemma TaylorOrder.toNat_two : TaylorOrder.two.toNat = 2 := by rfl
@[simp] lemma TaylorOrder.toNat_three : TaylorOrder.three.toNat = 3 := by rfl
@[simp] lemma TaylorOrder.minContDiff_three : TaylorOrder.three.minContDiff = 4 := by rfl
lemma TaylorOrder.three_le_minContDiff (o : TaylorOrder) : 3 ≤ o.minContDiff := by
  cases o <;> decide
lemma TaylorOrder.minContDiff_le_five (o : TaylorOrder) : o.minContDiff ≤ 5 := by
  cases o <;> decide

/-! ### Backward STORK Rollouts (`Alg 1–5`) -/
section StorkRollouts
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
private noncomputable def dd1TaylorAt (g₁ g₂ : E) (s₁ s₂ dt : ℝ) : E :=
  taylorVelocity1 g₁ (dd1 s₁ s₂ g₁ g₂) dt
private noncomputable def dd2TaylorAt (g₁ g₂ g₃ : E) (s₁ s₂ s₃ dt : ℝ) : E :=
  taylorVelocity2 g₁ (ddDeriv1 s₁ s₂ s₃ g₁ g₂ g₃) (ddDeriv2 s₁ s₂ s₃ g₁ g₂ g₃) dt
private noncomputable def dd3TaylorAt (g₁ g₂ g₃ g₄ : E) (s₁ s₂ s₃ s₄ dt : ℝ) : E :=
  taylorVelocity3 g₁ (ddDeriv1FourPt s₁ s₂ s₃ s₄ g₁ g₂ g₃ g₄)
    (ddDeriv2FourPt s₁ s₂ s₃ s₄ g₁ g₂ g₃ g₄) (ddDeriv3FourPt s₁ s₂ s₃ s₄ g₁ g₂ g₃ g₄) dt
/-- Non-Taylor backward STORK solver rollout (`thm:STORK_convergence` reference trajectory):
advances from `grid M` down to `grid 0` via `T.explicitStepNonauto`. -/
def storkExactRollout {s : ℕ} (T : ButcherTableau s) (v : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ)
    (xM : E) (i : ℕ) : E :=
  if M ≤ i then xM else T.explicitStepNonauto v (grid (i + 1)) (grid i - grid (i + 1))
    (storkExactRollout T v grid M xM (i + 1))
termination_by M - i
decreasing_by omega
/-- Unfolding `storkExactRollout` for `M ≤ i`. -/
@[simp, grind =] lemma storkExactRollout_of_le {s : ℕ} (T : ButcherTableau s) (v : ℝ → E → E)
    (grid : ℕ → ℝ) (M : ℕ) (xM : E) {i : ℕ} (hi : M ≤ i) :
    storkExactRollout T v grid M xM i = xM := by unfold storkExactRollout; simp [hi]
/-- Recursive step `i < M` of `storkExactRollout`. -/
lemma storkExactRollout_step {s : ℕ} (T : ButcherTableau s) (v : ℝ → E → E) (grid : ℕ → ℝ)
    {M i : ℕ} (hi : i < M) (xM : E) :
    storkExactRollout T v grid M xM i = T.explicitStepNonauto v (grid (i + 1))
      (grid i - grid (i + 1)) (storkExactRollout T v grid M xM (i + 1)) := by
  conv_lhs => unfold storkExactRollout; rw [ite_eq_right (by omega)]
/-- Repaired backward STORK-2 / STORK-4 Taylor rollout (`v2` Algorithms 1–2, `n ∈ {1, 2, 3}`):
uses `startUpEulerTraj` (Euler + AB2) for `M < i + (order.toNat + 1)`, then `taylorStepNonauto`. -/
noncomputable def storkTaylorRollout {s : ℕ} (T : ButcherTableau s) (order : TaylorOrder)
    (v : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E) (i : ℕ) : E :=
  if M ≤ i then xM
  else if i + (order.toNat + 1) ≤ M then
    let y1 := storkTaylorRollout T order v grid M xM (i + 1); let g1 := v (grid (i + 1)) y1
    let g2 := v (grid (i + 2)) (storkTaylorRollout T order v grid M xM (i + 2))
    let dt := fun j : Fin s ↦ (grid i - grid (i + 1)) * T.nodes j
    let vApprox : Fin s → E := match order with
      | .one => fun j ↦ dd1TaylorAt g1 g2 (grid (i + 1)) (grid (i + 2)) (dt j)
      | .two => let g3 := v (grid (i + 3)) (storkTaylorRollout T order v grid M xM (i + 3))
        fun j ↦ dd2TaylorAt g1 g2 g3 (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (dt j)
      | .three => let g3 := v (grid (i + 3)) (storkTaylorRollout T order v grid M xM (i + 3))
        let g4 := v (grid (i + 4)) (storkTaylorRollout T order v grid M xM (i + 4))
        fun j ↦ dd3TaylorAt g1 g2 g3 g4 (grid (i + 1)) (grid (i + 2)) (grid (i + 3))
          (grid (i + 4)) (dt j)
    ButcherTableau.taylorStepNonauto T v vApprox (grid (i + 1)) (grid i - grid (i + 1)) y1
  else startUpEulerTraj v grid M xM i
termination_by M - i
decreasing_by all_goals omega
@[simp, grind =] lemma storkTaylorRollout_of_le {s : ℕ} (T : ButcherTableau s) (order : TaylorOrder)
    (v : ℝ → E → E) (grid : ℕ → ℝ) (M : ℕ) (xM : E) {i : ℕ} (hi : M ≤ i) :
    storkTaylorRollout T order v grid M xM i = xM := by unfold storkTaylorRollout; simp [hi]
/-- Start-up equality `storkTaylorRollout T order = startUpEulerTraj` when
`M < i + (order.toNat + 1)`. -/
lemma storkTaylorRollout_startUp {s : ℕ} (T : ButcherTableau s) (order : TaylorOrder)
    (v : ℝ → E → E) (grid : ℕ → ℝ) {M i : ℕ} (hi : M < i + (order.toNat + 1)) (xM : E) :
    storkTaylorRollout T order v grid M xM i = startUpEulerTraj v grid M xM i := by
  by_cases hM : M ≤ i; · simp [hM]
  · conv_lhs => unfold storkTaylorRollout; rw [ite_eq_right hM, ite_eq_right (by omega)]
lemma storkTaylorRollout_step_one {s : ℕ} (T : ButcherTableau s) (v : ℝ → E → E) (grid : ℕ → ℝ)
    {M i : ℕ} (hi : i + 2 ≤ M) (xM : E) :
    storkTaylorRollout T .one v grid M xM i =
      let y1 := storkTaylorRollout T .one v grid M xM (i + 1); let g1 := v (grid (i + 1)) y1
      let g2 := v (grid (i + 2)) (storkTaylorRollout T .one v grid M xM (i + 2))
      ButcherTableau.taylorStepNonauto T v (fun j ↦ taylorVelocity1 g1
        (dd1 (grid (i + 1)) (grid (i + 2)) g1 g2) ((grid i - grid (i + 1)) * T.nodes j))
        (grid (i + 1)) (grid i - grid (i + 1)) y1 := by
  conv_lhs => unfold storkTaylorRollout; rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by simpa [TaylorOrder.toNat] using hi)]; simp only [dd1TaylorAt]
lemma storkTaylorRollout_step_two {s : ℕ} (T : ButcherTableau s) (v : ℝ → E → E) (grid : ℕ → ℝ)
    {M i : ℕ} (hi : i + 3 ≤ M) (xM : E) :
    storkTaylorRollout T .two v grid M xM i =
      let y1 := storkTaylorRollout T .two v grid M xM (i + 1); let g1 := v (grid (i + 1)) y1
      let g2 := v (grid (i + 2)) (storkTaylorRollout T .two v grid M xM (i + 2))
      let g3 := v (grid (i + 3)) (storkTaylorRollout T .two v grid M xM (i + 3))
      ButcherTableau.taylorStepNonauto T v (fun j ↦ taylorVelocity2 g1
        (ddDeriv1 (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) g1 g2 g3)
        (ddDeriv2 (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) g1 g2 g3)
        ((grid i - grid (i + 1)) * T.nodes j)) (grid (i + 1)) (grid i - grid (i + 1)) y1 := by
  conv_lhs => unfold storkTaylorRollout; rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by simpa [TaylorOrder.toNat] using hi)]; simp only [dd2TaylorAt]
lemma storkTaylorRollout_step_three {s : ℕ} (T : ButcherTableau s) (v : ℝ → E → E) (grid : ℕ → ℝ)
    {M i : ℕ} (hi : i + 4 ≤ M) (xM : E) :
    storkTaylorRollout T .three v grid M xM i =
      let y1 := storkTaylorRollout T .three v grid M xM (i + 1); let g1 := v (grid (i + 1)) y1
      let g2 := v (grid (i + 2)) (storkTaylorRollout T .three v grid M xM (i + 2))
      let g3 := v (grid (i + 3)) (storkTaylorRollout T .three v grid M xM (i + 3))
      let g4 := v (grid (i + 4)) (storkTaylorRollout T .three v grid M xM (i + 4))
      ButcherTableau.taylorStepNonauto T v (fun j ↦ taylorVelocity3 g1
        (ddDeriv1FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4)) g1 g2 g3 g4)
        (ddDeriv2FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4)) g1 g2 g3 g4)
        (ddDeriv3FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4)) g1 g2 g3 g4)
        ((grid i - grid (i + 1)) * T.nodes j)) (grid (i + 1)) (grid i - grid (i + 1)) y1 := by
  conv_lhs => unfold storkTaylorRollout; rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by simpa [TaylorOrder.toNat] using hi)]; simp only [dd3TaylorAt]
end StorkRollouts

end Papers.arxiv_2505_24210
