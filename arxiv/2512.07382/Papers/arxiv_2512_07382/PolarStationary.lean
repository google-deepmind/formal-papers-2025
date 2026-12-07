module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, "Two-dimensional
   nonlinear Schrödinger equations with potential and dispersion given by arbitrary functions:
   Reductions and exact solutions", arXiv:2512.07382 (v2), https://arxiv.org/abs/2512.07382v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_07382.Defs
public import Papers.arxiv_2512_07382.PolarTransform

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radially Symmetric Stationary and Angular-Periodic Polar Solutions (Sections 4.3 & 4.6)

Formalization of Sections 4.3 and 4.6 of Andrei D. Polyanin, "Two-dimensional nonlinear
Schrödinger equations with potential and dispersion given by arbitrary functions: Reductions and
exact solutions" (`arXiv:2512.07382v2`), proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 4.3 (`(e01)`–`(e02)`)**: `solvesRadialPolarSystemOn_e01_iff`,
  `solvesRadialPolarSystem_e01_iff`, `solvesRadialNLSE2DOn_e01_iff`,
  `solvesRadialNLSE2D_e01_iff`, `solvesNLSE2DOn_e01_iff`.
- **Source Sign Discrepancies & Sharp Repairs (`(eq91*)`, Example 9 `(eq93xx)`, Example 10
  `(eq93)`)**: `radialOp_quad`, `eq91star_counterexample`,
  `radialTimePeriodic_semiInverse_repaired_polar`, `radialTimePeriodic_semiInverse_repaired`,
  `example9_counterexample`, `example9_repaired`, `example9_repaired_witness`,
  `radialOp_inv_quad`, `example10_counterexample`, `example10_repaired`,
  `example10_repaired_witness`.
- **Example 11 (`(eq94)`–`(eq95)`, Bessel `J₀, Y₀, I₀, K₀`)**: `example11_ode_iff`,
  `example11_bessel_pos`, `example11_bessel_neg`, `example11_solves_pos`, `example11_solves_neg`,
  `example11_witness_besselI`, `example11_witness_besselJ`.
- **Section 4.6 (`(nn20)`–`(nn24)`, Example 12, Remarks 7–8)**:
  `solvesPolarCoordSystemOn_nn20_iff`, `solvesPolarCoordSystem_nn20_iff`, `example12_ode_iff`,
  `example12_bessel_pos`, `example12_bessel_neg`, `example12_solvesPolarCoordSystemOn_pos`,
  `example12_solvesPolarCoordSystemOn_neg`, `example12_witness_besselK`,
  `example12_solvesNLSE2DOn_pos_nat`, `example12_solvesNLSE2DOn_neg_nat`,
  `example12_nlse_witness_besselK`, `remark7_angularPeriodicity_iff`,
  `remark7_nn20_periodicity_iff`, `remark7_rotation_invariance`,
  `solvesPolarCoordSystemOn_nn23_iff`, `remark8_nn23_of_deriv_iff`,
  `remark8_quadrature_hasDerivAt`, `remark8_quadrature_solvesPolarCoordSystemOn_iff`,
  `remark8_witness`.
-/

public section

namespace Papers.arxiv_2512_07382

open Filter Topology
open scoped ContDiff

section Helpers

private lemma contDiffOn_nat_bessel_step (B : ℝ → ℝ → ℝ) (σ : ℝ) (k : ℕ)
    (hd : ∀ μ : ℝ, ∀ x : ℝ, 0 < x →
      HasDerivAt (B μ) ((B (μ - 1) x + σ * B (μ + 1) x) / 2) x) :
    ∀ μ : ℝ, ContDiffOn ℝ k (B μ) (Set.Ioi 0) := by
  induction k with
  | zero =>
    intro μ
    exact contDiffOn_zero.mpr fun x hx ↦ (hd μ x hx).continuousAt.continuousWithinAt
  | succ k ih =>
    intro μ x (hx : 0 < x)
    refine (contDiffAt_succ_iff_hasFDerivAt.mpr ?_).contDiffWithinAt
    let g : ℝ → ℝ := fun y ↦ (B (μ - 1) y + σ * B (μ + 1) y) / 2
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
    have hg : ContDiffAt ℝ k g x :=
      (((ih (μ - 1)).contDiffAt (isOpen_Ioi.mem_nhds hx)).add
        (contDiffAt_const.mul ((ih (μ + 1)).contDiffAt (isOpen_Ioi.mem_nhds hx)))).div_const 2
    exact ⟨fun y ↦ L (g y), ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hx, fun y hy ↦
      (hd μ y hy).hasFDerivAt⟩, L.contDiff.contDiffAt.comp x hg⟩

private lemma contDiffOn_besselJ_Ioi (ν : ℝ) : ContDiffOn ℝ 2 (Real.besselJ ν) (Set.Ioi 0) :=
  contDiffOn_nat_bessel_step Real.besselJ (-1) 2 (fun μ x hx ↦ by
    simpa [sub_eq_add_neg, neg_mul] using Real.hasDerivAt_besselJ_div μ hx) ν

private lemma contDiffOn_besselI_Ioi (ν : ℝ) : ContDiffOn ℝ 2 (Real.besselI ν) (Set.Ioi 0) :=
  contDiffOn_nat_bessel_step Real.besselI 1 2 (fun μ x hx ↦ by
    simpa [one_mul] using Real.hasDerivAt_besselI_div μ hx.ne') ν

private lemma radialOp_congr_of_isOpen {u v : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (huv : ∀ ρ ∈ I, 0 < ρ → u ρ = v ρ) {ρ : ℝ} (hρI : ρ ∈ I) (hρ : 0 < ρ) :
    radialOp u ρ = radialOp v ρ := by
  have hev : u =ᶠ[𝓝 ρ] v :=
    Filter.eventually_of_mem ((hI.inter isOpen_Ioi).mem_nhds ⟨hρI, hρ⟩) fun r hr ↦ huv r hr.1 hr.2
  have hdev : (fun r ↦ r * deriv u r) =ᶠ[𝓝 ρ] fun r ↦ r * deriv v r :=
    (hev.eventually_nhds).mono fun r hr ↦ congrArg (r * ·) (Filter.EventuallyEq.deriv_eq hr)
  rw [radialOp_apply, radialOp_apply, hdev.deriv_eq]

private lemma contDiffAt_radialWave {f : ℝ → ℝ} {I : Set ℝ} {r₀ : ℝ → ℝ} (C₁ C₂ : ℝ)
    (hI : IsOpen I) (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    {ρ t : ℝ} (hρ : 0 < ρ) (hρI : ρ ∈ I) :
    let w_rad := fun ρ' t' ↦
      (r₀ ρ' : ℂ) * Complex.exp (((C₁ * t' + C₂ : ℝ) : ℂ) * Complex.I)
    ContDiffAt ℝ 2 (fun ρ' ↦ (f ‖w_rad ρ' t‖ : ℂ) * w_rad ρ' t) ρ := by
  dsimp only
  let E : ℂ := Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)
  have hev : (fun ρ' ↦ (f ‖(r₀ ρ' : ℂ) * E‖ : ℂ) * ((r₀ ρ' : ℂ) * E)) =ᶠ[𝓝 ρ]
      fun ρ' ↦ ((r₀ ρ' * f (r₀ ρ') : ℝ) : ℂ) * E := by
    filter_upwards [(hI.inter isOpen_Ioi).mem_nhds ⟨hρI, hρ⟩] with ρ' ⟨h1, h2⟩
    have hnorm : ‖(r₀ ρ' : ℂ) * E‖ = r₀ ρ' := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr_nonneg ρ' h1 h2),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm, Complex.ofReal_mul]; ring
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (hh_reg ρ hρI hρ)).mul
    contDiffAt_const).congr_of_eventuallyEq hev

private lemma linear_bessel_combo_ode {B₁ B₂ : ℝ → ℝ}
    (hB₁ : ContDiffOn ℝ 2 B₁ (Set.Ioi 0)) (hB₂ : ContDiffOn ℝ 2 B₂ (Set.Ioi 0))
    {c ν σ A₁ A₂ ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hode₁ : ∀ x, 0 < x → x ^ 2 * deriv (deriv B₁) x + x * deriv B₁ x +
      (σ * x ^ 2 - ν ^ 2) * B₁ x = 0)
    (hode₂ : ∀ x, 0 < x → x ^ 2 * deriv (deriv B₂) x + x * deriv B₂ x +
      (σ * x ^ 2 - ν ^ 2) * B₂ x = 0) :
    ContDiffAt ℝ 2 (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) ρ ∧
      ρ ^ 2 * deriv (deriv fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) ρ +
        ρ * deriv (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) ρ +
        (σ * c ^ 2 * ρ ^ 2 - ν ^ 2) * (A₁ * B₁ (c * ρ) + A₂ * B₂ (c * ρ)) = 0 := by
  have hx : 0 < c * ρ := mul_pos hc hρ
  have hd_diff : ∀ {q : ℝ → ℝ} {x : ℝ}, ContDiffAt ℝ 2 q x → DifferentiableAt ℝ (deriv q) x :=
    fun hq ↦ ((hq.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have h1c : ContDiffAt ℝ 2 (fun ρ' ↦ B₁ (c * ρ')) ρ :=
    (hB₁.contDiffAt (isOpen_Ioi.mem_nhds hx)).comp ρ (contDiffAt_const.mul contDiffAt_id)
  have h2c : ContDiffAt ℝ 2 (fun ρ' ↦ B₂ (c * ρ')) ρ :=
    (hB₂.contDiffAt (isOpen_Ioi.mem_nhds hx)).comp ρ (contDiffAt_const.mul contDiffAt_id)
  have hscale : ∀ {B : ℝ → ℝ}, ContDiffOn ℝ 2 B (Set.Ioi 0) →
      deriv (fun ρ' ↦ B (c * ρ')) ρ = c * deriv B (c * ρ) ∧
        deriv (deriv (fun ρ' ↦ B (c * ρ'))) ρ = c ^ 2 * deriv (deriv B) (c * ρ) := by
    intro B hB
    have hD1 : ∀ ρ' : ℝ, 0 < ρ' →
        HasDerivAt (fun s ↦ B (c * s)) (c * deriv B (c * ρ')) ρ' := fun ρ' hρ' ↦
      (((hB.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hc hρ'))).differentiableAt
        two_ne_zero).hasDerivAt.comp ρ' ((hasDerivAt_id' ρ').const_mul c)).congr_deriv (by ring)
    have hev : deriv (fun s ↦ B (c * s)) =ᶠ[𝓝 ρ] fun s ↦ c * deriv B (c * s) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ) fun s hs ↦ (hD1 s hs).deriv
    have hD2 : HasDerivAt (fun s ↦ c * deriv B (c * s))
        (c ^ 2 * deriv (deriv B) (c * ρ)) ρ :=
      (((hd_diff (hB.contDiffAt (isOpen_Ioi.mem_nhds hx))).hasDerivAt.comp ρ
        ((hasDerivAt_id' ρ).const_mul c)).const_mul c).congr_deriv (by ring)
    exact ⟨(hD1 ρ hρ).deriv, hev.deriv_eq.trans hD2.deriv⟩
  have hs1 := hscale hB₁
  have hs2 := hscale hB₂
  have hd1 : deriv (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) ρ =
      A₁ * (c * deriv B₁ (c * ρ)) + A₂ * (c * deriv B₂ (c * ρ)) := by
    rw [(((h1c.differentiableAt two_ne_zero).hasDerivAt.const_mul A₁).fun_add
      ((h2c.differentiableAt two_ne_zero).hasDerivAt.const_mul A₂)).deriv, hs1.1, hs2.1]
  have hd2 : deriv (deriv (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ'))) ρ =
      A₁ * (c ^ 2 * deriv (deriv B₁) (c * ρ)) + A₂ * (c ^ 2 * deriv (deriv B₂) (c * ρ)) := by
    have hev : deriv (fun ρ' ↦ A₁ * B₁ (c * ρ') + A₂ * B₂ (c * ρ')) =ᶠ[𝓝 ρ]
        fun ρ' ↦ A₁ * deriv (fun s ↦ B₁ (c * s)) ρ' + A₂ * deriv (fun s ↦ B₂ (c * s)) ρ' := by
      filter_upwards [h1c.eventually (by simp), h2c.eventually (by simp)] with s hs1' hs2'
      exact (((hs1'.differentiableAt two_ne_zero).hasDerivAt.const_mul A₁).fun_add
        ((hs2'.differentiableAt two_ne_zero).hasDerivAt.const_mul A₂)).deriv
    rw [hev.deriv_eq, (((hd_diff h1c).hasDerivAt.const_mul A₁).fun_add
      ((hd_diff h2c).hasDerivAt.const_mul A₂)).deriv, hs1.2, hs2.2]
  refine ⟨(contDiffAt_const.mul h1c).add (contDiffAt_const.mul h2c), ?_⟩
  rw [hd1, hd2]
  linear_combination A₁ * hode₁ (c * ρ) hx + A₂ * hode₂ (c * ρ) hx

private lemma bessel_pos_ode {a : ℝ} (ha : 0 < a) (ν A₁ A₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ 2 (fun ρ' ↦ A₁ * Real.besselJ ν (Real.sqrt a * ρ') +
        A₂ * Real.besselY ν (Real.sqrt a * ρ')) ρ ∧
      ρ ^ 2 * deriv (deriv fun ρ' ↦ A₁ * Real.besselJ ν (Real.sqrt a * ρ') +
          A₂ * Real.besselY ν (Real.sqrt a * ρ')) ρ +
        ρ * deriv (fun ρ' ↦ A₁ * Real.besselJ ν (Real.sqrt a * ρ') +
          A₂ * Real.besselY ν (Real.sqrt a * ρ')) ρ +
        (a * ρ ^ 2 - ν ^ 2) * (A₁ * Real.besselJ ν (Real.sqrt a * ρ) +
          A₂ * Real.besselY ν (Real.sqrt a * ρ)) = 0 := by
  have hcomb := linear_bessel_combo_ode (contDiffOn_besselJ_Ioi ν)
    ((Real.contDiffOn_besselY_Ioi ν).of_le (by simp))
    (c := Real.sqrt a) (ν := ν) (σ := 1) (A₁ := A₁) (A₂ := A₂) (Real.sqrt_pos.mpr ha) hρ
    (fun x hx ↦ by simpa using Real.sq_mul_deriv_deriv_besselJ_add ν hx)
    (fun x hx ↦ by simpa using Real.sq_mul_deriv_deriv_besselY_add ν hx)
  have hsq : 1 * Real.sqrt a ^ 2 * ρ ^ 2 - ν ^ 2 = a * ρ ^ 2 - ν ^ 2 := by
    rw [one_mul, Real.sq_sqrt ha.le]
  exact ⟨hcomb.1, by have h2 := hcomb.2; rwa [hsq] at h2⟩

private lemma bessel_neg_ode {a : ℝ} (ha : a < 0) (ν A₁ A₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ 2 (fun ρ' ↦ A₁ * Real.besselI ν (Real.sqrt |a| * ρ') +
        A₂ * Real.besselK ν (Real.sqrt |a| * ρ')) ρ ∧
      ρ ^ 2 * deriv (deriv fun ρ' ↦ A₁ * Real.besselI ν (Real.sqrt |a| * ρ') +
          A₂ * Real.besselK ν (Real.sqrt |a| * ρ')) ρ +
        ρ * deriv (fun ρ' ↦ A₁ * Real.besselI ν (Real.sqrt |a| * ρ') +
          A₂ * Real.besselK ν (Real.sqrt |a| * ρ')) ρ +
        (a * ρ ^ 2 - ν ^ 2) * (A₁ * Real.besselI ν (Real.sqrt |a| * ρ) +
          A₂ * Real.besselK ν (Real.sqrt |a| * ρ)) = 0 := by
  have hcomb := linear_bessel_combo_ode (contDiffOn_besselI_Ioi ν)
    ((Real.contDiffOn_besselK_Ioi ν).of_le (by simp))
    (c := Real.sqrt |a|) (ν := ν) (σ := -1) (A₁ := A₁) (A₂ := A₂)
    (Real.sqrt_pos.mpr (abs_pos.mpr ha.ne)) hρ
    (fun x hx ↦ by have h := Real.sq_mul_deriv_deriv_besselI_sub ν hx.ne'; linear_combination h)
    (fun x hx ↦ by have h := Real.sq_mul_deriv_deriv_besselK_sub ν hx; linear_combination h)
  have hsq : (-1 : ℝ) * Real.sqrt |a| ^ 2 * ρ ^ 2 - ν ^ 2 = a * ρ ^ 2 - ν ^ 2 := by
    rw [Real.sq_sqrt (abs_nonneg a), abs_of_neg ha]; ring
  exact ⟨hcomb.1, by have h2 := hcomb.2; rwa [hsq] at h2⟩

private lemma bessel_zero_ode_cancel {h : ℝ → ℝ} {a ρ : ℝ} (hρ : 0 < ρ)
    (hode : ρ ^ 2 * deriv (deriv h) ρ + ρ * deriv h ρ + (a * ρ ^ 2 - 0 ^ 2) * h ρ = 0) :
    deriv (deriv h) ρ + ρ⁻¹ * deriv h ρ + a * h ρ = 0 := by
  simp only [zero_pow two_ne_zero, sub_zero] at hode
  apply mul_left_cancel₀ (pow_ne_zero 2 hρ.ne')
  rw [mul_add, mul_add, ← mul_assoc,
    show ρ ^ 2 * ρ⁻¹ = ρ from by rw [sq, mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one], mul_zero]
  linear_combination hode

private lemma radial_comp_ode_transfer {f r₀ h : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) = h ρ)
    {ρ : ℝ} (hρI : ρ ∈ I) (hρ : 0 < ρ) (hh : ContDiffAt ℝ 2 h ρ) :
    ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ ∧
      DifferentiableAt ℝ (deriv fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ ∧
      deriv (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ = deriv h ρ ∧
      deriv (deriv fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ = deriv (deriv h) ρ := by
  have hev : (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) =ᶠ[𝓝 ρ] h :=
    Filter.eventually_of_mem ((hI.inter isOpen_Ioi).mem_nhds ⟨hρI, hρ⟩)
      fun ρ' ⟨h1, h2⟩ ↦ hr_eq ρ' h1 h2
  have hreg : ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ := hh.congr_of_eventuallyEq hev
  have hdiff : DifferentiableAt ℝ (deriv fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ :=
    ((hreg.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hdev : deriv (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) =ᶠ[𝓝 ρ] deriv h :=
    hev.eventually_nhds.mono fun _ h' ↦ Filter.EventuallyEq.deriv_eq h'
  exact ⟨hreg, hdiff, hev.deriv_eq, hdev.deriv_eq⟩

private lemma exists_polar_of_ne_zero {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ ρ * Real.cos θ = x ∧ ρ * Real.sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz : z ≠ 0 := fun h ↦ hxy (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  exact ⟨‖z‖, z.arg, norm_pos_iff.mpr hz, Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z⟩

private lemma sqrt_sq_add_sq_polar {ρ θ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt ((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2) = ρ := by
  rw [show (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 from by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq hρ.le]

private lemma sq_add_sq_pos_of_ne_zero {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    0 < x ^ 2 + y ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h0 ↦ hxy ?_
  have hx : x ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x)
  have hy : y ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg x]) (sq_nonneg y)
  exact Prod.ext (sq_eq_zero_iff.mp hx) (sq_eq_zero_iff.mp hy)

private lemma contDiffAt_sqrt_normSq {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (x, y) :=
  ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt (sq_add_sq_pos_of_ne_zero hxy).ne'

private noncomputable def angularPhase (n : ℕ) (s x y : ℝ) : ℂ :=
  (((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I) ^ n) / ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) ^ n

private lemma angularPhase_polar (n : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) {ρ θ : ℝ} (hρ : 0 < ρ) :
    angularPhase n s (ρ * Real.cos θ) (ρ * Real.sin θ) =
      Complex.exp (((s * (n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  unfold angularPhase
  have hz : ((ρ * Real.cos θ : ℝ) : ℂ) + (s : ℂ) * ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I =
      (ρ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I) := by
    rcases hs with rfl | rfl
    · rw [one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [neg_mul, one_mul, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hzn : (((ρ * Real.cos θ : ℝ) : ℂ) +
      (s : ℂ) * ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ n =
      (ρ : ℂ) ^ n * Complex.exp (((s * (n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hz, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [sqrt_sq_add_sq_polar hρ, hzn,
    mul_div_cancel_left₀ _ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hρ.ne'))]

private lemma norm_angularPhase (n : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) {x y : ℝ}
    (hxy : (x, y) ≠ (0, 0)) : ‖angularPhase n s x y‖ = 1 := by
  obtain ⟨ρ, θ, hρ, hx, hy⟩ := exists_polar_of_ne_zero hxy
  rw [← hx, ← hy, angularPhase_polar n hs hρ, Complex.norm_exp_ofReal_mul_I]

private lemma contDiffAt_angularPhase (n : ℕ) (s : ℝ) {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ angularPhase n s p.1 p.2) (x, y) := by
  have hnum : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((p.1 : ℂ) + (s : ℂ) * (p.2 : ℂ) * Complex.I) ^ n) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
        contDiff_const)).pow n
  have hinv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ n)⁻¹) (x, y) :=
    ((contDiffAt_sqrt_normSq hxy).pow n).inv
      (pow_ne_zero n (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hxy)).ne')
  have hmul : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
      (((p.1 : ℂ) + (s : ℂ) * (p.2 : ℂ) * Complex.I) ^ n) *
        (((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ n)⁻¹ : ℝ) : ℂ)) (x, y) :=
    hnum.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (x, y) hinv)
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; unfold angularPhase; rw [div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_pow])

private lemma example12_solvesNLSE2DOn_of_ode (a b C₃ : ℝ) (n : ℕ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (f r₀ h : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) = h ρ)
    (hh : ∀ ρ, 0 < ρ → ContDiffAt ℝ 2 h ρ ∧
      ρ ^ 2 * deriv (deriv h) ρ + ρ * deriv h ρ + (a * ρ ^ 2 - (s * (n : ℝ)) ^ 2) * h ρ = 0) :
    let w : ℝ → ℝ → ℝ → ℂ := fun x y t ↦ (r₀ (Real.sqrt (x ^ 2 + y ^ 2)) : ℂ) *
      angularPhase n s x y * Complex.exp (((b * t + C₃ : ℝ) : ℂ) * Complex.I)
    (∀ ρ θ t : ℝ, 0 < ρ → w (ρ * Real.cos θ) (ρ * Real.sin θ) t = polarWave (fun ρ' _ _ ↦ r₀ ρ')
        (fun _ θ' t' ↦ b * t' + (s * n) * θ' + C₃) ρ θ t) ∧
      SolvesNLSE2DOn f (fun r ↦ a * f r + b)
        {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I} w := by
  dsimp only
  let Φ : ℝ → ℝ → ℂ := angularPhase n s
  let w : ℝ → ℝ → ℝ → ℂ := fun x y t ↦
    (r₀ (Real.sqrt (x ^ 2 + y ^ 2)) : ℂ) * Φ x y * Complex.exp (((b * t + C₃ : ℝ) : ℂ) * Complex.I)
  refine ⟨fun ρ θ t hρ ↦ by
    rw [angularPhase_polar n hs hρ, sqrt_sq_add_sq_polar hρ, polarWave_apply, mul_assoc,
      ← Complex.exp_add]; congr 2; push_cast; ring, ?_⟩
  rw [solvesNLSE2DOn_iff]; dsimp only
  intro x y t ⟨hxy, hmemI⟩; dsimp only at hxy hmemI
  obtain ⟨ρ, θ, hρ, hx, hy⟩ := exists_polar_of_ne_zero hxy
  have hrt : Real.sqrt (x ^ 2 + y ^ 2) = ρ := by rw [← hx, ← hy, sqrt_sq_add_sq_polar hρ]
  have hρI : ρ ∈ I := hrt ▸ hmemI
  let E_t : ℂ := Complex.exp (((b * t + C₃ : ℝ) : ℂ) * Complex.I)
  let E_θ : ℂ := Complex.exp (((s * (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  let U : ℝ → ℝ → ℝ → ℂ := fun x' y' t' ↦ (f ‖w x' y' t'‖ : ℂ) * w x' y' t'
  let U_sm : ℝ → ℝ → ℂ := fun x' y' ↦ (h (Real.sqrt (x' ^ 2 + y' ^ 2)) : ℂ) * Φ x' y' * E_t
  have hU_eq : ∀ {x' y' : ℝ}, (x', y') ≠ (0, 0) → Real.sqrt (x' ^ 2 + y' ^ 2) ∈ I →
      U x' y' t = U_sm x' y' := fun {x' y'} hxy' hI' ↦ by
    have hρ' : 0 < Real.sqrt (x' ^ 2 + y' ^ 2) := Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hxy')
    have hnorm : ‖w x' y' t‖ = r₀ (Real.sqrt (x' ^ 2 + y' ^ 2)) := by
      dsimp only [w]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hr_nonneg _ hI' hρ'), norm_angularPhase n hs hxy',
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    dsimp only [U, U_sm, w]
    rw [hnorm, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (f _), hr_eq _ hI' hρ']
  have hU_ev : (fun p : ℝ × ℝ ↦ U p.1 p.2 t) =ᶠ[𝓝 (x, y)] fun p ↦ U_sm p.1 p.2 :=
    Filter.eventually_of_mem ((isOpen_ne.inter
      (hI.preimage ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)).mem_nhds
      ⟨hxy, hmemI⟩) fun p hp ↦ hU_eq hp.1 hp.2
  have hU_sm_reg : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ U_sm p.1 p.2) (x, y) :=
    (((Complex.ofRealCLM.contDiff.contDiffAt.comp (Real.sqrt (x ^ 2 + y ^ 2))
      (hrt ▸ (hh ρ hρ).1)).comp (x, y) (contDiffAt_sqrt_normSq hxy)).mul
      (contDiffAt_angularPhase n s hxy)).mul contDiffAt_const
  have hlap := laplacian2D_polar_general U hρ.ne'
    (by rw [hx, hy]; exact hU_sm_reg.congr_of_eventuallyEq hU_ev)
  let u : ℝ → ℝ → ℝ → ℂ := fun ρ' θ' t' ↦ U (ρ' * Real.cos θ') (ρ' * Real.sin θ') t'
  have hu_pol : ∀ {r θ' : ℝ}, r ∈ I → 0 < r →
      u r θ' t = (h r : ℂ) * Complex.exp (((s * (n : ℝ) * θ' : ℝ) : ℂ) * Complex.I) * E_t :=
    fun {r θ'} hrI hr ↦ by
      have hne : (r * Real.cos θ', r * Real.sin θ') ≠ (0, 0) := fun h0 ↦ by
        have h1 := Real.cos_sq_add_sin_sq θ'
        rw [(mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hr.ne',
          (mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hr.ne'] at h1; norm_num at h1
      dsimp only [u]; rw [hU_eq hne (by rwa [sqrt_sq_add_sq_polar hr])]
      dsimp only [U_sm, Φ]; rw [angularPhase_polar n hs hr, sqrt_sq_add_sq_polar hr]
  have hh_diff : DifferentiableAt ℝ (deriv h) ρ :=
    (((hh ρ hρ).1.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hrad_ev : (fun r ↦ r • pdx u r θ t) =ᶠ[𝓝 ρ]
      fun r ↦ ((r * deriv h r : ℝ) : ℂ) * (E_θ * E_t) := by
    filter_upwards [(hI.inter isOpen_Ioi).mem_nhds ⟨hρI, hρ⟩] with r ⟨hrI, hr⟩
    have hu_ev_r : (fun r' ↦ u r' θ t) =ᶠ[𝓝 r] fun r' ↦ (h r' : ℂ) * (E_θ * E_t) :=
      Filter.eventually_of_mem ((hI.inter isOpen_Ioi).mem_nhds ⟨hrI, hr⟩) fun r' ⟨h1, h2⟩ ↦ by
        dsimp only; rw [hu_pol h1 h2, mul_assoc]
    have hdh : HasDerivAt (fun r' ↦ (h r' : ℂ) * (E_θ * E_t))
        (Complex.ofReal (deriv h r) * (E_θ * E_t)) r :=
      ((hh r hr).1.differentiableAt two_ne_zero).hasDerivAt.ofReal_comp.mul_const (E_θ * E_t)
    rw [pdx_apply, hu_ev_r.deriv_eq, hdh.deriv, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  have hrad_val : ρ⁻¹ • deriv (fun r ↦ r • pdx u r θ t) ρ =
      ((deriv (deriv h) ρ + ρ⁻¹ * deriv h ρ : ℝ) : ℂ) * (E_θ * E_t) := by
    have hd_prod : HasDerivAt (fun r ↦ ((r * deriv h r : ℝ) : ℂ) * (E_θ * E_t))
        (((deriv h ρ + ρ * deriv (deriv h) ρ : ℝ) : ℂ) * (E_θ * E_t)) ρ := by
      simpa [one_mul] using ((hasDerivAt_id' ρ).mul hh_diff.hasDerivAt).ofReal_comp.mul_const _
    rw [hrad_ev.deriv_eq, hd_prod.deriv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; field_simp [hρ.ne']; ring
  have hang_val : ρ⁻¹ ^ 2 • pdy (pdy u) ρ θ t =
      ((-(s * (n : ℝ)) ^ 2 * ρ⁻¹ ^ 2 * h ρ : ℝ) : ℂ) * (E_θ * E_t) := by
    have hlin : ∀ θ' : ℝ, HasDerivAt (fun ψ : ℝ ↦ (((s * (n : ℝ) * ψ : ℝ) : ℂ) * Complex.I))
        (((s * (n : ℝ) : ℝ) : ℂ) * Complex.I) θ' := fun θ' ↦ by
      simpa [one_mul] using
        (((hasDerivAt_id' θ').const_mul (s * (n : ℝ))).ofReal_comp).mul_const Complex.I
    have hpdy1 : (fun θ' ↦ pdy u ρ θ' t) = fun θ' ↦
        (h ρ : ℂ) * ((((s * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((s * (n : ℝ) * θ' : ℝ) : ℂ) * Complex.I)) * E_t :=
      funext fun θ' ↦ by
        rw [pdy_apply, show (fun ψ ↦ u ρ ψ t) =
            fun ψ ↦ (h ρ : ℂ) * Complex.exp (((s * (n : ℝ) * ψ : ℝ) : ℂ) * Complex.I) * E_t from
          funext fun ψ ↦ hu_pol hρI hρ]
        exact (((hlin θ').cexp.const_mul (h ρ : ℂ)).mul_const E_t).congr_deriv (by ring) |>.deriv
    have hD2 : HasDerivAt (fun θ' ↦ pdy u ρ θ' t) ((h ρ : ℂ) * ((((s * (n : ℝ) : ℝ) : ℂ) *
        Complex.I) * ((((s * (n : ℝ) : ℝ) : ℂ) * Complex.I) * E_θ)) * E_t) θ := by
      rw [hpdy1]
      exact ((((hlin θ).cexp.const_mul (((s * (n : ℝ) : ℝ) : ℂ) * Complex.I)).const_mul
        (h ρ : ℂ)).mul_const E_t).congr_deriv (by ring)
    rw [pdy_apply, hD2.deriv, Complex.real_smul]; push_cast
    linear_combination (ρ⁻¹ : ℂ) ^ 2 * (h ρ : ℂ) * ((s : ℂ) * (n : ℂ)) ^ 2 * E_θ * E_t *
      Complex.I_sq
  have hΦxy : Φ x y = E_θ := by rw [← hx, ← hy]; exact angularPhase_polar n hs hρ
  have hpdt_val : Complex.I * pdt w x y t = ((-(b * r₀ ρ) : ℝ) : ℂ) * (E_θ * E_t) := by
    have hlin : HasDerivAt (fun t' : ℝ ↦ (((b * t' + C₃ : ℝ) : ℂ) * Complex.I))
        ((b : ℂ) * Complex.I) t := by
      simpa [one_mul] using
        ((((hasDerivAt_id' t).const_mul b).add_const C₃).ofReal_comp).mul_const Complex.I
    have hwt : HasDerivAt (fun t' ↦ w x y t')
        (((r₀ ρ : ℂ) * E_θ) * (E_t * ((b : ℂ) * Complex.I))) t := by
      dsimp only [w]; rw [hrt, hΦxy]; exact hlin.cexp.const_mul ((r₀ ρ : ℂ) * E_θ)
    rw [pdt_apply, hwt.deriv]; push_cast
    linear_combination (b : ℂ) * (r₀ ρ : ℂ) * E_θ * E_t * Complex.I_sq
  have hpot_val : ((a * f ‖w x y t‖ + b : ℝ) : ℂ) * w x y t =
      ((a * h ρ + b * r₀ ρ : ℝ) : ℂ) * (E_θ * E_t) := by
    have hnorm : ‖w x y t‖ = r₀ ρ := by
      dsimp only [w]
      rw [hrt, hΦxy, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hr_nonneg ρ hρI hρ), Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    rw [hnorm]; dsimp only [w]
    rw [hrt, hΦxy, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      show (a * f (r₀ ρ) + b) * r₀ ρ = a * h ρ + b * r₀ ρ by rw [← hr_eq ρ hρI hρ]; ring,
      mul_assoc]
  have hlap_xy : laplacian2D U x y t =
      ((deriv (deriv h) ρ + ρ⁻¹ * deriv h ρ - (s * (n : ℝ)) ^ 2 * ρ⁻¹ ^ 2 * h ρ : ℝ) : ℂ) *
        (E_θ * E_t) := by
    rw [← hx, ← hy, ← hlap, hrad_val, hang_val, ← add_mul, ← Complex.ofReal_add]; congr 2; ring
  change DifferentiableAt ℝ (fun t' ↦ w x y t') t ∧
    ContDiffAt ℝ 2 (fun x' ↦ U x' y t) x ∧
    ContDiffAt ℝ 2 (fun y' ↦ U x y' t) y ∧
    Complex.I * pdt w x y t + laplacian2D U x y t + ((a * f ‖w x y t‖ + b : ℝ) : ℂ) * w x y t = 0
  have hU_reg_xy : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 t) (x, y) :=
    hU_sm_reg.congr_of_eventuallyEq hU_ev
  have hwt_diff : DifferentiableAt ℝ (fun t' ↦ w x y t') t :=
    ((((((hasDerivAt_id' t).const_mul b).add_const C₃).ofReal_comp).mul_const Complex.I).cexp
      |>.const_mul ((r₀ (Real.sqrt (x ^ 2 + y ^ 2)) : ℂ) * Φ x y)).differentiableAt
  refine ⟨hwt_diff,
    hU_reg_xy.comp x (contDiffAt_id.prodMk contDiffAt_const),
    hU_reg_xy.comp y (contDiffAt_const.prodMk contDiffAt_id), ?_⟩
  rw [hpdt_val, hlap_xy, hpot_val, ← add_mul, ← add_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_add, show -(b * r₀ ρ) + (deriv (deriv h) ρ + ρ⁻¹ * deriv h ρ -
      (s * (n : ℝ)) ^ 2 * ρ⁻¹ ^ 2 * h ρ) + (a * h ρ + b * r₀ ρ) =
      ρ⁻¹ ^ 2 * (ρ ^ 2 * deriv (deriv h) ρ + ρ * deriv h ρ +
        (a * ρ ^ 2 - (s * (n : ℝ)) ^ 2) * h ρ) by field_simp [hρ.ne']; ring,
    (hh ρ hρ).2, mul_zero, Complex.ofReal_zero, zero_mul]

end Helpers

section Section43TimePeriodic

/-- Equivalence `(e01)`–`(e02)` for the radially symmetric amplitude-phase system `(eq04b)`
with `r(ρ, t) = r₀(ρ)` and `φ(ρ, t) = C₁ t + C₂` on `I ×ˢ Set.univ`. -/
theorem solvesRadialPolarSystemOn_e01_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ)
    (I : Set ℝ) (r₀ : ℝ → ℝ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    SolvesRadialPolarSystemOn f g (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ) (fun _ t ↦ C₁ * t + C₂) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ ∈ I, 0 < ρ → radialOp h ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  rw [solvesRadialPolarSystemOn_iff]; dsimp only
  have hdt : ∀ t : ℝ, deriv (fun t' ↦ C₁ * t' + C₂) t = C₁ := fun t ↦ by simp
  have hrad0 : ∀ ρ t : ℝ, radialOp (fun _ ↦ C₁ * t + C₂) ρ = 0 := fun _ _ ↦ by
    simp [radialOp_apply]
  refine ⟨fun h ρ hρI hρ ↦ ?_, fun h ρ t hρ hmem ↦ ?_⟩
  · have h0 := (h ρ 0 hρ ⟨hρI, Set.mem_univ _⟩).2.2.2.2
    simp only [hdt, deriv_const, zero_pow two_ne_zero, mul_zero, sub_zero] at h0
    linear_combination h0.1
  · refine ⟨differentiableAt_const _,
      ((hasDerivAt_id t).const_mul C₁ |>.add_const C₂).differentiableAt,
      hh_reg ρ hmem.1 hρ, contDiffAt_const, ?_⟩
    have h0 := h ρ hmem.1 hρ
    rw [hrad0 ρ t]; simp only [hdt, deriv_const, mul_zero, add_zero, and_true]
    linear_combination h0

/-- Global equivalence `(e01)`–`(e02)` on `ρ > 0` for `SolvesRadialPolarSystem`. -/
theorem solvesRadialPolarSystem_e01_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ) (r₀ : ℝ → ℝ)
    (hh_reg : ∀ ρ : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    SolvesRadialPolarSystem f g (fun ρ _ ↦ r₀ ρ) (fun _ t ↦ C₁ * t + C₂) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ : ℝ, 0 < ρ → radialOp h ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  rw [solvesRadialPolarSystem_iff_on_univ, ← Set.univ_prod_univ,
    solvesRadialPolarSystemOn_e01_iff f g C₁ C₂ Set.univ r₀ (fun ρ _ hρ ↦ hh_reg ρ hρ)]; simp

/-- Equivalence between `(e02)` on an open radial set `I` and the radial NLSE `(eq01c)` for
`w(ρ, t) = r₀(ρ) exp(i (C₁ t + C₂))`. -/
theorem solvesRadialNLSE2DOn_e01_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ) {I : Set ℝ} (hI : IsOpen I)
    (r₀ : ℝ → ℝ) (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    SolvesRadialNLSE2DOn f g (I ×ˢ Set.univ)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ ∈ I, 0 < ρ → radialOp h ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  rw [solvesRadialNLSE2DOn_polarWave_iff f g (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ)
      (fun _ t ↦ C₁ * t + C₂) (hI.prod isOpen_univ)
      (fun ρ _ hρ hm ↦ hr_nonneg ρ hm.1 hρ) (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun _ t _ _ ↦ ((hasDerivAt_id t).const_mul C₁ |>.add_const C₂).differentiableAt)
      (fun ρ _ hρ hm ↦ hh_reg ρ hm.1 hρ) (fun _ _ _ _ ↦ contDiffAt_const),
    solvesRadialPolarSystemOn_e01_iff f g C₁ C₂ I r₀ hh_reg]

/-- Global equivalence between `(e02)` on `ρ > 0` and `SolvesRadialNLSE2D`. -/
theorem solvesRadialNLSE2D_e01_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ) (r₀ : ℝ → ℝ)
    (hr_nonneg : ∀ ρ : ℝ, 0 < ρ → 0 ≤ r₀ ρ)
    (hh_reg : ∀ ρ : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    SolvesRadialNLSE2D f g
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ : ℝ, 0 < ρ → radialOp h ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  rw [solvesRadialNLSE2D_iff_on_univ, ← Set.univ_prod_univ, solvesRadialNLSE2DOn_e01_iff f g C₁ C₂
    isOpen_univ r₀ (fun ρ _ hρ ↦ hr_nonneg ρ hρ) (fun ρ _ hρ ↦ hh_reg ρ hρ)]; simp

/-- Cartesian lift of `(e01)`–`(e02)`: equivalence between `(e02)` on an open radial set `I` and
`SolvesNLSE2DOn` on `{(x, y, t) | (x, y) ≠ (0, 0) ∧ √(x² + y²) ∈ I}`. -/
theorem solvesNLSE2DOn_e01_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ) {I : Set ℝ} (hI : IsOpen I)
    (r₀ : ℝ → ℝ) (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
          Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
        (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2))) (fun _ _ t ↦ C₁ * t + C₂)) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ ∈ I, 0 < ρ → radialOp h ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  let w_rad : ℝ → ℝ → ℂ :=
    fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)
  have hEq : polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2))) (fun _ _ t ↦ C₁ * t + C₂) =
      fun x y t ↦ w_rad (Real.sqrt (x ^ 2 + y ^ 2)) t := by ext x y t; rw [polarWave_apply]
  have hSet : {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I} =
      {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
        (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2), p.2.2) ∈ I ×ˢ Set.univ} := by ext p; simp
  rw [hEq, hSet, solvesNLSE2DOn_radialLift_on_iff f g (I ×ˢ Set.univ) w_rad
      (fun ρ t hρ hm ↦ contDiffAt_radialWave C₁ C₂ hI hr_nonneg hh_reg hρ hm.1),
    solvesRadialNLSE2DOn_e01_iff f g C₁ C₂ hI r₀ hr_nonneg hh_reg]

end Section43TimePeriodic

section Section43ErrataAndRepairs

private lemma e01_counterexample_neg (f g r₀ : ℝ → ℝ) (C₁ C₂ ρ : ℝ) (hρ : 0 < ρ)
    (hr_nonneg : ∀ ρ', 0 < ρ' → 0 ≤ r₀ ρ')
    (hh_reg : ∀ ρ', 0 < ρ' → ContDiffAt ℝ 2 (fun s ↦ r₀ s * f (r₀ s)) ρ')
    (hne : radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) ≠ 0) :
    ¬ SolvesRadialPolarSystem f g (fun ρ' _ ↦ r₀ ρ') (fun _ t ↦ C₁ * t + C₂) ∧
      ¬ SolvesRadialNLSE2D f g
          (fun ρ' t ↦ (r₀ ρ' : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      ¬ SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
            (fun _ _ t ↦ C₁ * t + C₂)) := by
  have hnot_pol : ¬ SolvesRadialPolarSystem f g (fun ρ' _ ↦ r₀ ρ') (fun _ t ↦ C₁ * t + C₂) :=
    fun hsol ↦ hne (((solvesRadialPolarSystem_e01_iff f g C₁ C₂ r₀ hh_reg).mp hsol) ρ hρ)
  have hnot_rad : ¬ SolvesRadialNLSE2D f g
      (fun ρ' t ↦ (r₀ ρ' : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)) :=
    fun hsol ↦ hnot_pol ((solvesRadialPolarSystem_e01_iff f g C₁ C₂ r₀ hh_reg).mpr
      ((solvesRadialNLSE2D_e01_iff f g C₁ C₂ r₀ hr_nonneg hh_reg).mp hsol))
  refine ⟨hnot_pol, hnot_rad, fun hsol ↦ hne ?_⟩
  have hiff := solvesNLSE2DOn_e01_iff f g C₁ C₂ isOpen_univ r₀
    (fun ρ' _ hρ' ↦ hr_nonneg ρ' hρ') (fun ρ' _ hρ' ↦ hh_reg ρ' hρ')
  rw [show {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
      Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ (Set.univ : Set ℝ)} =
      {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)} from by ext p; simp] at hiff
  exact (hiff.mp hsol) ρ (Set.mem_univ _) hρ

/-- Exact computation for Example 9: `radialOp (fun ρ ↦ a * ρ ^ 2 + b) ρ = 4 * a` for `ρ ≠ 0`. -/
theorem radialOp_quad (a b : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    radialOp (fun r ↦ a * r ^ 2 + b) ρ = 4 * a := by
  have hd1 : ∀ r : ℝ, HasDerivAt (fun r' ↦ a * r' ^ 2 + b) (2 * a * r) r := fun r ↦
    (((hasDerivAt_pow 2 r).const_mul a).add_const b).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun r ↦ r * deriv (fun r' ↦ a * r' ^ 2 + b) r) (4 * a * ρ) ρ := by
    rw [show (fun r : ℝ ↦ r * deriv (fun r' ↦ a * r' ^ 2 + b) r) = fun r ↦ 2 * a * r ^ 2 from
      funext fun r ↦ by rw [(hd1 r).deriv]; ring]
    exact ((hasDerivAt_pow 2 ρ).const_mul (2 * a)).congr_deriv (by ring)
  rw [radialOp_eq_of_hasDerivAt hd2]; field_simp [hρ]

/-- **Source Sign Discrepancy 1 (`(eq91*)`)**: The compiled formula
`g = C₁ + radialOp h ρ * r⁻¹` fails `(e02)`, `SolvesRadialPolarSystem`, `SolvesRadialNLSE2D`, and
`SolvesNLSE2DOn`. Witness: `f ≡ 1`, `C₁ = 0`, `h(ρ) = ρ² + 1`, `r₀ = h`, `g(r) = 4 r⁻¹`, residual
`8 ≠ 0` at `ρ = 1`. -/
theorem eq91star_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 1
    let C₁ : ℝ := 0
    let h : ℝ → ℝ := fun ρ ↦ ρ ^ 2 + 1
    let r₀ : ℝ → ℝ := h
    let g : ℝ → ℝ := fun r ↦ 4 * r⁻¹
    (∀ ρ : ℝ, 0 < ρ →
        r₀ ρ * f (r₀ ρ) = h ρ ∧ 0 < r₀ ρ ∧ g (r₀ ρ) = C₁ + radialOp h ρ * (r₀ ρ)⁻¹) ∧
      radialOp h 1 - C₁ * r₀ 1 + r₀ 1 * g (r₀ 1) = 8 ∧
      ¬ SolvesRadialPolarSystem f g (fun ρ _ ↦ r₀ ρ) (fun _ _ ↦ 0) ∧
      ¬ SolvesRadialNLSE2D f g
          (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + 0 : ℝ) : ℂ) * Complex.I)) ∧
      ¬ SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2))) (fun _ _ _ ↦ 0)) := by
  dsimp only
  have hrad : ∀ ρ : ℝ, 0 < ρ → radialOp (fun ρ' ↦ ρ' ^ 2 + 1) ρ = 4 := fun ρ hρ ↦ by
    simpa [one_mul] using radialOp_quad 1 1 hρ.ne'
  have hres : radialOp (fun ρ ↦ ρ ^ 2 + 1) 1 - 0 * (1 ^ 2 + 1) +
      (1 ^ 2 + 1) * (4 * (1 ^ 2 + 1)⁻¹) = 8 := by rw [hrad 1 zero_lt_one]; norm_num
  have hne : radialOp (fun ρ' ↦ (ρ' ^ 2 + 1) * 1) 1 - 0 * (1 ^ 2 + 1) +
      (1 ^ 2 + 1) * (4 * (1 ^ 2 + 1)⁻¹) ≠ 0 := by
    rw [show (fun ρ' : ℝ ↦ (ρ' ^ 2 + 1) * 1) = fun ρ' ↦ ρ' ^ 2 + 1 from funext fun _ ↦ mul_one _,
      hres]; norm_num
  have hneg := e01_counterexample_neg (fun _ ↦ 1) (fun r ↦ 4 * r⁻¹) (fun ρ ↦ ρ ^ 2 + 1) 0 0 1
    zero_lt_one (fun ρ _ ↦ by positivity)
    (fun ρ _ ↦ (((contDiff_id.pow 2).add contDiff_const).mul contDiff_const).contDiffAt) hne
  refine ⟨fun ρ hρ ↦ ⟨mul_one _, by positivity, by rw [hrad ρ hρ, zero_add]⟩, hres,
    by simpa using hneg.1, hneg.2.1, by simpa using hneg.2.2⟩

/-- **Sharp repair of `(eq91*)` (polar system)**: Setting `g(r₀ ρ) = C₁ - radialOp h ρ * r₀(ρ)⁻¹`
on an open radial set `I` with `h` `C^2` solves `(e02)` and `SolvesRadialPolarSystemOn`. -/
theorem radialTimePeriodic_semiInverse_repaired_polar (f g h r₀ : ℝ → ℝ) (C₁ C₂ : ℝ)
    {I : Set ℝ} (hI : IsOpen I)
    (hr_ne : ∀ ρ ∈ I, 0 < ρ → r₀ ρ ≠ 0)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) = h ρ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 h ρ)
    (hg_eq : ∀ ρ ∈ I, 0 < ρ → g (r₀ ρ) = C₁ - radialOp h ρ * (r₀ ρ)⁻¹) :
    (∀ ρ ∈ I, 0 < ρ →
        radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0) ∧
      SolvesRadialPolarSystemOn f g (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ)
        (fun _ t ↦ C₁ * t + C₂) := by
  have hode : ∀ ρ ∈ I, 0 < ρ →
      radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
    intro ρ hρI hρ
    rw [radialOp_congr_of_isOpen hI hr_eq hρI hρ, hg_eq ρ hρI hρ]
    field_simp [hr_ne ρ hρI hρ]; ring
  have hh_reg' : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ :=
    fun ρ hρI hρ ↦ (radial_comp_ode_transfer hI hr_eq hρI hρ (hh_reg ρ hρI hρ)).1
  exact ⟨hode, (solvesRadialPolarSystemOn_e01_iff f g C₁ C₂ I r₀ hh_reg').mpr hode⟩

/-- **Sharp repair of `(eq91*)` (full radial and lifted 2D NLSE)**: Under
`g(r₀ ρ) = C₁ - radialOp h ρ * r₀(ρ)⁻¹` with `0 < r₀ ρ` and `h` `C^2` on open `I`,
`(e02)`, `SolvesRadialPolarSystemOn`, `SolvesRadialNLSE2DOn`, and `SolvesNLSE2DOn` all hold. -/
theorem radialTimePeriodic_semiInverse_repaired (f g h r₀ : ℝ → ℝ) (C₁ C₂ : ℝ)
    {I : Set ℝ} (hI : IsOpen I)
    (hr_pos : ∀ ρ ∈ I, 0 < ρ → 0 < r₀ ρ)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) = h ρ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 h ρ)
    (hg_eq : ∀ ρ ∈ I, 0 < ρ → g (r₀ ρ) = C₁ - radialOp h ρ * (r₀ ρ)⁻¹) :
    (∀ ρ ∈ I, 0 < ρ →
        radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0) ∧
      SolvesRadialPolarSystemOn f g (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ)
        (fun _ t ↦ C₁ * t + C₂) ∧
      SolvesRadialNLSE2DOn f g (I ×ˢ Set.univ)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
            Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
            (fun _ _ t ↦ C₁ * t + C₂)) := by
  have hpol := radialTimePeriodic_semiInverse_repaired_polar f g h r₀ C₁ C₂ hI
    (fun ρ hρI hρ ↦ (hr_pos ρ hρI hρ).ne') hr_eq hh_reg hg_eq
  have hh_reg' : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ :=
    fun ρ hρI hρ ↦ (radial_comp_ode_transfer hI hr_eq hρI hρ (hh_reg ρ hρI hρ)).1
  have hnonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ := fun ρ hρI hρ ↦ (hr_pos ρ hρI hρ).le
  exact ⟨hpol.1, hpol.2,
    (solvesRadialNLSE2DOn_e01_iff f g C₁ C₂ hI r₀ hnonneg hh_reg').mpr hpol.1,
    (solvesNLSE2DOn_e01_iff f g C₁ C₂ hI r₀ hnonneg hh_reg').mpr hpol.1⟩

/-- **Source Sign Discrepancy 2 (Example 9 `(eq93xx)`)**: With `h(ρ) = a ρ² + b`
(`a = 1, b = 1, f ≡ 1, C₁ = 0`), the compiled potential `g(r) = C₁ + 4 a r⁻¹` fails `(e02)`,
`SolvesRadialPolarSystem`, `SolvesRadialNLSE2D`, and `SolvesNLSE2DOn` (residual `8 ≠ 0` at
`ρ = 1`). -/
theorem example9_counterexample :
    let a : ℝ := 1
    let b : ℝ := 1
    let C₁ : ℝ := 0
    let f : ℝ → ℝ := fun _ ↦ 1
    let r₀ : ℝ → ℝ := fun ρ ↦ a * ρ ^ 2 + b
    let g : ℝ → ℝ := fun r ↦ C₁ + 4 * a * r⁻¹
    (∀ ρ : ℝ, 0 < ρ → r₀ ρ * f (r₀ ρ) = a * ρ ^ 2 + b ∧ 0 < r₀ ρ) ∧
      radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) 1 - C₁ * r₀ 1 + r₀ 1 * g (r₀ 1) = 8 ∧
      ¬ SolvesRadialPolarSystem f g (fun ρ _ ↦ r₀ ρ) (fun _ t ↦ C₁ * t + 0) ∧
      ¬ SolvesRadialNLSE2D f g
          (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + 0 : ℝ) : ℂ) * Complex.I)) ∧
      ¬ SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
            (fun _ _ t ↦ C₁ * t + 0)) := by
  have h := eq91star_counterexample; dsimp only at h ⊢
  refine ⟨fun ρ hρ ↦ ⟨by simp [one_mul], by simpa using (h.1 ρ hρ).2.1⟩, ?_⟩
  simpa [one_mul, zero_mul, zero_add] using h.2

/-- **Sharp repair of Example 9 (`(eq93xx)`)**: With `g(r) = C₁ - 4 a r⁻¹`, any `r₀` solving
`r₀(ρ) f(r₀(ρ)) = a ρ² + b` with `r₀(ρ) > 0` on an open radial set `I` solves `(e02)`,
`SolvesRadialPolarSystemOn`, `SolvesRadialNLSE2DOn`, and `SolvesNLSE2DOn`. -/
theorem example9_repaired (a b C₁ C₂ : ℝ) (f r₀ : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hr_pos : ∀ ρ ∈ I, 0 < ρ → 0 < r₀ ρ)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) = a * ρ ^ 2 + b) :
    let g : ℝ → ℝ := fun r ↦ C₁ - 4 * a * r⁻¹
    (∀ ρ ∈ I, 0 < ρ →
        radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0) ∧
      SolvesRadialPolarSystemOn f g (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ)
        (fun _ t ↦ C₁ * t + C₂) ∧
      SolvesRadialNLSE2DOn f g (I ×ˢ Set.univ)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
            Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
            (fun _ _ t ↦ C₁ * t + C₂)) :=
  radialTimePeriodic_semiInverse_repaired f (fun r ↦ C₁ - 4 * a * r⁻¹)
    (fun ρ ↦ a * ρ ^ 2 + b) r₀ C₁ C₂ hI hr_pos hr_eq
    (fun ρ _ _ ↦ ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffAt)
    (fun ρ _ hρ ↦ by rw [radialOp_quad a b hρ.ne'])

/-- Non-vacuous global witness for the repaired Example 9 (`f ≡ 1`, `a > 0`, `b ≥ 0`). -/
theorem example9_repaired_witness {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (C₁ C₂ : ℝ) :
    let r₀ : ℝ → ℝ := fun ρ ↦ a * ρ ^ 2 + b
    let g : ℝ → ℝ := fun r ↦ C₁ - 4 * a * r⁻¹
    (∀ ρ : ℝ, 0 < ρ → 0 < r₀ ρ ∧ r₀ ρ * (1 : ℝ) = a * ρ ^ 2 + b) ∧
      SolvesRadialNLSE2DStandard g
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DStandardOn g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
        (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2))) (fun _ _ t ↦ C₁ * t + C₂)) := by
  have hrep := example9_repaired a b C₁ C₂ (fun _ ↦ 1) (fun ρ ↦ a * ρ ^ 2 + b) isOpen_univ
    (fun ρ _ hρ ↦ by positivity) (fun ρ _ _ ↦ mul_one _)
  refine ⟨fun ρ hρ ↦ ⟨by positivity, mul_one _⟩, ?_, ?_⟩
  · rw [← solvesRadialNLSE2D_one_iff, solvesRadialNLSE2D_iff_on_univ, ← Set.univ_prod_univ]
    exact hrep.2.2.1
  · rw [← solvesNLSE2DOn_one_iff]; simpa [Set.mem_univ, and_true] using hrep.2.2.2

/-- Exact computation for Example 10:
`radialOp (fun ρ ↦ (a * ρ ^ 2 + b)⁻¹) ρ = 4 a h² - 8 a b h³` whenever `ρ ≠ 0` and
`a ρ² + b ≠ 0`. -/
theorem radialOp_inv_quad (a b : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (hab : a * ρ ^ 2 + b ≠ 0) :
    radialOp (fun r ↦ (a * r ^ 2 + b)⁻¹) ρ =
      4 * a * ((a * ρ ^ 2 + b)⁻¹) ^ 2 - 8 * a * b * ((a * ρ ^ 2 + b)⁻¹) ^ 3 := by
  let q : ℝ → ℝ := fun r ↦ a * r ^ 2 + b
  have hq_cont : Continuous q := (continuous_const.mul (continuous_pow 2)).add continuous_const
  have hq_deriv : ∀ r : ℝ, HasDerivAt q (2 * a * r) r := fun r ↦
    (((hasDerivAt_pow 2 r).const_mul a).add_const b).congr_deriv (by ring)
  have hinv_ev : (fun r ↦ r * deriv (fun r' ↦ (q r')⁻¹) r) =ᶠ[𝓝 ρ]
      fun r ↦ -2 * a * r ^ 2 / q r ^ 2 := by
    filter_upwards [hq_cont.continuousAt.eventually_ne hab] with r hr
    rw [((hq_deriv r).fun_inv hr).deriv]; ring
  have hnum : HasDerivAt (fun r ↦ -2 * a * r ^ 2) (-4 * a * ρ) ρ :=
    ((hasDerivAt_pow 2 ρ).const_mul (-2 * a)).congr_deriv (by ring)
  have hden : HasDerivAt (fun r ↦ q r ^ 2) (2 * q ρ * (2 * a * ρ)) ρ :=
    ((hq_deriv ρ).pow 2).congr_deriv (by ring)
  rw [radialOp_apply, hinv_ev.deriv_eq, (hnum.fun_div hden (pow_ne_zero 2 hab)).deriv]
  dsimp only [q]; field_simp [hρ, hab]; ring

/-- **Source Sign Discrepancy 3 (Example 10 `(eq93)`)**: With `h(ρ) = (a ρ² + b)⁻¹`
(`a = 1, b = 0, f ≡ 1, C₁ = 0`), the compiled potential
`g(r) = C₁ + 4 a r f(r)² - 8 a b r² f(r)³` fails `(e02)`, `SolvesRadialPolarSystem`,
`SolvesRadialNLSE2D`, and `SolvesNLSE2DOn` (residual `8 ≠ 0` at `ρ = 1`). -/
theorem example10_counterexample :
    let a : ℝ := 1
    let b : ℝ := 0
    let C₁ : ℝ := 0
    let f : ℝ → ℝ := fun _ ↦ 1
    let r₀ : ℝ → ℝ := fun ρ ↦ (a * ρ ^ 2 + b)⁻¹
    let g : ℝ → ℝ := fun r ↦ C₁ + 4 * a * r * f r ^ 2 - 8 * a * b * r ^ 2 * f r ^ 3
    (∀ ρ : ℝ, 0 < ρ → a * ρ ^ 2 + b ≠ 0 ∧ r₀ ρ * f (r₀ ρ) = (a * ρ ^ 2 + b)⁻¹ ∧ 0 < r₀ ρ) ∧
      radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) 1 - C₁ * r₀ 1 + r₀ 1 * g (r₀ 1) = 8 ∧
      ¬ SolvesRadialPolarSystem f g (fun ρ _ ↦ r₀ ρ) (fun _ _ ↦ 0) ∧
      ¬ SolvesRadialNLSE2D f g
          (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + 0 : ℝ) : ℂ) * Complex.I)) ∧
      ¬ SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2))) (fun _ _ _ ↦ 0)) := by
  dsimp only
  let r₀ : ℝ → ℝ := fun ρ ↦ ((1 : ℝ) * ρ ^ 2 + 0)⁻¹
  let g : ℝ → ℝ := fun r ↦ 0 + 4 * 1 * r * (1 : ℝ) ^ 2 - 8 * 1 * 0 * r ^ 2 * (1 : ℝ) ^ 3
  have hrad1 : radialOp (fun ρ' ↦ r₀ ρ' * 1) 1 = 4 := by
    rw [show (fun ρ' ↦ r₀ ρ' * 1) = fun ρ' ↦ ((1 : ℝ) * ρ' ^ 2 + 0)⁻¹ from
        funext fun _ ↦ mul_one _,
      radialOp_inv_quad 1 0 one_ne_zero (by norm_num)]; norm_num
  have hres : radialOp (fun ρ' ↦ r₀ ρ' * 1) 1 - 0 * r₀ 1 + r₀ 1 * g (r₀ 1) = 8 := by
    rw [hrad1]; norm_num [r₀, g]
  have hreg : ∀ ρ : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * (1 : ℝ)) ρ := fun ρ hρ ↦
    (((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffAt.inv
      (by simp [hρ.ne'])).mul contDiffAt_const
  have hneg := e01_counterexample_neg (fun _ ↦ 1) g r₀ 0 0 1 zero_lt_one
    (fun ρ hρ ↦ by dsimp only [r₀]; positivity) hreg (by rw [hres]; norm_num)
  dsimp only [r₀, g] at hneg
  exact ⟨fun ρ hρ ↦ ⟨by simp [hρ.ne'], mul_one _, by positivity⟩, hres,
    by simpa only [zero_mul, zero_add] using hneg.1, hneg.2.1,
    by simpa only [zero_mul, zero_add] using hneg.2.2⟩

/-- **Sharp repair of Example 10 (`(eq93)`)**: With `g(r) = C₁ - 4 a r f(r)² + 8 a b r² f(r)³`,
any `r₀` solving `r₀(ρ) f(r₀(ρ)) = (a ρ² + b)⁻¹` with `r₀(ρ) > 0` and `a ρ² + b ≠ 0` on an open
radial set `I` solves `(e02)`, `SolvesRadialPolarSystemOn`, `SolvesRadialNLSE2DOn`, and
`SolvesNLSE2DOn`. -/
theorem example10_repaired (a b C₁ C₂ : ℝ) (f r₀ : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hab : ∀ ρ ∈ I, 0 < ρ → a * ρ ^ 2 + b ≠ 0)
    (hr_pos : ∀ ρ ∈ I, 0 < ρ → 0 < r₀ ρ)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) = (a * ρ ^ 2 + b)⁻¹) :
    let g : ℝ → ℝ := fun r ↦ C₁ - 4 * a * r * f r ^ 2 + 8 * a * b * r ^ 2 * f r ^ 3
    (∀ ρ ∈ I, 0 < ρ →
        radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0) ∧
      SolvesRadialPolarSystemOn f g (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ)
        (fun _ t ↦ C₁ * t + C₂) ∧
      SolvesRadialNLSE2DOn f g (I ×ˢ Set.univ)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
            Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
            (fun _ _ t ↦ C₁ * t + C₂)) := by
  refine radialTimePeriodic_semiInverse_repaired f
    (fun r ↦ C₁ - 4 * a * r * f r ^ 2 + 8 * a * b * r ^ 2 * f r ^ 3)
    (fun ρ ↦ (a * ρ ^ 2 + b)⁻¹) r₀ C₁ C₂ hI hr_pos hr_eq
    (fun ρ hρI hρ ↦ ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffAt.inv
      (hab ρ hρI hρ))
    (fun ρ hρI hρ ↦ ?_)
  rw [radialOp_inv_quad a b hρ.ne' (hab ρ hρI hρ), ← hr_eq ρ hρI hρ]
  field_simp [(hr_pos ρ hρI hρ).ne']; ring

/-- Non-vacuous global witness for the repaired Example 10 (`f ≡ 1`, `a > 0`, `b ≥ 0`). -/
theorem example10_repaired_witness {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (C₁ C₂ : ℝ) :
    let r₀ : ℝ → ℝ := fun ρ ↦ (a * ρ ^ 2 + b)⁻¹
    let g : ℝ → ℝ := fun r ↦ C₁ - 4 * a * r + 8 * a * b * r ^ 2
    (∀ ρ : ℝ, 0 < ρ → 0 < r₀ ρ ∧ r₀ ρ * (1 : ℝ) = (a * ρ ^ 2 + b)⁻¹) ∧
      SolvesRadialNLSE2DStandard g
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((C₁ * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DStandardOn g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
        (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2))) (fun _ _ t ↦ C₁ * t + C₂)) := by
  have hrep := example10_repaired a b C₁ C₂ (fun _ ↦ 1) (fun ρ ↦ (a * ρ ^ 2 + b)⁻¹) isOpen_univ
    (fun ρ _ hρ ↦ by positivity) (fun ρ _ hρ ↦ by positivity) (fun ρ _ _ ↦ mul_one _)
  rw [show (fun r : ℝ ↦ C₁ - 4 * a * r * (1 : ℝ) ^ 2 + 8 * a * b * r ^ 2 * (1 : ℝ) ^ 3) =
    fun r ↦ C₁ - 4 * a * r + 8 * a * b * r ^ 2 from funext fun _ ↦ by ring] at hrep
  refine ⟨fun ρ hρ ↦ ⟨by positivity, mul_one _⟩, ?_, ?_⟩
  · rw [← solvesRadialNLSE2D_one_iff, solvesRadialNLSE2D_iff_on_univ, ← Set.univ_prod_univ]
    exact hrep.2.2.1
  · rw [← solvesNLSE2DOn_one_iff]; simpa [Set.mem_univ, and_true] using hrep.2.2.2

end Section43ErrataAndRepairs

section Section43Example11

/-- Example 11 (`(eq94)`–`(eq95)`): When `g(r) = a f(r) + b` and `C₁ = b`, equation `(e02)` reduces
equivalently on `ρ > 0` to the linear ODE `h'' + ρ⁻¹ h' + a h = 0` for `h = r₀ f(r₀)`. -/
theorem example11_ode_iff (a b : ℝ) (f r₀ : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hh : DifferentiableAt ℝ (deriv fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ - b * r₀ ρ + r₀ ρ * (a * f (r₀ ρ) + b) = 0 ↔
      deriv (deriv fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ +
        ρ⁻¹ * deriv (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ + a * (r₀ ρ * f (r₀ ρ)) = 0 := by
  rw [radialOp_eq_add hρ.ne' hh]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Example 11 (`a > 0`): `h(ρ) = A₁ J₀(√a ρ) + A₂ Y₀(√a ρ)` is `C^2` and satisfies `(eq95)`
for all `ρ > 0`. -/
theorem example11_bessel_pos {a : ℝ} (ha : 0 < a) (A₁ A₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let h := fun ρ' ↦ A₁ * Real.besselJ 0 (Real.sqrt a * ρ') +
      A₂ * Real.besselY 0 (Real.sqrt a * ρ')
    ContDiffAt ℝ 2 h ρ ∧ deriv (deriv h) ρ + ρ⁻¹ * deriv h ρ + a * h ρ = 0 :=
  have hb := bessel_pos_ode ha 0 A₁ A₂ hρ
  ⟨hb.1, bessel_zero_ode_cancel hρ hb.2⟩

/-- Example 11 (`a < 0`): `h(ρ) = A₁ I₀(√|a| ρ) + A₂ K₀(√|a| ρ)` is `C^2` and satisfies `(eq95)`
for all `ρ > 0`. -/
theorem example11_bessel_neg {a : ℝ} (ha : a < 0) (A₁ A₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let h := fun ρ' ↦ A₁ * Real.besselI 0 (Real.sqrt |a| * ρ') +
      A₂ * Real.besselK 0 (Real.sqrt |a| * ρ')
    ContDiffAt ℝ 2 h ρ ∧ deriv (deriv h) ρ + ρ⁻¹ * deriv h ρ + a * h ρ = 0 :=
  have hb := bessel_neg_ode ha 0 A₁ A₂ hρ
  ⟨hb.1, bessel_zero_ode_cancel hρ hb.2⟩

private lemma example11_solves_of_ode (a b C₂ : ℝ) (f r₀ h : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) = h ρ)
    (hh : ∀ ρ, 0 < ρ → ContDiffAt ℝ 2 h ρ ∧ deriv (deriv h) ρ + ρ⁻¹ * deriv h ρ + a * h ρ = 0) :
    SolvesRadialPolarSystemOn f (fun r ↦ a * f r + b) (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ)
        (fun _ t ↦ b * t + C₂) ∧
      SolvesRadialNLSE2DOn f (fun r ↦ a * f r + b) (I ×ˢ Set.univ)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((b * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DOn f (fun r ↦ a * f r + b)
          {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
            (fun _ _ t ↦ b * t + C₂)) := by
  have hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ :=
    fun ρ hρI hρ ↦ (radial_comp_ode_transfer hI hr_eq hρI hρ (hh ρ hρ).1).1
  have hode : ∀ ρ ∈ I, 0 < ρ →
      radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ - b * r₀ ρ + r₀ ρ * (a * f (r₀ ρ) + b) = 0 := by
    intro ρ hρI hρ
    obtain ⟨_, hdiff, hd1, hd2⟩ := radial_comp_ode_transfer hI hr_eq hρI hρ (hh ρ hρ).1
    rw [example11_ode_iff a b f r₀ hρ hdiff, hd1, hd2, hr_eq ρ hρI hρ]
    exact (hh ρ hρ).2
  exact ⟨(solvesRadialPolarSystemOn_e01_iff f _ b C₂ I r₀ hh_reg).mpr hode,
    (solvesRadialNLSE2DOn_e01_iff f _ b C₂ hI r₀ hr_nonneg hh_reg).mpr hode,
    (solvesNLSE2DOn_e01_iff f _ b C₂ hI r₀ hr_nonneg hh_reg).mpr hode⟩

/-- Example 11 (`a > 0`): exact Bessel solution of `(eq94)` whenever
`r₀(ρ) f(r₀(ρ)) = A₁ J₀(√a ρ) + A₂ Y₀(√a ρ)` with `r₀ ≥ 0` on open `I`. -/
theorem example11_solves_pos {a : ℝ} (ha : 0 < a) (b C₂ A₁ A₂ : ℝ) (f r₀ : ℝ → ℝ)
    {I : Set ℝ} (hI : IsOpen I) (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ →
      r₀ ρ * f (r₀ ρ) = A₁ * Real.besselJ 0 (Real.sqrt a * ρ) +
        A₂ * Real.besselY 0 (Real.sqrt a * ρ)) :
    let g := fun r ↦ a * f r + b
    SolvesRadialPolarSystemOn f g (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ) (fun _ t ↦ b * t + C₂) ∧
      SolvesRadialNLSE2DOn f g (I ×ˢ Set.univ)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((b * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
            Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
            (fun _ _ t ↦ b * t + C₂)) :=
  example11_solves_of_ode a b C₂ f r₀
    (fun ρ' ↦ A₁ * Real.besselJ 0 (Real.sqrt a * ρ') + A₂ * Real.besselY 0 (Real.sqrt a * ρ'))
    hI hr_nonneg hr_eq (fun _ hρ ↦ example11_bessel_pos ha A₁ A₂ hρ)

/-- Example 11 (`a < 0`): exact modified-Bessel solution of `(eq94)` whenever
`r₀(ρ) f(r₀(ρ)) = A₁ I₀(√|a| ρ) + A₂ K₀(√|a| ρ)` with `r₀ ≥ 0` on open `I`. -/
theorem example11_solves_neg {a : ℝ} (ha : a < 0) (b C₂ A₁ A₂ : ℝ) (f r₀ : ℝ → ℝ)
    {I : Set ℝ} (hI : IsOpen I) (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ →
      r₀ ρ * f (r₀ ρ) = A₁ * Real.besselI 0 (Real.sqrt |a| * ρ) +
        A₂ * Real.besselK 0 (Real.sqrt |a| * ρ)) :
    let g := fun r ↦ a * f r + b
    SolvesRadialPolarSystemOn f g (I ×ˢ Set.univ) (fun ρ _ ↦ r₀ ρ) (fun _ t ↦ b * t + C₂) ∧
      SolvesRadialNLSE2DOn f g (I ×ˢ Set.univ)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((b * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DOn f g {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧
            Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
          (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2)))
            (fun _ _ t ↦ b * t + C₂)) :=
  example11_solves_of_ode a b C₂ f r₀
    (fun ρ' ↦ A₁ * Real.besselI 0 (Real.sqrt |a| * ρ') + A₂ * Real.besselK 0 (Real.sqrt |a| * ρ'))
    hI hr_nonneg hr_eq (fun _ hρ ↦ example11_bessel_neg ha A₁ A₂ hρ)

/-- Global non-vacuous witness for Example 11 (`a < 0`, `f ≡ 1`) via `I₀(√|a| ρ) ≥ 1 > 0` and
`K₀(√|a| ρ) > 0`. -/
theorem example11_witness_besselI {a : ℝ} (ha : a < 0) (b C₂ : ℝ)
    {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hsum : 0 < A₁ + A₂) :
    let r₀ : ℝ → ℝ := fun ρ ↦
      A₁ * Real.besselI 0 (Real.sqrt |a| * ρ) + A₂ * Real.besselK 0 (Real.sqrt |a| * ρ)
    (∀ ρ : ℝ, 0 < ρ → 0 < r₀ ρ) ∧
      SolvesRadialNLSE2DStandard (fun _ ↦ a + b)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((b * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DStandardOn (fun _ ↦ a + b) {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
        (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2))) (fun _ _ t ↦ b * t + C₂)) := by
  have hpos : ∀ ρ : ℝ, 0 < ρ →
      0 < A₁ * Real.besselI 0 (Real.sqrt |a| * ρ) + A₂ * Real.besselK 0 (Real.sqrt |a| * ρ) := by
    intro ρ hρ
    have hI0 : 0 < Real.besselI 0 (Real.sqrt |a| * ρ) := Real.besselI_zero_left_pos _
    have hK0 : 0 < Real.besselK 0 (Real.sqrt |a| * ρ) :=
      Real.besselK_pos 0 (mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr ha.ne)) hρ)
    rcases lt_or_eq_of_le hA₁ with h1 | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 hI0) (mul_nonneg hA₂ hK0.le)
    · rw [zero_add] at hsum; rw [zero_mul, zero_add]; exact mul_pos hsum hK0
  have hsol := example11_solves_neg ha b C₂ A₁ A₂ (fun _ ↦ 1)
    (fun ρ ↦ A₁ * Real.besselI 0 (Real.sqrt |a| * ρ) + A₂ * Real.besselK 0 (Real.sqrt |a| * ρ))
    isOpen_univ (fun ρ _ hρ ↦ (hpos ρ hρ).le) (fun ρ _ _ ↦ mul_one _)
  refine ⟨hpos, ?_, ?_⟩
  · rw [← solvesRadialNLSE2D_one_iff, solvesRadialNLSE2D_iff_on_univ, ← Set.univ_prod_univ]
    simpa [one_mul] using hsol.2.1
  · rw [← solvesNLSE2DOn_one_iff]; simpa [one_mul, Set.mem_univ, and_true] using hsol.2.2

/-- Non-vacuous witness for Example 11 (`a > 0`, `f ≡ 1`) on the maximal positivity disk
`0 < ρ < besselJZero 1 / √a` where `J₀(√a ρ) > 0`. -/
theorem example11_witness_besselJ {a : ℝ} (ha : 0 < a) (b C₂ : ℝ) :
    let I : Set ℝ := Set.Ioo 0 (Real.besselJZero 1 / Real.sqrt a)
    let r₀ : ℝ → ℝ := fun ρ ↦ Real.besselJ 0 (Real.sqrt a * ρ)
    0 < Real.besselJZero 1 / Real.sqrt a ∧ (∀ ρ ∈ I, 0 < r₀ ρ) ∧
      SolvesRadialNLSE2DStandardOn (fun _ ↦ a + b) (I ×ˢ Set.univ)
        (fun ρ t ↦ (r₀ ρ : ℂ) * Complex.exp (((b * t + C₂ : ℝ) : ℂ) * Complex.I)) ∧
      SolvesNLSE2DStandardOn (fun _ ↦ a + b)
        {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I}
        (polarWave (fun x y _ ↦ r₀ (Real.sqrt (x ^ 2 + y ^ 2))) (fun _ _ t ↦ b * t + C₂)) := by
  have hR_pos : 0 < Real.besselJZero 1 / Real.sqrt a :=
    div_pos (Real.besselJZero_pos le_rfl) (Real.sqrt_pos.mpr ha)
  have hpos : ∀ ρ ∈ Set.Ioo 0 (Real.besselJZero 1 / Real.sqrt a),
      0 < Real.besselJ 0 (Real.sqrt a * ρ) := by
    intro ρ ⟨hρ0, hρ1⟩
    have hx_pos : 0 < Real.sqrt a * ρ := mul_pos (Real.sqrt_pos.mpr ha) hρ0
    have hx_lt : Real.sqrt a * ρ < Real.besselJZero 1 :=
      (lt_div_iff₀' (Real.sqrt_pos.mpr ha)).mp hρ1
    by_contra hle
    have hcont : ContinuousOn (Real.besselJ 0) (Set.Icc 0 (Real.sqrt a * ρ)) := by
      simpa using (Real.continuous_besselJ_natCast 0).continuousOn.mono Set.Icc_subset_Ici_self
    obtain ⟨y, hy_mem, hy_zero⟩ := intermediate_value_Icc' hx_pos.le hcont
      ⟨not_lt.mp hle, by simp⟩
    have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 fun hy0 ↦ by
      rw [← hy0, Real.besselJ_zero_zero] at hy_zero; norm_num at hy_zero
    obtain ⟨k, hk1, hky⟩ := (Real.besselJ_zero_eq_zero_iff_exists_besselJZero hy_pos).mp hy_zero
    linarith [hy_mem.2, hx_lt, hky, Real.strictMono_besselJZero.monotone hk1]
  have hsol := example11_solves_pos ha b C₂ 1 0 (fun _ ↦ 1)
    (fun ρ ↦ Real.besselJ 0 (Real.sqrt a * ρ))
    isOpen_Ioo (fun ρ hρ _ ↦ (hpos ρ hρ).le) (fun ρ _ _ ↦ by simp)
  refine ⟨hR_pos, hpos, ?_, ?_⟩
  · rw [← solvesRadialNLSE2DOn_one_iff]; simpa [one_mul, zero_mul, add_zero] using hsol.2.1
  · rw [← solvesNLSE2DOn_one_iff]; simpa [one_mul, zero_mul, add_zero] using hsol.2.2

end Section43Example11

section Section46AngularAndBessel

/-- Equivalence `(nn20)`–`(nn21)`: `r = r₀(ρ)`, `φ = C₁ t + C₂ θ + C₃` solves the polar
real PDE system `(eq04ab)` on `{(ρ, _θ, t) | (ρ, t) ∈ Ω₀}` iff `(nn21)` holds. -/
theorem solvesPolarCoordSystemOn_nn20_iff (f g : ℝ → ℝ) (C₁ C₂ C₃ : ℝ)
    (Ω₀ : Set (ℝ × ℝ)) (r₀ : ℝ → ℝ)
    (hh_reg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    SolvesPolarCoordSystemOn f g {(ρ, _θ, t) | (ρ, t) ∈ Ω₀}
        (fun ρ _ _ ↦ r₀ ρ) (fun _ θ t ↦ C₁ * t + C₂ * θ + C₃) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ →
        radialOp h ρ - C₂ ^ 2 * ρ⁻¹ ^ 2 * h ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  have hφ : (fun (_ : ℝ) θ t ↦ C₁ * t + C₂ * θ + C₃) =
      fun _ θ t ↦ C₂ * θ + (C₁ * t + C₃) := by ext ρ θ t; ring
  rw [hφ, solvesPolarCoordSystemOn_angularPeriodic_iff,
    solvesAngularPeriodicPolarSystemOn_nn20_iff f g C₁ C₂ C₃ Ω₀ r₀ hh_reg]

/-- Global equivalence `(nn20)`–`(nn21)` on `ρ > 0` for `SolvesPolarCoordSystem`. -/
theorem solvesPolarCoordSystem_nn20_iff (f g : ℝ → ℝ) (C₁ C₂ C₃ : ℝ) (r₀ : ℝ → ℝ)
    (hh_reg : ∀ ρ : ℝ, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    SolvesPolarCoordSystem f g (fun ρ _ _ ↦ r₀ ρ) (fun _ θ t ↦ C₁ * t + C₂ * θ + C₃) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ : ℝ, 0 < ρ →
        radialOp h ρ - C₂ ^ 2 * ρ⁻¹ ^ 2 * h ρ - C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  rw [solvesPolarCoordSystem_iff_on_univ,
    show (Set.univ : Set (ℝ × ℝ × ℝ)) = {(ρ, _θ, t) | (ρ, t) ∈ (Set.univ : Set (ℝ × ℝ))} from
      by ext p; simp,
    solvesPolarCoordSystemOn_nn20_iff f g C₁ C₂ C₃ Set.univ r₀ (fun ρ _ hρ _ ↦ hh_reg ρ hρ)]
  simp only [Set.mem_univ, forall_true_left]
  exact ⟨fun H ρ hρ ↦ H ρ 0 hρ, fun H ρ _ hρ ↦ H ρ hρ⟩

/-- Example 12 ODE equivalence: when `g(r) = a f(r) + b`, `C₁ = b`, and `C₂ = ν`, `(nn21)`
reduces on `ρ > 0` to Bessel's differential equation `ρ² h'' + ρ h' + (a ρ² - ν²) h = 0`. -/
theorem example12_ode_iff (a b ν : ℝ) (f r₀ : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hh : DifferentiableAt ℝ (deriv fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ) :
    radialOp (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ -
        ν ^ 2 * ρ⁻¹ ^ 2 * (r₀ ρ * f (r₀ ρ)) - b * r₀ ρ + r₀ ρ * (a * f (r₀ ρ) + b) = 0 ↔
      ρ ^ 2 * deriv (deriv fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ +
        ρ * deriv (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ +
        (a * ρ ^ 2 - ν ^ 2) * (r₀ ρ * f (r₀ ρ)) = 0 := by
  rw [radialOp_eq_add hρ.ne' hh,
    show deriv (deriv fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ +
        ρ⁻¹ * deriv (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ -
        ν ^ 2 * ρ⁻¹ ^ 2 * (r₀ ρ * f (r₀ ρ)) - b * r₀ ρ + r₀ ρ * (a * f (r₀ ρ) + b) =
        ρ⁻¹ ^ 2 * (ρ ^ 2 * deriv (deriv fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ +
          ρ * deriv (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ +
          (a * ρ ^ 2 - ν ^ 2) * (r₀ ρ * f (r₀ ρ))) from by field_simp [hρ.ne']; ring,
    mul_eq_zero, or_iff_right (pow_ne_zero 2 (inv_ne_zero hρ.ne'))]

/-- Example 12 (`a > 0`): `h(ρ) = A₁ J_ν(√a ρ) + A₂ Y_ν(√a ρ)` is `C^2` and satisfies
`ρ² h'' + ρ h' + (a ρ² - ν²) h = 0` for all `ρ > 0`. -/
theorem example12_bessel_pos {a : ℝ} (ha : 0 < a) (ν A₁ A₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let h := fun ρ' ↦ A₁ * Real.besselJ ν (Real.sqrt a * ρ') +
      A₂ * Real.besselY ν (Real.sqrt a * ρ')
    ContDiffAt ℝ 2 h ρ ∧
      ρ ^ 2 * deriv (deriv h) ρ + ρ * deriv h ρ + (a * ρ ^ 2 - ν ^ 2) * h ρ = 0 :=
  bessel_pos_ode ha ν A₁ A₂ hρ

/-- Example 12 (`a < 0`): `h(ρ) = A₁ I_ν(√|a| ρ) + A₂ K_ν(√|a| ρ)` is `C^2` and satisfies
`ρ² h'' + ρ h' + (a ρ² - ν²) h = 0` for all `ρ > 0`. -/
theorem example12_bessel_neg {a : ℝ} (ha : a < 0) (ν A₁ A₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let h := fun ρ' ↦ A₁ * Real.besselI ν (Real.sqrt |a| * ρ') +
      A₂ * Real.besselK ν (Real.sqrt |a| * ρ')
    ContDiffAt ℝ 2 h ρ ∧
      ρ ^ 2 * deriv (deriv h) ρ + ρ * deriv h ρ + (a * ρ ^ 2 - ν ^ 2) * h ρ = 0 :=
  bessel_neg_ode ha ν A₁ A₂ hρ

private lemma example12_solvesPolar_of_ode (a b ν C₃ : ℝ) (f r₀ h : ℝ → ℝ)
    {I : Set ℝ} (hI : IsOpen I)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) = h ρ)
    (hh : ∀ ρ, 0 < ρ → ContDiffAt ℝ 2 h ρ ∧
      ρ ^ 2 * deriv (deriv h) ρ + ρ * deriv h ρ + (a * ρ ^ 2 - ν ^ 2) * h ρ = 0) :
    SolvesPolarCoordSystemOn f (fun r ↦ a * f r + b) {(ρ, _θ, t) | (ρ, t) ∈ I ×ˢ Set.univ}
      (fun ρ _ _ ↦ r₀ ρ) (fun _ θ t ↦ b * t + ν * θ + C₃) := by
  have hh_reg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ I ×ˢ Set.univ →
      ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ := fun ρ _ hρ hm ↦
    (radial_comp_ode_transfer hI hr_eq hm.1 hρ (hh ρ hρ).1).1
  rw [solvesPolarCoordSystemOn_nn20_iff _ _ _ _ _ _ _ hh_reg]; dsimp only
  intro ρ t hρ hmem
  obtain ⟨_, hdiff, hd1, hd2⟩ := radial_comp_ode_transfer hI hr_eq hmem.1 hρ (hh ρ hρ).1
  rw [example12_ode_iff a b ν f r₀ hρ hdiff, hd1, hd2, hr_eq ρ hmem.1 hρ]
  exact (hh ρ hρ).2

/-- Example 12 (`a > 0`): exact Bessel polar-coordinate solution of `(eq04ab)` when
`r₀(ρ) f(r₀(ρ)) = A₁ J_ν(√a ρ) + A₂ Y_ν(√a ρ)` on open `I`. -/
theorem example12_solvesPolarCoordSystemOn_pos {a : ℝ} (ha : 0 < a) (b ν C₃ A₁ A₂ : ℝ)
    (f r₀ : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ →
      r₀ ρ * f (r₀ ρ) = A₁ * Real.besselJ ν (Real.sqrt a * ρ) +
        A₂ * Real.besselY ν (Real.sqrt a * ρ)) :
    SolvesPolarCoordSystemOn f (fun r ↦ a * f r + b) {(ρ, _θ, t) | (ρ, t) ∈ I ×ˢ Set.univ}
      (fun ρ _ _ ↦ r₀ ρ) (fun _ θ t ↦ b * t + ν * θ + C₃) :=
  example12_solvesPolar_of_ode a b ν C₃ f r₀
    (fun ρ' ↦ A₁ * Real.besselJ ν (Real.sqrt a * ρ') + A₂ * Real.besselY ν (Real.sqrt a * ρ'))
    hI hr_eq (fun _ hρ ↦ example12_bessel_pos ha ν A₁ A₂ hρ)

/-- Example 12 (`a < 0`): exact modified-Bessel polar-coordinate solution of `(eq04ab)` when
`r₀(ρ) f(r₀(ρ)) = A₁ I_ν(√|a| ρ) + A₂ K_ν(√|a| ρ)` on open `I`. -/
theorem example12_solvesPolarCoordSystemOn_neg {a : ℝ} (ha : a < 0) (b ν C₃ A₁ A₂ : ℝ)
    (f r₀ : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ →
      r₀ ρ * f (r₀ ρ) = A₁ * Real.besselI ν (Real.sqrt |a| * ρ) +
        A₂ * Real.besselK ν (Real.sqrt |a| * ρ)) :
    SolvesPolarCoordSystemOn f (fun r ↦ a * f r + b) {(ρ, _θ, t) | (ρ, t) ∈ I ×ˢ Set.univ}
      (fun ρ _ _ ↦ r₀ ρ) (fun _ θ t ↦ b * t + ν * θ + C₃) :=
  example12_solvesPolar_of_ode a b ν C₃ f r₀
    (fun ρ' ↦ A₁ * Real.besselI ν (Real.sqrt |a| * ρ') + A₂ * Real.besselK ν (Real.sqrt |a| * ρ'))
    hI hr_eq (fun _ hρ ↦ example12_bessel_neg ha ν A₁ A₂ hρ)

/-- Global non-vacuous witness for Example 12 (`a < 0`, arbitrary `ν : ℝ`, `f ≡ 1`) using
`K_ν(√|a| ρ) > 0`. -/
theorem example12_witness_besselK {a : ℝ} (ha : a < 0) (b ν C₃ : ℝ) :
    let r₀ : ℝ → ℝ := fun ρ ↦ Real.besselK ν (Real.sqrt |a| * ρ)
    (∀ ρ : ℝ, 0 < ρ → 0 < r₀ ρ) ∧
      SolvesPolarCoordSystem (fun _ ↦ 1) (fun _ ↦ a + b)
        (fun ρ _ _ ↦ r₀ ρ) (fun _ θ t ↦ b * t + ν * θ + C₃) := by
  have hsol := example12_solvesPolarCoordSystemOn_neg ha b ν C₃ 0 1 (fun _ ↦ 1)
    (fun ρ ↦ Real.besselK ν (Real.sqrt |a| * ρ)) isOpen_univ (fun ρ _ _ ↦ by simp)
  refine ⟨fun ρ hρ ↦ Real.besselK_pos ν (mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr ha.ne)) hρ), ?_⟩
  rw [solvesPolarCoordSystem_iff_on_univ]; simpa using hsol

/-- Example 12 + Remark 7 (`a > 0`, `C₂ = ±n`, `n : ℕ`): single-valued Cartesian lift to
`SolvesNLSE2DOn` on `{(x, y, t) | (x, y) ≠ (0, 0) ∧ √(x² + y²) ∈ I}` using the smooth angular
phase factor `((x + s y i) / √(x² + y²))^n = exp(i s n θ)` (`s = ±1`). -/
theorem example12_solvesNLSE2DOn_pos_nat {a : ℝ} (ha : 0 < a) (b C₃ A₁ A₂ : ℝ) (n : ℕ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (f r₀ : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ →
      r₀ ρ * f (r₀ ρ) = A₁ * Real.besselJ (s * n) (Real.sqrt a * ρ) +
        A₂ * Real.besselY (s * n) (Real.sqrt a * ρ)) :
    let w : ℝ → ℝ → ℝ → ℂ := fun x y t ↦
      (r₀ (Real.sqrt (x ^ 2 + y ^ 2)) : ℂ) *
        ((((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I) ^ n) /
          ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) ^ n) *
        Complex.exp (((b * t + C₃ : ℝ) : ℂ) * Complex.I)
    (∀ ρ θ t : ℝ, 0 < ρ →
        w (ρ * Real.cos θ) (ρ * Real.sin θ) t =
          polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun _ θ' t' ↦ b * t' + (s * n) * θ' + C₃) ρ θ t) ∧
      SolvesNLSE2DOn f (fun r ↦ a * f r + b)
        {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I} w :=
  example12_solvesNLSE2DOn_of_ode a b C₃ n hs f r₀
    (fun ρ' ↦ A₁ * Real.besselJ (s * n) (Real.sqrt a * ρ') +
      A₂ * Real.besselY (s * n) (Real.sqrt a * ρ'))
    hI hr_nonneg hr_eq (fun _ hρ ↦ example12_bessel_pos ha (s * n) A₁ A₂ hρ)

/-- Example 12 + Remark 7 (`a < 0`, `C₂ = ±n`, `n : ℕ`): single-valued Cartesian lift to
`SolvesNLSE2DOn` on `{(x, y, t) | (x, y) ≠ (0, 0) ∧ √(x² + y²) ∈ I}` using the smooth angular
phase factor `((x + s y i) / √(x² + y²))^n = exp(i s n θ)` (`s = ±1`). -/
theorem example12_solvesNLSE2DOn_neg_nat {a : ℝ} (ha : a < 0) (b C₃ A₁ A₂ : ℝ) (n : ℕ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (f r₀ : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hr_nonneg : ∀ ρ ∈ I, 0 < ρ → 0 ≤ r₀ ρ)
    (hr_eq : ∀ ρ ∈ I, 0 < ρ →
      r₀ ρ * f (r₀ ρ) = A₁ * Real.besselI (s * n) (Real.sqrt |a| * ρ) +
        A₂ * Real.besselK (s * n) (Real.sqrt |a| * ρ)) :
    let w : ℝ → ℝ → ℝ → ℂ := fun x y t ↦
      (r₀ (Real.sqrt (x ^ 2 + y ^ 2)) : ℂ) *
        ((((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I) ^ n) /
          ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) ^ n) *
        Complex.exp (((b * t + C₃ : ℝ) : ℂ) * Complex.I)
    (∀ ρ θ t : ℝ, 0 < ρ →
        w (ρ * Real.cos θ) (ρ * Real.sin θ) t =
          polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun _ θ' t' ↦ b * t' + (s * n) * θ' + C₃) ρ θ t) ∧
      SolvesNLSE2DOn f (fun r ↦ a * f r + b)
        {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0) ∧ Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) ∈ I} w :=
  example12_solvesNLSE2DOn_of_ode a b C₃ n hs f r₀
    (fun ρ' ↦ A₁ * Real.besselI (s * n) (Real.sqrt |a| * ρ') +
      A₂ * Real.besselK (s * n) (Real.sqrt |a| * ρ'))
    hI hr_nonneg hr_eq (fun _ hρ ↦ example12_bessel_neg ha (s * n) A₁ A₂ hρ)

/-- Global punctured-plane non-vacuous witness for Example 12 + Remark 7 (`a < 0`, `f ≡ 1`,
`C₂ = ±n`, `n : ℕ`) using `K_n(√|a| ρ) > 0`. -/
theorem example12_nlse_witness_besselK {a : ℝ} (ha : a < 0) (b C₃ : ℝ) (n : ℕ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let r₀ : ℝ → ℝ := fun ρ ↦ Real.besselK n (Real.sqrt |a| * ρ)
    let w : ℝ → ℝ → ℝ → ℂ := fun x y t ↦
      (r₀ (Real.sqrt (x ^ 2 + y ^ 2)) : ℂ) *
        ((((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I) ^ n) /
          ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) ^ n) *
        Complex.exp (((b * t + C₃ : ℝ) : ℂ) * Complex.I)
    (∀ ρ : ℝ, 0 < ρ → 0 < r₀ ρ) ∧
      (∀ ρ θ t : ℝ, 0 < ρ →
        w (ρ * Real.cos θ) (ρ * Real.sin θ) t =
          polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun _ θ' t' ↦ b * t' + (s * n) * θ' + C₃) ρ θ t) ∧
      SolvesNLSE2DOn (fun _ ↦ 1) (fun _ ↦ a + b)
        {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)} w ∧
      SolvesNLSE2DStandardOn (fun _ ↦ a + b)
        {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)} w := by
  have hpos : ∀ ρ : ℝ, 0 < ρ → 0 < Real.besselK n (Real.sqrt |a| * ρ) :=
    fun ρ hρ ↦ Real.besselK_pos n (mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr ha.ne)) hρ)
  have hKeq : ∀ ρ : ℝ, Real.besselK (s * n) (Real.sqrt |a| * ρ) =
      Real.besselK n (Real.sqrt |a| * ρ) := fun ρ ↦ by
    rcases hs with rfl | rfl
    · rw [one_mul]
    · rw [neg_mul, one_mul, Real.besselK_neg_left]
  have hsol := example12_solvesNLSE2DOn_neg_nat ha b C₃ 0 1 n hs (fun _ ↦ 1)
    (fun ρ ↦ Real.besselK n (Real.sqrt |a| * ρ)) isOpen_univ (fun ρ _ hρ ↦ (hpos ρ hρ).le)
    (fun ρ _ _ ↦ by simp [hKeq ρ])
  have hnlse : SolvesNLSE2DOn (fun _ ↦ 1) (fun _ ↦ a + b)
      {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ≠ (0, 0)}
      (fun x y t ↦ (Real.besselK n (Real.sqrt |a| * Real.sqrt (x ^ 2 + y ^ 2)) : ℂ) *
        ((((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I) ^ n) /
          ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) ^ n) *
        Complex.exp (((b * t + C₃ : ℝ) : ℂ) * Complex.I)) := by
    simpa [mul_one, Set.mem_univ, and_true] using hsol.2
  exact ⟨hpos, hsol.1, hnlse, (solvesNLSE2DOn_one_iff _ _ _).mp hnlse⟩

/-- Remark 7 (`(nn22)`): For `r(ρ, θ, t) = r₀(ρ)` (with `r₀(ρ) ≠ 0`) and
`φ(ρ, θ, t) = C₁ t + C₂ θ + ξ(ρ)`, the wave function is `2π`-periodic in `θ` iff `C₂ ∈ ℤ`. -/
theorem remark7_angularPeriodicity_iff (r₀ ξ : ℝ → ℝ) (C₁ C₂ ρ θ t : ℝ) (hr : r₀ ρ ≠ 0) :
    polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun ρ' θ' t' ↦ C₁ * t' + C₂ * θ' + ξ ρ')
        ρ (θ + 2 * Real.pi) t =
      polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun ρ' θ' t' ↦ C₁ * t' + C₂ * θ' + ξ ρ') ρ θ t ↔
      ∃ n : ℤ, C₂ = (n : ℝ) := by
  have hmul : polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun ρ' θ' t' ↦ C₁ * t' + C₂ * θ' + ξ ρ')
        ρ (θ + 2 * Real.pi) t =
      polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun ρ' θ' t' ↦ C₁ * t' + C₂ * θ' + ξ ρ') ρ θ t *
        Complex.exp (((C₂ * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    simp only [polarWave_apply]
    rw [show (((C₁ * t + C₂ * (θ + 2 * Real.pi) + ξ ρ : ℝ) : ℂ) * Complex.I) =
      (((C₁ * t + C₂ * θ + ξ ρ : ℝ) : ℂ) * Complex.I) +
        (((C₂ * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, mul_assoc]
  have hw_ne : polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun ρ' θ' t' ↦ C₁ * t' + C₂ * θ' + ξ ρ')
      ρ θ t ≠ 0 := by
    rw [polarWave_apply]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)
  rw [hmul, mul_eq_left₀ hw_ne, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, by rw [hn]; push_cast; ring⟩⟩
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, zero_mul, add_zero, Complex.intCast_re, Complex.intCast_im] at him
  exact mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by simpa using him)

/-- Remark 7 specialized to `(nn20)` (`φ = C₁ t + C₂ θ + C₃`): `2π`-periodicity in `θ` holds
iff `C₂ = ± n` for some `n : ℕ` (equivalently `∃ n : ℤ, C₂ = (n : ℝ)`). -/
theorem remark7_nn20_periodicity_iff (r₀ : ℝ → ℝ) (C₁ C₂ C₃ ρ θ t : ℝ) (hr : r₀ ρ ≠ 0) :
    polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun _ θ' t' ↦ C₁ * t' + C₂ * θ' + C₃)
        ρ (θ + 2 * Real.pi) t =
      polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun _ θ' t' ↦ C₁ * t' + C₂ * θ' + C₃) ρ θ t ↔
      ∃ n : ℕ, C₂ = (n : ℝ) ∨ C₂ = -(n : ℝ) := by
  rw [remark7_angularPeriodicity_iff r₀ (fun _ ↦ C₃) C₁ C₂ ρ θ t hr]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k.natAbs, ?_⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  · rcases Int.natAbs_eq k with hpos | hneg
    · exact Or.inl (by rw [hk]; exact congrArg Int.cast hpos)
    · exact Or.inr (by rw [hk, ← Int.cast_natCast, ← Int.cast_neg, ← hneg])
  · rcases hn with rfl | rfl
    · exact ⟨(n : ℤ), by push_cast; rfl⟩
    · exact ⟨-(n : ℤ), by push_cast; rfl⟩

/-- Remark 7 rotation invariance: whenever `C₂ = ±n` with `1 ≤ n`, `polarWave` is invariant under
rotation by `2π / n`. -/
theorem remark7_rotation_invariance (r₀ ξ : ℝ → ℝ) (C₁ C₂ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hC₂ : C₂ = (n : ℝ) ∨ C₂ = -(n : ℝ)) (ρ θ t : ℝ) :
    polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun ρ' θ' t' ↦ C₁ * t' + C₂ * θ' + ξ ρ')
        ρ (θ + 2 * Real.pi / n) t =
      polarWave (fun ρ' _ _ ↦ r₀ ρ') (fun ρ' θ' t' ↦ C₁ * t' + C₂ * θ' + ξ ρ') ρ θ t := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : Complex.exp (((C₂ * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I) = 1 := by
    rcases hC₂ with rfl | rfl
    · rw [show (((n : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I by push_cast; rw [mul_div_cancel₀ _ hn0]]
      exact Complex.exp_two_pi_mul_I
    · rw [show (((-(n : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
        -(2 * Real.pi * Complex.I) by push_cast; rw [neg_mul, mul_div_cancel₀ _ hn0]; ring]
      rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  simp only [polarWave_apply]
  rw [show (((C₁ * t + C₂ * (θ + 2 * Real.pi / n) + ξ ρ : ℝ) : ℂ) * Complex.I) =
    (((C₁ * t + C₂ * θ + ξ ρ : ℝ) : ℂ) * Complex.I) +
      (((C₂ * (2 * Real.pi / n) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, ← mul_assoc, mul_assoc (r₀ ρ : ℂ), hexp, mul_one]

/-- Remark 8 (`(nn23)`): Polar-coordinate system reduction for `r = r₀(ρ)` and
`φ = C₁ t + C₂ θ + ξ(ρ)`. -/
theorem solvesPolarCoordSystemOn_nn23_iff (f g : ℝ → ℝ) (C₁ C₂ : ℝ)
    (Ω₀ : Set (ℝ × ℝ)) (r₀ ξ : ℝ → ℝ)
    (hh_reg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hξ_reg : ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ → ContDiffAt ℝ 2 ξ ρ) :
    SolvesPolarCoordSystemOn f g {(ρ, _θ, t) | (ρ, t) ∈ Ω₀}
        (fun ρ _ _ ↦ r₀ ρ) (fun ρ θ t ↦ C₁ * t + C₂ * θ + ξ ρ) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ t : ℝ, 0 < ρ → (ρ, t) ∈ Ω₀ →
        -C₁ * r₀ ρ + radialOp h ρ - h ρ * (deriv ξ ρ ^ 2 + C₂ ^ 2 * ρ⁻¹ ^ 2) +
            r₀ ρ * g (r₀ ρ) = 0 ∧
          2 * deriv h ρ * deriv ξ ρ + h ρ * radialOp ξ ρ = 0 := by
  rw [show (fun ρ θ t ↦ C₁ * t + C₂ * θ + ξ ρ) = fun ρ θ t ↦ C₂ * θ + (C₁ * t + ξ ρ) from
      by ext _ _ _; ring,
    solvesPolarCoordSystemOn_angularPeriodic_iff,
    solvesAngularPeriodicPolarSystemOn_nn23_iff f g C₁ C₂ Ω₀ r₀ ξ hh_reg hξ_reg]

/-- Remark 8 (`(nn23)`–`(nn24)`): Whenever `deriv ξ ρ = C₃ ρ⁻¹ h(ρ)⁻²` on an open set `I`
where `h = r₀ f(r₀)` and `ξ` are `C^2` and `h` is nonzero, the second equation vanishes identically
and `SolvesPolarCoordSystemOn` reduces equivalently to `(nn24)`. -/
theorem remark8_nn23_of_deriv_iff (f g : ℝ → ℝ) (C₁ C₂ C₃ : ℝ)
    {I : Set ℝ} (hI : IsOpen I) (r₀ ξ : ℝ → ℝ)
    (hh_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hh_ne : ∀ ρ ∈ I, 0 < ρ → r₀ ρ * f (r₀ ρ) ≠ 0)
    (hξ_reg : ∀ ρ ∈ I, 0 < ρ → ContDiffAt ℝ 2 ξ ρ)
    (hξ : ∀ ρ ∈ I, 0 < ρ →
      deriv ξ ρ = C₃ * ρ⁻¹ * (r₀ ρ * f (r₀ ρ))⁻¹ ^ 2) :
    SolvesPolarCoordSystemOn f g {(ρ, _θ, t) | (ρ, t) ∈ I ×ˢ Set.univ}
        (fun ρ _ _ ↦ r₀ ρ) (fun ρ θ t ↦ C₁ * t + C₂ * θ + ξ ρ) ↔
      let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
      ∀ ρ ∈ I, 0 < ρ →
        radialOp h ρ - C₃ ^ 2 * ρ⁻¹ ^ 2 * (h ρ)⁻¹ ^ 3 - C₂ ^ 2 * ρ⁻¹ ^ 2 * h ρ -
          C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  rw [solvesPolarCoordSystemOn_nn23_iff f g C₁ C₂ (I ×ˢ Set.univ) r₀ ξ
    (fun ρ _ hρ hm ↦ hh_reg ρ hm.1 hρ) (fun ρ _ hρ hm ↦ hξ_reg ρ hm.1 hρ)]
  dsimp only
  let h : ℝ → ℝ := fun ρ' ↦ r₀ ρ' * f (r₀ ρ')
  have heq2 : ∀ ρ ∈ I, 0 < ρ → 2 * deriv h ρ * deriv ξ ρ + h ρ * radialOp ξ ρ = 0 := by
    intro ρ hρI hρ
    have hne : h ρ ≠ 0 := hh_ne ρ hρI hρ
    have hh_diff : DifferentiableAt ℝ h ρ := (hh_reg ρ hρI hρ).differentiableAt two_ne_zero
    have hev : (fun r ↦ r * deriv ξ r) =ᶠ[𝓝 ρ] fun r ↦ C₃ * ((h r) ^ 2)⁻¹ := by
      filter_upwards [(hI.inter isOpen_Ioi).mem_nhds ⟨hρI, hρ⟩] with r ⟨hrI, hr⟩
      have hner : h r ≠ 0 := hh_ne r hrI hr
      rw [hξ r hrI hr]; dsimp only [h] at hner ⊢; field_simp [hr.ne', hner]
    have hdh2 : HasDerivAt (fun r ↦ C₃ * ((h r) ^ 2)⁻¹)
        (C₃ * (-(2 * h ρ * deriv h ρ) / (h ρ ^ 2) ^ 2)) ρ := by
      refine ((((hh_diff.hasDerivAt.fun_pow 2).inv
        (pow_ne_zero 2 hne)).const_mul C₃).congr_deriv ?_)
      dsimp only [h]; set x := r₀ ρ * f (r₀ ρ); have hx : x ≠ 0 := hne; field_simp [hx]; ring
    rw [hξ ρ hρI hρ, radialOp_apply, hev.deriv_eq, hdh2.deriv]
    set x := h ρ; have hx : x ≠ 0 := hne
    change 2 * deriv h ρ * (C₃ * ρ⁻¹ * x⁻¹ ^ 2) +
      x * (ρ⁻¹ * (C₃ * (-(2 * x * deriv h ρ) / (x ^ 2) ^ 2))) = 0
    field_simp [hρ.ne', hx]; ring
  have heq1 : ∀ ρ ∈ I, 0 < ρ →
      (-C₁ * r₀ ρ + radialOp h ρ - h ρ * (deriv ξ ρ ^ 2 + C₂ ^ 2 * ρ⁻¹ ^ 2) +
          r₀ ρ * g (r₀ ρ) = 0 ↔
        radialOp h ρ - C₃ ^ 2 * ρ⁻¹ ^ 2 * (h ρ)⁻¹ ^ 3 - C₂ ^ 2 * ρ⁻¹ ^ 2 * h ρ -
          C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0) := by
    intro ρ hρI hρ; rw [hξ ρ hρI hρ]
    set x := h ρ; have hx : x ≠ 0 := hh_ne ρ hρI hρ
    rw [show -C₁ * r₀ ρ + radialOp h ρ -
        x * ((C₃ * ρ⁻¹ * x⁻¹ ^ 2) ^ 2 + C₂ ^ 2 * ρ⁻¹ ^ 2) + r₀ ρ * g (r₀ ρ) =
        radialOp h ρ - C₃ ^ 2 * ρ⁻¹ ^ 2 * x⁻¹ ^ 3 - C₂ ^ 2 * ρ⁻¹ ^ 2 * x -
          C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) by field_simp [hρ.ne', hx]; ring]
  refine ⟨fun H ρ hρI hρ ↦ (heq1 ρ hρI hρ).mp (H ρ 0 hρ ⟨hρI, Set.mem_univ _⟩).1,
    fun H ρ _ hρ hm ↦ ⟨(heq1 ρ hm.1 hρ).mpr (H ρ hm.1 hρ), heq2 ρ hm.1 hρ⟩⟩

/-- Remark 8 quadrature derivative: on an open convex set `I ⊆ (0, ∞)` where `h = r₀ f(r₀)` is
continuous and nonzero, `ξ(ρ) = (C₃ ∫_{ρ₀}^ρ (u r₀(u)² f(r₀(u))²)⁻¹ du) + C₄` satisfies
`HasDerivAt ξ (C₃ ρ⁻¹ h(ρ)⁻²) ρ`. -/
theorem remark8_quadrature_hasDerivAt (f r₀ : ℝ → ℝ) (C₃ C₄ ρ₀ : ℝ)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_pos : ∀ ρ ∈ I, 0 < ρ) (hρ₀ : ρ₀ ∈ I)
    (hh_cont : ContinuousOn (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) I)
    (hh_ne : ∀ ρ ∈ I, r₀ ρ * f (r₀ ρ) ≠ 0) :
    let ξ := fun ρ ↦ (C₃ * ∫ u in ρ₀..ρ, (u * r₀ u ^ 2 * f (r₀ u) ^ 2)⁻¹) + C₄
    ∀ ρ ∈ I, HasDerivAt ξ (C₃ * ρ⁻¹ * (r₀ ρ * f (r₀ ρ))⁻¹ ^ 2) ρ := by
  dsimp only
  let F : ℝ → ℝ := fun u ↦ (u * r₀ u ^ 2 * f (r₀ u) ^ 2)⁻¹
  have hF_cont : ContinuousOn F I := by
    have hden : ContinuousOn (fun u ↦ u * r₀ u ^ 2 * f (r₀ u) ^ 2) I :=
      (continuousOn_id.mul (hh_cont.pow 2)).congr fun u _ ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, id_eq]; ring
    refine hden.inv₀ fun u hu ↦ ?_
    rw [show u * r₀ u ^ 2 * f (r₀ u) ^ 2 = u * (r₀ u * f (r₀ u)) ^ 2 by ring]
    exact mul_ne_zero (hI_pos u hu).ne' (pow_ne_zero 2 (hh_ne u hu))
  intro ρ hρ
  have hd_int : HasDerivAt (fun x ↦ ∫ u in ρ₀..x, F u) (F ρ) ρ :=
    intervalIntegral.integral_hasDerivAt_right
      (hF_cont.mono (hI_conv.ordConnected.uIcc_subset hρ₀ hρ)).intervalIntegrable
      (hF_cont.stronglyMeasurableAtFilter hI_open ρ hρ)
      (hF_cont.continuousAt (hI_open.mem_nhds hρ))
  refine ((hd_int.const_mul C₃).add_const C₄).congr_deriv ?_
  dsimp only [F]
  rw [show ρ * r₀ ρ ^ 2 * f (r₀ ρ) ^ 2 = ρ * (r₀ ρ * f (r₀ ρ)) ^ 2 by ring]
  set x := r₀ ρ * f (r₀ ρ); have hx : x ≠ 0 := hh_ne ρ hρ; field_simp [(hI_pos ρ hρ).ne', hx]

/-- Remark 8 quadrature reduction (`(nn23)`–`(nn24)`): With
`ξ(ρ) = (C₃ ∫_{ρ₀}^ρ (u r₀(u)² f(r₀(u))²)⁻¹ du) + C₄` on an open convex set `I ⊆ (0, ∞)`,
`SolvesPolarCoordSystemOn` holds iff `(nn24)` holds on `I`. -/
theorem remark8_quadrature_solvesPolarCoordSystemOn_iff (f g : ℝ → ℝ) (C₁ C₂ C₃ C₄ ρ₀ : ℝ)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_pos : ∀ ρ ∈ I, 0 < ρ) (hρ₀ : ρ₀ ∈ I) (r₀ : ℝ → ℝ)
    (hh_reg : ∀ ρ ∈ I, ContDiffAt ℝ 2 (fun ρ' ↦ r₀ ρ' * f (r₀ ρ')) ρ)
    (hh_ne : ∀ ρ ∈ I, r₀ ρ * f (r₀ ρ) ≠ 0) :
    let h := fun ρ ↦ r₀ ρ * f (r₀ ρ)
    let ξ := fun ρ ↦ (C₃ * ∫ u in ρ₀..ρ, (u * r₀ u ^ 2 * f (r₀ u) ^ 2)⁻¹) + C₄
    SolvesPolarCoordSystemOn f g {(ρ, _θ, t) | (ρ, t) ∈ I ×ˢ Set.univ}
        (fun ρ _ _ ↦ r₀ ρ) (fun ρ θ t ↦ C₁ * t + C₂ * θ + ξ ρ) ↔
      ∀ ρ ∈ I,
        radialOp h ρ - C₃ ^ 2 * ρ⁻¹ ^ 2 * (h ρ)⁻¹ ^ 3 - C₂ ^ 2 * ρ⁻¹ ^ 2 * h ρ -
          C₁ * r₀ ρ + r₀ ρ * g (r₀ ρ) = 0 := by
  dsimp only
  let h : ℝ → ℝ := fun ρ' ↦ r₀ ρ' * f (r₀ ρ')
  have hh_c1 : ContDiffOn ℝ 1 h I := fun ρ hρ ↦ ((hh_reg ρ hρ).of_le (by decide)).contDiffWithinAt
  have hξ_d := remark8_quadrature_hasDerivAt f r₀ C₃ C₄ ρ₀ hI_open hI_conv hI_pos hρ₀
    hh_c1.continuousOn hh_ne
  dsimp only at hξ_d
  have hξ_reg : ∀ ρ ∈ I,
      ContDiffAt ℝ 2 (fun ρ' ↦ (C₃ * ∫ u in ρ₀..ρ', (u * r₀ u ^ 2 * f (r₀ u) ^ 2)⁻¹) + C₄) ρ := by
    intro ρ hρ
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ?_
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
    have hd_c1 : ContDiffOn ℝ 1 (fun r ↦ C₃ * r⁻¹ * (h r)⁻¹ ^ 2) I :=
      (contDiffOn_const.mul (contDiffOn_id.inv fun r hr ↦ (hI_pos r hr).ne')).mul
        ((hh_c1.inv hh_ne).pow 2)
    exact ⟨fun y ↦ L (C₃ * y⁻¹ * (h y)⁻¹ ^ 2),
      ⟨I, hI_open.mem_nhds hρ, fun y hy ↦ (hξ_d y hy).hasFDerivAt⟩,
      L.contDiff.contDiffAt.comp ρ (hd_c1.contDiffAt (hI_open.mem_nhds hρ))⟩
  rw [remark8_nn23_of_deriv_iff f g C₁ C₂ C₃ hI_open r₀ _
    (fun ρ hρ _ ↦ hh_reg ρ hρ) (fun ρ hρ _ ↦ hh_ne ρ hρ)
    (fun ρ hρ _ ↦ hξ_reg ρ hρ) (fun ρ hρ _ ↦ (hξ_d ρ hρ).deriv)]
  exact ⟨fun H ρ hρ ↦ H ρ hρ (hI_pos ρ hρ), fun H ρ hρ _ ↦ H ρ hρ⟩

/-- Non-vacuous witness for Remark 8 (`(nn23)`–`(nn24)`) for arbitrary constants `C₁, C₂, C₃, C₄`:
`f ≡ 1`, `r₀(ρ) = ρ`, `g(r) = C₁ + (C₂² - 1) r⁻² + C₃² r⁻⁶` on `I = (0, ∞)`. -/
theorem remark8_witness (C₁ C₂ C₃ C₄ : ℝ) :
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun r ↦ C₁ + (C₂ ^ 2 - 1) * r⁻¹ ^ 2 + C₃ ^ 2 * r⁻¹ ^ 6
    let r₀ : ℝ → ℝ := id
    let ξ : ℝ → ℝ := fun ρ ↦ (C₃ * ∫ u in (1 : ℝ)..ρ, (u * r₀ u ^ 2 * f (r₀ u) ^ 2)⁻¹) + C₄
    (∀ ρ : ℝ, 0 < ρ → 0 < r₀ ρ ∧ HasDerivAt ξ (C₃ * ρ⁻¹ * (r₀ ρ * f (r₀ ρ))⁻¹ ^ 2) ρ) ∧
      SolvesPolarCoordSystem f g (fun ρ _ _ ↦ r₀ ρ) (fun ρ θ t ↦ C₁ * t + C₂ * θ + ξ ρ) := by
  dsimp only
  have hd_id : ∀ ρ : ℝ, 0 < ρ → radialOp (fun ρ' ↦ id ρ' * (1 : ℝ)) ρ = ρ⁻¹ := fun ρ _ ↦ by
    rw [radialOp_apply, show (fun ρ' : ℝ ↦ ρ' * deriv (fun s ↦ id s * (1 : ℝ)) ρ') = fun ρ' ↦ ρ'
      from funext fun ρ' ↦ by
        rw [show (fun s : ℝ ↦ id s * (1 : ℝ)) = fun s ↦ s from funext fun _ ↦ mul_one _,
          deriv_id'', mul_one], deriv_id'', mul_one]
  have hquad_d := remark8_quadrature_hasDerivAt (fun _ ↦ 1) id C₃ C₄ 1 isOpen_Ioi (convex_Ioi 0)
    (fun _ hρ ↦ hρ) (by simp) (continuousOn_id.mul continuousOn_const)
    (fun ρ (hρ : 0 < ρ) ↦ by simpa using hρ.ne')
  have hsol_on := (remark8_quadrature_solvesPolarCoordSystemOn_iff (fun _ ↦ 1)
    (fun r ↦ C₁ + (C₂ ^ 2 - 1) * r⁻¹ ^ 2 + C₃ ^ 2 * r⁻¹ ^ 6) C₁ C₂ C₃ C₄ 1
    isOpen_Ioi (convex_Ioi 0) (fun _ hρ ↦ hρ) (by simp) id
    (fun _ _ ↦ contDiffAt_id.mul contDiffAt_const)
    (fun ρ (hρ : 0 < ρ) ↦ by simpa using hρ.ne')).mpr (fun ρ (hρ : 0 < ρ) ↦ by
      rw [hd_id ρ hρ]; simp only [id_eq, mul_one]; field_simp [hρ.ne']; ring)
  refine ⟨fun ρ hρ ↦ ⟨hρ, hquad_d ρ hρ⟩, ?_⟩
  rw [solvesPolarCoordSystem_iff]; rw [solvesPolarCoordSystemOn_iff] at hsol_on
  dsimp only at hsol_on ⊢
  exact fun ρ θ t hρ ↦ hsol_on ρ θ t hρ ⟨hρ, Set.mem_univ _⟩

end Section46AngularAndBessel

end Papers.arxiv_2512_07382
