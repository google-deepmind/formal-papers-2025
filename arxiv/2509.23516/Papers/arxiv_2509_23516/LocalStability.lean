module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, "Network-Optimised Spiking
   Neural Network for Event-Driven Networking", arXiv:2509.23516 (v4),
   https://arxiv.org/abs/2509.23516v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2509_23516.Defs
public import Papers.arxiv_2509_23516.Equilibrium

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases

/-!
# Local Jacobian Stability, Saturation Monotonicity, and Bifurcation Structure

Single-node Fréchet linearisation, 2D Routh–Hurwitz criteria, overdamped/underdamped modes and
linear return times, monotone stabilisation by saturation (Lemma 1), implicit-function sensitivity
along moving equilibrium branches, network coupling threshold monotonicity (Corollary 1.1), and
saddle-node, Hopf, and Bogdanov–Takens bifurcation structure of NOS under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_23516.nosNodeField`, `hasFDerivAt_nosNodeField`,
  `isHurwitzStable_nosNodeJacobian_iff`, `nosNodeJacobian_overdamped_spectrum`,
  `nosNodeJacobian_underdamped_spectrum`, `hasDerivAt_fSatDeriv_kappa`,
  `isHurwitzStable_nosNodeJacobian_mono_kappa`, `exists_local_equilibrium_branch_kappa`.
- `Papers.arxiv_2509_23516.strictMonoOn_kStar_kappa`, `strictMonoOn_gStar_kappa`,
  `nosNodeDet_eq_zero_iff_fold`, `hopf_admissible_iff`, `bogdanov_takens_iff`, `nosEqDrive`,
  `quadSnDrive`, `quadHopfV`, `quadHopfDrive`, `quadSnDrive_sub_quadHopfDrive`,
  `quadHopfDrive_le_quadSnDrive`, `quadHopfDrive_lt_quadSnDrive_iff`,
  `quadHopfDrive_eq_quadSnDrive_iff`, `strictMono_quadHopfDrive_lam`,
  `strictMono_quadHopfDrive_chi`, `strictAnti_quadHopfDrive_alpha`,
  `hasDerivAt_nosEqDrive_along_fold`, `hasDerivAt_nosEqDrive_along_hopf`,
  `exists_quadHopf_and_sn_witness`.

## Source correspondence

- `references.tex` (`arXiv:2509.23516v4`): Sections 3.2 and 3.4, Discussion (`L463`), Appendix K.3,
  and Appendix L (`L1918`–`L1985`).

## Formalization notes

None in this module; see `## Formalization Notes` in `README.md` for downstream repairs.
-/

public section

namespace Papers.arxiv_2509_23516

open Filter Polynomial
open scoped Matrix Topology

/-! ### 1. Two-state Fréchet linearisation, trace, determinant, and Routh–Hurwitz stability -/

/-- Two-state node drift vector field $(v, u) \mapsto (\dot v, \dot u)$ on `Fin 2 → ℝ`. -/
noncomputable def nosNodeField (α κ β γ lam χ vRest I a b μ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![nosVDrift α κ β γ lam χ vRest I (x 0) (x 1), nosUDrift a b μ (x 0) (x 1)]

theorem nosNodeField_eq (α κ β γ lam χ vRest I a b μ : ℝ) (x : Fin 2 → ℝ) :
    nosNodeField α κ β γ lam χ vRest I a b μ x =
      ![nosVDrift α κ β γ lam χ vRest I (x 0) (x 1), nosUDrift a b μ (x 0) (x 1)] := by rfl

theorem nosNodeField_def (α κ β γ lam χ vRest I a b μ : ℝ) :
    nosNodeField α κ β γ lam χ vRest I a b μ = fun x ↦
      ![nosVDrift α κ β γ lam χ vRest I (x 0) (x 1), nosUDrift a b μ (x 0) (x 1)] := by rfl

@[simp] theorem nosNodeField_zero (α κ β γ lam χ vRest I a b μ : ℝ) (x : Fin 2 → ℝ) :
    nosNodeField α κ β γ lam χ vRest I a b μ x 0 =
      nosVDrift α κ β γ lam χ vRest I (x 0) (x 1) := by rfl

@[simp] theorem nosNodeField_one (α κ β γ lam χ vRest I a b μ : ℝ) (x : Fin 2 → ℝ) :
    nosNodeField α κ β γ lam χ vRest I a b μ x 1 = nosUDrift a b μ (x 0) (x 1) := by rfl

@[simp] theorem nosNodeJacobian_mulVec_zero (dBar a b μ : ℝ) (δ : Fin 2 → ℝ) :
    (nosNodeJacobian dBar a b μ *ᵥ δ) 0 = dBar * δ 0 - δ 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nosNodeJacobian_zero_zero,
    nosNodeJacobian_zero_one]; ring

@[simp] theorem nosNodeJacobian_mulVec_one (dBar a b μ : ℝ) (δ : Fin 2 → ℝ) :
    (nosNodeJacobian dBar a b μ *ᵥ δ) 1 = a * b * δ 0 - (a + μ) * δ 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nosNodeJacobian_one_zero,
    nosNodeJacobian_one_one]; ring

/-- Fréchet differentiability of `nosNodeField` at $x = (v, u)$ when $1 + \kappa x_0^2 \ne 0$. -/
theorem hasFDerivAt_nosNodeField {α κ β γ lam χ vRest I a b μ : ℝ} {x : Fin 2 → ℝ}
    (hden : 1 + κ * (x 0) ^ 2 ≠ 0) :
    HasFDerivAt (nosNodeField α κ β γ lam χ vRest I a b μ)
      (Matrix.toLin' (nosNodeJacobian (nosDamping (fSatDeriv α κ (x 0)) β lam χ)
        a b μ)).toContinuousLinearMap x := by
  have hp₀ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) (ContinuousLinearMap.proj (R := ℝ) 0) x :=
    hasFDerivAt_apply 0 x
  have hp₁ : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) (ContinuousLinearMap.proj (R := ℝ) 1) x :=
    hasFDerivAt_apply 1 x
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [show (fun y : Fin 2 → ℝ ↦ nosNodeField α κ β γ lam χ vRest I a b μ y 0) =
      fun y ↦ fSat α κ (y 0) + β * y 0 + γ - y 1 + I - lam * y 0 - χ * (y 0 - vRest) from
      funext fun y ↦ by rw [nosNodeField_zero, nosVDrift_eq]]
    have hf := (hasDerivAt_fSat (α := α) hden).comp_hasFDerivAt x hp₀
    refine ((((((hf.add (hp₀.const_mul β)).add_const γ).sub hp₁).add_const I).sub
      (hp₀.const_mul lam)).sub ((hp₀.sub_const vRest).const_mul χ)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp [LinearMap.coe_toContinuousLinearMap', nosDamping_eq]; ring
  · simp only [Fin.mk_one]
    rw [show (fun y : Fin 2 → ℝ ↦ nosNodeField α κ β γ lam χ vRest I a b μ y 1) =
      fun y ↦ a * (b * y 0 - y 1) - μ * y 1 from
      funext fun y ↦ by rw [nosNodeField_one, nosUDrift_eq]]
    refine ((((hp₀.const_mul b).sub hp₁).const_mul a).sub (hp₁.const_mul μ)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp [LinearMap.coe_toContinuousLinearMap']; ring

theorem fderiv_nosNodeField_apply {α κ β γ lam χ vRest I a b μ : ℝ} {x : Fin 2 → ℝ}
    (hden : 1 + κ * (x 0) ^ 2 ≠ 0) (δ : Fin 2 → ℝ) :
    fderiv ℝ (nosNodeField α κ β γ lam χ vRest I a b μ) x δ =
      nosNodeJacobian (nosDamping (fSatDeriv α κ (x 0)) β lam χ) a b μ *ᵥ δ := by
  rw [(hasFDerivAt_nosNodeField hden).fderiv]; rfl

@[simp] theorem trace_nosNodeJacobian (dBar a b μ : ℝ) :
    (nosNodeJacobian dBar a b μ).trace = nosNodeTrace dBar a μ := by
  rw [Matrix.trace_fin_two, nosNodeJacobian_zero_zero, nosNodeJacobian_one_one, nosNodeTrace_eq]
  ring

@[simp] theorem det_nosNodeJacobian (dBar a b μ : ℝ) :
    (nosNodeJacobian dBar a b μ).det = nosNodeDet dBar a b μ := by
  rw [Matrix.det_fin_two, nosNodeJacobian_zero_zero, nosNodeJacobian_zero_one,
    nosNodeJacobian_one_zero, nosNodeJacobian_one_one, nosNodeDet_eq]; ring

theorem nosNodeTrace_nosDamping_fSatDeriv (α κ vStar β lam χ a μ : ℝ) :
    nosNodeTrace (nosDamping (fSatDeriv α κ vStar) β lam χ) a μ =
      2 * α * vStar / (1 + κ * vStar ^ 2) ^ 2 + β - lam - χ - (a + μ) := by
  rw [nosNodeTrace_eq, nosDamping_eq, fSatDeriv_eq]

theorem nosNodeDet_nosDamping_fSatDeriv (α κ vStar β lam χ a b μ : ℝ) :
    nosNodeDet (nosDamping (fSatDeriv α κ vStar) β lam χ) a b μ =
      a * b - (2 * α * vStar / (1 + κ * vStar ^ 2) ^ 2 + β - lam - χ) * (a + μ) := by
  rw [nosNodeDet_eq, nosDamping_eq, fSatDeriv_eq]

/-- Two-dimensional Routh–Hurwitz criterion for `nosNodeJacobian`. -/
theorem isHurwitzStable_nosNodeJacobian_iff (dBar a b μ : ℝ) :
    (nosNodeJacobian dBar a b μ).IsHurwitzStable ↔
      nosNodeTrace dBar a μ < 0 ∧ 0 < nosNodeDet dBar a b μ := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_nosNodeJacobian, det_nosNodeJacobian]

/-- Discussion characterization (`references.tex:461-464`): single-node Hurwitz stability holds iff
$f'_{\mathrm{sat}}(v^*) < \min(a + \mu, ab / (a + \mu)) - (\beta - \lambda - \chi)$. -/
theorem isHurwitzStable_nosNode_iff_fSatDeriv_lt_nodeDrainMargin
    {fDeriv β lam χ a b μ : ℝ} (haμ : 0 < a + μ) :
    (nosNodeJacobian (nosDamping fDeriv β lam χ) a b μ).IsHurwitzStable ↔
      fDeriv < min (a + μ) (a * b / (a + μ)) - (β - lam - χ) := by
  rw [isHurwitzStable_nosNodeJacobian_iff, nosNodeTrace_eq, nosNodeDet_eq, nosDamping_eq]
  have h1 : fDeriv + β - lam - χ - (a + μ) < 0 ↔ fDeriv < (a + μ) - (β - lam - χ) := by
    constructor <;> intro h <;> linarith
  have h2 : 0 < a * b - (fDeriv + β - lam - χ) * (a + μ) ↔
      fDeriv < a * b / (a + μ) - (β - lam - χ) := by
    rw [sub_pos, lt_sub_iff_add_lt, lt_div_iff₀ haμ]; constructor <;> intro h <;> linarith
  rw [h1, h2, ← min_sub_sub_right, lt_min_iff]

theorem exists_exp_decay_of_nosNodeTrace_neg_of_nosNodeDet_pos {dBar a b μ : ℝ}
    (hT : nosNodeTrace dBar a μ < 0) (hΔ : 0 < nosNodeDet dBar a b μ) :
    ∃ K rate : ℝ, 0 < K ∧ 0 < rate ∧ ∀ t : ℝ, 0 ≤ t → ∀ e : ℝ → Fin 2 → ℝ,
      (∀ s, HasDerivAt e (nosNodeJacobian dBar a b μ *ᵥ e s) s) →
        ‖e t‖ ≤ K * Real.exp (-rate * t) * ‖e 0‖ :=
  ((isHurwitzStable_nosNodeJacobian_iff dBar a b μ).mpr ⟨hT, hΔ⟩).exists_exp_decay

/-! ### 2. Characteristic polynomial, overdamped/underdamped modes, and linear return time -/

theorem charpoly_nosNodeJacobian (dBar a b μ : ℝ) :
    (nosNodeJacobian dBar a b μ).charpoly =
      X ^ 2 - C (nosNodeTrace dBar a μ) * X + C (nosNodeDet dBar a b μ) := by
  rw [Matrix.charpoly_fin_two, trace_nosNodeJacobian, det_nosNodeJacobian]

theorem aeval_charpoly_nosNodeJacobian_eq_zero_iff (dBar a b μ : ℝ) (z : ℂ) :
    aeval z (nosNodeJacobian dBar a b μ).charpoly = 0 ↔
      z ^ 2 - (nosNodeTrace dBar a μ : ℂ) * z + (nosNodeDet dBar a b μ : ℂ) = 0 := by
  rw [charpoly_nosNodeJacobian]; simp

/-- Overdamped spectral characterisation ($T_i < 0$, $\Delta_i > 0$, $4\Delta_i < T_i^2$). -/
theorem nosNodeJacobian_overdamped_spectrum {dBar a b μ : ℝ}
    (hT : nosNodeTrace dBar a μ < 0) (hΔ : 0 < nosNodeDet dBar a b μ)
    (hdisc : 4 * nosNodeDet dBar a b μ < nosNodeTrace dBar a μ ^ 2) :
    let T := nosNodeTrace dBar a μ; let Δ := nosNodeDet dBar a b μ
    let s := Real.sqrt (T ^ 2 - 4 * Δ); let lam₁ := (T - s) / 2; let lam₂ := (T + s) / 2
    lam₁ < lam₂ ∧ lam₂ < 0 ∧
      (∀ z : ℂ, aeval z (nosNodeJacobian dBar a b μ).charpoly = 0 ↔
        z = (lam₁ : ℂ) ∨ z = (lam₂ : ℂ)) ∧
      1 / min (-lam₁) (-lam₂) = 2 / (-T - s) ∧ 0 < 2 / (-T - s) := by
  intro T Δ s lam₁ lam₂
  have hsub_pos : 0 < T ^ 2 - 4 * Δ := sub_pos.mpr hdisc
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsub_pos
  have hs_lt : s < -T := calc s = Real.sqrt (T ^ 2 - 4 * Δ) := rfl
    _ < Real.sqrt ((-T) ^ 2) := Real.sqrt_lt_sqrt hsub_pos.le (by linarith)
    _ = -T := Real.sqrt_sq (by linarith)
  have hret : 1 / min (-lam₁) (-lam₂) = 2 / (-T - s) := by
    rw [min_eq_right (by dsimp [lam₁, lam₂]; linarith : -lam₂ ≤ -lam₁),
      show -lam₂ = (-T - s) / 2 by dsimp [lam₂]; ring]
    field_simp [show -T - s ≠ 0 by linarith]
  refine ⟨by dsimp [lam₁, lam₂]; linarith, by dsimp [lam₂]; linarith, fun z ↦ ?_, hret,
    div_pos zero_lt_two (by linarith)⟩
  rw [aeval_charpoly_nosNodeJacobian_eq_zero_iff]
  have hs_sq_c : (s : ℂ) ^ 2 = (T : ℂ) ^ 2 - 4 * (Δ : ℂ) := by
    exact_mod_cast Real.sq_sqrt hsub_pos.le
  have hfac : z ^ 2 - (T : ℂ) * z + (Δ : ℂ) = (z - (lam₁ : ℂ)) * (z - (lam₂ : ℂ)) := by
    dsimp [lam₁, lam₂]; push_cast; linear_combination hs_sq_c / 4
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Underdamped spectral characterisation ($T_i < 0$, $T_i^2 < 4\Delta_i$). -/
theorem nosNodeJacobian_underdamped_spectrum {dBar a b μ : ℝ}
    (hT : nosNodeTrace dBar a μ < 0)
    (hdisc : nosNodeTrace dBar a μ ^ 2 < 4 * nosNodeDet dBar a b μ) :
    let T := nosNodeTrace dBar a μ; let Δ := nosNodeDet dBar a b μ
    let ω := Real.sqrt (Δ - (T / 2) ^ 2)
    let zPos : ℂ := ⟨T / 2, Real.sqrt (4 * Δ - T ^ 2) / 2⟩
    let zNeg : ℂ := ⟨T / 2, -Real.sqrt (4 * Δ - T ^ 2) / 2⟩
    0 < Δ ∧ (∀ z : ℂ, aeval z (nosNodeJacobian dBar a b μ).charpoly = 0 ↔ z = zPos ∨ z = zNeg) ∧
      zPos.re = T / 2 ∧ zNeg.re = T / 2 ∧ T / 2 < 0 ∧
      zPos.im = ω ∧ 0 < ω ∧ 0 < 2 * Real.pi / ω ∧
      1 / min (-zPos.re) (-zNeg.re) = -2 / T ∧ 0 < -2 / T := by
  intro T Δ ω zPos zNeg
  have hsub_pos : 0 < 4 * Δ - T ^ 2 := sub_pos.mpr hdisc
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith : 0 < Δ - (T / 2) ^ 2)
  have hω_eq : Real.sqrt (4 * Δ - T ^ 2) / 2 = ω := by
    dsimp [ω]; rw [show Δ - (T / 2) ^ 2 = (4 * Δ - T ^ 2) / 4 by ring,
      Real.sqrt_div hsub_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine ⟨by nlinarith [sq_nonneg T], fun z ↦ ?_, rfl, rfl, by linarith, hω_eq, hω_pos,
    div_pos (mul_pos zero_lt_two Real.pi_pos) hω_pos, ?_, div_pos_of_neg_of_neg (by norm_num) hT⟩
  · rw [aeval_charpoly_nosNodeJacobian_eq_zero_iff]
    set s := Real.sqrt (4 * Δ - T ^ 2)
    have hzP : zPos = (T : ℂ) / 2 + (s : ℂ) / 2 * Complex.I := by
      apply Complex.ext <;> simp [zPos, s]
    have hzN : zNeg = (T : ℂ) / 2 - (s : ℂ) / 2 * Complex.I := by
      apply Complex.ext <;> simp [zNeg, s, neg_div]
    have hs_sq_c : (s : ℂ) ^ 2 = 4 * (Δ : ℂ) - (T : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt hsub_pos.le
    have hfac : z ^ 2 - (T : ℂ) * z + (Δ : ℂ) = (z - zPos) * (z - zNeg) := by
      rw [hzP, hzN]
      calc z ^ 2 - (T : ℂ) * z + (Δ : ℂ) = (z - (T : ℂ) / 2) ^ 2 + (s : ℂ) ^ 2 / 4 := by
            linear_combination -hs_sq_c / 4
        _ = (z - ((T : ℂ) / 2 + (s : ℂ) / 2 * Complex.I)) *
              (z - ((T : ℂ) / 2 - (s : ℂ) / 2 * Complex.I)) := by
            ring_nf; rw [Complex.I_sq]; ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · change 1 / min (-(T / 2)) (-(T / 2)) = -2 / T; rw [min_self]; field_simp [hT.ne]

/-! ### 3. Monotone stabilisation by saturation at a fixed operating point -/

private theorem strictMonoOn_Ioi_of_hasDerivAt_pos {f f' : ℝ → ℝ}
    (hd : ∀ κ > 0, HasDerivAt f (f' κ) κ) (hp : ∀ κ > 0, 0 < f' κ) :
    StrictMonoOn f (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun κ (hκ : 0 < κ) ↦ (hd κ hκ).continuousAt.continuousWithinAt) fun κ hκ ↦ ?_
  rw [isOpen_Ioi.interior_eq] at hκ; rw [(hd κ hκ).deriv]; exact hp κ hκ

/-- Pointwise partial derivative $\partial_\kappa f'_{\mathrm{sat}}(v) =
-4\alpha v^3 / (1 + \kappa v^2)^3$ whenever $1 + \kappa v^2 \ne 0$. -/
theorem hasDerivAt_fSatDeriv_kappa {α κ v : ℝ} (hden : 1 + κ * v ^ 2 ≠ 0) :
    HasDerivAt (fun κ' ↦ fSatDeriv α κ' v) (-4 * α * v ^ 3 / (1 + κ * v ^ 2) ^ 3) κ := by
  have hbase : HasDerivAt (fun κ' : ℝ ↦ 1 + κ' * v ^ 2) (v ^ 2) κ :=
    (((hasDerivAt_id κ).mul_const (v ^ 2)).const_add 1).congr_deriv (by ring)
  rw [show (fun κ' ↦ fSatDeriv α κ' v) = fun κ' ↦ 2 * α * v / (1 + κ' * v ^ 2) ^ 2 from
    funext fun κ' ↦ fSatDeriv_eq α κ' v]
  refine ((hasDerivAt_const κ (2 * α * v)).div (hbase.pow 2) (pow_ne_zero 2 hden)).congr_deriv ?_
  simp only [Pi.pow_apply]; norm_num; field_simp; ring

theorem deriv_fSatDeriv_kappa_nonpos_and_eq_zero_iff {α κ v : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hv : 0 ≤ v) :
    -4 * α * v ^ 3 / (1 + κ * v ^ 2) ^ 3 ≤ 0 ∧
      (-4 * α * v ^ 3 / (1 + κ * v ^ 2) ^ 3 = 0 ↔ v = 0) := by
  have hden : 0 < (1 + κ * v ^ 2) ^ 3 := by positivity
  refine ⟨div_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_nonneg hv 3]) hden.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hden.ne']
  refine ⟨fun h0 ↦ by_contra fun hv0 ↦ ?_, fun h ↦ by simp [h]⟩
  nlinarith [pow_pos (lt_of_le_of_ne hv (Ne.symm hv0)) 3]

theorem deriv_fSatDeriv_kappa_neg {α κ vStar : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hv : 0 < vStar) :
    -4 * α * vStar ^ 3 / (1 + κ * vStar ^ 2) ^ 3 < 0 :=
  div_neg_of_neg_of_pos (by nlinarith [pow_pos hv 3]) (by positivity)

theorem hasDerivAt_nosNodeTrace_kappa {α κ vStar β lam χ a μ : ℝ}
    (hden : 1 + κ * vStar ^ 2 ≠ 0) :
    HasDerivAt (fun κ' ↦ nosNodeTrace (nosDamping (fSatDeriv α κ' vStar) β lam χ) a μ)
      (-4 * α * vStar ^ 3 / (1 + κ * vStar ^ 2) ^ 3) κ := by
  rw [show (fun κ' ↦ nosNodeTrace (nosDamping (fSatDeriv α κ' vStar) β lam χ) a μ) =
    fun κ' ↦ fSatDeriv α κ' vStar + (β - lam - χ - (a + μ)) from
    funext fun κ' ↦ by rw [nosNodeTrace_eq, nosDamping_eq]; ring]
  exact (hasDerivAt_fSatDeriv_kappa hden).add_const _

theorem hasDerivAt_nosNodeDet_kappa {α κ vStar β lam χ a b μ : ℝ}
    (hden : 1 + κ * vStar ^ 2 ≠ 0) :
    HasDerivAt (fun κ' ↦ nosNodeDet (nosDamping (fSatDeriv α κ' vStar) β lam χ) a b μ)
      (-(a + μ) * (-4 * α * vStar ^ 3 / (1 + κ * vStar ^ 2) ^ 3)) κ := by
  rw [show (fun κ' ↦ nosNodeDet (nosDamping (fSatDeriv α κ' vStar) β lam χ) a b μ) =
    fun κ' ↦ -(a + μ) * fSatDeriv α κ' vStar + (a * b - (β - lam - χ) * (a + μ)) from
    funext fun κ' ↦ by rw [nosNodeDet_eq, nosDamping_eq]; ring]
  exact ((hasDerivAt_fSatDeriv_kappa hden).const_mul (-(a + μ))).add_const _

theorem strictAntiOn_nosNodeTrace_kappa {α vStar β lam χ a μ : ℝ}
    (hα : 0 < α) (hv : 0 < vStar) :
    StrictAntiOn (fun κ ↦ nosNodeTrace (nosDamping (fSatDeriv α κ vStar) β lam χ) a μ)
      (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun κ hκ ↦ ?_
  · intro _ (hκ : 0 < _)
    exact (hasDerivAt_nosNodeTrace_kappa (by positivity)).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq] at hκ; have hκ_pos : 0 < κ := hκ
    rw [(hasDerivAt_nosNodeTrace_kappa (by positivity)).deriv]
    exact deriv_fSatDeriv_kappa_neg hα hκ_pos hv

theorem strictMonoOn_nosNodeDet_kappa {α vStar β lam χ a b μ : ℝ} (hα : 0 < α) (hv : 0 < vStar)
    (haμ : 0 < a + μ) :
    StrictMonoOn (fun κ ↦ nosNodeDet (nosDamping (fSatDeriv α κ vStar) β lam χ) a b μ)
      (Set.Ioi 0) :=
  strictMonoOn_Ioi_of_hasDerivAt_pos (fun _ hκ ↦ hasDerivAt_nosNodeDet_kappa (by positivity))
    fun _ hκ ↦ mul_pos_of_neg_of_neg (neg_lt_zero.mpr haμ) (deriv_fSatDeriv_kappa_neg hα hκ hv)

/-- Enlargement of the Hurwitz stability region as $\kappa$ increases at fixed $v^* > 0$. -/
theorem isHurwitzStable_nosNodeJacobian_mono_kappa {α κ₁ κ₂ vStar β lam χ a b μ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hv : 0 < vStar) (hα : 0 < α) (haμ : 0 < a + μ)
    (hstab :
      (nosNodeJacobian (nosDamping (fSatDeriv α κ₁ vStar) β lam χ) a b μ).IsHurwitzStable) :
    (nosNodeJacobian (nosDamping (fSatDeriv α κ₂ vStar) β lam χ) a b μ).IsHurwitzStable := by
  rcases eq_or_lt_of_le hκ with rfl | hlt
  · exact hstab
  · rw [isHurwitzStable_nosNodeJacobian_iff] at hstab ⊢; have hκ₂ : 0 < κ₂ := lt_trans hκ₁ hlt
    exact ⟨lt_trans (strictAntiOn_nosNodeTrace_kappa hα hv hκ₁ hκ₂ hlt) hstab.1,
      lt_trans hstab.2 (strictMonoOn_nosNodeDet_kappa hα hv haμ hκ₁ hκ₂ hlt)⟩

/-- Strict enlargement (`⊂`) of the Hurwitz-stable parameter region
$\{(\beta, \lambda, \chi, a, b, \mu) : a + \mu > 0,\ J_i \text{ Hurwitz stable}\}$ as $\kappa$
increases from $\kappa_1$ to $\kappa_2$ at fixed $\alpha > 0$, $v^* > 0$. -/
theorem hurwitz_region_ssubset_of_kappa_lt {α κ₁ κ₂ vStar : ℝ}
    (hα : 0 < α) (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₂) (hv : 0 < vStar) :
    {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
      0 < p.2.2.2.1 + p.2.2.2.2.2 ∧
        (nosNodeJacobian (nosDamping (fSatDeriv α κ₁ vStar) p.1 p.2.1 p.2.2.1)
          p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).IsHurwitzStable} ⊂
    {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
      0 < p.2.2.2.1 + p.2.2.2.2.2 ∧
        (nosNodeJacobian (nosDamping (fSatDeriv α κ₂ vStar) p.1 p.2.1 p.2.2.1)
          p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).IsHurwitzStable} := by
  refine ⟨fun ⟨β, lam, χ, a, b, μ⟩ ⟨haμ, hstab⟩ ↦
    ⟨haμ, isHurwitzStable_nosNodeJacobian_mono_kappa hκ₁ hκ.le hv hα haμ hstab⟩, ?_⟩
  intro hsub
  have hκ₂ : 0 < κ₂ := hκ₁.trans hκ
  have hden₁ : 0 < 1 + κ₁ * vStar ^ 2 := by positivity
  have hden₂ : 0 < 1 + κ₂ * vStar ^ 2 := by positivity
  have hlt_den : (1 + κ₁ * vStar ^ 2) ^ 2 < (1 + κ₂ * vStar ^ 2) ^ 2 :=
    pow_lt_pow_left₀ (by nlinarith [pow_pos hv 2]) hden₁.le (by norm_num)
  have hf_lt : fSatDeriv α κ₂ vStar < fSatDeriv α κ₁ vStar := by
    rw [fSatDeriv_eq, fSatDeriv_eq]
    exact div_lt_div_of_pos_left (by positivity) (pow_pos hden₁ 2) hlt_den
  set m := (fSatDeriv α κ₁ vStar + fSatDeriv α κ₂ vStar) / 2
  have hm₂ : fSatDeriv α κ₂ vStar < m := by dsimp [m]; linarith
  have hm₁ : m < fSatDeriv α κ₁ vStar := by dsimp [m]; linarith
  have hin₂ : (1 - m, (0 : ℝ), (0 : ℝ), (1 : ℝ), (1 : ℝ), (0 : ℝ)) ∈
      {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
        0 < p.2.2.2.1 + p.2.2.2.2.2 ∧
          (nosNodeJacobian (nosDamping (fSatDeriv α κ₂ vStar) p.1 p.2.1 p.2.2.1)
            p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).IsHurwitzStable} := by
    refine ⟨by norm_num, (isHurwitzStable_nosNodeJacobian_iff _ _ _ _).mpr ?_⟩
    rw [nosNodeTrace_eq, nosNodeDet_eq, nosDamping_eq]
    constructor <;> linarith
  have hin₁ := hsub hin₂
  have hT := ((isHurwitzStable_nosNodeJacobian_iff _ _ _ _).mp hin₁.2).1
  rw [nosNodeTrace_eq, nosDamping_eq] at hT
  linarith

/-! ### 4. Implicit-function sensitivity and total derivatives along $v^*(\kappa)$ -/

theorem hasDerivAt_fSat_kappa {α κ v : ℝ} (hden : 1 + κ * v ^ 2 ≠ 0) :
    HasDerivAt (fun κ' ↦ fSat α κ' v) (-α * v ^ 4 / (1 + κ * v ^ 2) ^ 2) κ := by
  have hbase : HasDerivAt (fun κ' : ℝ ↦ 1 + κ' * v ^ 2) (v ^ 2) κ :=
    (((hasDerivAt_id κ).mul_const (v ^ 2)).const_add 1).congr_deriv (by ring)
  rw [show (fun κ' ↦ fSat α κ' v) = fun κ' ↦ α * v ^ 2 / (1 + κ' * v ^ 2) from
    funext fun κ' ↦ fSat_eq α κ' v]
  refine ((hasDerivAt_const κ (α * v ^ 2)).div hbase hden).congr_deriv ?_; field_simp; ring

theorem deriv_fSat_kappa_neg {α κ v : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hv : v ≠ 0) :
    -α * v ^ 4 / (1 + κ * v ^ 2) ^ 2 < 0 :=
  div_neg_of_neg_of_pos (by nlinarith [show 0 < v ^ 4 by positivity]) (by positivity)

private theorem hasFDerivAt_fSat_prod {α : ℝ} {p : ℝ × ℝ} (hden : 1 + p.1 * p.2 ^ 2 ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ fSat α q.1 q.2)
      ((-α * p.2 ^ 4 / (1 + p.1 * p.2 ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fSatDeriv α p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * p.2) p.2 := by simpa using hasDerivAt_pow 2 p.2
  have hsq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := hp2.comp_hasFDerivAt p hasFDerivAt_snd
  have hinv := (hasDerivAt_inv hden).comp_hasFDerivAt p ((hasFDerivAt_fst.mul hsq).const_add 1)
  rw [show (fun q : ℝ × ℝ ↦ fSat α q.1 q.2) =
    fun q : ℝ × ℝ ↦ (α * q.2 ^ 2) * (Inv.inv ∘ fun r : ℝ × ℝ ↦ 1 + r.1 * r.2 ^ 2) q from
    funext fun q ↦ by rw [fSat_eq, div_eq_mul_inv]; rfl]
  refine ((hsq.const_mul α).mul hinv).congr_fderiv (ContinuousLinearMap.ext fun ⟨δκ, δv⟩ ↦ ?_)
  simp [fSatDeriv_eq, smul_eq_mul]; field_simp; ring

theorem hasDerivAt_vStar_of_nosEqMap_zero {α κ L C : ℝ} {vStar : ℝ → ℝ}
    (hden : 1 + κ * (vStar κ) ^ 2 ≠ 0) (hv_diff : DifferentiableAt ℝ vStar κ)
    (heq_deriv : HasDerivAt (fun κ' ↦ nosEqMap α κ' L C (vStar κ')) 0 κ)
    (hslope : fSatDeriv α κ (vStar κ) + L ≠ 0) :
    HasDerivAt vStar
      (-(-α * (vStar κ) ^ 4 / (1 + κ * (vStar κ) ^ 2) ^ 2) /
        (fSatDeriv α κ (vStar κ) + L)) κ := by
  have hv := hv_diff.hasDerivAt
  have hf : HasDerivAt (fun κ' ↦ fSat α κ' (vStar κ'))
      (-α * (vStar κ) ^ 4 / (1 + κ * (vStar κ) ^ 2) ^ 2 +
        fSatDeriv α κ (vStar κ) * deriv vStar κ) κ := by
    refine ((hasFDerivAt_fSat_prod (α := α) (p := (κ, vStar κ)) hden).comp_hasDerivAt κ
      ((hasDerivAt_id κ).prodMk hv)).congr_deriv ?_
    simp [smul_eq_mul]
  have htot : HasDerivAt (fun κ' ↦ nosEqMap α κ' L C (vStar κ'))
      (-α * (vStar κ) ^ 4 / (1 + κ * (vStar κ) ^ 2) ^ 2 +
        (fSatDeriv α κ (vStar κ) + L) * deriv vStar κ) κ := by
    rw [show (fun κ' ↦ nosEqMap α κ' L C (vStar κ')) =
      fun κ' ↦ fSat α κ' (vStar κ') + L * vStar κ' + C from
      funext fun κ' ↦ nosEqMap_eq α κ' L C (vStar κ')]
    exact ((hf.add (hv.const_mul L)).add_const C).congr_deriv (by ring)
  have hzero := htot.unique heq_deriv
  exact hv.congr_deriv ((eq_div_iff hslope).mpr (by linarith))

/-- Local equilibrium curve existence and derivative around $(\kappa_0, v_0)$ via
`ImplicitFunctionData` when `nosEqMap α κ₀ L C v₀ = 0` and $f'_{\mathrm{sat}}(v_0) + L \ne 0$. -/
theorem exists_local_equilibrium_branch_kappa {α κ₀ L C v₀ : ℝ}
    (hden : 1 + κ₀ * v₀ ^ 2 ≠ 0) (heq : nosEqMap α κ₀ L C v₀ = 0)
    (hslope : fSatDeriv α κ₀ v₀ + L ≠ 0) :
    ∃ vStar : ℝ → ℝ, vStar κ₀ = v₀ ∧
      (∀ᶠ κ in 𝓝 κ₀, nosEqMap α κ L C (vStar κ) = 0) ∧
      HasDerivAt vStar
        (-(-α * v₀ ^ 4 / (1 + κ₀ * v₀ ^ 2) ^ 2) / (fSatDeriv α κ₀ v₀ + L)) κ₀ := by
  let leftFun : ℝ × ℝ → ℝ := fun q ↦ nosEqMap α q.1 L C q.2
  let fderivMap : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q ↦
    (-α * q.2 ^ 4 / (1 + q.1 * q.2 ^ 2) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (fSatDeriv α q.1 q.2 + L) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hcont_den : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + q.1 * q.2 ^ 2) (κ₀, v₀) := by fun_prop
  have hder_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (κ₀, v₀), HasFDerivAt leftFun (fderivMap q) q := by
    filter_upwards [hcont_den.eventually_ne hden] with q hq
    rw [show leftFun = fun r : ℝ × ℝ ↦ fSat α r.1 r.2 + L * r.2 + C from
      funext fun r ↦ nosEqMap_eq α r.1 L C r.2]
    refine (((hasFDerivAt_fSat_prod (α := α) hq).add (hasFDerivAt_snd.const_mul L)).add_const
      C).congr_fderiv (ContinuousLinearMap.ext fun ⟨δκ, δv⟩ ↦ ?_)
    simp [fderivMap, smul_eq_mul]; ring
  have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ -α * q.2 ^ 4 / (1 + q.1 * q.2 ^ 2) ^ 2) (κ₀, v₀) :=
    ContinuousAt.div (by fun_prop) (hcont_den.pow 2) (pow_ne_zero 2 hden)
  have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ fSatDeriv α q.1 q.2 + L) (κ₀, v₀) := by
    rw [show (fun q : ℝ × ℝ ↦ fSatDeriv α q.1 q.2 + L) =
      fun q : ℝ × ℝ ↦ 2 * α * q.2 / (1 + q.1 * q.2 ^ 2) ^ 2 + L from
      funext fun q ↦ by rw [fSatDeriv_eq]]
    exact (ContinuousAt.div (by fun_prop) (hcont_den.pow 2) (pow_ne_zero 2 hden)).add
      continuousAt_const
  have hstrict := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder_ev
    ((hc1.smul continuousAt_const).add (hc2.smul continuousAt_const))
  set fk := -α * v₀ ^ 4 / (1 + κ₀ * v₀ ^ 2) ^ 2
  set fv := fSatDeriv α κ₀ v₀ + L
  have hcompl : IsCompl (LinearMap.ker (fderivMap (κ₀, v₀) : ℝ × ℝ →ₗ[ℝ] ℝ))
      (LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →ₗ[ℝ] ℝ)) := by
    refine IsCompl.of_eq ?_ ?_
    · rw [Submodule.eq_bot_iff]; rintro ⟨x, y⟩ ⟨hl, hr⟩
      have hx : x = 0 := hr; have hy0 : fk * x + fv * y = 0 := hl
      rw [hx, mul_zero, zero_add] at hy0
      exact Prod.ext hx ((mul_eq_zero.mp hy0).resolve_left hslope)
    · rw [Submodule.eq_top_iff']; rintro ⟨x, y⟩
      refine Submodule.mem_sup.mpr ⟨(x, -fk / fv * x), ?_, (0, y + fk / fv * x), rfl, ?_⟩
      · change fk * x + fv * (-fk / fv * x) = 0; field_simp [hslope]; ring
      · ext <;> simp; ring
  let φ : ImplicitFunctionData ℝ (ℝ × ℝ) ℝ ℝ :=
    { leftFun := leftFun, leftDeriv := fderivMap (κ₀, v₀), rightFun := Prod.fst
      rightDeriv := ContinuousLinearMap.fst ℝ ℝ ℝ, pt := (κ₀, v₀)
      hasStrictFDerivAt_leftFun := hstrict, hasStrictFDerivAt_rightFun := hasStrictFDerivAt_fst
      range_leftDeriv := LinearMap.range_eq_top.mpr fun y ↦
        ⟨(0, y / fv), by change fk * 0 + fv * (y / fv) = y; simp [mul_div_cancel₀ _ hslope]⟩
      range_rightDeriv := LinearMap.range_eq_top.mpr fun x ↦ ⟨(x, 0), rfl⟩
      isCompl_ker := hcompl }
  have hpt : φ.leftFun φ.pt = 0 := heq
  have hrpt : φ.rightFun φ.pt = κ₀ := rfl
  refine ⟨fun κ ↦ (φ.implicitFunction 0 κ).2, ?_, ?_, ?_⟩
  · have himg := φ.implicitFunction_apply_image.self_of_nhds
    rw [hpt, hrpt] at himg; exact congrArg Prod.snd himg
  · have hprod := φ.prodFun_implicitFunction
    rw [show φ.prodFun φ.pt = (0, κ₀) by rw [φ.prodFun_apply]; exact Prod.ext heq rfl] at hprod
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hprod] with κ hκ
    rw [φ.prodFun_apply] at hκ
    have hl : leftFun (φ.implicitFunction 0 κ) = 0 := congrArg Prod.fst hκ
    have hr : (φ.implicitFunction 0 κ).1 = κ := congrArg Prod.snd hκ
    simpa [leftFun, hr] using hl
  · let g'inv : ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.id ℝ ℝ).prod ((-fk / fv) • ContinuousLinearMap.id ℝ ℝ)
    have hsi := φ.hasStrictFDerivAt_implicitFunction g'inv (ContinuousLinearMap.ext fun _ ↦ rfl)
      (ContinuousLinearMap.ext fun x ↦ by
        change fk * x + fv * (-fk / fv * x) = 0; field_simp [hslope]; ring)
    rw [hpt, hrpt] at hsi
    exact hsi.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp [g'inv, fk, fv, neg_div])

theorem hasDerivAt_fSatDeriv_along_branch {α κ v' : ℝ} {vStar : ℝ → ℝ}
    (hden : 1 + κ * (vStar κ) ^ 2 ≠ 0) (hv : HasDerivAt vStar v' κ) :
    HasDerivAt (fun κ' ↦ fSatDeriv α κ' (vStar κ'))
      (-4 * α * (vStar κ) ^ 3 / (1 + κ * (vStar κ) ^ 2) ^ 3 +
        fSatSecondDeriv α κ (vStar κ) * v') κ := by
  have hbase : HasDerivAt (fun κ' ↦ 1 + κ' * (vStar κ') ^ 2)
      (1 * (vStar κ) ^ 2 + κ * (2 * (vStar κ) ^ (2 - 1) * v')) κ :=
    ((hasDerivAt_id κ).mul (hv.pow 2)).const_add 1
  rw [show (fun κ' ↦ fSatDeriv α κ' (vStar κ')) =
    fun κ' ↦ 2 * α * vStar κ' / (1 + κ' * (vStar κ') ^ 2) ^ 2 from
    funext fun κ' ↦ fSatDeriv_eq α κ' (vStar κ')]
  refine ((hv.const_mul (2 * α)).div (hbase.pow 2) (pow_ne_zero 2 hden)).congr_deriv ?_
  rw [fSatSecondDeriv_eq]; norm_num; field_simp; ring

theorem hasDerivAt_nosNodeTrace_along_branch {α κ β lam χ a μ v' : ℝ} {vStar : ℝ → ℝ}
    (hden : 1 + κ * (vStar κ) ^ 2 ≠ 0) (hv : HasDerivAt vStar v' κ) :
    HasDerivAt (fun κ' ↦ nosNodeTrace (nosDamping (fSatDeriv α κ' (vStar κ')) β lam χ) a μ)
      (-4 * α * (vStar κ) ^ 3 / (1 + κ * (vStar κ) ^ 2) ^ 3 +
        fSatSecondDeriv α κ (vStar κ) * v') κ := by
  rw [show (fun κ' ↦ nosNodeTrace (nosDamping (fSatDeriv α κ' (vStar κ')) β lam χ) a μ) =
    fun κ' ↦ fSatDeriv α κ' (vStar κ') + (β - lam - χ - (a + μ)) from
    funext fun κ' ↦ by rw [nosNodeTrace_eq, nosDamping_eq]; ring]
  exact (hasDerivAt_fSatDeriv_along_branch hden hv).add_const _

theorem hasDerivAt_nosNodeDet_along_branch {α κ β lam χ a b μ v' : ℝ} {vStar : ℝ → ℝ}
    (hden : 1 + κ * (vStar κ) ^ 2 ≠ 0) (hv : HasDerivAt vStar v' κ) :
    HasDerivAt (fun κ' ↦ nosNodeDet (nosDamping (fSatDeriv α κ' (vStar κ')) β lam χ) a b μ)
      (-(a + μ) * (-4 * α * (vStar κ) ^ 3 / (1 + κ * (vStar κ) ^ 2) ^ 3 +
        fSatSecondDeriv α κ (vStar κ) * v')) κ := by
  rw [show (fun κ' ↦ nosNodeDet (nosDamping (fSatDeriv α κ' (vStar κ')) β lam χ) a b μ) =
    fun κ' ↦ -(a + μ) * fSatDeriv α κ' (vStar κ') + (a * b - (β - lam - χ) * (a + μ)) from
    funext fun κ' ↦ by rw [nosNodeDet_eq, nosDamping_eq]; ring]
  exact ((hasDerivAt_fSatDeriv_along_branch hden hv).const_mul (-(a + μ))).add_const _

theorem hasDerivAt_vStar_dcGain {α κ L γ χ vRest I₀ : ℝ} {vStar : ℝ → ℝ}
    (hden : 1 + κ * (vStar I₀) ^ 2 ≠ 0) (hv_diff : DifferentiableAt ℝ vStar I₀)
    (heq_deriv : HasDerivAt
      (fun I ↦ nosEqMap α κ L (nosConstDrive γ χ vRest I) (vStar I)) 0 I₀)
    (hslope : fSatDeriv α κ (vStar I₀) + L ≠ 0) :
    HasDerivAt vStar (-1 / (fSatDeriv α κ (vStar I₀) + L)) I₀ := by
  have hv := hv_diff.hasDerivAt
  have htot : HasDerivAt (fun I ↦ nosEqMap α κ L (nosConstDrive γ χ vRest I) (vStar I))
      ((fSatDeriv α κ (vStar I₀) + L) * deriv vStar I₀ + 1) I₀ := by
    rw [show (fun I ↦ nosEqMap α κ L (nosConstDrive γ χ vRest I) (vStar I)) =
      fun I ↦ (fSat α κ (vStar I) + L * vStar I + (γ + χ * vRest)) + I from
      funext fun I ↦ by rw [nosEqMap_eq, nosConstDrive_eq]; ring]
    exact (((((hasDerivAt_fSat (α := α) hden).comp I₀ hv).add (hv.const_mul L)).add_const
      (γ + χ * vRest)).add (hasDerivAt_id I₀)).congr_deriv (by ring)
  have hzero := htot.unique heq_deriv
  exact hv.congr_deriv ((eq_div_iff hslope).mpr (by linarith))

/-! ### 5. Network coupling threshold identity and monotonicity in saturation -/

theorem detBranch_nosDamping_eq (fDeriv β lam χ a b μ : ℝ) :
    a * b / (a + μ) - nosDamping fDeriv β lam χ = netDrain β lam χ a b μ - fDeriv := by
  rw [nosDamping_eq, netDrain_eq]; ring

theorem lt_detBranch_nosDamping_iff (α κ vStar β lam χ a b μ k : ℝ) :
    k < a * b / (a + μ) - nosDamping (fSatDeriv α κ vStar) β lam χ ↔
      k + fSatDeriv α κ vStar < netDrain β lam χ a b μ := by
  rw [detBranch_nosDamping_eq]; constructor <;> intro h <;> linarith

theorem isHurwitzStable_nosNodeJacobian_add_iff_lt_kStar {dBar a b μ k : ℝ} (haμ : 0 < a + μ) :
    (nosNodeJacobian (dBar + k) a b μ).IsHurwitzStable ↔ k < kStar dBar a b μ := by
  rw [isHurwitzStable_nosNodeJacobian_iff, nosNodeTrace_eq, nosNodeDet_eq, kStar_eq, lt_min_iff]
  refine and_congr (by constructor <;> intro h <;> linarith) ?_
  rw [sub_pos, lt_sub_iff_add_lt, lt_div_iff₀ haμ]; constructor <;> intro h <;> linarith

theorem kStar_nosDamping_eq (fDeriv β lam χ a b μ : ℝ) :
    kStar (nosDamping fDeriv β lam χ) a b μ =
      min (a + μ) (a * b / (a + μ)) - (β - lam - χ) - fDeriv := by
  rw [kStar_eq, min_sub_sub_right, nosDamping_eq]; ring

theorem kStar_nosDamping_eq_netDrain_sub {fDeriv β lam χ a b μ : ℝ} (haμ : 0 < a + μ)
    (hdet_active : a * b ≤ (a + μ) ^ 2) :
    kStar (nosDamping fDeriv β lam χ) a b μ = netDrain β lam χ a b μ - fDeriv := by
  rw [kStar_nosDamping_eq, min_eq_right ((div_le_iff₀ haμ).mpr (by nlinarith)), netDrain_eq]; ring

theorem hasDerivAt_nosDamping_fSatDeriv_kappa {α κ vStar β lam χ : ℝ}
    (hden : 1 + κ * vStar ^ 2 ≠ 0) :
    HasDerivAt (fun κ' ↦ nosDamping (fSatDeriv α κ' vStar) β lam χ)
      (-4 * α * vStar ^ 3 / (1 + κ * vStar ^ 2) ^ 3) κ := by
  rw [show (fun κ' ↦ nosDamping (fSatDeriv α κ' vStar) β lam χ) =
    fun κ' ↦ fSatDeriv α κ' vStar + (β - lam - χ) from
    funext fun κ' ↦ by rw [nosDamping_eq]; ring]
  exact (hasDerivAt_fSatDeriv_kappa hden).add_const _

theorem deriv_nosDamping_fSatDeriv_kappa_neg {α κ vStar β lam χ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hv : 0 < vStar) :
    deriv (fun κ' ↦ nosDamping (fSatDeriv α κ' vStar) β lam χ) κ < 0 := by
  rw [(hasDerivAt_nosDamping_fSatDeriv_kappa (by positivity)).deriv]
  exact deriv_fSatDeriv_kappa_neg hα hκ hv

theorem hasDerivAt_kStar_kappa {α κ vStar β lam χ a b μ : ℝ} (hden : 1 + κ * vStar ^ 2 ≠ 0) :
    HasDerivAt (fun κ' ↦ kStar (nosDamping (fSatDeriv α κ' vStar) β lam χ) a b μ)
      (4 * α * vStar ^ 3 / (1 + κ * vStar ^ 2) ^ 3) κ := by
  rw [show (fun κ' ↦ kStar (nosDamping (fSatDeriv α κ' vStar) β lam χ) a b μ) =
    fun κ' ↦ (min (a + μ) (a * b / (a + μ)) - (β - lam - χ)) - fSatDeriv α κ' vStar from
    funext fun κ' ↦ kStar_nosDamping_eq (fSatDeriv α κ' vStar) β lam χ a b μ]
  exact ((hasDerivAt_const κ _).sub (hasDerivAt_fSatDeriv_kappa hden)).congr_deriv (by ring)

theorem hasDerivAt_gStar_kappa {α κ vStar β lam χ a b μ ρW : ℝ} (hden : 1 + κ * vStar ^ 2 ≠ 0) :
    HasDerivAt (fun κ' ↦ gStar (nosDamping (fSatDeriv α κ' vStar) β lam χ) a b μ ρW)
      (4 * α * vStar ^ 3 / (1 + κ * vStar ^ 2) ^ 3 / ρW) κ := by
  rw [show (fun κ' ↦ gStar (nosDamping (fSatDeriv α κ' vStar) β lam χ) a b μ ρW) =
    fun κ' ↦ kStar (nosDamping (fSatDeriv α κ' vStar) β lam χ) a b μ / ρW from
    funext fun _ ↦ gStar_eq _ a b μ ρW]
  exact (hasDerivAt_kStar_kappa hden).div_const ρW

theorem strictMonoOn_kStar_kappa {α vStar β lam χ a b μ : ℝ} (hα : 0 < α) (hv : 0 < vStar) :
    StrictMonoOn (fun κ ↦ kStar (nosDamping (fSatDeriv α κ vStar) β lam χ) a b μ) (Set.Ioi 0) :=
  strictMonoOn_Ioi_of_hasDerivAt_pos (fun _ hκ ↦ hasDerivAt_kStar_kappa (by positivity))
    fun _ _ ↦ by positivity

theorem strictMonoOn_gStar_kappa {α vStar β lam χ a b μ ρW : ℝ} (hα : 0 < α) (hv : 0 < vStar)
    (hρ : 0 < ρW) :
    StrictMonoOn (fun κ ↦ gStar (nosDamping (fSatDeriv α κ vStar) β lam χ) a b μ ρW)
      (Set.Ioi 0) :=
  strictMonoOn_Ioi_of_hasDerivAt_pos (fun _ hκ ↦ hasDerivAt_gStar_kappa (by positivity))
    fun _ _ ↦ by positivity

/-! ### 6. Saddle-node fold, Hopf admissibility, Bogdanov–Takens locus, and parameter trends -/

theorem nosNodeDet_eq_neg_add_mul_slope {fDeriv β lam χ a b μ : ℝ} (haμ : a + μ ≠ 0) :
    nosNodeDet (nosDamping fDeriv β lam χ) a b μ =
      -(a + μ) * (fDeriv + nosLinSlope β lam χ a b μ) := by
  rw [nosNodeDet_eq, nosDamping_eq, nosLinSlope_eq]; field_simp; ring

theorem nosNodeDet_eq_zero_iff_fold {α κ vStar β lam χ a b μ : ℝ} (haμ : 0 < a + μ) :
    nosNodeDet (nosDamping (fSatDeriv α κ vStar) β lam χ) a b μ = 0 ↔
      fSatDeriv α κ vStar + nosLinSlope β lam χ a b μ = 0 := by
  rw [nosNodeDet_eq_neg_add_mul_slope haμ.ne', mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr haμ.ne')]

theorem nosNodeDet_pos_iff_slope_neg {α κ vStar β lam χ a b μ : ℝ} (haμ : 0 < a + μ) :
    0 < nosNodeDet (nosDamping (fSatDeriv α κ vStar) β lam χ) a b μ ↔
      fSatDeriv α κ vStar + nosLinSlope β lam χ a b μ < 0 := by
  rw [nosNodeDet_eq_neg_add_mul_slope haμ.ne']; constructor <;> intro h <;> nlinarith

/-- Hopf admissibility: $(\exists \bar d,\, T_i = 0 \land \Delta_i > 0) \iff (a + \mu)^2 < ab$. -/
theorem hopf_admissible_iff (a b μ : ℝ) :
    (∃ dBar, nosNodeTrace dBar a μ = 0 ∧ 0 < nosNodeDet dBar a b μ) ↔ (a + μ) ^ 2 < a * b := by
  refine ⟨fun ⟨dBar, hT, hΔ⟩ ↦ ?_, fun hab ↦
    ⟨a + μ, by rw [nosNodeTrace_eq]; ring, by rw [nosNodeDet_eq]; nlinarith⟩⟩
  rw [nosNodeTrace_eq] at hT; rw [show dBar = a + μ by linarith, nosNodeDet_eq] at hΔ; nlinarith

theorem not_hopf_of_mul_le_sq {a b μ : ℝ} (hle : a * b ≤ (a + μ) ^ 2) :
    ¬ ∃ dBar : ℝ, nosNodeTrace dBar a μ = 0 ∧ 0 < nosNodeDet dBar a b μ := by
  rw [hopf_admissible_iff]; linarith

theorem nosNodeJacobian_hopf_purelyImaginary_spectrum {dBar a b μ : ℝ}
    (hT : nosNodeTrace dBar a μ = 0) (hab : (a + μ) ^ 2 < a * b) :
    let ω := Real.sqrt (a * b - (a + μ) ^ 2)
    0 < ω ∧ (∀ z : ℂ, aeval z (nosNodeJacobian dBar a b μ).charpoly = 0 ↔
      z = Complex.I * (ω : ℂ) ∨ z = -(Complex.I * (ω : ℂ))) := by
  intro ω; have hsub : 0 < a * b - (a + μ) ^ 2 := sub_pos.mpr hab
  have hd : dBar = a + μ := by rw [nosNodeTrace_eq] at hT; linarith
  have hΔ : nosNodeDet dBar a b μ = a * b - (a + μ) ^ 2 := by rw [hd, nosNodeDet_eq]; ring
  have hω_sq : (ω : ℂ) ^ 2 = ((a * b - (a + μ) ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hsub.le
  refine ⟨Real.sqrt_pos.mpr hsub, fun z ↦ ?_⟩
  rw [aeval_charpoly_nosNodeJacobian_eq_zero_iff, hT, hΔ]
  have hfac : z ^ 2 - ((0 : ℝ) : ℂ) * z + ((a * b - (a + μ) ^ 2 : ℝ) : ℂ) =
      (z - Complex.I * (ω : ℂ)) * (z + Complex.I * (ω : ℂ)) := by
    rw [← hω_sq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem bogdanov_takens_iff (a b μ : ℝ) :
    (∃ dBar, nosNodeTrace dBar a μ = 0 ∧ nosNodeDet dBar a b μ = 0) ↔ a * b = (a + μ) ^ 2 := by
  refine ⟨fun ⟨dBar, hT, hΔ⟩ ↦ ?_, fun hab ↦
    ⟨a + μ, by rw [nosNodeTrace_eq]; ring, by rw [nosNodeDet_eq]; nlinarith⟩⟩
  rw [nosNodeTrace_eq] at hT; rw [show dBar = a + μ by linarith, nosNodeDet_eq] at hΔ; nlinarith

/-- Equilibrium external drive $I^*(v^*) = -f_{\mathrm{sat}}(v^*) - L v^* - \gamma - \chi
v_{\mathrm{rest}}$ sustaining steady queue level $v^*$. -/
noncomputable def nosEqDrive (α κ β γ lam χ vRest a b μ vStar : ℝ) : ℝ :=
  -fSat α κ vStar - nosLinSlope β lam χ a b μ * vStar - γ - χ * vRest

theorem nosEqDrive_eq (α κ β γ lam χ vRest a b μ vStar : ℝ) :
    nosEqDrive α κ β γ lam χ vRest a b μ vStar =
      -fSat α κ vStar - nosLinSlope β lam χ a b μ * vStar - γ - χ * vRest := by rfl

theorem nosEqDrive_def (α κ β γ lam χ vRest a b μ : ℝ) :
    nosEqDrive α κ β γ lam χ vRest a b μ = fun vStar ↦
      -fSat α κ vStar - nosLinSlope β lam χ a b μ * vStar - γ - χ * vRest := by rfl

theorem nosEqMap_eq_zero_iff_eq_nosEqDrive (α κ β γ lam χ vRest a b μ vStar I : ℝ) :
    nosEqMap α κ (nosLinSlope β lam χ a b μ) (γ + χ * vRest + I) vStar = 0 ↔
      I = nosEqDrive α κ β γ lam χ vRest a b μ vStar := by
  rw [nosEqMap_eq, nosEqDrive_eq]; constructor <;> intro h <;> linarith

theorem strictMono_nosEqDrive_lam {α κ β γ χ vRest a b μ vStar : ℝ} (hv : 0 < vStar) :
    StrictMono fun lam ↦ nosEqDrive α κ β γ lam χ vRest a b μ vStar := by
  intro lam₁ lam₂ hlt; dsimp only
  rw [nosEqDrive_eq, nosEqDrive_eq, nosLinSlope_eq, nosLinSlope_eq]; nlinarith

theorem strictMono_nosEqDrive_chi {α κ β γ lam vRest a b μ vStar : ℝ} (hv : vRest < vStar) :
    StrictMono fun χ ↦ nosEqDrive α κ β γ lam χ vRest a b μ vStar := by
  intro χ₁ χ₂ hlt; dsimp only
  rw [nosEqDrive_eq, nosEqDrive_eq, nosLinSlope_eq, nosLinSlope_eq]; nlinarith

theorem strictAnti_nosEqDrive_alpha {κ β γ lam χ vRest a b μ vStar : ℝ} (hκ : 0 ≤ κ)
    (hv : 0 < vStar) :
    StrictAnti fun α ↦ nosEqDrive α κ β γ lam χ vRest a b μ vStar := by
  intro α₁ α₂ hlt; dsimp only
  have hpos : 0 < vStar ^ 2 / (1 + κ * vStar ^ 2) := by positivity
  have hmul := mul_lt_mul_of_pos_right hlt hpos
  rw [nosEqDrive_eq, nosEqDrive_eq, fSat_eq, fSat_eq, mul_div_assoc α₁, mul_div_assoc α₂]
  linarith

/-- Implicit-function queue reduction $\frac{dv^*}{d\kappa}(\kappa_0) < 0$ along any
differentiable equilibrium branch $\kappa \mapsto v^*(\kappa)$ with $v^*(\kappa_0) \ne 0$ and
$f'_{\mathrm{sat}}(v^*(\kappa_0)) + L < 0$ (Equation (78)). -/
theorem deriv_vStar_kappa_neg {α κ₀ L C : ℝ} {vStar : ℝ → ℝ}
    (hα : 0 < α) (hκ₀ : 0 < κ₀) (hv₀ : vStar κ₀ ≠ 0)
    (hv_diff : DifferentiableAt ℝ vStar κ₀)
    (heq : ∀ᶠ κ in 𝓝 κ₀, nosEqMap α κ L C (vStar κ) = 0)
    (hneg : fSatDeriv α κ₀ (vStar κ₀) + L < 0) :
    deriv vStar κ₀ < 0 := by
  have hden : 1 + κ₀ * (vStar κ₀) ^ 2 ≠ 0 := by positivity
  have heq_deriv : HasDerivAt (fun κ' ↦ nosEqMap α κ' L C (vStar κ')) 0 κ₀ :=
    (hasDerivAt_const κ₀ (0 : ℝ)).congr_of_eventuallyEq heq
  have hd := hasDerivAt_vStar_of_nosEqMap_zero hden hv_diff heq_deriv hneg.ne
  rw [hd.deriv]
  exact div_neg_of_pos_of_neg (neg_pos.mpr (deriv_fSat_kappa_neg hα hκ₀ hv₀)) hneg

/-- Quadratic saddle-node onset drive
$I_{\mathrm{SN}} = \frac{L^2}{4\alpha} - \gamma - \chi v_{\mathrm{rest}}$. -/
noncomputable def quadSnDrive (α L γ χ vRest : ℝ) : ℝ :=
  L ^ 2 / (4 * α) - γ - χ * vRest

theorem quadSnDrive_eq (α L γ χ vRest : ℝ) :
    quadSnDrive α L γ χ vRest = L ^ 2 / (4 * α) - γ - χ * vRest := by rfl

theorem quadSnDrive_def (α L γ χ : ℝ) :
    quadSnDrive α L γ χ = fun vRest ↦ L ^ 2 / (4 * α) - γ - χ * vRest := by rfl

/-- Zero-discriminant saddle-node condition $D = 0 \iff I = I_{\mathrm{SN}}$ for $\alpha \ne 0$. -/
theorem nosQuadDisc_eq_zero_iff_eq_quadSnDrive {α : ℝ} (L γ χ vRest I : ℝ) (hα : α ≠ 0) :
    nosQuadDisc α L (nosConstDrive γ χ vRest I) = 0 ↔ I = quadSnDrive α L γ χ vRest := by
  rw [nosQuadDisc_eq, nosConstDrive_eq, quadSnDrive_eq]
  constructor <;> intro h
  · have h4α : 4 * α ≠ 0 := mul_ne_zero (by norm_num) hα
    have heq : 4 * α * I = L ^ 2 - 4 * α * (γ + χ * vRest) := by linarith
    calc I = (4 * α * I) / (4 * α) := by field_simp
      _ = (L ^ 2 - 4 * α * (γ + χ * vRest)) / (4 * α) := by rw [heq]
      _ = L ^ 2 / (4 * α) - γ - χ * vRest := by field_simp; ring
  · rw [h]; field_simp; ring

/-- Increasing service rate $\lambda$ in $L < 0$ shifts the quadratic saddle-node onset
$I_{\mathrm{SN}}$ to larger drive. -/
theorem strictMono_quadSnDrive_lam {α β γ χ vRest a b μ lam₁ lam₂ : ℝ}
    (hα : 0 < α) (hL₁ : nosLinSlope β lam₁ χ a b μ < 0) (hlt : lam₁ < lam₂) :
    quadSnDrive α (nosLinSlope β lam₁ χ a b μ) γ χ vRest <
      quadSnDrive α (nosLinSlope β lam₂ χ a b μ) γ χ vRest := by
  have hdiff : nosLinSlope β lam₂ χ a b μ - nosLinSlope β lam₁ χ a b μ = -(lam₂ - lam₁) := by
    rw [nosLinSlope_eq, nosLinSlope_eq]; ring
  have hsq : nosLinSlope β lam₁ χ a b μ ^ 2 < nosLinSlope β lam₂ χ a b μ ^ 2 := by nlinarith
  have hdiv : nosLinSlope β lam₁ χ a b μ ^ 2 / (4 * α) <
      nosLinSlope β lam₂ χ a b μ ^ 2 / (4 * α) :=
    (div_lt_div_iff_of_pos_right (by positivity)).mpr hsq
  rw [quadSnDrive_eq, quadSnDrive_eq]; linarith

/-- Increasing subthreshold damping $\chi$ when $v_{\mathrm{rest}} < -L / (2\alpha)$ shifts the
quadratic saddle-node onset $I_{\mathrm{SN}}$ to larger drive. -/
theorem strictMono_quadSnDrive_chi {α β γ lam vRest a b μ χ₁ χ₂ : ℝ}
    (hα : 0 < α) (hv : vRest < -nosLinSlope β lam χ₁ a b μ / (2 * α)) (hlt : χ₁ < χ₂) :
    quadSnDrive α (nosLinSlope β lam χ₁ a b μ) γ χ₁ vRest <
      quadSnDrive α (nosLinSlope β lam χ₂ a b μ) γ χ₂ vRest := by
  set L₁ := nosLinSlope β lam χ₁ a b μ
  set L₂ := nosLinSlope β lam χ₂ a b μ
  have hL₂ : L₂ = L₁ - (χ₂ - χ₁) := by dsimp [L₁, L₂]; rw [nosLinSlope_eq, nosLinSlope_eq]; ring
  have hgap : 0 < -L₁ / (2 * α) - vRest := sub_pos.mpr hv
  have hterm : 0 < (χ₂ - χ₁) * ((-L₁ / (2 * α) - vRest) + (χ₂ - χ₁) / (4 * α)) :=
    mul_pos (sub_pos.mpr hlt) (by positivity)
  have hid : quadSnDrive α L₂ γ χ₂ vRest - quadSnDrive α L₁ γ χ₁ vRest =
      (χ₂ - χ₁) * ((-L₁ / (2 * α) - vRest) + (χ₂ - χ₁) / (4 * α)) := by
    rw [quadSnDrive_eq, quadSnDrive_eq, hL₂]
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp; ring
  linarith

/-- Increasing excitability $\alpha > 0$ when $L \ne 0$ shifts the quadratic saddle-node onset
$I_{\mathrm{SN}}$ to smaller drive. -/
theorem strictAnti_quadSnDrive_alpha {L γ χ vRest α₁ α₂ : ℝ}
    (hL : L ≠ 0) (hα₁ : 0 < α₁) (hlt : α₁ < α₂) :
    quadSnDrive α₂ L γ χ vRest < quadSnDrive α₁ L γ χ vRest := by
  have hα₂ : 0 < α₂ := hα₁.trans hlt
  have hL2 : 0 < L ^ 2 := sq_pos_of_ne_zero hL
  have hdiv : L ^ 2 / (4 * α₂) < L ^ 2 / (4 * α₁) :=
    div_lt_div_of_pos_left hL2 (by positivity) (by linarith)
  rw [quadSnDrive_eq, quadSnDrive_eq]; linarith

/-- Envelope derivative of the saddle-node drive along a differentiable fold branch
$f'_{\mathrm{sat}}(v^*(p)) + L(\lambda(p)) = 0$. -/
theorem hasDerivAt_nosEqDrive_along_fold {α κ β γ χ vRest a b μ p v' : ℝ}
    {vStar lam lam' : ℝ → ℝ}
    (hden : 1 + κ * (vStar p) ^ 2 ≠ 0)
    (hv : HasDerivAt vStar v' p) (hlam : HasDerivAt lam (lam' p) p)
    (hfold : fSatDeriv α κ (vStar p) + nosLinSlope β (lam p) χ a b μ = 0) :
    HasDerivAt (fun q ↦ nosEqDrive α κ β γ (lam q) χ vRest a b μ (vStar q))
      (vStar p * lam' p) p := by
  have hf : HasDerivAt (fun q ↦ fSat α κ (vStar q)) (fSatDeriv α κ (vStar p) * v') p :=
    (hasDerivAt_fSat (α := α) hden).comp p hv
  have hL : HasDerivAt (fun q ↦ nosLinSlope β (lam q) χ a b μ) (-lam' p) p := by
    rw [show (fun q ↦ nosLinSlope β (lam q) χ a b μ) =
      fun q ↦ (β - χ - a * b / (a + μ)) - lam q from
      funext fun q ↦ by rw [nosLinSlope_eq]; ring]
    exact ((hasDerivAt_const p _).sub hlam).congr_deriv (by ring)
  have hmul := hL.mul hv
  rw [show (fun q ↦ nosEqDrive α κ β γ (lam q) χ vRest a b μ (vStar q)) =
    fun q ↦ -fSat α κ (vStar q) - nosLinSlope β (lam q) χ a b μ * vStar q - γ - χ * vRest from
    funext fun q ↦ nosEqDrive_eq α κ β γ (lam q) χ vRest a b μ (vStar q)]
  refine (((hf.neg.sub hmul).sub_const γ).sub_const (χ * vRest)).congr_deriv ?_
  rw [show -(fSatDeriv α κ (vStar p) * v') -
      (-lam' p * vStar p + nosLinSlope β (lam p) χ a b μ * v') =
      -(fSatDeriv α κ (vStar p) + nosLinSlope β (lam p) χ a b μ) * v' + vStar p * lam' p
    by ring, hfold]
  ring

/-- Quadratic small-signal Hopf-onset membrane equilibrium
$v_{\mathrm{H}} = \frac{a + \mu + \lambda + \chi - \beta}{2\alpha}$. -/
noncomputable def quadHopfV (α β lam χ a μ : ℝ) : ℝ :=
  (a + μ + lam + χ - β) / (2 * α)

theorem quadHopfV_eq (α β lam χ a μ : ℝ) :
    quadHopfV α β lam χ a μ = (a + μ + lam + χ - β) / (2 * α) := by rfl

theorem quadHopfV_def (α β lam χ a : ℝ) :
    quadHopfV α β lam χ a = fun μ ↦ (a + μ + lam + χ - β) / (2 * α) := by rfl

/-- At $v = v_{\mathrm{H}}$ ($\alpha \ne 0$), the quadratic small-signal Jacobian trace
vanishes: $T_i = 0$. -/
theorem quadHopfV_trace_zero {α β lam χ a μ : ℝ} (hα : α ≠ 0) :
    nosNodeTrace (nosDamping (2 * α * quadHopfV α β lam χ a μ) β lam χ) a μ = 0 := by
  rw [nosNodeTrace_eq, nosDamping_eq, quadHopfV_eq]
  field_simp
  ring

/-- Quadratic small-signal Hopf-onset external drive
$I_{\mathrm{H}} = -\alpha v_{\mathrm{H}}^2 - L v_{\mathrm{H}} - \gamma - \chi v_{\mathrm{rest}}$. -/
noncomputable def quadHopfDrive (α β γ lam χ vRest a b μ : ℝ) : ℝ :=
  -α * (quadHopfV α β lam χ a μ) ^ 2 - nosLinSlope β lam χ a b μ * quadHopfV α β lam χ a μ -
    γ - χ * vRest

theorem quadHopfDrive_eq (α β γ lam χ vRest a b μ : ℝ) :
    quadHopfDrive α β γ lam χ vRest a b μ =
      -α * (quadHopfV α β lam χ a μ) ^ 2 -
        nosLinSlope β lam χ a b μ * quadHopfV α β lam χ a μ - γ - χ * vRest := by rfl

theorem quadHopfDrive_def (α β γ lam χ vRest a b : ℝ) :
    quadHopfDrive α β γ lam χ vRest a b = fun μ ↦
      -α * (quadHopfV α β lam χ a μ) ^ 2 -
        nosLinSlope β lam χ a b μ * quadHopfV α β lam χ a μ - γ - χ * vRest := by rfl

/-- Exact Bogdanov--Takens onset gap identity:
$I_{\mathrm{SN}} - I_{\mathrm{H}} = \frac{(ab - (a + \mu)^2)^2}{4\alpha(a + \mu)^2}$
for $\alpha \ne 0$ and $a + \mu \ne 0$. -/
theorem quadSnDrive_sub_quadHopfDrive {α β γ lam χ vRest a b μ : ℝ}
    (hα : α ≠ 0) (haμ : a + μ ≠ 0) :
    quadSnDrive α (nosLinSlope β lam χ a b μ) γ χ vRest -
        quadHopfDrive α β γ lam χ vRest a b μ =
      (a * b - (a + μ) ^ 2) ^ 2 / (4 * α * (a + μ) ^ 2) := by
  rw [quadSnDrive_eq, quadHopfDrive_eq, quadHopfV_eq, nosLinSlope_eq]
  field_simp
  ring

/-- For $\alpha > 0$ and $a + \mu \ne 0$, the quadratic Hopf onset never exceeds the
saddle-node onset: $I_{\mathrm{H}} \le I_{\mathrm{SN}}$. -/
theorem quadHopfDrive_le_quadSnDrive {α β γ lam χ vRest a b μ : ℝ}
    (hα : 0 < α) (haμ : a + μ ≠ 0) :
    quadHopfDrive α β γ lam χ vRest a b μ ≤
      quadSnDrive α (nosLinSlope β lam χ a b μ) γ χ vRest := by
  have hsub := quadSnDrive_sub_quadHopfDrive (β := β) (γ := γ) (lam := lam) (χ := χ)
    (vRest := vRest) (b := b) hα.ne' haμ
  have hden : 0 < 4 * α * (a + μ) ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero haμ)
  have hnonneg : 0 ≤ (a * b - (a + μ) ^ 2) ^ 2 / (4 * α * (a + μ) ^ 2) :=
    div_nonneg (sq_nonneg _) hden.le
  linarith

/-- For $\alpha > 0$ and $a + \mu \ne 0$, $I_{\mathrm{H}} < I_{\mathrm{SN}}$ holds strictly iff
$ab \ne (a + \mu)^2$. -/
theorem quadHopfDrive_lt_quadSnDrive_iff {α β γ lam χ vRest a b μ : ℝ}
    (hα : 0 < α) (haμ : a + μ ≠ 0) :
    quadHopfDrive α β γ lam χ vRest a b μ <
        quadSnDrive α (nosLinSlope β lam χ a b μ) γ χ vRest ↔
      a * b ≠ (a + μ) ^ 2 := by
  have hsub := quadSnDrive_sub_quadHopfDrive (β := β) (γ := γ) (lam := lam) (χ := χ)
    (vRest := vRest) (b := b) hα.ne' haμ
  have hden : 0 < 4 * α * (a + μ) ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero haμ)
  rw [← sub_pos, hsub, div_pos_iff_of_pos_right hden, sq_pos_iff, sub_ne_zero]

/-- For $\alpha \ne 0$ and $a + \mu \ne 0$, $I_{\mathrm{H}} = I_{\mathrm{SN}}$ holds iff the
Bogdanov--Takens condition $ab = (a + \mu)^2$ holds. -/
theorem quadHopfDrive_eq_quadSnDrive_iff {α β γ lam χ vRest a b μ : ℝ}
    (hα : α ≠ 0) (haμ : a + μ ≠ 0) :
    quadHopfDrive α β γ lam χ vRest a b μ =
        quadSnDrive α (nosLinSlope β lam χ a b μ) γ χ vRest ↔
      a * b = (a + μ) ^ 2 := by
  have hsub := quadSnDrive_sub_quadHopfDrive (β := β) (γ := γ) (lam := lam) (χ := χ)
    (vRest := vRest) (b := b) hα haμ
  have hden : 4 * α * (a + μ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hα) (pow_ne_zero 2 haμ)
  rw [eq_comm, ← sub_eq_zero, hsub, div_eq_zero_iff, or_iff_left hden, sq_eq_zero_iff,
    sub_eq_zero]

/-- Increasing service rate $\lambda$ when $L(\lambda_1) < 0$ shifts the quadratic Hopf onset
$I_{\mathrm{H}}$ to larger drive. -/
theorem strictMono_quadHopfDrive_lam {α β γ χ vRest a b μ lam₁ lam₂ : ℝ}
    (hα : 0 < α) (haμ : a + μ ≠ 0)
    (hL₁ : nosLinSlope β lam₁ χ a b μ < 0) (hlt : lam₁ < lam₂) :
    quadHopfDrive α β γ lam₁ χ vRest a b μ < quadHopfDrive α β γ lam₂ χ vRest a b μ := by
  have h1 := quadSnDrive_sub_quadHopfDrive (β := β) (γ := γ) (lam := lam₁) (χ := χ)
    (vRest := vRest) (b := b) hα.ne' haμ
  have h2 := quadSnDrive_sub_quadHopfDrive (β := β) (γ := γ) (lam := lam₂) (χ := χ)
    (vRest := vRest) (b := b) hα.ne' haμ
  have hsn := strictMono_quadSnDrive_lam (γ := γ) (vRest := vRest) hα hL₁ hlt
  linarith

/-- Increasing subthreshold damping $\chi$ when $v_{\mathrm{rest}} < -L(\chi_1) / (2\alpha)$
shifts the quadratic Hopf onset $I_{\mathrm{H}}$ to larger drive. -/
theorem strictMono_quadHopfDrive_chi {α β γ lam vRest a b μ χ₁ χ₂ : ℝ}
    (hα : 0 < α) (haμ : a + μ ≠ 0)
    (hv : vRest < -nosLinSlope β lam χ₁ a b μ / (2 * α)) (hlt : χ₁ < χ₂) :
    quadHopfDrive α β γ lam χ₁ vRest a b μ < quadHopfDrive α β γ lam χ₂ vRest a b μ := by
  have h1 := quadSnDrive_sub_quadHopfDrive (β := β) (γ := γ) (lam := lam) (χ := χ₁)
    (vRest := vRest) (b := b) hα.ne' haμ
  have h2 := quadSnDrive_sub_quadHopfDrive (β := β) (γ := γ) (lam := lam) (χ := χ₂)
    (vRest := vRest) (b := b) hα.ne' haμ
  have hsn := strictMono_quadSnDrive_chi (γ := γ) hα hv hlt
  linarith

/-- Increasing excitability $\alpha > 0$ in the Hopf-admissible regime $(a + \mu)^2 < ab$
with $a + \mu > 0$ and $v_{\mathrm{H}} > 0$ shifts the quadratic Hopf onset $I_{\mathrm{H}}$
to smaller drive. -/
theorem strictAnti_quadHopfDrive_alpha {β γ lam χ vRest a b μ α₁ α₂ : ℝ}
    (haμ : 0 < a + μ) (hHopf : (a + μ) ^ 2 < a * b)
    (hv : 0 < a + μ + lam + χ - β) (hα₁ : 0 < α₁) (hlt : α₁ < α₂) :
    quadHopfDrive α₂ β γ lam χ vRest a b μ < quadHopfDrive α₁ β γ lam χ vRest a b μ := by
  have hα₂ : 0 < α₂ := hα₁.trans hlt
  set S := a + μ + lam + χ - β
  set N := S * (S + 2 * (a * b - (a + μ) ^ 2) / (a + μ))
  have hdiff_pos : 0 < a * b - (a + μ) ^ 2 := sub_pos.mpr hHopf
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hid (α : ℝ) (hα : α ≠ 0) :
      quadHopfDrive α β γ lam χ vRest a b μ = N / (4 * α) - γ - χ * vRest := by
    dsimp [N, S]
    rw [quadHopfDrive_eq, quadHopfV_eq, nosLinSlope_eq]
    have haμ_ne : a + μ ≠ 0 := haμ.ne'
    field_simp
    ring
  rw [hid α₂ hα₂.ne', hid α₁ hα₁.ne']
  have hdiv : N / (4 * α₂) < N / (4 * α₁) :=
    div_lt_div_of_pos_left hN_pos (by positivity) (by linarith)
  linarith

/-- Envelope derivative of the equilibrium drive along a differentiable Hopf branch
$T_i(v^*(p), \lambda(p)) = 0$. -/
theorem hasDerivAt_nosEqDrive_along_hopf {α κ β γ χ vRest a b μ p v' : ℝ}
    {vStar lam lam' : ℝ → ℝ}
    (hden : 1 + κ * (vStar p) ^ 2 ≠ 0) (haμ : a + μ ≠ 0)
    (hv : HasDerivAt vStar v' p) (hlam : HasDerivAt lam (lam' p) p)
    (hhopf : nosNodeTrace (nosDamping (fSatDeriv α κ (vStar p)) β (lam p) χ) a μ = 0) :
    HasDerivAt (fun q ↦ nosEqDrive α κ β γ (lam q) χ vRest a b μ (vStar q))
      ((a * b / (a + μ) - (a + μ)) * v' + vStar p * lam' p) p := by
  have hf : HasDerivAt (fun q ↦ fSat α κ (vStar q)) (fSatDeriv α κ (vStar p) * v') p :=
    (hasDerivAt_fSat (α := α) hden).comp p hv
  have hL : HasDerivAt (fun q ↦ nosLinSlope β (lam q) χ a b μ) (-lam' p) p := by
    rw [show (fun q ↦ nosLinSlope β (lam q) χ a b μ) =
      fun q ↦ (β - χ - a * b / (a + μ)) - lam q from
      funext fun q ↦ by rw [nosLinSlope_eq]; ring]
    exact ((hasDerivAt_const p _).sub hlam).congr_deriv (by ring)
  have hmul := hL.mul hv
  rw [show (fun q ↦ nosEqDrive α κ β γ (lam q) χ vRest a b μ (vStar q)) =
    fun q ↦ -fSat α κ (vStar q) - nosLinSlope β (lam q) χ a b μ * vStar q - γ - χ * vRest from
    funext fun q ↦ nosEqDrive_eq α κ β γ (lam q) χ vRest a b μ (vStar q)]
  refine (((hf.neg.sub hmul).sub_const γ).sub_const (χ * vRest)).congr_deriv ?_
  rw [nosNodeTrace_eq, nosDamping_eq] at hhopf
  have hf_eq : fSatDeriv α κ (vStar p) = a + μ - β + lam p + χ := by linarith
  rw [hf_eq, nosLinSlope_eq]
  field_simp
  ring

/-- Unconditional witnesses for (i) overdamped Hurwitz stability, (ii) underdamped Hurwitz
stability with positive oscillation period, and (iii) Hopf purely imaginary spectrum. -/
theorem exists_nosNodeJacobian_regime_witnesses :
    (∃ dBar a b μ : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ μ ∧
      (nosNodeJacobian dBar a b μ).IsHurwitzStable ∧
      nosNodeTrace dBar a μ < 0 ∧ 0 < nosNodeDet dBar a b μ ∧
      4 * nosNodeDet dBar a b μ < nosNodeTrace dBar a μ ^ 2) ∧
    (∃ dBar a b μ : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ μ ∧
      (nosNodeJacobian dBar a b μ).IsHurwitzStable ∧
      nosNodeTrace dBar a μ < 0 ∧
      nosNodeTrace dBar a μ ^ 2 < 4 * nosNodeDet dBar a b μ ∧
      0 < 2 * Real.pi /
        Real.sqrt (nosNodeDet dBar a b μ - (nosNodeTrace dBar a μ / 2) ^ 2)) ∧
    (∃ dBar a b μ : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ μ ∧
      nosNodeTrace dBar a μ = 0 ∧ 0 < nosNodeDet dBar a b μ ∧
      ∀ z : ℂ, aeval z (nosNodeJacobian dBar a b μ).charpoly = 0 ↔
        z = Complex.I * (Real.sqrt (a * b - (a + μ) ^ 2) : ℂ) ∨
          z = -(Complex.I * (Real.sqrt (a * b - (a + μ) ^ 2) : ℂ))) := by
  refine ⟨⟨-4, 1, 2, 0, by norm_num, by norm_num, le_rfl, ?_, ?_, ?_, ?_⟩,
    ⟨-1, 1, 4, 0, by norm_num, by norm_num, le_rfl, ?_, ?_, ?_, ?_⟩,
    ⟨1, 1, 2, 0, by norm_num, by norm_num, le_rfl, ?_, ?_, ?_⟩⟩
  · rw [isHurwitzStable_nosNodeJacobian_iff, nosNodeTrace_eq, nosNodeDet_eq]; norm_num
  · rw [nosNodeTrace_eq]; norm_num
  · rw [nosNodeDet_eq]; norm_num
  · rw [nosNodeTrace_eq, nosNodeDet_eq]; norm_num
  · rw [isHurwitzStable_nosNodeJacobian_iff, nosNodeTrace_eq, nosNodeDet_eq]; norm_num
  · rw [nosNodeTrace_eq]; norm_num
  · rw [nosNodeTrace_eq, nosNodeDet_eq]; norm_num
  · rw [nosNodeTrace_eq, nosNodeDet_eq]
    have hpos : 0 < Real.sqrt (1 * 4 - (-1) * (1 + 0) - ((-1 - (1 + 0)) / 2) ^ 2) :=
      Real.sqrt_pos.mpr (by norm_num)
    exact div_pos (mul_pos zero_lt_two Real.pi_pos) hpos
  · rw [nosNodeTrace_eq]; norm_num
  · rw [nosNodeDet_eq]; norm_num
  · exact (nosNodeJacobian_hopf_purelyImaginary_spectrum
      (by rw [nosNodeTrace_eq]; norm_num) (by norm_num)).2

/-- Unconditional Table 4 witness for quadratic Hopf admissibility $(a + \mu)^2 < ab$,
positive onset queue level $v_{\mathrm{H}} > 0$, strict ordering $I_{\mathrm{H}} < I_{\mathrm{SN}}$,
strictly increasing $I_{\mathrm{H}}$ under a service-rate sweep $\lambda \in [1/5, 3/10]$, and
Bogdanov--Takens coincidence $I_{\mathrm{H}} = I_{\mathrm{SN}}$ at $b = 5/4$. -/
theorem exists_quadHopf_and_sn_witness :
    ∃ α β γ lam₁ lam₂ χ vRest a b bBT μ : ℝ,
      α ∈ Set.Icc (2 / 5 : ℝ) 1 ∧ β ∈ Set.Icc (-1 / 10 : ℝ) (4 / 5) ∧
      γ ∈ Set.Icc (0 : ℝ) (3 / 20) ∧
      lam₁ ∈ Set.Icc (1 / 10 : ℝ) (3 / 10) ∧ lam₂ ∈ Set.Icc (1 / 10 : ℝ) (3 / 10) ∧
      χ ∈ Set.Icc (0 : ℝ) (2 / 25) ∧
      a ∈ Set.Icc (3 / 5 : ℝ) (9 / 5) ∧ b ∈ Set.Icc (3 / 5 : ℝ) (8 / 5) ∧
      bBT ∈ Set.Icc (3 / 5 : ℝ) (8 / 5) ∧ μ ∈ Set.Icc (0 : ℝ) (7 / 20) ∧
      0 < α ∧ 0 < a ∧ 0 < b ∧ 0 < μ ∧ lam₁ < lam₂ ∧
      (a + μ) ^ 2 < a * b ∧
      0 < quadHopfV α β lam₁ χ a μ ∧
      nosNodeTrace (nosDamping (2 * α * quadHopfV α β lam₁ χ a μ) β lam₁ χ) a μ = 0 ∧
      0 < nosNodeDet (nosDamping (2 * α * quadHopfV α β lam₁ χ a μ) β lam₁ χ) a b μ ∧
      quadHopfDrive α β γ lam₁ χ vRest a b μ <
        quadSnDrive α (nosLinSlope β lam₁ χ a b μ) γ χ vRest ∧
      quadHopfDrive α β γ lam₁ χ vRest a b μ <
        quadHopfDrive α β γ lam₂ χ vRest a b μ ∧
      a * bBT = (a + μ) ^ 2 ∧
      quadHopfDrive α β γ lam₁ χ vRest a bBT μ =
        quadSnDrive α (nosLinSlope β lam₁ χ a bBT μ) γ χ vRest := by
  refine ⟨1, 1 / 2, 0, 1 / 5, 3 / 10, 0, 0, 4 / 5, 3 / 2, 5 / 4, 1 / 5,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · rw [quadHopfV_eq]; norm_num
  · exact quadHopfV_trace_zero (by norm_num)
  · rw [nosNodeDet_eq, nosDamping_eq, quadHopfV_eq]; norm_num
  · exact (quadHopfDrive_lt_quadSnDrive_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact strictMono_quadHopfDrive_lam (by norm_num) (by norm_num)
      (by rw [nosLinSlope_eq]; norm_num) (by norm_num)
  · exact (quadHopfDrive_eq_quadSnDrive_iff (by norm_num) (by norm_num)).mpr (by norm_num)

end Papers.arxiv_2509_23516

end
