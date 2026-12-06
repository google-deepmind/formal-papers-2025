module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagna Wiśniewska, "Two-boost problem for
   the Newtonian potential at the infinity", arXiv:2512.13373v2,
   https://arxiv.org/abs/2512.13373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2512_13373.HamiltonianDynamics

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compactly Supported Hamiltonian Perturbations (`arXiv:2512.13373v2`, Section 2.2)

This module constructs the smooth cutoff function `χ : ℝ → [0, 1]` satisfying `χ(x) = 1` for
`x ≤ 0`, `χ(x) = 0` for `x ≥ 1`, and `-2 ≤ χ'(x) ≤ 0`, together with the spatial cutoff `χ₀`,
energy cutoff `χ₁`, and truncated Hamiltonian `H₁ = H₀ - χ₀ χ₁ V`, proving Remarks 2.4–2.5 and
Lemma 2.6 (`χ₀ χ₁ V + c ∈ ℋ`).

## Main declarations

* `Papers.arxiv_2512_13373.stdCutoff`: smooth monotone cutoff `χ : ℝ → [0, 1]` (`DefChi`).
* `Papers.arxiv_2512_13373.cutoffChi0`, `Papers.arxiv_2512_13373.cutoffChi1`: spatial and
  energy cutoffs (`DefChi0`, `DefChi1`).
* `Papers.arxiv_2512_13373.perturbedPotential`, `Papers.arxiv_2512_13373.perturbedHam`:
  truncated potential `χ₀ χ₁ V` and Hamiltonian `H₁ = H₀ - χ₀ χ₁ V` (`DefH1`).
* `Papers.arxiv_2512_13373.rem_relHvsH1`: `H₁⁻¹(c)`, `H⁻¹(c)`, and `H₀⁻¹(c)` lie in `χ₁⁻¹(1)`
  (`Remark 2.4`).
* `Papers.arxiv_2512_13373.fderiv_perturbedHam_eq_totalHam`,
  `Papers.arxiv_2512_13373.cotangentHamVecField_perturbedHam_eq_totalHam`,
  `Papers.arxiv_2512_13373.rem_equality`: agreement of `H₁` and `H` (and their differentials and
  Hamiltonian vector fields) on `T*B(R₁) ∩ H₁⁻¹(c)` and inclusion of radially confined critical
  points (`Remark 2.5`).
* `Papers.arxiv_2512_13373.perturbedPotential_mem_HSet`: `χ₀ χ₁ V + c ∈ ℋ` (`Lemma 2.6`).

## Source correspondence

* `DefChi` (`main2.tex:284-290`): `stdCutoff`
* `DefChi0`, `DefChi1`, `DefH1` (`main2.tex:293-297`): `cutoffChi0`, `cutoffChi1`, `perturbedHam`
* `rem:relHvsH1` (`main2.tex:299-301`): `rem_relHvsH1`
* `rem:equality` (`main2.tex:309-318`): `rem_equality`
* Lemma 2.6 (`main2.tex:321-351`): `perturbedPotential_mem_HSet`

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13373

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ContDiff ENNReal Interval

/-! ### Smooth Monotone Cutoff `χ : ℝ → [0, 1]` (`DefChi`, `main2.tex:284-290`) -/

/-- Smooth non-negative bump kernel supported in `[0, 1]` and equal to `1` on `[1/4, 3/4]`. -/
@[nolint defsWithUnderscore]
def bumpKernel (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t))

/-- Definitional expansion of `bumpKernel`. -/
theorem bumpKernel_def (t : ℝ) :
    bumpKernel t = Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t)) := by
  rw [bumpKernel]

/-- Non-negativity of `bumpKernel`. -/
theorem bumpKernel_nonneg (t : ℝ) : 0 ≤ bumpKernel t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- Upper bound `bumpKernel t ≤ 1`. -/
theorem bumpKernel_le_one (t : ℝ) : bumpKernel t ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (4 * t)
  have h2 := Real.smoothTransition.le_one (4 * t)
  have h3 := Real.smoothTransition.nonneg (4 * (1 - t))
  have h4 := Real.smoothTransition.le_one (4 * (1 - t))
  rw [bumpKernel_def]
  nlinarith

/-- Vanishing of `bumpKernel` for `t ≤ 0`. -/
theorem bumpKernel_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : bumpKernel t = 0 := by
  simp [bumpKernel_def, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t ≤ 0)]

/-- Vanishing of `bumpKernel` for `t ≥ 1`. -/
theorem bumpKernel_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpKernel t = 0 := by
  simp [bumpKernel_def, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (1 - t) ≤ 0)]

/-- On `[1/4, 3/4]`, `bumpKernel` equals `1`. -/
theorem bumpKernel_eq_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    bumpKernel t = 1 := by
  simp [bumpKernel_def,
    Real.smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ 4 * t),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2] : 1 ≤ 4 * (1 - t))]

/-- Smoothness (`ContDiff ℝ n`) of `bumpKernel`. -/
theorem contDiff_bumpKernel {n : ℕ∞} : ContDiff ℝ n bumpKernel := by
  have heq : bumpKernel =
      fun t ↦ Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t)) :=
    funext bumpKernel_def
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.smoothTransition (4 * t)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.mul contDiff_id : ContDiff ℝ ω fun t : ℝ ↦ 4 * t).of_le le_top)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.smoothTransition (4 * (1 - t))) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id) :
        ContDiff ℝ ω fun t : ℝ ↦ 4 * (1 - t)).of_le le_top)
  rw [heq]
  exact (h1.mul h2).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Total integral `∫₀¹ bumpKernel(t) dt`, bounded between `1/2` and `1`. -/
@[nolint defsWithUnderscore]
def bumpMass : ℝ :=
  ∫ t in (0 : ℝ)..1, bumpKernel t

/-- Definitional expansion of `bumpMass`. -/
theorem bumpMass_def : bumpMass = ∫ t in (0 : ℝ)..1, bumpKernel t := by
  rw [bumpMass]

/-- Lower bound `1 / 2 ≤ bumpMass`. -/
theorem bumpMass_ge_half : (1 / 2 : ℝ) ≤ bumpMass := by
  have hc : Continuous bumpKernel := (contDiff_bumpKernel (n := 0)).continuous
  have h1 : (∫ t in (0 : ℝ)..1, bumpKernel t) =
      ((∫ t in (0 : ℝ)..(1 / 4 : ℝ), bumpKernel t) +
        (∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ), bumpKernel t)) +
      (∫ t in (3 / 4 : ℝ)..1, bumpKernel t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (1 / 4)) (hc.intervalIntegrable (1 / 4) (3 / 4)),
        intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (3 / 4)) (hc.intervalIntegrable (3 / 4) 1)]
  have hi1 : 0 ≤ ∫ t in (0 : ℝ)..(1 / 4 : ℝ), bumpKernel t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ bumpKernel_nonneg t
  have hi3 : 0 ≤ ∫ t in (3 / 4 : ℝ)..1, bumpKernel t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ bumpKernel_nonneg t
  have hi2 : (∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ), bumpKernel t) = 1 / 2 := by
    have hcongr : Set.EqOn bumpKernel (fun _ ↦ (1 : ℝ)) (uIcc (1 / 4 : ℝ) (3 / 4)) := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      exact bumpKernel_eq_one_of_mem_Icc ht
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    norm_num
  rw [bumpMass_def]
  linarith

/-- Upper bound `bumpMass ≤ 1`. -/
theorem bumpMass_le_one : bumpMass ≤ 1 := by
  have hc : Continuous bumpKernel := (contDiff_bumpKernel (n := 0)).continuous
  have hle : (∫ t in (0 : ℝ)..1, bumpKernel t) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one
      (hc.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      fun t _ ↦ bumpKernel_le_one t
  simpa [bumpMass_def] using hle

/-- Strict positivity `0 < bumpMass`. -/
theorem bumpMass_pos : 0 < bumpMass := by
  linarith [bumpMass_ge_half]

/-- Smooth non-increasing cutoff function `χ : ℝ → [0, 1]` satisfying `χ(x) = 1` for `x ≤ 0`,
`χ(x) = 0` for `x ≥ 1`, and `-2 ≤ χ'(x) ≤ 0`. -/
@[nolint defsWithUnderscore]
def stdCutoff (x : ℝ) : ℝ :=
  1 - bumpMass⁻¹ * ∫ t in (0 : ℝ)..x, bumpKernel t

/-- Definitional expansion of `stdCutoff`. -/
theorem stdCutoff_def (x : ℝ) :
    stdCutoff x = 1 - bumpMass⁻¹ * ∫ t in (0 : ℝ)..x, bumpKernel t := by
  rw [stdCutoff]

/-- Explicit derivative of `stdCutoff` via the fundamental theorem of calculus. -/
theorem hasDerivAt_stdCutoff (x : ℝ) :
    HasDerivAt stdCutoff (-bumpMass⁻¹ * bumpKernel x) x := by
  have hc : Continuous bumpKernel := (contDiff_bumpKernel (n := 0)).continuous
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hsub := ((hasDerivAt_const x (1 : ℝ)).sub (hi.const_mul bumpMass⁻¹)).congr_deriv
    (show (0 : ℝ) - bumpMass⁻¹ * bumpKernel x = -bumpMass⁻¹ * bumpKernel x by ring)
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (stdCutoff_def y).symm)

/-- Formula for `deriv stdCutoff x`. -/
theorem deriv_stdCutoff (x : ℝ) : deriv stdCutoff x = -bumpMass⁻¹ * bumpKernel x :=
  (hasDerivAt_stdCutoff x).deriv

/-- Smoothness (`ContDiff ℝ n`) of `stdCutoff`. -/
theorem contDiff_stdCutoff {n : ℕ∞} : ContDiff ℝ n stdCutoff := by
  refine ((contDiff_all_iff_nat (𝕜 := ℝ) (E := ℝ) (F := ℝ) (f := stdCutoff)).2 fun m ↦ ?_) n
  induction m with
  | zero =>
    exact contDiff_zero.2
      (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_stdCutoff x).continuousAt)
  | succ m _ =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
    refine contDiff_succ_iff_deriv.2
      ⟨fun x ↦ (hasDerivAt_stdCutoff x).differentiableAt, by simp, ?_⟩
    have heq : deriv stdCutoff = fun x ↦ -bumpMass⁻¹ * bumpKernel x := funext deriv_stdCutoff
    rw [heq]
    exact contDiff_const.mul (contDiff_bumpKernel (n := m))

/-- For `x ≤ 0`, `stdCutoff x = 1`. -/
theorem stdCutoff_eq_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : stdCutoff x = 1 := by
  have hzero : (∫ t in (0 : ℝ)..x, bumpKernel t) = 0 := by
    have hcongr : Set.EqOn bumpKernel (fun _ ↦ (0 : ℝ)) (uIcc 0 x) := by
      intro t ht
      rw [uIcc_of_ge hx] at ht
      exact bumpKernel_eq_zero_of_nonpos ht.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  simp [stdCutoff_def, hzero]

/-- For `1 ≤ x`, `stdCutoff x = 0`. -/
theorem stdCutoff_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : stdCutoff x = 0 := by
  have hc : Continuous bumpKernel := (contDiff_bumpKernel (n := 0)).continuous
  have hsplit : (∫ t in (0 : ℝ)..x, bumpKernel t) =
      bumpMass + ∫ t in (1 : ℝ)..x, bumpKernel t := by
    rw [bumpMass_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 x)).symm
  have htail : (∫ t in (1 : ℝ)..x, bumpKernel t) = 0 := by
    have hcongr : Set.EqOn bumpKernel (fun _ ↦ (0 : ℝ)) (uIcc 1 x) := by
      intro t ht
      rw [uIcc_of_le hx] at ht
      exact bumpKernel_eq_zero_of_one_le ht.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  simp [stdCutoff_def, hsplit, htail, inv_mul_cancel₀ bumpMass_pos.ne']

/-- Monotonicity: `stdCutoff` is antitone on `ℝ`. -/
theorem stdCutoff_antitone : Antitone stdCutoff := by
  refine antitone_of_deriv_nonpos (fun x ↦ (hasDerivAt_stdCutoff x).differentiableAt) fun x ↦ ?_
  rw [deriv_stdCutoff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (inv_nonneg.mpr bumpMass_pos.le)) (bumpKernel_nonneg x)

/-- Non-negativity `0 ≤ stdCutoff x`. -/
theorem stdCutoff_nonneg (x : ℝ) : 0 ≤ stdCutoff x := by
  rcases le_or_gt 1 x with hx | hx
  · rw [stdCutoff_eq_zero_of_one_le hx]
  · exact (stdCutoff_eq_zero_of_one_le le_rfl).symm.le.trans (stdCutoff_antitone hx.le)

/-- Upper bound `stdCutoff x ≤ 1`. -/
theorem stdCutoff_le_one (x : ℝ) : stdCutoff x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [stdCutoff_eq_one_of_nonpos hx]
  · exact (stdCutoff_antitone hx.le).trans (stdCutoff_eq_one_of_nonpos le_rfl).le

/-- Non-positivity `deriv stdCutoff x ≤ 0`. -/
theorem deriv_stdCutoff_nonpos (x : ℝ) : deriv stdCutoff x ≤ 0 := by
  rw [deriv_stdCutoff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (inv_nonneg.mpr bumpMass_pos.le)) (bumpKernel_nonneg x)

/-- Lower derivative bound `-2 ≤ deriv stdCutoff x`. -/
theorem neg_two_le_deriv_stdCutoff (x : ℝ) : -2 ≤ deriv stdCutoff x := by
  rw [deriv_stdCutoff]
  have hinv : bumpMass⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ bumpMass_pos two_pos]
    linarith [bumpMass_ge_half]
  nlinarith [bumpKernel_nonneg x, bumpKernel_le_one x]

/-! ### Spatial Cutoff `χ₀`, Energy Cutoff `χ₁`, and Truncated Hamiltonian `H₁` (`DefH1`) -/

/-- Spatial cutoff `χ₀(q) = χ((‖q‖ - R₁) / (R₂ - R₁))` supported in `B(R₂)` and equal to `1` on
`B(R₁)`. -/
@[nolint defsWithUnderscore]
def cutoffChi0 (R₁ R₂ : ℝ) (q : Plane) : ℝ :=
  stdCutoff ((‖q‖ - R₁) / (R₂ - R₁))

/-- Definitional expansion of `cutoffChi0`. -/
theorem cutoffChi0_def (R₁ R₂ : ℝ) (q : Plane) :
    cutoffChi0 R₁ R₂ q = stdCutoff ((‖q‖ - R₁) / (R₂ - R₁)) := by
  rw [cutoffChi0]

/-- On `‖q‖ ≤ R₁`, `cutoffChi0 R₁ R₂ q = 1`. -/
theorem cutoffChi0_eq_one {R₁ R₂ : ℝ} (hR : R₁ < R₂) {q : Plane} (hq : ‖q‖ ≤ R₁) :
    cutoffChi0 R₁ R₂ q = 1 := by
  rw [cutoffChi0_def]
  exact stdCutoff_eq_one_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_pos.mpr hR).le)

/-- On `R₂ ≤ ‖q‖`, `cutoffChi0 R₁ R₂ q = 0`. -/
theorem cutoffChi0_eq_zero {R₁ R₂ : ℝ} (hR : R₁ < R₂) {q : Plane} (hq : R₂ ≤ ‖q‖) :
    cutoffChi0 R₁ R₂ q = 0 := by
  rw [cutoffChi0_def]
  apply stdCutoff_eq_zero_of_one_le
  rw [le_div_iff₀ (sub_pos.mpr hR)]
  linarith

/-- Non-negativity `0 ≤ cutoffChi0 R₁ R₂ q`. -/
theorem cutoffChi0_nonneg (R₁ R₂ : ℝ) (q : Plane) : 0 ≤ cutoffChi0 R₁ R₂ q := by
  rw [cutoffChi0_def]
  exact stdCutoff_nonneg _

/-- Upper bound `cutoffChi0 R₁ R₂ q ≤ 1`. -/
theorem cutoffChi0_le_one (R₁ R₂ : ℝ) (q : Plane) : cutoffChi0 R₁ R₂ q ≤ 1 := by
  rw [cutoffChi0_def]
  exact stdCutoff_le_one _

private lemma hasFDerivAt_norm_plane {q : Plane} (hq : q ≠ 0) :
    HasFDerivAt (fun y : Plane ↦ ‖y‖) (‖q‖⁻¹ • InnerProductSpace.toDual ℝ Plane q) q := by
  have heq : (fun y : Plane ↦ ‖y‖) = fun y : Plane ↦ Real.sqrt ⟪y, y⟫_ℝ := by
    ext y
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  rw [heq]
  have hinner := (hasFDerivAt_id (𝕜 := ℝ) q).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) q)
  have hne : ⟪q, q⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  have hsqrt := hinner.sqrt hne
  refine hsqrt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, id_eq,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_comm v q, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg q), smul_eq_mul]
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  field_simp [hr]
  ring

/-- Smoothness (`ContDiff ℝ n`) of `cutoffChi0 R₁ R₂` when `0 < R₁ < R₂`. -/
theorem contDiff_cutoffChi0 {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {n : ℕ∞} :
    ContDiff ℝ n (cutoffChi0 R₁ R₂) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  rcases lt_or_ge ‖q‖ R₁ with hlt | hge
  · have hev : cutoffChi0 R₁ R₂ =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := by
      have hopen : IsOpen {y : Plane | ‖y‖ < R₁} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact cutoffChi0_eq_one hR hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (hR₁.trans_le hge).ne'
    have hnorm : ContDiffAt ℝ n (fun y : Plane ↦ (‖y‖ - R₁) / (R₂ - R₁)) q :=
      ((((contDiff_id : ContDiff ℝ n (id : Plane → Plane)).contDiffAt (x := q)).norm ℝ hq0).sub
        contDiffAt_const).div_const (R₂ - R₁)
    have heq : cutoffChi0 R₁ R₂ = fun y ↦ stdCutoff ((‖y‖ - R₁) / (R₂ - R₁)) :=
      funext (cutoffChi0_def R₁ R₂)
    rw [heq]
    exact (contDiff_stdCutoff.contDiffAt).comp q hnorm

/-- Radial derivative of `cutoffChi0 R₁ R₂` for `R₁ ≤ ‖q‖`. -/
theorem radialDeriv_cutoffChi0 {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) {q : Plane}
    (hq : R₁ ≤ ‖q‖) :
    radialDeriv (cutoffChi0 R₁ R₂) q =
      deriv stdCutoff ((‖q‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁) := by
  have hr_pos : 0 < ‖q‖ := hR₁.trans_le hq
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hnorm : HasFDerivAt (fun y : Plane ↦ (‖y‖ - R₁) / (R₂ - R₁))
      ((R₂ - R₁)⁻¹ • (‖q‖⁻¹ • InnerProductSpace.toDual ℝ Plane q)) q := by
    have heq_div : (fun y : Plane ↦ (‖y‖ - R₁) / (R₂ - R₁)) =
        fun y : Plane ↦ (‖y‖ - R₁) * (R₂ - R₁)⁻¹ := by
      ext y; ring
    rw [heq_div]
    have h1 := ((hasFDerivAt_norm_plane hq0).sub_const R₁).mul_const (R₂ - R₁)⁻¹
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [mul_comm]
  have hcomp := (hasDerivAt_stdCutoff ((‖q‖ - R₁) / (R₂ - R₁))).comp_hasFDerivAt q hnorm
  have heq : cutoffChi0 R₁ R₂ = stdCutoff ∘ fun y : Plane ↦ (‖y‖ - R₁) / (R₂ - R₁) :=
    funext (cutoffChi0_def R₁ R₂)
  rw [radialDeriv_def, heq, hcomp.fderiv]
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  have hr_ne : ‖q‖ ≠ 0 := hr_pos.ne'
  have hR_ne : R₂ - R₁ ≠ 0 := (sub_pos.mpr hR).ne'
  field_simp [hr_ne, hR_ne]
  rw [deriv_stdCutoff]
  ring

/-- Vanishing of the angular derivative of `cutoffChi0 R₁ R₂` for `R₁ ≤ ‖q‖`. -/
theorem angDeriv_cutoffChi0 {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) {q : Plane} (hq : R₁ ≤ ‖q‖) :
    angDeriv (cutoffChi0 R₁ R₂) q = 0 := by
  have hr_pos : 0 < ‖q‖ := hR₁.trans_le hq
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hnorm : HasFDerivAt (fun y : Plane ↦ (‖y‖ - R₁) / (R₂ - R₁))
      ((R₂ - R₁)⁻¹ • (‖q‖⁻¹ • InnerProductSpace.toDual ℝ Plane q)) q := by
    have heq_div : (fun y : Plane ↦ (‖y‖ - R₁) / (R₂ - R₁)) =
        fun y : Plane ↦ (‖y‖ - R₁) * (R₂ - R₁)⁻¹ := by
      ext y; ring
    rw [heq_div]
    have h1 := ((hasFDerivAt_norm_plane hq0).sub_const R₁).mul_const (R₂ - R₁)⁻¹
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [mul_comm]
  have hcomp := (hasDerivAt_stdCutoff ((‖q‖ - R₁) / (R₂ - R₁))).comp_hasFDerivAt q hnorm
  have heq : cutoffChi0 R₁ R₂ = stdCutoff ∘ fun y : Plane ↦ (‖y‖ - R₁) / (R₂ - R₁) :=
    funext (cutoffChi0_def R₁ R₂)
  rw [angDeriv_def, heq, hcomp.fderiv]
  simp [RabinowitzFloer.inner_self_planarRotVec]

/-- Energy cutoff `χ₁(q, p) = χ(H₀(q, p) - sup V - c)`. -/
@[nolint defsWithUnderscore]
def cutoffChi1 (V : Plane → ℝ) (c : ℝ) (x : PhaseSpace) : ℝ :=
  stdCutoff (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c)

/-- Definitional expansion of `cutoffChi1`. -/
theorem cutoffChi1_def (V : Plane → ℝ) (c : ℝ) (x : PhaseSpace) :
    cutoffChi1 V c x =
      stdCutoff (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c) := by
  rw [cutoffChi1]

/-- Smoothness (`ContDiff ℝ n`) of `cutoffChi1 V c`. -/
theorem contDiff_cutoffChi1 (V : Plane → ℝ) (c : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (cutoffChi1 V c) := by
  have heq : cutoffChi1 V c =
      fun x ↦ stdCutoff (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c) :=
    funext (cutoffChi1_def V c)
  rw [heq]
  exact contDiff_stdCutoff.comp
    ((RabinowitzFloer.contDiff_planarCoriolisHam.sub contDiff_const).sub contDiff_const)

/-- For `H₀(x) ≤ sup V + c`, `cutoffChi1 V c x = 1`. -/
theorem cutoffChi1_eq_one_of_le {V : Plane → ℝ} {c : ℝ} {x : PhaseSpace}
    (hx : RabinowitzFloer.planarCoriolisHam x ≤ sSup (Set.range V) + c) :
    cutoffChi1 V c x = 1 := by
  rw [cutoffChi1_def]
  exact stdCutoff_eq_one_of_nonpos (by linarith)

/-- For `sup V + c + 1 ≤ H₀(x)`, `cutoffChi1 V c x = 0`. -/
theorem cutoffChi1_eq_zero_of_ge {V : Plane → ℝ} {c : ℝ} {x : PhaseSpace}
    (hx : sSup (Set.range V) + c + 1 ≤ RabinowitzFloer.planarCoriolisHam x) :
    cutoffChi1 V c x = 0 := by
  rw [cutoffChi1_def]
  exact stdCutoff_eq_zero_of_one_le (by linarith)

/-- Non-negativity `0 ≤ cutoffChi1 V c x`. -/
theorem cutoffChi1_nonneg (V : Plane → ℝ) (c : ℝ) (x : PhaseSpace) : 0 ≤ cutoffChi1 V c x := by
  rw [cutoffChi1_def]
  exact stdCutoff_nonneg _

/-- Upper bound `cutoffChi1 V c x ≤ 1`. -/
theorem cutoffChi1_le_one (V : Plane → ℝ) (c : ℝ) (x : PhaseSpace) : cutoffChi1 V c x ≤ 1 := by
  rw [cutoffChi1_def]
  exact stdCutoff_le_one _

/-- The truncated potential `χ₀(q) χ₁(q, p) V(q)`. -/
@[nolint defsWithUnderscore]
def perturbedPotential (V : Plane → ℝ) (R₁ R₂ c : ℝ) (x : PhaseSpace) : ℝ :=
  cutoffChi0 R₁ R₂ x.1 * cutoffChi1 V c x * V x.1

/-- Definitional expansion of `perturbedPotential`. -/
theorem perturbedPotential_def (V : Plane → ℝ) (R₁ R₂ c : ℝ) (x : PhaseSpace) :
    perturbedPotential V R₁ R₂ c x = cutoffChi0 R₁ R₂ x.1 * cutoffChi1 V c x * V x.1 := by
  rw [perturbedPotential]

/-- The truncated Hamiltonian `H₁ = H₀ - χ₀ χ₁ V`. -/
@[nolint defsWithUnderscore]
def perturbedHam (V : Plane → ℝ) (R₁ R₂ c : ℝ) (x : PhaseSpace) : ℝ :=
  RabinowitzFloer.planarCoriolisHam x - perturbedPotential V R₁ R₂ c x

/-- Definitional expansion of `perturbedHam`. -/
theorem perturbedHam_def (V : Plane → ℝ) (R₁ R₂ c : ℝ) (x : PhaseSpace) :
    perturbedHam V R₁ R₂ c x =
      RabinowitzFloer.planarCoriolisHam x - perturbedPotential V R₁ R₂ c x := by
  rw [perturbedHam]

/-- Smoothness (`ContDiff ℝ n`) of `perturbedHam V R₁ R₂ c` for smooth `V` and `0 < R₁ < R₂`. -/
theorem contDiff_perturbedHam {V : Plane → ℝ} (hV : ContDiff ℝ ∞ V) {R₁ R₂ c : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) {n : ℕ∞} :
    ContDiff ℝ n (perturbedHam V R₁ R₂ c) := by
  have heq : perturbedHam V R₁ R₂ c = fun x ↦
      RabinowitzFloer.planarCoriolisHam x -
        (cutoffChi0 R₁ R₂ x.1 * cutoffChi1 V c x * V x.1) := by
    ext x
    rw [perturbedHam_def, perturbedPotential_def]
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : PhaseSpace ↦
      RabinowitzFloer.planarCoriolisHam x -
        (cutoffChi0 R₁ R₂ x.1 * cutoffChi1 V c x * V x.1)) :=
    (RabinowitzFloer.contDiff_planarCoriolisHam.of_le le_top).sub
      ((((contDiff_cutoffChi0 hR₁ hR).comp contDiff_fst).mul
        (contDiff_cutoffChi1 V c)).mul (hV.comp contDiff_fst))
  rw [heq]
  exact h0.of_le (WithTop.coe_le_coe.mpr le_top)

/-! ### Energy Cutoff Bounds, Remarks 2.4 & 2.5, and Lemma 2.6 (`main2.tex:299-351`) -/

/-- Points on `H₁⁻¹(c)` for an admissible potential satisfy `H₀(x) ≤ sup V + c`. -/
theorem planarCoriolisHam_le_sSup_add_of_perturbedHam_eq {V : Plane → ℝ} {R₁ a c R₂ : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) {x : PhaseSpace}
    (hx : perturbedHam V R₁ R₂ c x = c) :
    RabinowitzFloer.planarCoriolisHam x ≤ sSup (Set.range V) + c := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  rw [perturbedHam_def, perturbedPotential_def] at hx
  have hV_le : V x.1 ≤ sSup (Set.range V) := le_sSup_range_of_isAdmissiblePotential hR₁ hV x.1
  have hprod_le : cutoffChi0 R₁ R₂ x.1 * cutoffChi1 V c x * V x.1 ≤ V x.1 := by
    have h1 : cutoffChi0 R₁ R₂ x.1 * cutoffChi1 V c x ≤ 1 := by
      have hc0 := cutoffChi0_nonneg R₁ R₂ x.1
      have hc0' := cutoffChi0_le_one R₁ R₂ x.1
      have hc1 := cutoffChi1_nonneg V c x
      have hc1' := cutoffChi1_le_one V c x
      nlinarith
    nlinarith [hV_spec.2.1 x.1]
  linarith

/-- On `H₀(x) ≤ sup V + c`, the differential of the energy cutoff `χ₁` vanishes. -/
theorem fderiv_cutoffChi1_eq_zero_of_le {V : Plane → ℝ} {c : ℝ} {x : PhaseSpace}
    (hx : RabinowitzFloer.planarCoriolisHam x ≤ sSup (Set.range V) + c) :
    fderiv ℝ (cutoffChi1 V c) x = 0 := by
  have hderiv0 :
      deriv stdCutoff (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c) = 0 := by
    rw [deriv_stdCutoff, bumpKernel_eq_zero_of_nonpos (by linarith), mul_zero]
  have hda : DifferentiableAt ℝ
      (fun y : PhaseSpace ↦ RabinowitzFloer.planarCoriolisHam y - sSup (Set.range V) - c) x :=
    (((RabinowitzFloer.contDiff_planarCoriolisHam (n := 1)).differentiable
      one_ne_zero x).sub_const _).sub_const _
  have hcomp := (hasDerivAt_stdCutoff
    (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c)).comp_hasFDerivAt
    x hda.hasFDerivAt
  have heq : cutoffChi1 V c =
      stdCutoff ∘ fun y : PhaseSpace ↦
        RabinowitzFloer.planarCoriolisHam y - sSup (Set.range V) - c :=
    funext (cutoffChi1_def V c)
  rw [heq, hcomp.fderiv]
  simp only [deriv_stdCutoff] at hderiv0
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp [hderiv0]

private lemma fderiv_cutoffChi0_eq_zero_of_le {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {x : PhaseSpace} (hxB : ‖x.1‖ ≤ R₁) :
    fderiv ℝ (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) x = 0 := by
  have harg_le : (‖x.1‖ - R₁) / (R₂ - R₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxB) (sub_pos.mpr hR).le
  have hderiv0 : deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) = 0 := by
    rw [deriv_stdCutoff, bumpKernel_eq_zero_of_nonpos harg_le, mul_zero]
  rcases lt_or_eq_of_le hxB with hlt | heqR
  · have hev : (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      have hopen : IsOpen {y : PhaseSpace | ‖y.1‖ < R₁} :=
        isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact cutoffChi0_eq_one hR hy.le
    exact hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
  · have hq0 : x.1 ≠ 0 := norm_ne_zero_iff.mp (hR₁.trans_eq heqR.symm).ne'
    have hda : DifferentiableAt ℝ (fun y : PhaseSpace ↦ (‖y.1‖ - R₁) / (R₂ - R₁)) x := by
      have heq_comp : (fun y : PhaseSpace ↦ (‖y.1‖ - R₁) / (R₂ - R₁)) =
          fun y : PhaseSpace ↦ (‖y.1‖ - R₁) * (R₂ - R₁)⁻¹ := by
        ext y; ring
      rw [heq_comp]
      exact (((hasFDerivAt_norm_plane hq0).differentiableAt.comp x
        differentiableAt_fst).sub_const R₁).mul_const (R₂ - R₁)⁻¹
    have hcomp := (hasDerivAt_stdCutoff
      ((‖x.1‖ - R₁) / (R₂ - R₁))).comp_hasFDerivAt x hda.hasFDerivAt
    have heq : (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) =
        stdCutoff ∘ fun y : PhaseSpace ↦ (‖y.1‖ - R₁) / (R₂ - R₁) :=
      funext fun y ↦ cutoffChi0_def R₁ R₂ y.1
    rw [heq, hcomp.fderiv]
    simp only [deriv_stdCutoff] at hderiv0
    refine ContinuousLinearMap.ext fun δ ↦ ?_
    simp [hderiv0]

/-- The energy hypersurfaces `H₁⁻¹(c)`, `H⁻¹(c)`, and `H₀⁻¹(c)` are all contained in `χ₁⁻¹(1)`. -/
theorem rem_relHvsH1 {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (R₂ : ℝ) :
    ((perturbedHam V R₁ R₂ c) ⁻¹' {c} ⊆ (cutoffChi1 V c) ⁻¹' {1}) ∧
    ((totalHam V) ⁻¹' {c} ⊆ (cutoffChi1 V c) ⁻¹' {1}) ∧
    (RabinowitzFloer.planarCoriolisHam ⁻¹' {c} ⊆ (cutoffChi1 V c) ⁻¹' {1}) := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · change cutoffChi1 V c x = 1
    exact cutoffChi1_eq_one_of_le (planarCoriolisHam_le_sSup_add_of_perturbedHam_eq hR₁ hV hx)
  · change cutoffChi1 V c x = 1
    apply cutoffChi1_eq_one_of_le
    have hHc : RabinowitzFloer.planarCoriolisHam x - V x.1 = c := by
      have hx' : totalHam V x = c := hx
      rwa [totalHam_def] at hx'
    have hV_le : V x.1 ≤ sSup (Set.range V) := le_sSup_range_of_isAdmissiblePotential hR₁ hV x.1
    linarith
  · change cutoffChi1 V c x = 1
    apply cutoffChi1_eq_one_of_le
    have hHc : RabinowitzFloer.planarCoriolisHam x = c := hx
    have hV_nonneg : 0 ≤ sSup (Set.range V) :=
      (hV_spec.2.1 0).trans
        (le_csSup (bddAbove_range_of_isAdmissiblePotential hR₁ hV) (Set.mem_range_self 0))
    linarith

/-- On `T*B(R₁) ∩ H⁻¹(c)`, the Fréchet derivatives of `H₁` and `H` agree. -/
theorem fderiv_perturbedHam_eq_totalHam {V : Plane → ℝ} {R₁ a c R₂ : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hR : R₁ < R₂)
    {x : PhaseSpace} (hxB : x ∈ cotangentBall R₁) (hxH : totalHam V x = c) :
    fderiv ℝ (perturbedHam V R₁ R₂ c) x = fderiv ℝ (totalHam V) x := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have hxB' : ‖x.1‖ ≤ R₁ := (mem_cotangentBall_iff R₁ x).mp hxB
  have hchi0 : cutoffChi0 R₁ R₂ x.1 = 1 := cutoffChi0_eq_one hR hxB'
  have hchi1 : cutoffChi1 V c x = 1 := (rem_relHvsH1 hR₁ hV R₂).2.1 hxH
  have hd_chi0 : fderiv ℝ (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) x = 0 :=
    fderiv_cutoffChi0_eq_zero_of_le hR₁ hR hxB'
  have hle : RabinowitzFloer.planarCoriolisHam x ≤ sSup (Set.range V) + c := by
    rw [totalHam_def] at hxH
    have hV_le := le_sSup_range_of_isAdmissiblePotential hR₁ hV x.1
    linarith
  have hd_chi1 : fderiv ℝ (cutoffChi1 V c) x = 0 := fderiv_cutoffChi1_eq_zero_of_le hle
  have hdH0 : DifferentiableAt ℝ RabinowitzFloer.planarCoriolisHam x :=
    (RabinowitzFloer.contDiff_planarCoriolisHam (n := 1)).differentiable one_ne_zero x
  have hd0 : DifferentiableAt ℝ (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) x :=
    ((contDiff_cutoffChi0 hR₁ hR (n := 1)).differentiable one_ne_zero x.1).comp
      x differentiableAt_fst
  have hd1 : DifferentiableAt ℝ (cutoffChi1 V c) x :=
    (contDiff_cutoffChi1 V c (n := 1)).differentiable one_ne_zero x
  have hdV : DifferentiableAt ℝ (fun y : PhaseSpace ↦ V y.1) x :=
    ((hV_spec.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x.1).comp
      x differentiableAt_fst
  have hph : perturbedHam V R₁ R₂ c =
      RabinowitzFloer.planarCoriolisHam - perturbedPotential V R₁ R₂ c :=
    funext (perturbedHam_def V R₁ R₂ c)
  have hpp : perturbedPotential V R₁ R₂ c =
      (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) * cutoffChi1 V c * fun y : PhaseSpace ↦ V y.1 :=
    funext (perturbedPotential_def V R₁ R₂ c)
  have hth : totalHam V =
      RabinowitzFloer.planarCoriolisHam - fun y : PhaseSpace ↦ V y.1 :=
    funext (totalHam_def V)
  rw [hph, hpp, hth, fderiv_sub hdH0 ((hd0.mul hd1).mul hdV), fderiv_sub hdH0 hdV,
    fderiv_mul (hd0.mul hd1) hdV, fderiv_mul hd0 hd1]
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp [hd_chi0, hd_chi1, hchi0, hchi1]

/-- On `T*B(R₁) ∩ H⁻¹(c)`, the Hamiltonian vector fields of `H₁` and `H` agree. -/
theorem cotangentHamVecField_perturbedHam_eq_totalHam {V : Plane → ℝ} {R₁ a c R₂ : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hR : R₁ < R₂)
    {x : PhaseSpace} (hxB : x ∈ cotangentBall R₁) (hxH : totalHam V x = c) :
    RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c) x =
      RabinowitzFloer.cotangentHamVecField (totalHam V) x := by
  rw [RabinowitzFloer.cotangentHamVecField_def, RabinowitzFloer.cotangentHamVecField_def]
  refine (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).2 fun δ ↦ ?_
  rw [← fderiv_perturbedHam_eq_totalHam hR₁ hV hR hxB hxH]
  exact (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).1 rfl δ

/-- On `T*B(R₁)`, `H₁⁻¹(c)` and `H⁻¹(c)` coincide, `H₁` and `H` agree on their intersection,
and every critical point of `𝒜^{H₁-c}_{q₀,q₁}` contained in `T*B(R₁)` is a critical point of
`𝒜^{H-c}_{q₀,q₁}`. -/
theorem rem_equality {V : Plane → ℝ} {R₁ a c R₂ : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hR : R₁ < R₂) :
    (cotangentBall R₁ ∩ (perturbedHam V R₁ R₂ c) ⁻¹' {c} =
      cotangentBall R₁ ∩ (totalHam V) ⁻¹' {c}) ∧
    Set.EqOn (perturbedHam V R₁ R₂ c) (totalHam V)
      (cotangentBall R₁ ∩ (perturbedHam V R₁ R₂ c) ⁻¹' {c}) ∧
    (∀ {q₀ q₁ : Plane}, ‖q₀‖ ≤ R₁ → ‖q₁‖ ≤ R₁ →
      {x ∈ RabinowitzFloer.cotangentRabinowitzCrit (perturbedHam V R₁ R₂ c) c q₀ q₁ |
        ∀ t ∈ Set.Icc (0 : ℝ) 1, x.1.1 t ∈ cotangentBall R₁} ⊆
        RabinowitzFloer.cotangentRabinowitzCrit (totalHam V) c q₀ q₁) := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have heq_on : ∀ x ∈ cotangentBall R₁ ∩ (perturbedHam V R₁ R₂ c) ⁻¹' {c},
      perturbedHam V R₁ R₂ c x = totalHam V x := by
    intro x ⟨hxB, hxH1⟩
    rw [mem_cotangentBall_iff] at hxB
    have hchi1 : cutoffChi1 V c x = 1 := (rem_relHvsH1 hR₁ hV R₂).1 hxH1
    rw [perturbedHam_def, perturbedPotential_def, totalHam_def,
      cutoffChi0_eq_one hR hxB, hchi1, one_mul, one_mul]
  have hset : cotangentBall R₁ ∩ (perturbedHam V R₁ R₂ c) ⁻¹' {c} =
      cotangentBall R₁ ∩ (totalHam V) ⁻¹' {c} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hxB, hxH1⟩ ↦ ⟨hxB, (heq_on x ⟨hxB, hxH1⟩).symm.trans hxH1⟩,
      fun ⟨hxB, hxH⟩ ↦ ?_⟩
    have hxB' : ‖x.1‖ ≤ R₁ := (mem_cotangentBall_iff R₁ x).mp hxB
    have hchi1 : cutoffChi1 V c x = 1 := (rem_relHvsH1 hR₁ hV R₂).2.1 hxH
    refine ⟨hxB, ?_⟩
    rw [perturbedHam_def, perturbedPotential_def, cutoffChi0_eq_one hR hxB', hchi1,
      one_mul, one_mul]
    rw [totalHam_def] at hxH
    exact hxH
  refine ⟨hset, fun x hx ↦ heq_on x hx, ?_⟩
  intro q₀ q₁ _ _ x ⟨hcrit, hball⟩
  rw [RabinowitzFloer.mem_cotangentRabinowitzCrit_iff] at hcrit ⊢
  have hH1_c1 : ContDiff ℝ 1 (perturbedHam V R₁ R₂ c) :=
    contDiff_perturbedHam hV_spec.1 hR₁ hR (n := 1)
  have hchord := RabinowitzFloer.isCotangentReebChord_of_isCotangentRabinowitzCrit hH1_c1 hcrit
  have hchord_H : RabinowitzFloer.IsCotangentReebChord (totalHam V) c q₀ q₁ x.1.1 x.2 := by
    rw [RabinowitzFloer.isCotangentReebChord_iff]
    refine ⟨hchord.left_eq, hchord.right_eq, fun t ht ↦ ?_, ?_⟩
    · have hxB : x.1.1 t ∈ cotangentBall R₁ := hball t ht
      have hxH1 : perturbedHam V R₁ R₂ c (x.1.1 t) = c := hchord.level_eq ht
      exact (heq_on (x.1.1 t) ⟨hxB, hxH1⟩).symm.trans hxH1
    · refine hchord.hasWeakLineDerivOn.congr_ae_deriv
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      dsimp only
      have ht_icc := Ioo_subset_Icc_self ht
      have hxB : x.1.1 t ∈ cotangentBall R₁ := hball t ht_icc
      have hxH1 : perturbedHam V R₁ R₂ c (x.1.1 t) = c := hchord.level_eq ht_icc
      have hxH : totalHam V (x.1.1 t) = c := (heq_on (x.1.1 t) ⟨hxB, hxH1⟩).symm.trans hxH1
      rw [cotangentHamVecField_perturbedHam_eq_totalHam hR₁ hV hR hxB hxH]
  exact RabinowitzFloer.isCotangentRabinowitzCrit_of_isCotangentReebChord
    ((contDiff_totalHam hV_spec.1).of_le (WithTop.coe_le_coe.mpr le_top)) hchord_H

/-- For every admissible potential `V` and every `c > 0`, the shifted truncated potential
`χ₀ χ₁ V + c` belongs to the perturbation class `ℋ`. -/
theorem perturbedPotential_mem_HSet {V : Plane → ℝ} {R₁ a c R₂ : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hR : R₁ < R₂) (hc : 0 < c) :
    (fun x : PhaseSpace ↦ perturbedPotential V R₁ R₂ c x + c) ∈
      RabinowitzFloer.planarMagneticPerturbations := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  let h₀ : PhaseSpace → ℝ := perturbedPotential V R₁ R₂ c
  have hh₀_cd : ContDiff ℝ (⊤ : ℕ∞) h₀ := by
    have heq : h₀ = fun x : PhaseSpace ↦ cutoffChi0 R₁ R₂ x.1 * cutoffChi1 V c x * V x.1 :=
      funext (perturbedPotential_def V R₁ R₂ c)
    rw [heq]
    exact (((contDiff_cutoffChi0 hR₁ hR).comp contDiff_fst).mul
      (contDiff_cutoffChi1 V c)).mul (hV_spec.1.comp contDiff_fst)
  rw [RabinowitzFloer.mem_planarMagneticPerturbations_iff]
  refine ⟨hh₀_cd.add contDiff_const, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hfd_eq : fderiv ℝ (fun y : PhaseSpace ↦ h₀ y + c) = fderiv ℝ h₀ := by
      funext y
      exact (((hh₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
        one_ne_zero y).hasFDerivAt.add_const c).fderiv
    rw [hfd_eq]
    let M : ℝ := R₂ + Real.sqrt (R₂ ^ 2 + 2 * (sSup (Set.range V) + c + 1))
    let K : Set PhaseSpace :=
      Metric.closedBall (0 : Plane) R₂ ×ˢ Metric.closedBall (0 : StrongDual ℝ Plane) M
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : Plane) R₂).prod
        (isCompact_closedBall (0 : StrongDual ℝ Plane) M)
    refine IsCompact.of_isClosed_subset hK_compact (isClosed_tsupport _)
      (closure_minimal ?_ hK_compact.isClosed)
    intro x hx_supp
    by_contra hxK
    simp only [K, Metric.mem_closedBall, dist_zero_right, mem_prod, not_and_or, not_le] at hxK
    have hzero_nhds : h₀ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      rcases hxK with hq | hp
      · have hopen : IsOpen {y : PhaseSpace | R₂ < ‖y.1‖} :=
          isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
        filter_upwards [hopen.mem_nhds hq] with y hy
        simp [h₀, perturbedPotential_def, cutoffChi0_eq_zero hR hy.le]
      · rcases lt_or_ge R₂ ‖x.1‖ with hq | hq_le
        · have hopen : IsOpen {y : PhaseSpace | R₂ < ‖y.1‖} :=
            isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
          filter_upwards [hopen.mem_nhds hq] with y hy
          simp [h₀, perturbedPotential_def, cutoffChi0_eq_zero hR hy.le]
        · have hopen :
              IsOpen {y : PhaseSpace |
                sSup (Set.range V) + c + 1 < RabinowitzFloer.planarCoriolisHam y} :=
            isOpen_lt continuous_const
              (RabinowitzFloer.contDiff_planarCoriolisHam (n := 0)).continuous
          have hH0_gt : sSup (Set.range V) + c + 1 < RabinowitzFloer.planarCoriolisHam x := by
            dsimp only [M] at hp
            have hang_ge : -(‖x.2‖ * R₂) ≤ RabinowitzFloer.planarAngMom x := by
              have hcs : |RabinowitzFloer.planarAngMom x| ≤ ‖x.2‖ * ‖x.1‖ := by
                rw [← RabinowitzFloer.norm_planarMomVec]
                have hrot : RabinowitzFloer.planarAngMom x =
                    -⟪RabinowitzFloer.planarMomVec x.2,
                      RabinowitzFloer.planarRotVec x.1⟫_ℝ := by
                  simp only [RabinowitzFloer.planarAngMom_def,
                    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
                    RabinowitzFloer.planarRotVec_apply_zero,
                    RabinowitzFloer.planarRotVec_apply_one, star_trivial]
                  ring
                rw [hrot, abs_neg]
                exact (abs_real_inner_le_norm _ _).trans_eq
                  (by rw [RabinowitzFloer.norm_planarRotVec])
              have h1 : -(‖x.2‖ * ‖x.1‖) ≤ RabinowitzFloer.planarAngMom x := (abs_le.mp hcs).1
              nlinarith [norm_nonneg x.2]
            have hV_nonneg : 0 ≤ sSup (Set.range V) :=
              (hV_spec.2.1 0).trans
                (le_csSup (bddAbove_range_of_isAdmissiblePotential hR₁ hV)
                  (Set.mem_range_self 0))
            have hrad_nonneg : 0 ≤ R₂ ^ 2 + 2 * (sSup (Set.range V) + c + 1) := by positivity
            have hM_sub : Real.sqrt (R₂ ^ 2 + 2 * (sSup (Set.range V) + c + 1)) < ‖x.2‖ - R₂ := by
              linarith
            have hsq : R₂ ^ 2 + 2 * (sSup (Set.range V) + c + 1) < (‖x.2‖ - R₂) ^ 2 := by
              rw [← Real.sq_sqrt hrad_nonneg]
              exact sq_lt_sq'
                (by linarith [Real.sqrt_nonneg (R₂ ^ 2 + 2 * (sSup (Set.range V) + c + 1))])
                hM_sub
            rw [RabinowitzFloer.planarCoriolisHam_def]
            linarith [show (‖x.2‖ - R₂) ^ 2 = ‖x.2‖ ^ 2 - 2 * (‖x.2‖ * R₂) + R₂ ^ 2 by ring]
          filter_upwards [hopen.mem_nhds hH0_gt] with y hy
          simp [h₀, perturbedPotential_def, cutoffChi1_eq_zero_of_ge hy.le]
    exact hx_supp (hzero_nhds.fderiv_eq.trans (fderiv_const_apply (0 : ℝ)))
  · have hnonneg : 0 ≤ perturbedPotential V R₁ R₂ c x := by
      rw [perturbedPotential_def]
      exact mul_nonneg (mul_nonneg (cutoffChi0_nonneg _ _ _) (cutoffChi1_nonneg _ _ _))
        (hV_spec.2.1 x.1)
    linarith
  · have hd_const : fderiv ℝ (fun y : PhaseSpace ↦ h₀ y + c) x = fderiv ℝ h₀ x :=
      (((hh₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
        one_ne_zero x).hasFDerivAt.add_const c).fderiv
    rw [hd_const]
    have hd0 : DifferentiableAt ℝ (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) x :=
      ((contDiff_cutoffChi0 hR₁ hR (n := 1)).differentiable one_ne_zero x.1).comp
        x differentiableAt_fst
    have hd1 : DifferentiableAt ℝ (cutoffChi1 V c) x :=
      (contDiff_cutoffChi1 V c (n := 1)).differentiable one_ne_zero x
    have hdV : DifferentiableAt ℝ (fun y : PhaseSpace ↦ V y.1) x :=
      ((hV_spec.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x.1).comp
        x differentiableAt_fst
    have hd0_vert :
        fderiv ℝ (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) x
          (TauCeti.cotangentLiouvilleField x) = 0 := by
      have hc0 : HasFDerivAt (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1)
          ((fderiv ℝ (cutoffChi0 R₁ R₂) x.1).comp
            (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))) x :=
        ((contDiff_cutoffChi0 hR₁ hR (n := 1)).differentiable one_ne_zero x.1).hasFDerivAt.comp
          x (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane)).hasFDerivAt
      rw [hc0.fderiv, TauCeti.cotangentLiouvilleField_apply]
      simp
    have hdV_vert :
        fderiv ℝ (fun y : PhaseSpace ↦ V y.1) x (TauCeti.cotangentLiouvilleField x) = 0 := by
      have hcV : HasFDerivAt (fun y : PhaseSpace ↦ V y.1)
          ((fderiv ℝ V x.1).comp (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))) x :=
        ((hV_spec.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero
          x.1).hasFDerivAt.comp x
          (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane)).hasFDerivAt
      rw [hcV.fderiv, TauCeti.cotangentLiouvilleField_apply]
      simp
    have hprod_vert : fderiv ℝ h₀ x (TauCeti.cotangentLiouvilleField x) =
        cutoffChi0 R₁ R₂ x.1 * V x.1 *
          fderiv ℝ (cutoffChi1 V c) x (TauCeti.cotangentLiouvilleField x) := by
      have hd01 : DifferentiableAt ℝ
          (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1 * cutoffChi1 V c y) x :=
        hd0.mul hd1
      have h1 := fderiv_fun_mul hd01 hdV
      have h2 := fderiv_fun_mul hd0 hd1
      have heq : h₀ = fun y : PhaseSpace ↦ (cutoffChi0 R₁ R₂ y.1 * cutoffChi1 V c y) * V y.1 :=
        funext (perturbedPotential_def V R₁ R₂ c)
      rw [heq, h1, h2]
      simp only [add_apply, smul_apply, smul_eq_mul, hd0_vert, hdV_vert, mul_zero, zero_add]
      ring
    have hd1_vert : fderiv ℝ (cutoffChi1 V c) x (TauCeti.cotangentLiouvilleField x) =
        deriv stdCutoff (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c) *
          ((1 / 2 : ℝ) * ‖x.2‖ ^ 2 + RabinowitzFloer.planarCoriolisHam x) := by
      have hH0_da : DifferentiableAt ℝ RabinowitzFloer.planarCoriolisHam x :=
        (RabinowitzFloer.contDiff_planarCoriolisHam (n := 1)).differentiable one_ne_zero x
      have hcomp := (hasDerivAt_stdCutoff
        (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c)).comp_hasFDerivAt x
        ((hH0_da.sub_const _).sub_const _).hasFDerivAt
      have heq : cutoffChi1 V c =
          stdCutoff ∘ fun y : PhaseSpace ↦
            RabinowitzFloer.planarCoriolisHam y - sSup (Set.range V) - c :=
        funext (cutoffChi1_def V c)
      rw [heq, hcomp.fderiv]
      simp only [smul_apply, smul_eq_mul, fderiv_sub_const,
        RabinowitzFloer.fderiv_planarCoriolisHam_cotangentLiouvilleField, deriv_stdCutoff]
    have hliouv_nonpos : fderiv ℝ h₀ x (TauCeti.cotangentLiouvilleField x) ≤ 0 := by
      rw [hprod_vert, hd1_vert]
      rcases le_or_gt (RabinowitzFloer.planarCoriolisHam x) (sSup (Set.range V) + c) with
        hle | hgt
      · have hderiv0 :
            deriv stdCutoff (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c) = 0 := by
          rw [deriv_stdCutoff, bumpKernel_eq_zero_of_nonpos (by linarith), mul_zero]
        simp [hderiv0]
      · have hV_nonneg : 0 ≤ sSup (Set.range V) :=
          (hV_spec.2.1 0).trans
            (le_csSup (bddAbove_range_of_isAdmissiblePotential hR₁ hV) (Set.mem_range_self 0))
        have hpos_rhs : 0 ≤ (1 / 2 : ℝ) * ‖x.2‖ ^ 2 + RabinowitzFloer.planarCoriolisHam x := by
          linarith [sq_nonneg ‖x.2‖, hV_nonneg]
        have hprod_nonneg : 0 ≤ cutoffChi0 R₁ R₂ x.1 * V x.1 *
            ((1 / 2 : ℝ) * ‖x.2‖ ^ 2 + RabinowitzFloer.planarCoriolisHam x) :=
          mul_nonneg (mul_nonneg (cutoffChi0_nonneg _ _ _) (hV_spec.2.1 x.1)) hpos_rhs
        have hrearr : cutoffChi0 R₁ R₂ x.1 * V x.1 *
            (deriv stdCutoff (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c) *
              ((1 / 2 : ℝ) * ‖x.2‖ ^ 2 + RabinowitzFloer.planarCoriolisHam x)) =
            deriv stdCutoff (RabinowitzFloer.planarCoriolisHam x - sSup (Set.range V) - c) *
              (cutoffChi0 R₁ R₂ x.1 * V x.1 *
                ((1 / 2 : ℝ) * ‖x.2‖ ^ 2 + RabinowitzFloer.planarCoriolisHam x)) := by
          ring
        rw [hrearr]
        exact mul_nonpos_of_nonpos_of_nonneg (deriv_stdCutoff_nonpos _) hprod_nonneg
    have hh₀_nonneg : 0 ≤ h₀ x := by
      dsimp only [h₀]
      rw [perturbedPotential_def]
      exact mul_nonneg (mul_nonneg (cutoffChi0_nonneg _ _ _) (cutoffChi1_nonneg _ _ _))
        (hV_spec.2.1 x.1)
    linarith

end Papers.arxiv_2512_13373

end
