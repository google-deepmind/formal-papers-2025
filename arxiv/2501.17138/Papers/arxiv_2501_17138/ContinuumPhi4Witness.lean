module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17138.ContinuumEffectiveAction

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuum `λφ⁴` Exponential-Moment & Non-Vacuity Witnesses on `ℝ^d`

Main declarations: `continuumPhi4ModeAction`, `continuum_phi4_integrable_exp_moments`,
`continuum_phi4_nonvacuity_master_equation`, `continuum_phi4_nonvacuity_gamma'B_critical`,
`continuum_phi4_even`, and `continuum_phi4_nonvacuity_gamma'B_ward`, under standard Lean axioms.

Source: Sections 2–4 & Appendix A of `arXiv:2501.17138v3` (Eqs. (10), (25)–(27)).
-/

public section
namespace Papers.arxiv_2501_17138
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped ContDiff BigOperators Topology RealInnerProductSpace

section ContinuumPhi4Witness

/-- Quartic `λφ⁴` continuum mode action `S(c) = (m^2 / 2) c^2 + (λ / 24) c^4`. -/
noncomputable def continuumPhi4ModeAction (m lam : ℝ) (c : ℝ) : ℝ :=
  m ^ 2 / 2 * c ^ 2 + lam / 24 * c ^ 4

private lemma continuum_phi4_delta_bound (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let δ : ℝ := √(lam / (24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1)))
    0 < δ ∧ (δ ^ 2 / 2) * ‖gaussianBumpHalfSqLp d‖ ^ 2 < lam / 24 := by
  intro δ
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ2 : δ ^ 2 = lam / (24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1)) :=
    Real.sq_sqrt (by positivity)
  refine ⟨hδ, ?_⟩
  rw [hδ2]
  have hb : ‖gaussianBumpHalfSqLp d‖ ^ 2 < ‖gaussianBumpHalfSqLp d‖ ^ 2 + 1 := lt_add_one _
  have hmul : lam * ‖gaussianBumpHalfSqLp d‖ ^ 2 <
      lam * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1) := mul_lt_mul_of_pos_left hb hlam
  have hpos : (0 : ℝ) < 24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1) := by positivity
  rw [div_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Unconditional joint polynomial exponential-moment integrability on `ℝ^d` (`0 < lam`)
for the continuum Gaussian bump field `c ↦ c • gaussianBumpLp d` and composite square
`c ↦ c^2 • gaussianBumpHalfSqLp d` under standard Gaussian field measure `gaussianReal 0 1`. -/
theorem continuum_phi4_integrable_exp_moments (d : ℕ) (m lam : ℝ) (_hlam : 0 < lam)
    {δ η : ℝ} (_hδ : 0 < δ)
    (hδ_bd : (δ ^ 2 / 2) * ‖gaussianBumpHalfSqLp d‖ ^ 2 < lam / 24) (hη : 0 < η) (k : ℕ) :
    Integrable (fun c : ℝ ↦
      (1 + (‖c • gaussianBumpLp d‖ + ‖c ^ 2 • gaussianBumpHalfSqLp d‖)) ^ k *
        rexp (-continuumPhi4ModeAction m lam c +
          (δ ^ 2 / 2) * ‖c ^ 2 • gaussianBumpHalfSqLp d‖ ^ 2 +
          η * (‖c • gaussianBumpLp d‖ + ‖c ^ 2 • gaussianBumpHalfSqLp d‖)))
      (gaussianReal 0 1) := by
  let a : ℝ := ‖gaussianBumpLp d‖
  let b : ℝ := ‖gaussianBumpHalfSqLp d‖
  let c4 : ℝ := lam / 24 - (δ ^ 2 / 2) * b ^ 2
  have hc4 : 0 < c4 := sub_pos.mpr hδ_bd
  let B : ℝ := ((k : ℝ) + η) * (a / 2 + b)
  let C : ℝ := rexp (((k : ℝ) + η) * (a / 2) + B ^ 2 / (4 * c4))
  have hm : AEStronglyMeasurable (fun c : ℝ ↦
      (1 + (‖c • gaussianBumpLp d‖ + ‖c ^ 2 • gaussianBumpHalfSqLp d‖)) ^ k *
        rexp (-continuumPhi4ModeAction m lam c +
          (δ ^ 2 / 2) * ‖c ^ 2 • gaussianBumpHalfSqLp d‖ ^ 2 +
          η * (‖c • gaussianBumpLp d‖ + ‖c ^ 2 • gaussianBumpHalfSqLp d‖)))
      (gaussianReal 0 1) := by
    have hcont : Continuous (fun c : ℝ ↦
        (1 + (‖c • gaussianBumpLp d‖ + ‖c ^ 2 • gaussianBumpHalfSqLp d‖)) ^ k *
          rexp (-continuumPhi4ModeAction m lam c +
            (δ ^ 2 / 2) * ‖c ^ 2 • gaussianBumpHalfSqLp d‖ ^ 2 +
            η * (‖c • gaussianBumpLp d‖ + ‖c ^ 2 • gaussianBumpHalfSqLp d‖))) := by
      unfold continuumPhi4ModeAction; fun_prop
    exact hcont.aestronglyMeasurable
  refine Integrable.of_bound hm C (Filter.Eventually.of_forall fun c ↦ ?_)
  have hn1 : ‖c • gaussianBumpLp d‖ = |c| * a := by rw [norm_smul, Real.norm_eq_abs]
  have hn2 : ‖c ^ 2 • gaussianBumpHalfSqLp d‖ = c ^ 2 * b := by
    rw [norm_smul, Real.norm_eq_abs, abs_sq]
  have hM : ‖c • gaussianBumpLp d‖ + ‖c ^ 2 • gaussianBumpHalfSqLp d‖ = |c| * a + c ^ 2 * b := by
    rw [hn1, hn2]
  have hpoly : (1 + (|c| * a + c ^ 2 * b)) ^ k ≤ rexp ((k : ℝ) * (|c| * a + c ^ 2 * b)) := by
    calc (1 + (|c| * a + c ^ 2 * b)) ^ k ≤ (rexp (|c| * a + c ^ 2 * b)) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (|c| * a + c ^ 2 * b)]) k
      _ = rexp ((k : ℝ) * (|c| * a + c ^ 2 * b)) := by rw [← exp_nat_mul]
  have hca : |c| ≤ (1 + c ^ 2) / 2 := by nlinarith [sq_abs c, sq_nonneg (|c| - 1)]
  have hlin : (k + η) * (|c| * a + c ^ 2 * b) ≤ (k + η) * (a / 2) + B * c ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hca (norm_nonneg (gaussianBumpLp d) : 0 ≤ a)
    have h2 : |c| * a + c ^ 2 * b ≤ a / 2 + (a / 2 + b) * c ^ 2 := by linarith
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) + η)]
  have hcomp : B * c ^ 2 - c4 * c ^ 4 = B ^ 2 / (4 * c4) - c4 * (c ^ 2 - B / (2 * c4)) ^ 2 := by
    field_simp [hc4.ne']; ring
  have hexp_le : (k : ℝ) * (|c| * a + c ^ 2 * b) + (-continuumPhi4ModeAction m lam c +
      (δ ^ 2 / 2) * (c ^ 2 * b) ^ 2 + η * (|c| * a + c ^ 2 * b)) ≤
      ((k : ℝ) + η) * (a / 2) + B ^ 2 / (4 * c4) := by
    have hsq : 0 ≤ c4 * (c ^ 2 - B / (2 * c4)) ^ 2 := by positivity
    have hm2 : 0 ≤ m ^ 2 / 2 * c ^ 2 := by positivity
    have hc4_mul : (δ ^ 2 / 2) * (c ^ 2 * b) ^ 2 - (lam / 24) * c ^ 4 = -c4 * c ^ 4 := by
      dsimp [c4]; ring
    dsimp [continuumPhi4ModeAction]
    linarith [hlin, hcomp, hc4_mul]
  rw [Real.norm_of_nonneg (by positivity), hM, hn2]
  exact (mul_le_mul_of_nonneg_right hpoly (exp_pos _).le).trans
    (by rw [← exp_add]; exact exp_le_exp.mpr hexp_le)

private lemma continuum_phi4_setup (d : ℕ) (m lam : ℝ) (hlam : 0 < lam) :
    let δ : ℝ := √(lam / (24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1)))
    0 < δ ∧
      AEStronglyMeasurable (continuumPhi4ModeAction m lam) (gaussianReal 0 1) ∧
      AEStronglyMeasurable (fun c : ℝ ↦ c • gaussianBumpLp d) (gaussianReal 0 1) ∧
      AEStronglyMeasurable (fun c : ℝ ↦ c ^ 2 • gaussianBumpHalfSqLp d) (gaussianReal 0 1) ∧
      (∀ k : ℕ, Integrable (fun c : ℝ ↦
        (1 + (‖c • gaussianBumpLp d‖ + ‖c ^ 2 • gaussianBumpHalfSqLp d‖)) ^ k *
          rexp (-continuumPhi4ModeAction m lam c +
            (δ ^ 2 / 2) * ‖c ^ 2 • gaussianBumpHalfSqLp d‖ ^ 2 +
            (1 : ℝ) * (‖c • gaussianBumpLp d‖ + ‖c ^ 2 • gaussianBumpHalfSqLp d‖)))
        (gaussianReal 0 1)) ∧
      (gaussianReal (0 : ℝ) 1 ≠ 0) := by
  obtain ⟨hδ, hδ_bd⟩ := continuum_phi4_delta_bound d hlam
  have hS_cont : Continuous (continuumPhi4ModeAction m lam) := by
    unfold continuumPhi4ModeAction
    exact (continuous_const.mul (continuous_pow 2)).add (continuous_const.mul (continuous_pow 4))
  have hφ_cont : Continuous (fun c : ℝ ↦ c • gaussianBumpLp d) :=
    continuous_id.smul continuous_const
  have hO_cont : Continuous (fun c : ℝ ↦ c ^ 2 • gaussianBumpHalfSqLp d) :=
    (continuous_pow 2).smul continuous_const
  refine ⟨hδ, hS_cont.aestronglyMeasurable, hφ_cont.aestronglyMeasurable,
    hO_cont.aestronglyMeasurable,
    continuum_phi4_integrable_exp_moments d m lam hlam hδ hδ_bd zero_lt_one,
    IsProbabilityMeasure.ne_zero (gaussianReal 0 1)⟩

/-- Joint non-vacuity instantiation of the **Continuum Master Equation** (Eq. (10)) on `ℝ^d`
for `λφ⁴` composite operator `φ^2 / 2` across all dimensions `d : ℕ` and orders `r ≥ 1`. -/
theorem continuum_phi4_nonvacuity_master_equation (d : ℕ) (m lam : ℝ) (hlam : 0 < lam)
    {r : ℕ} (hr : 1 ≤ r) (hs : Fin r → L2Rd d) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ (-1 : ℝ) ^ (r - 1) *
        iteratedFDeriv ℝ r (fun JB ↦ continuumWB d (gaussianReal 0 1)
          (continuumPhi4ModeAction m lam) (fun c ↦ c • gaussianBumpLp d)
          (fun c ↦ c ^ 2 • gaussianBumpHalfSqLp d) 0 JB α) 0 hs) 0 =
      (-1 : ℝ) ^ (r - 1) * iteratedFDeriv ℝ r (fun ρ ↦ continuumW d (gaussianReal 0 1)
        (continuumPhi4ModeAction m lam) (fun c ↦ c • gaussianBumpLp d)
        (fun c ↦ c ^ 2 • gaussianBumpHalfSqLp d) 0 ρ) 0 hs := by
  obtain ⟨hδ, hS_meas, hφ_meas, hO_meas, hint, hμφ⟩ := continuum_phi4_setup d m lam hlam
  exact continuum_master_equation_from_ward
    hS_meas hφ_meas hO_meas hδ zero_lt_one hint hμφ hr hs

/-- Joint non-vacuity instantiation of **Continuum Legendre Duality (Eq. (26))** on `ℝ^d`
for the `λφ⁴` composite operator at the symmetric point `(Jφ, JB, ρ, α) = (0, 0, 0, 0)`. -/
theorem continuum_phi4_nonvacuity_gamma'B_critical (d : ℕ) (m lam : ℝ) (hlam : 0 < lam) :
    let μφ := gaussianReal 0 1
    let S := continuumPhi4ModeAction m lam
    let φF : ℝ → L2Rd d := fun c ↦ c • gaussianBumpLp d
    let O : ℝ → L2Rd d := fun c ↦ c ^ 2 • gaussianBumpHalfSqLp d
    let δ : ℝ := √(lam / (24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1)))
    let φ₀ := (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun Jφ ↦ continuumW'B d μφ S φF O Jφ 0 0 0) 0)
    let B₀ := (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun JB ↦ continuumW'B d μφ S φF O 0 JB 0 0) 0)
    continuumGamma'B μφ S φF O δ 1 φ₀ B₀ 0 0 =
      continuumW'B d μφ S φF O 0 0 0 0 := by
  obtain ⟨hδ, hS_meas, hφ_meas, hO_meas, hint, hμφ⟩ := continuum_phi4_setup d m lam hlam
  have hmem : ((0 : L2Rd d), (0 : L2Rd d), (0 : L2Rd d), (0 : ℝ)) ∈
      continuumExtMomentDomain d (√(lam / (24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1)))) 1 :=
    (mem_continuumExtMomentDomain d).mpr ⟨by simp, by simp, by simpa only [abs_zero] using hδ⟩
  have hdual : ∀ L : L2Rd d →L[ℝ] ℝ, L = innerSL ℝ ((InnerProductSpace.toDual ℝ (L2Rd d)).symm L) :=
    fun L ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  simpa only [inner_zero_left, add_zero, sub_zero] using continuumGamma'B_eq_at_critical
    hS_meas hφ_meas hO_meas hδ zero_lt_one hint hμφ hmem (hdual _) (hdual _)

/-- Evenness of continuum `λφ⁴` generating functional `W'_B` in `J_φ` (`φ ↦ -φ` symmetry of
`gaussianReal 0 1`, `S`, and `O`) on `continuumExtMomentDomain`. -/
theorem continuum_phi4_even (d : ℕ) (m lam : ℝ) (hlam : 0 < lam)
    {Jφ JB ρ : L2Rd d} {α : ℝ}
    (hm : (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d
      √(lam / (24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1))) 1) :
    continuumW'B d (gaussianReal 0 1) (continuumPhi4ModeAction m lam)
      (fun c : ℝ ↦ c • gaussianBumpLp d) (fun c : ℝ ↦ c ^ 2 • gaussianBumpHalfSqLp d)
      (-Jφ) JB ρ α =
    continuumW'B d (gaussianReal 0 1) (continuumPhi4ModeAction m lam)
      (fun c : ℝ ↦ c • gaussianBumpLp d) (fun c : ℝ ↦ c ^ 2 • gaussianBumpHalfSqLp d)
      Jφ JB ρ α := by
  let μφ := gaussianReal (0 : ℝ) 1
  let S := continuumPhi4ModeAction m lam
  let φF : ℝ → L2Rd d := fun c ↦ c • gaussianBumpLp d
  let O : ℝ → L2Rd d := fun c ↦ c ^ 2 • gaussianBumpHalfSqLp d
  let δ : ℝ := √(lam / (24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1)))
  obtain ⟨hδ, hS_meas, hφ_meas, hO_meas, hint, hμφ⟩ := continuum_phi4_setup d m lam hlam
  have hm' := (mem_continuumExtMomentDomain d).mp hm
  have hp1 : (Jφ, ρ + α • JB, α) ∈ continuumExpMomentDomain d δ 1 :=
    (mem_continuumExpMomentDomain d).mpr ⟨hm'.1, hm'.2.1, hm'.2.2⟩
  have hp2 : (-Jφ, ρ + α • JB, α) ∈ continuumExpMomentDomain d δ 1 :=
    (mem_continuumExpMomentDomain d).mpr ⟨by simpa using hm'.1, hm'.2.1, hm'.2.2⟩
  have hnum1 : 0 < continuumUnnormZMod d μφ S φF O Jφ (ρ + α • JB) α :=
    continuumUnnormZMod_pos hS_meas hφ_meas hO_meas hδ hint hp1 hμφ
  have hnum2 : 0 < continuumUnnormZMod d μφ S φF O (-Jφ) (ρ + α • JB) α :=
    continuumUnnormZMod_pos hS_meas hφ_meas hO_meas hδ hint hp2 hμφ
  have hden : 0 < continuumPartitionMod d μφ S φF O α :=
    continuumPartitionMod_pos hS_meas hφ_meas hO_meas hδ zero_lt_one hint hm'.2.2 hμφ
  have hunnorm (r : L2Rd d) :
      continuumUnnormZMod d μφ S φF O (-Jφ) r α =
      continuumUnnormZMod d μφ S φF O Jφ r α := by
    let f : ℝ → ℝ := fun c ↦ rexp (-(continuumModifiedAction d S O α c +
      ⟪Jφ, φF c⟫ + ⟪r, O c⟫))
    have hmap : ∫ c : ℝ, f (-c) ∂(gaussianReal 0 1) = ∫ c : ℝ, f c ∂(gaussianReal 0 1) := by
      have hm_neg : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
        simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))
      have hf_meas : AEStronglyMeasurable f ((gaussianReal (0 : ℝ) 1).map Neg.neg) := by
        have hcont : Continuous f := by
          have hf_eq : f = fun c : ℝ ↦ rexp (-((continuumPhi4ModeAction m lam c -
              (α ^ 2 / 2 : ℝ) * ‖c ^ 2 • gaussianBumpHalfSqLp d‖ ^ 2) +
              ⟪Jφ, c • gaussianBumpLp d⟫ + ⟪r, c ^ 2 • gaussianBumpHalfSqLp d⟫)) := by
            funext c; simp only [f, S, φF, O, continuumModifiedAction_def]
          rw [hf_eq]
          unfold continuumPhi4ModeAction
          fun_prop
        exact hcont.aestronglyMeasurable
      calc ∫ c : ℝ, f (-c) ∂(gaussianReal 0 1)
          = ∫ c : ℝ, f c ∂((gaussianReal (0 : ℝ) 1).map Neg.neg) :=
              (integral_map measurable_neg.aemeasurable hf_meas).symm
        _ = ∫ c : ℝ, f c ∂(gaussianReal 0 1) := by rw [hm_neg]
    have hpt (c : ℝ) : rexp (-(continuumModifiedAction d S O α c +
        ⟪-Jφ, φF c⟫ + ⟪r, O c⟫)) = f (-c) := by
      dsimp only [f, S, φF, O]
      rw [continuumModifiedAction_def, continuumModifiedAction_def]
      simp only [continuumPhi4ModeAction, even_two, Even.neg_pow, inner_neg_left,
        inner_neg_right, real_inner_smul_right, neg_smul, norm_smul, Real.norm_eq_abs, abs_sq]
      congr 1; ring
    rw [continuumUnnormZMod_def, continuumUnnormZMod_def]
    simp_rw [hpt]
    exact hmap
  rw [continuumW'B_eq d μφ S φF O (-Jφ) JB ρ α hnum2 hden,
    continuumW'B_eq d μφ S φF O Jφ JB ρ α hnum1 hden,
    continuumWMod_def, continuumWMod_def, continuumZMod_def, continuumZMod_def, hunnorm]

/-- Joint non-vacuity instantiation of **Continuum Legendre Duality & the 1PI Effective Action
Ward Identity (Eqs. (25)–(26))** on `L²(ℝ^d)` for `λφ⁴` across all dimensions `d : ℕ` (`0 < α₀`). -/
theorem continuum_phi4_nonvacuity_gamma'B_ward (d : ℕ) (m lam : ℝ) (hlam : 0 < lam) :
    let μφ := gaussianReal 0 1
    let S := continuumPhi4ModeAction m lam
    let φF : ℝ → L2Rd d := fun c ↦ c • gaussianBumpLp d
    let O : ℝ → L2Rd d := fun c ↦ c ^ 2 • gaussianBumpHalfSqLp d
    let δ : ℝ := √(lam / (24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1)))
    ∃ α₀ : ℝ, 0 < α₀ ∧ (0, 0, 0, α₀) ∈ continuumExtMomentDomain d δ 1 ∧
      let B₀ := (InnerProductSpace.toDual ℝ (L2Rd d)).symm
        (fderiv ℝ (fun JB ↦ continuumW'B d μφ S φF O 0 JB 0 α₀) 0)
      ContDiffAt ℝ ∞ (fun y : L2Rd d × L2Rd d × ℝ ↦
          continuumGamma'B μφ S φF O δ 1 0 y.1 y.2.1 y.2.2) (B₀, 0, α₀) ∧
      (∀ h : L2Rd d,
        fderiv ℝ (fun B ↦ continuumGamma'B μφ S φF O δ 1 0 B 0 α₀) B₀ h =
          ⟪B₀, h⟫ - α₀ * fderiv ℝ (fun ρ ↦ continuumGamma'B μφ S φF O δ 1 0 B₀ ρ α₀) 0 h) ∧
      continuumGamma'B μφ S φF O δ 1 0 B₀ 0 α₀ = continuumW'B d μφ S φF O 0 0 0 α₀ := by
  let μφ := gaussianReal 0 1
  let S := continuumPhi4ModeAction m lam
  let φF : ℝ → L2Rd d := fun c ↦ c • gaussianBumpLp d
  let O : ℝ → L2Rd d := fun c ↦ c ^ 2 • gaussianBumpHalfSqLp d
  let δ : ℝ := √(lam / (24 * (‖gaussianBumpHalfSqLp d‖ ^ 2 + 1)))
  obtain ⟨hδ, hS_meas, hφ_meas, hO_meas, hint, hμφ⟩ := continuum_phi4_setup d m lam hlam
  have hW_cd := contDiffOn_continuumWMod hS_meas hφ_meas hO_meas hδ zero_lt_one hint hμφ
  let U₀ : Set (L2Rd d × ℝ) := {q | ((0 : L2Rd d), q.1, q.2) ∈ continuumExpMomentDomain d δ 1}
  have hU₀ : IsOpen U₀ := (isOpen_continuumExpMomentDomain d δ 1).preimage (by fun_prop)
  have hH₀_cd : ContDiffOn ℝ ∞ (fun q : L2Rd d × ℝ ↦ continuumWMod d μφ S φF O 0 q.1 q.2) U₀ :=
    hW_cd.comp (f := fun q : L2Rd d × ℝ ↦ ((0 : L2Rd d), q.1, q.2)) (by fun_prop) fun _ h ↦ h
  let ι : L2Rd d →L[ℝ] L2Rd d × ℝ := (ContinuousLinearMap.id ℝ (L2Rd d)).prod 0
  let toDualInv : (L2Rd d →L[ℝ] ℝ) →L[ℝ] L2Rd d :=
    (InnerProductSpace.toDual ℝ (L2Rd d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P : (L2Rd d × ℝ →L[ℝ] ℝ) →L[ℝ] L2Rd d :=
    toDualInv.comp ((ContinuousLinearMap.compL ℝ (L2Rd d) (L2Rd d × ℝ) ℝ).flip ι)
  let K₂ : L2Rd d × ℝ → L2Rd d := P ∘ fderiv ℝ (fun q : L2Rd d × ℝ ↦
    continuumWMod d μφ S φF O 0 q.1 q.2)
  have hK₂_cd : ContDiffOn ℝ ∞ K₂ U₀ :=
    P.contDiff.comp_contDiffOn (hH₀_cd.fderiv_of_isOpen hU₀ (by simp))
  let Q : (L2Rd d × ℝ →L[ℝ] L2Rd d) →L[ℝ] (L2Rd d →L[ℝ] L2Rd d) :=
    (ContinuousLinearMap.compL ℝ (L2Rd d) (L2Rd d × ℝ) (L2Rd d)).flip ι
  have hDK_cont : ContinuousAt (fun α : ℝ ↦ (Q ∘ fderiv ℝ K₂) (0, α)) 0 := by
    have hq_cd : ContDiffOn ℝ ∞ (Q ∘ fderiv ℝ K₂) U₀ :=
      Q.contDiff.comp_contDiffOn (hK₂_cd.fderiv_of_isOpen hU₀ (by simp))
    have h00 : ((0 : L2Rd d), (0 : ℝ)) ∈ U₀ := by
      change ((0 : L2Rd d), (0 : L2Rd d), (0 : ℝ)) ∈ continuumExpMomentDomain d δ 1
      rw [mem_continuumExpMomentDomain]
      exact ⟨by simp, by simp, by simpa only [abs_zero] using hδ⟩
    exact (hq_cd.continuousOn.continuousAt (hU₀.mem_nhds h00)).comp
      ((by fun_prop : Continuous fun α : ℝ ↦ ((0 : L2Rd d), α)).continuousAt)
  have hsmall_cont : ContinuousAt (fun α : ℝ ↦ α ^ 2 * ‖(Q ∘ fderiv ℝ K₂) (0, α)‖) 0 :=
    ((continuous_pow 2).continuousAt).mul (hDK_cont.norm)
  have hev_small : ∀ᶠ α : ℝ in 𝓝 0, α ^ 2 * ‖(Q ∘ fderiv ℝ K₂) (0, α)‖ < 1 :=
    hsmall_cont.eventually (Iio_mem_nhds (by simp))
  have hev_ball : ∀ᶠ α : ℝ in 𝓝 0, |α| < δ :=
    continuous_abs.continuousAt.eventually (Iio_mem_nhds (by simpa only [abs_zero] using hδ))
  obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp (hev_small.and hev_ball)
  let α₀ : ℝ := ε / 2
  have hα₀_pos : 0 < α₀ := half_pos hε
  have hα₀_dist : dist α₀ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα₀_pos]
    exact half_lt_self hε
  have hα₀_prop := hε_prop hα₀_dist
  have hmem : (0, 0, 0, α₀) ∈ continuumExtMomentDomain d δ 1 := by
    simpa [mem_continuumExtMomentDomain] using hα₀_prop.2
  have hK₂_eq : (fun r ↦ (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun r' ↦ continuumWMod d μφ S φF O 0 r' α₀) r)) =ᶠ[𝓝 0] fun r ↦ K₂ (r, α₀) := by
    have hU_r : IsOpen {r : L2Rd d | (r, α₀) ∈ U₀} := hU₀.preimage (by fun_prop)
    have h0_mem : (0 : L2Rd d) ∈ {r : L2Rd d | (r, α₀) ∈ U₀} := by
      simpa [U₀, mem_continuumExpMomentDomain] using hα₀_prop.2
    filter_upwards [hU_r.mem_nhds h0_mem] with r hr
    have hd := (hH₀_cd.contDiffAt (hU₀.mem_nhds hr)).differentiableAt (by simp)
    have hmap : HasFDerivAt (fun r' : L2Rd d ↦ (r', α₀)) ι r :=
      (hasFDerivAt_id r).prodMk (hasFDerivAt_const α₀ r)
    change (InnerProductSpace.toDual ℝ (L2Rd d)).symm
        (fderiv ℝ ((fun q : L2Rd d × ℝ ↦ continuumWMod d μφ S φF O 0 q.1 q.2) ∘
          fun r' : L2Rd d ↦ (r', α₀)) r) =
      (InnerProductSpace.toDual ℝ (L2Rd d)).symm ((fderiv ℝ (fun q : L2Rd d × ℝ ↦
        continuumWMod d μφ S φF O 0 q.1 q.2) (r, α₀)).comp ι)
    rw [(hd.hasFDerivAt.comp r hmap).fderiv]
  have hDK_eq : fderiv ℝ (fun r ↦ (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun r' ↦ continuumWMod d μφ S φF O 0 r' α₀) r)) (0 + α₀ • 0) =
      (Q ∘ fderiv ℝ K₂) (0, α₀) := by
    rw [smul_zero, add_zero, hK₂_eq.fderiv_eq]
    have hK0 : DifferentiableAt ℝ K₂ (0, α₀) :=
      (hK₂_cd.contDiffAt (hU₀.mem_nhds
        (by simpa [U₀, mem_continuumExpMomentDomain] using hα₀_prop.2))).differentiableAt (by simp)
    have hmap : HasFDerivAt (fun r : L2Rd d ↦ (r, α₀)) ι 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const α₀ 0)
    exact (hK0.hasFDerivAt.comp 0 hmap).fderiv
  have hsmall : α₀ ^ 2 * ‖fderiv ℝ (fun r ↦ (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun r' ↦ continuumWMod d μφ S φF O 0 r' α₀) r)) (0 + α₀ • 0)‖ < 1 := by
    rw [hDK_eq]; exact hα₀_prop.1
  have heven : ∀ (Jφ JB ρ : L2Rd d) (α : ℝ),
      (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ 1 →
      continuumW'B d μφ S φF O (-Jφ) JB ρ α = continuumW'B d μφ S φF O Jφ JB ρ α :=
    fun Jφ JB ρ α hJ ↦ continuum_phi4_even d m lam hlam hJ
  have hw := continuumGamma'B_zero_contDiffAt_and_ward
    hS_meas hφ_meas hO_meas hδ zero_lt_one hint hμφ hmem heven hsmall
  have hphi0 : fderiv ℝ (fun Jφ ↦ continuumW'B d μφ S φF O Jφ 0 0 α₀) 0 = innerSL ℝ 0 := by
    have hU_phi : IsOpen {Jφ : L2Rd d | (Jφ, (0 : L2Rd d), (0 : L2Rd d), α₀) ∈
        continuumExtMomentDomain d δ 1} :=
      (isOpen_continuumExtMomentDomain d δ 1).preimage (by fun_prop)
    have hev0 : (fun Jφ ↦ continuumW'B d μφ S φF O (-Jφ) 0 0 α₀) =ᶠ[𝓝 0]
        fun Jφ ↦ continuumW'B d μφ S φF O Jφ 0 0 α₀ := by
      filter_upwards [hU_phi.mem_nhds hmem] with Jφ hJφ
      exact continuum_phi4_even d m lam hlam hJφ
    have hd0 : DifferentiableAt ℝ (fun Jφ ↦ continuumW'B d μφ S φF O Jφ 0 0 α₀) 0 :=
      (((contDiffOn_continuumW'B hS_meas hφ_meas hO_meas hδ zero_lt_one hint hμφ).contDiffAt
        ((isOpen_continuumExtMomentDomain d δ 1).mem_nhds hmem)).comp 0
        (f := fun Jφ : L2Rd d ↦ (Jφ, 0, 0, α₀)) (by fun_prop)).differentiableAt (by simp)
    have hc := (by simpa only [neg_zero] using hd0.hasFDerivAt :
        HasFDerivAt (fun Jφ ↦ continuumW'B d μφ S φF O Jφ 0 0 α₀) _ (-0)).comp 0
      ((hasFDerivAt_id (0 : L2Rd d)).neg)
    simp only [Function.comp_def, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id] at hc
    have heq := (hc.congr_of_eventuallyEq hev0.symm).fderiv.symm.trans hd0.hasFDerivAt.fderiv
    apply ContinuousLinearMap.ext; intro v
    have hv := congrArg (fun (L : L2Rd d →L[ℝ] ℝ) ↦ L v) heq
    simp only [neg_apply, innerSL_apply_apply, inner_zero_left] at hv ⊢
    linarith
  have hB0 : fderiv ℝ (fun JB ↦ continuumW'B d μφ S φF O 0 JB 0 α₀) 0 =
      innerSL ℝ ((InnerProductSpace.toDual ℝ (L2Rd d)).symm
        (fderiv ℝ (fun JB ↦ continuumW'B d μφ S φF O 0 JB 0 α₀) 0)) := by
    apply ContinuousLinearMap.ext; intro v
    rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  have hcrit := continuumGamma'B_eq_at_critical
    hS_meas hφ_meas hO_meas hδ zero_lt_one hint hμφ hmem hphi0 hB0
  simp only [inner_zero_left, add_zero, sub_zero] at hcrit
  refine ⟨α₀, hα₀_pos, hmem, hw.1, hw.2.2.2, hcrit⟩

end ContinuumPhi4Witness
end Papers.arxiv_2501_17138
