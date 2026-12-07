module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongze Tan, Yuchen Li, "Improving DAPO from
   a Mixed-Policy Perspective", arXiv:2507.12931 (v3), https://arxiv.org/abs/2507.12931v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12931.Convergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Joint Intended-Domain Non-Vacuity Witness

This module constructs an explicit global rational-bump probability policy witnessing joint
non-vacuity of all standing assumptions across the on-policy, off-policy, and zero-reward mixed
DAPO objectives and the cross-section convergence guarantee in `Convergence.lean` (Hongze Tan and
Yuchen Li, *"Improving DAPO from a Mixed-Policy Perspective"*, `arXiv:2507.12931v3`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_12931.exists_joint_intended_domain_dapo_model`:
  simultaneously witnesses positivity and normalization of the two-action policy and uniform
  guiding policy, positive batch/pool reward variances and strictly negative zero-reward
  advantages, global $L$-Lipschitz smoothness and $\sigma$-bounded gradients for $J_{\mathrm{on}}$,
  $J_1$, and $J_2$, strict suboptimality $J(\theta_0) < J(\theta^*)$ with global maximality, and
  the policy-gradient convergence bound for `mixedObjective2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2507.12931v3`), Sections 2 and
3.1–3.2 (lines 71–176).
-/

public section

open Filter Set InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_12931

/-! ### Joint Intended-Domain Non-Vacuity Witness with Global Rational-Bump Policy -/

section JointWitness

/-- On $\mathbb{R}$, a scalar derivative `HasDerivAt f f' θ` gives `HasGradientAt f f' θ`. -/
private theorem hasGradientAt_of_hasDerivAt {f : ℝ → ℝ} {f' θ : ℝ} (h : HasDerivAt f f' θ) :
    HasGradientAt f f' θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.hasFDerivAt using 1
  ext
  simp [InnerProductSpace.toDual_apply_apply, mul_comm]

/-- A twice-differentiable real function with globally bounded second derivative is Lipschitz
smooth. -/
private theorem isLipschitzSmooth_real_of_deriv_bound {f f' f'' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ θ : ℝ, HasDerivAt f (f' θ) θ)
    (hf' : ∀ θ : ℝ, HasDerivAt f' (f'' θ) θ)
    (hbound : ∀ θ : ℝ, |f'' θ| ≤ L) :
    IsLipschitzSmooth f L := by
  rw [isLipschitzSmooth_iff]
  refine ⟨(abs_nonneg (f'' 0)).trans (hbound 0), fun θ ↦ (hf θ).differentiableAt, fun θ₁ θ₂ ↦ ?_⟩
  rw [(hasGradientAt_of_hasDerivAt (hf θ₁)).gradient,
    (hasGradientAt_of_hasDerivAt (hf θ₂)).gradient]
  have hdiff' : ∀ θ ∈ (univ : Set ℝ), DifferentiableAt ℝ f' θ := fun θ _ ↦ (hf' θ).differentiableAt
  have hnorm : ∀ θ ∈ univ, ‖deriv f' θ‖ ≤ L := fun θ _ ↦ by
    rw [(hf' θ).deriv, Real.norm_eq_abs]; exact hbound θ
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff' hnorm (mem_univ θ₂) (mem_univ θ₁)

/-- A differentiable real function with globally bounded first derivative has bounded gradient. -/
private theorem hasBoundedGradient_real_of_deriv_bound {f f' : ℝ → ℝ} {σ : ℝ}
    (hf : ∀ θ : ℝ, HasDerivAt f (f' θ) θ) (hbound : ∀ θ : ℝ, |f' θ| ≤ σ) :
    HasBoundedGradient f σ := by
  intro θ
  rw [(hasGradientAt_of_hasDerivAt (hf θ)).gradient, Real.norm_eq_abs]
  exact hbound θ

/-- Globally smooth rational bump $h(\theta) = (1 + \theta^2)^{-1}$. -/
private noncomputable def bumpFun (θ : ℝ) : ℝ := (1 + θ ^ 2)⁻¹

/-- First derivative $h'(\theta) = -2\theta / (1 + \theta^2)^2$ of `bumpFun`. -/
private noncomputable def bumpDeriv (θ : ℝ) : ℝ := -2 * θ / (1 + θ ^ 2) ^ 2

/-- Second derivative $h''(\theta) = (6\theta^2 - 2) / (1 + \theta^2)^3$ of `bumpFun`. -/
private noncomputable def bumpDeriv2 (θ : ℝ) : ℝ := (6 * θ ^ 2 - 2) / (1 + θ ^ 2) ^ 3

private theorem bumpFun_pos (θ : ℝ) : 0 < bumpFun θ := by
  unfold bumpFun; positivity

private theorem bumpFun_le_one (θ : ℝ) : bumpFun θ ≤ 1 := by
  unfold bumpFun
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg θ])

private theorem hasDerivAt_bumpFun (θ : ℝ) : HasDerivAt bumpFun (bumpDeriv θ) θ := by
  unfold bumpFun bumpDeriv
  have hden : 1 + θ ^ 2 ≠ 0 := by positivity
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * θ) θ := by
    convert (hasDerivAt_pow 2 θ).const_add (1 : ℝ) using 1
    ring
  convert hpoly.inv hden using 1
  ring

private theorem hasDerivAt_bumpDeriv (θ : ℝ) : HasDerivAt bumpDeriv (bumpDeriv2 θ) θ := by
  unfold bumpDeriv bumpDeriv2
  have hden1 : 1 + θ ^ 2 ≠ 0 := by positivity
  have hden2 : (1 + θ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) θ := by
    simpa using (hasDerivAt_id θ).const_mul (-2 : ℝ)
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * θ) θ := by
    convert (hasDerivAt_pow 2 θ).const_add (1 : ℝ) using 1
    ring
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) (2 * (1 + θ ^ 2) * (2 * θ)) θ := by
    convert hpoly.pow 2 using 1
    ring
  convert hnum.div hsq hden2 using 1
  field_simp [hden1]
  ring

private theorem abs_bumpDeriv_le_one (θ : ℝ) : |bumpDeriv θ| ≤ 1 := by
  unfold bumpDeriv
  have hpos : 0 < (1 + θ ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
  constructor <;> nlinarith [sq_nonneg (θ - 1), sq_nonneg (θ + 1), sq_nonneg θ, sq_nonneg (θ ^ 2)]

private theorem abs_bumpDeriv2_le_two (θ : ℝ) : |bumpDeriv2 θ| ≤ 2 := by
  unfold bumpDeriv2
  have hpos : 0 < (1 + θ ^ 2) ^ 3 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
  have hq : 0 ≤ θ ^ 2 := sq_nonneg θ
  constructor <;> nlinarith [sq_nonneg (θ ^ 2), mul_nonneg hq (sq_nonneg (θ ^ 2))]

/-- Single globally valid two-action rational-bump policy $\pi : \mathbb{R} \to \mathrm{Fin}\; 2
\to \mathbb{R}$. -/
private noncomputable def witnessPolicy (θ : ℝ) : Fin 2 → ℝ :=
  ![1 / 2 - (1 / 8) * bumpFun θ, 1 / 2 + (1 / 8) * bumpFun θ]

private theorem witnessPolicy_valid (θ : ℝ) :
    witnessPolicy θ 0 ∈ Ioo 0 1 ∧ witnessPolicy θ 1 ∈ Ioo 0 1 ∧
      witnessPolicy θ 0 + witnessPolicy θ 1 = 1 := by
  have hpos : 0 < bumpFun θ := bumpFun_pos θ
  have hle : bumpFun θ ≤ 1 := bumpFun_le_one θ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp only [witnessPolicy, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linarith

/-- Uniform guiding policy $\pi_{\mathrm{guide}} \equiv 1/2$. -/
private noncomputable def witnessGuide : ℝ → Fin 2 → ℕ → ℝ := fun _ _ _ ↦ 1 / 2

private theorem witness_R_on_stats :
    let R_on : Fin 2 → ℝ := ![1, 3]
    batchMean R_on = 2 ∧ batchVariance R_on = 1 ∧ batchStd R_on = 1 ∧
      normalizedAdvantage R_on 0 = -1 ∧ normalizedAdvantage R_on 1 = 1 := by
  intro R_on
  have hmean : batchMean R_on = 2 := by
    rw [batchMean_def]; simp [R_on, Fin.sum_univ_two]; norm_num
  have hvar : batchVariance R_on = 1 := by
    rw [batchVariance_def, hmean]; simp [R_on, Fin.sum_univ_two]; norm_num
  have hstd : batchStd R_on = 1 := by rw [batchStd_def, hvar, Real.sqrt_one]
  refine ⟨hmean, hvar, hstd, ?_, ?_⟩
  · rw [normalizedAdvantage_def, hmean, hstd]; simp [R_on]; norm_num
  · rw [normalizedAdvantage_def, hmean, hstd]; simp [R_on]; norm_num

private theorem witness_pool_stats :
    let R_off : Fin 2 → ℝ := ![1, 3]
    let R_zero : Fin 2 → ℝ := ![0, 0]
    combinedPoolMean R_off R_zero = 1 ∧
      combinedPoolVariance R_off R_zero = 3 / 2 ∧
      combinedPoolStd R_off R_zero = Real.sqrt (3 / 2) ∧
      method2OffPolicyAdvantage R_off R_zero 0 = 0 ∧
      method2OffPolicyAdvantage R_off R_zero 1 = 2 / Real.sqrt (3 / 2) ∧
      (∀ k : Fin 2, method2ZeroRewardAdvantage R_off R_zero k = -1 / Real.sqrt (3 / 2)) := by
  intro R_off R_zero
  have hmean : combinedPoolMean R_off R_zero = 1 := by
    rw [combinedPoolMean_eq]; simp [R_off, R_zero, Fin.sum_univ_two]; norm_num
  have hvar : combinedPoolVariance R_off R_zero = 3 / 2 := by
    rw [combinedPoolVariance_def, batchVariance_def, ← combinedPoolMean_def, hmean,
      Fintype.card_sum, Fintype.sum_sum_type]
    simp [R_off, R_zero, Fin.sum_univ_two]; norm_num
  have hstd : combinedPoolStd R_off R_zero = Real.sqrt (3 / 2) := by
    rw [combinedPoolStd_def, batchStd_def, ← combinedPoolVariance_def, hvar]
  refine ⟨hmean, hvar, hstd, ?_, ?_, ?_⟩
  · rw [method2OffPolicyAdvantage_eq, hmean, hstd]; simp [R_off]
  · rw [method2OffPolicyAdvantage_eq, hmean, hstd]; simp [R_off]; norm_num
  · intro k
    rw [method2ZeroRewardAdvantage_eq, hmean, hstd]
    fin_cases k <;> simp [R_zero]

private theorem witness_onPolicy_eq (θ : ℝ) :
    onPolicyObjective (fun _ : Fin 2 ↦ 2) ![1, 3] (fun x i _ ↦ witnessPolicy x i)
      (fun x i _ ↦ witnessPolicy x i) 1 (1 / 2) θ = -8 / 63 + (16 / 63) * bumpFun θ := by
  have hpos : 0 < bumpFun θ := bumpFun_pos θ
  have hle : bumpFun θ ≤ 1 := bumpFun_le_one θ
  have hb1 : bumpFun 1 = 1 / 2 := by unfold bumpFun; norm_num
  have hstats := witness_R_on_stats
  have hr0 : tokenImportanceRatio (fun x i _ ↦ witnessPolicy x i)
      (fun x i _ ↦ witnessPolicy x i) θ 1 0 0 = (8 - 2 * bumpFun θ) / 7 := by
    rw [tokenImportanceRatio_def]; simp [witnessPolicy, hb1]; ring
  have hr1 : tokenImportanceRatio (fun x i _ ↦ witnessPolicy x i)
      (fun x i _ ↦ witnessPolicy x i) θ 1 1 0 = (8 + 2 * bumpFun θ) / 9 := by
    rw [tokenImportanceRatio_def]; simp [witnessPolicy, hb1]; ring
  have hr0_mem : (8 - 2 * bumpFun θ) / 7 ∈ Icc (1 - (1 / 2 : ℝ)) (1 + (1 / 2 : ℝ)) := by
    constructor <;> linarith
  have hr1_mem : (8 + 2 * bumpFun θ) / 9 ∈ Icc (1 - (1 / 2 : ℝ)) (1 + (1 / 2 : ℝ)) := by
    constructor <;> linarith
  rw [onPolicyObjective_def, totalTokenCount_def]
  simp only [Fin.sum_univ_two, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hstats.2.2.2.1, hstats.2.2.2.2]
  have hratio01 : tokenImportanceRatio (fun x i _ ↦ witnessPolicy x i)
      (fun x i _ ↦ witnessPolicy x i) θ 1 0 1 = (8 - 2 * bumpFun θ) / 7 := hr0
  have hratio11 : tokenImportanceRatio (fun x i _ ↦ witnessPolicy x i)
      (fun x i _ ↦ witnessPolicy x i) θ 1 1 1 = (8 + 2 * bumpFun θ) / 9 := hr1
  rw [hr0, hr1, hratio01, hratio11, ppoClipSurrogate_eq_mul_of_mem_Icc hr0_mem,
    ppoClipSurrogate_eq_mul_of_mem_Icc hr1_mem]
  norm_num; ring

private theorem witness_J1_eq (θ : ℝ) :
    method2OffPolicyComponent (fun _ : Fin 2 ↦ 2) ![1, 3] ![0, 0]
      (fun x j _ ↦ witnessPolicy x j) witnessGuide 0 (1 / 2) θ =
      (1 / Real.sqrt (3 / 2)) * shapingFun (1 / 2) (1 + (1 / 4) * bumpFun θ) := by
  have hstats := witness_pool_stats
  have hr1 : ∀ t : ℕ, tokenImportanceRatio (fun x j _ ↦ witnessPolicy x j) witnessGuide θ 0 1 t =
      1 + (1 / 4) * bumpFun θ := fun _ ↦ by
    rw [tokenImportanceRatio_def]; simp [witnessPolicy, witnessGuide]; ring
  rw [method2OffPolicyComponent_def, totalTokenCount_def]
  simp only [Fin.sum_univ_two, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hstats.2.2.2.1, hstats.2.2.2.2.1, mul_zero, hr1]
  ring

private theorem witness_J2_eq (θ : ℝ) :
    method2ZeroRewardComponent (fun _ : Fin 2 ↦ 2) ![1, 3] ![0, 0]
      (fun x _ _ ↦ witnessPolicy x 0) witnessGuide 0 (1 / 2) θ =
      (-1 / Real.sqrt (3 / 2)) + (1 / (4 * Real.sqrt (3 / 2))) * bumpFun θ := by
  have hpos : 0 < bumpFun θ := bumpFun_pos θ
  have hle : bumpFun θ ≤ 1 := bumpFun_le_one θ
  have hstats := witness_pool_stats
  have hr : ∀ (k : Fin 2) (t : ℕ), tokenImportanceRatio (fun x _ _ ↦ witnessPolicy x 0)
      witnessGuide θ 0 k t = 1 - (1 / 4) * bumpFun θ := fun _ _ ↦ by
    rw [tokenImportanceRatio_def]; simp [witnessPolicy, witnessGuide]; ring
  have hr_mem : 1 - (1 / 4) * bumpFun θ ∈ Icc (1 - (1 / 2 : ℝ)) (1 + (1 / 2 : ℝ)) := by
    constructor <;> linarith
  rw [method2ZeroRewardComponent_def, totalTokenCount_def]
  simp only [Fin.sum_univ_two, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hstats.2.2.2.2.2, hr, ppoClipSurrogate_eq_mul_of_mem_Icc hr_mem]
  ring

/-- Smoothness and bounded gradient for the Method 2 off-policy shaped component $J_1$ in the
rational-bump witness. -/
private theorem witness_J1_smooth_and_bdd :
    let J₁ := method2OffPolicyComponent (fun _ : Fin 2 ↦ 2) ![1, 3] ![0, 0]
      (fun x j _ ↦ witnessPolicy x j) witnessGuide 0 (1 / 2)
    IsLipschitzSmooth J₁ 4 ∧ HasBoundedGradient J₁ 2 := by
  intro J₁
  have hsqrt_gt_one : 1 < Real.sqrt (3 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hc_pos : 0 < 1 / Real.sqrt (3 / 2) := by positivity
  have hc_le_one : 1 / Real.sqrt (3 / 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hsqrt_gt_one.le
  let c : ℝ := 1 / Real.sqrt (3 / 2)
  let u : ℝ → ℝ := fun θ ↦ 1 + (1 / 4) * bumpFun θ
  let u' : ℝ → ℝ := fun θ ↦ (1 / 4) * bumpDeriv θ
  let u'' : ℝ → ℝ := fun θ ↦ (1 / 4) * bumpDeriv2 θ
  let J₁' : ℝ → ℝ := fun θ ↦ c * (shapingDeriv (1 / 2) (u θ) * u' θ)
  let J₁'' : ℝ → ℝ := fun θ ↦
    c * ((-1 / (u θ + 1 / 2) ^ 3) * (u' θ) ^ 2 + shapingDeriv (1 / 2) (u θ) * u'' θ)
  have hu_ge : ∀ θ : ℝ, 3 / 2 ≤ u θ + 1 / 2 := fun θ ↦ by
    dsimp [u]; linarith [bumpFun_pos θ]
  have hu_deriv : ∀ θ : ℝ, HasDerivAt u (u' θ) θ := fun θ ↦ by
    simpa [u, u'] using ((hasDerivAt_bumpFun θ).const_mul (1 / 4 : ℝ)).const_add (1 : ℝ)
  have hu'_deriv : ∀ θ : ℝ, HasDerivAt u' (u'' θ) θ := fun θ ↦ by
    simpa [u', u''] using (hasDerivAt_bumpDeriv θ).const_mul (1 / 4 : ℝ)
  have hJ₁_deriv : ∀ θ : ℝ, HasDerivAt J₁ (J₁' θ) θ := fun θ ↦ by
    dsimp only [J₁]
    rw [funext witness_J1_eq]
    have hden : u θ + 1 / 2 ≠ 0 := by linarith [hu_ge θ]
    have hcomp := (hasDerivAt_shapingFun (γ := 1 / 2) hden).comp θ (hu_deriv θ)
    simpa [c, J₁', u, u'] using hcomp.const_mul c
  have hJ₁'_deriv : ∀ θ : ℝ, HasDerivAt J₁' (J₁'' θ) θ := fun θ ↦ by
    have hden : u θ + 1 / 2 ≠ 0 := by linarith [hu_ge θ]
    have hden2 : (u θ + 1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have hadd : HasDerivAt (fun x : ℝ ↦ u x + 1 / 2) (u' θ) θ := by
      simpa using (hu_deriv θ).add_const (1 / 2 : ℝ)
    have hsq : HasDerivAt (fun x : ℝ ↦ (u x + 1 / 2) ^ 2) (2 * (u θ + 1 / 2) * u' θ) θ := by
      convert hadd.pow 2 using 1
      ring
    have hsd : HasDerivAt (fun x : ℝ ↦ shapingDeriv (1 / 2) (u x))
        ((-1 / (u θ + 1 / 2) ^ 3) * u' θ) θ := by
      have hq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) / (u x + 1 / 2) ^ 2)
          ((0 * (u θ + 1 / 2) ^ 2 - (1 / 2) * (2 * (u θ + 1 / 2) * u' θ)) /
            ((u θ + 1 / 2) ^ 2) ^ 2) θ :=
        (hasDerivAt_const θ (1 / 2 : ℝ)).div hsq hden2
      have hfun : (fun x : ℝ ↦ shapingDeriv (1 / 2) (u x)) =
          fun x : ℝ ↦ (1 / 2 : ℝ) / (u x + 1 / 2) ^ 2 := by
        funext x
        exact shapingDeriv_def (1 / 2) (u x)
      rw [hfun]
      convert hq using 1
      field_simp [hden]
      ring
    have hprod := hsd.mul (hu'_deriv θ)
    convert hprod.const_mul c using 1
    dsimp [J₁'']
    ring
  have hsd_bound : ∀ θ : ℝ, |shapingDeriv (1 / 2) (u θ)| ≤ 2 / 9 := fun θ ↦ by
    have h32 : (3 / 2 : ℝ) ≤ u θ + 1 / 2 := hu_ge θ
    have hpos : 0 < (u θ + 1 / 2) ^ 2 := by positivity
    rw [shapingDeriv_def, abs_of_pos (div_pos (by norm_num) hpos), div_le_iff₀ hpos]
    nlinarith
  have hu'_bound : ∀ θ : ℝ, |u' θ| ≤ 1 / 4 := fun θ ↦ by
    rw [show u' θ = (1 / 4) * bumpDeriv θ from rfl, abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_bumpDeriv_le_one θ]
  have hu''_bound : ∀ θ : ℝ, |u'' θ| ≤ 1 / 2 := fun θ ↦ by
    rw [show u'' θ = (1 / 4) * bumpDeriv2 θ from rfl, abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_bumpDeriv2_le_two θ]
  refine ⟨isLipschitzSmooth_real_of_deriv_bound hJ₁_deriv hJ₁'_deriv fun θ ↦ ?_,
    hasBoundedGradient_real_of_deriv_bound hJ₁_deriv fun θ ↦ ?_⟩
  · have h32 : (3 / 2 : ℝ) ≤ u θ + 1 / 2 := hu_ge θ
    have hcube_ge : (27 / 8 : ℝ) ≤ (u θ + 1 / 2) ^ 3 := by nlinarith [sq_nonneg (u θ + 1 / 2)]
    have hcube_pos : 0 < (u θ + 1 / 2) ^ 3 := by positivity
    have hinv3 : |-1 / (u θ + 1 / 2) ^ 3| ≤ 8 / 27 := by
      rw [abs_div, abs_neg, abs_one, abs_of_pos hcube_pos, div_le_iff₀ hcube_pos]
      linarith
    have hu'sq : (u' θ) ^ 2 ≤ 1 / 16 := by
      have h := sq_abs (u' θ)
      nlinarith [hu'_bound θ, abs_nonneg (u' θ)]
    have ht1 : |(-1 / (u θ + 1 / 2) ^ 3) * (u' θ) ^ 2| ≤ 1 / 54 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (u' θ))]
      nlinarith [abs_nonneg (-1 / (u θ + 1 / 2) ^ 3), sq_nonneg (u' θ)]
    have ht2 : |shapingDeriv (1 / 2) (u θ) * u'' θ| ≤ 1 / 9 := by
      rw [abs_mul]
      nlinarith [hsd_bound θ, hu''_bound θ, abs_nonneg (shapingDeriv (1 / 2) (u θ)),
        abs_nonneg (u'' θ)]
    have hinner : |(-1 / (u θ + 1 / 2) ^ 3) * (u' θ) ^ 2 +
        shapingDeriv (1 / 2) (u θ) * u'' θ| ≤ 7 / 54 := by
      calc |(-1 / (u θ + 1 / 2) ^ 3) * (u' θ) ^ 2 + shapingDeriv (1 / 2) (u θ) * u'' θ|
          ≤ |(-1 / (u θ + 1 / 2) ^ 3) * (u' θ) ^ 2| + |shapingDeriv (1 / 2) (u θ) * u'' θ| :=
            abs_add_le _ _
        _ ≤ 1 / 54 + 1 / 9 := add_le_add ht1 ht2
        _ = 7 / 54 := by norm_num
    rw [show J₁'' θ = c * ((-1 / (u θ + 1 / 2) ^ 3) * (u' θ) ^ 2 +
        shapingDeriv (1 / 2) (u θ) * u'' θ) from rfl, abs_mul, abs_of_pos hc_pos]
    nlinarith [abs_nonneg ((-1 / (u θ + 1 / 2) ^ 3) * (u' θ) ^ 2 +
      shapingDeriv (1 / 2) (u θ) * u'' θ)]
  · rw [show J₁' θ = c * (shapingDeriv (1 / 2) (u θ) * u' θ) from rfl,
      abs_mul, abs_mul, abs_of_pos hc_pos]
    have hprod_le : |shapingDeriv (1 / 2) (u θ)| * |u' θ| ≤ (2 / 9) * (1 / 4) :=
      mul_le_mul (hsd_bound θ) (hu'_bound θ) (abs_nonneg _) (by norm_num)
    have hprod_nonneg : 0 ≤ |shapingDeriv (1 / 2) (u θ)| * |u' θ| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [hc_le_one]

/-- Joint intended-domain non-vacuity witness: there exists a single globally valid two-action
probability policy $\pi : \mathbb{R} \to \mathrm{Fin}\; 2 \to \mathbb{R}$ (with values in $(0, 1)$
summing to $1$ for all $\theta \in \mathbb{R}$) and a uniform guiding policy $\pi_{\mathrm{guide}}$
simultaneously satisfying all standing assumptions of the on-policy, off-policy, and zero-reward
mixed DAPO objectives, global $L$-Lipschitz smoothness and $\sigma$-bounded gradients for all three
components $J_{\mathrm{on}}$, $J_1$, and $J_2$, strict suboptimality $J(\theta_0) < J(\theta^*)$
with global maximality $J(\theta) \le J(\theta^*)$, and the non-convex policy-gradient convergence
bound for `mixedObjective2`. -/
theorem exists_joint_intended_domain_dapo_model :
    ∃ (len_on len_off len_zero : Fin 2 → ℕ)
      (R_on R_off R_zero : Fin 2 → ℝ)
      (π : ℝ → Fin 2 → ℝ)
      (π_on π_old π_off π_guide_off π_zero π_guide_zero : ℝ → Fin 2 → ℕ → ℝ)
      (θ_old φ γ ε L σ w_low w_high : ℝ)
      (w : ℕ → ℝ) (θ₀ θ_star : ℝ) (K : ℕ) (_ : NeZero K),
      (∀ θ : ℝ, π θ 0 ∈ Ioo 0 1 ∧ π θ 1 ∈ Ioo 0 1 ∧ π θ 0 + π θ 1 = 1) ∧
      (∀ θ i t, π_on θ i t = π θ i) ∧
      π_old = π_on ∧
      (∀ θ j t, π_off θ j t = π θ j) ∧
      (∀ θ k t, π_zero θ k t = π θ 0) ∧
      (∀ θ j t, π_guide_off θ j t ∈ Ioo 0 1) ∧
      (∀ θ t, π_guide_off θ 0 t + π_guide_off θ 1 t = 1) ∧
      π_guide_zero = π_guide_off ∧
      0 < totalTokenCount len_on ∧ 0 < totalTokenCount len_off ∧ 0 < totalTokenCount len_zero ∧
      (∀ i, 0 < R_on i) ∧ 0 < batchStd R_on ∧
      (∀ j, 0 < R_off j) ∧ (∀ k, R_zero k = 0) ∧ 0 < combinedPoolStd R_off R_zero ∧
      (∀ k, method2ZeroRewardAdvantage R_off R_zero k < 0) ∧
      0 < γ ∧ 0 < ε ∧ ε < 1 ∧ 0 < L ∧ 0 < σ ∧ 0 < w_low ∧ w_high ≤ 1 ∧
      (∀ k < K, w k ∈ Icc w_low w_high) ∧
      IsLipschitzSmooth (onPolicyObjective len_on R_on π_on π_old θ_old ε) L ∧
      HasBoundedGradient (onPolicyObjective len_on R_on π_on π_old θ_old ε) σ ∧
      IsLipschitzSmooth
        (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) L ∧
      HasBoundedGradient
        (method2OffPolicyComponent len_off R_off R_zero π_off π_guide_off φ γ) σ ∧
      IsLipschitzSmooth
        (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) L ∧
      HasBoundedGradient
        (method2ZeroRewardComponent len_zero R_off R_zero π_zero π_guide_zero φ ε) σ ∧
      (let J := mixedObjective2 len_on R_on π_on π_old θ_old
        len_off len_zero R_off R_zero π_off π_guide_off π_zero π_guide_zero φ γ ε
       let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
       J θ₀ < J θ_star ∧
       (∀ θ : ℝ, J θ ≤ J θ_star) ∧
       (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
           (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ≤
         w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ) := by
  let len : Fin 2 → ℕ := fun _ ↦ 2
  let R_pos : Fin 2 → ℝ := ![1, 3]
  let R_zero : Fin 2 → ℝ := ![0, 0]
  let π_on : ℝ → Fin 2 → ℕ → ℝ := fun θ i _ ↦ witnessPolicy θ i
  let π_zero : ℝ → Fin 2 → ℕ → ℝ := fun θ _ _ ↦ witnessPolicy θ 0
  refine ⟨len, len, len, R_pos, R_pos, R_zero, witnessPolicy,
    π_on, π_on, π_on, witnessGuide, π_zero, witnessGuide,
    1, 0, 1 / 2, 1 / 2, 4, 2, 1 / 2, 1, fun _ ↦ 1 / 2, 1, 0, 100, ⟨by norm_num⟩, ?_⟩
  have hlen : 0 < totalTokenCount len := by
    rw [totalTokenCount_def]; simp [len]
  have hR_on := witness_R_on_stats
  have hpool := witness_pool_stats
  have hsqrt_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt_one : 1 < Real.sqrt (3 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h_on_smooth : IsLipschitzSmooth (onPolicyObjective len R_pos π_on π_on 1 (1 / 2)) 4 := by
    rw [funext witness_onPolicy_eq]
    refine isLipschitzSmooth_real_of_deriv_bound
      (f' := fun θ ↦ (16 / 63 : ℝ) * bumpDeriv θ)
      (f'' := fun θ ↦ (16 / 63 : ℝ) * bumpDeriv2 θ)
      (fun θ ↦ ((hasDerivAt_bumpFun θ).const_mul (16 / 63 : ℝ)).const_add (-8 / 63 : ℝ))
      (fun θ ↦ (hasDerivAt_bumpDeriv θ).const_mul (16 / 63 : ℝ))
      (fun θ ↦ by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_bumpDeriv2_le_two θ])
  have h_on_bdd : HasBoundedGradient (onPolicyObjective len R_pos π_on π_on 1 (1 / 2)) 2 := by
    rw [funext witness_onPolicy_eq]
    refine hasBoundedGradient_real_of_deriv_bound
      (f' := fun θ ↦ (16 / 63 : ℝ) * bumpDeriv θ)
      (fun θ ↦ ((hasDerivAt_bumpFun θ).const_mul (16 / 63 : ℝ)).const_add (-8 / 63 : ℝ))
      (fun θ ↦ by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_bumpDeriv_le_one θ])
  have ⟨hJ₁_smooth, hJ₁_bdd⟩ := witness_J1_smooth_and_bdd
  have hc2_pos : 0 < 1 / (4 * Real.sqrt (3 / 2)) := by positivity
  have hc2_le : 1 / (4 * Real.sqrt (3 / 2)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hJ₂_smooth :
      IsLipschitzSmooth
        (method2ZeroRewardComponent len R_pos R_zero π_zero witnessGuide 0 (1 / 2)) 4 := by
    rw [funext witness_J2_eq]
    refine isLipschitzSmooth_real_of_deriv_bound
      (f' := fun θ ↦ (1 / (4 * Real.sqrt (3 / 2))) * bumpDeriv θ)
      (f'' := fun θ ↦ (1 / (4 * Real.sqrt (3 / 2))) * bumpDeriv2 θ)
      (fun θ ↦ ((hasDerivAt_bumpFun θ).const_mul (1 / (4 * Real.sqrt (3 / 2)))).const_add
        (-1 / Real.sqrt (3 / 2)))
      (fun θ ↦ (hasDerivAt_bumpDeriv θ).const_mul (1 / (4 * Real.sqrt (3 / 2))))
      (fun θ ↦ by
        rw [abs_mul, abs_of_pos hc2_pos]
        nlinarith [abs_bumpDeriv2_le_two θ, abs_nonneg (bumpDeriv2 θ)])
  have hJ₂_bdd :
      HasBoundedGradient
        (method2ZeroRewardComponent len R_pos R_zero π_zero witnessGuide 0 (1 / 2)) 2 := by
    rw [funext witness_J2_eq]
    refine hasBoundedGradient_real_of_deriv_bound
      (f' := fun θ ↦ (1 / (4 * Real.sqrt (3 / 2))) * bumpDeriv θ)
      (fun θ ↦ ((hasDerivAt_bumpFun θ).const_mul (1 / (4 * Real.sqrt (3 / 2)))).const_add
        (-1 / Real.sqrt (3 / 2)))
      (fun θ ↦ by
        rw [abs_mul, abs_of_pos hc2_pos]
        nlinarith [abs_bumpDeriv_le_one θ, abs_nonneg (bumpDeriv θ)])
  have hb0 : bumpFun 0 = 1 := by unfold bumpFun; norm_num
  have hb1 : bumpFun 1 = 1 / 2 := by unfold bumpFun; norm_num
  have hJ_opt : ∀ θ : ℝ,
      mixedObjective2 len R_pos π_on π_on 1 len len R_pos R_zero
          π_on witnessGuide π_zero witnessGuide 0 (1 / 2) (1 / 2) θ ≤
        mixedObjective2 len R_pos π_on π_on 1 len len R_pos R_zero
          π_on witnessGuide π_zero witnessGuide 0 (1 / 2) (1 / 2) 0 := by
    intro θ
    rw [mixedObjective2_def, mixedObjective2_def,
      mixedPoolObjective_eq_weighted_sum hlen hlen, mixedPoolObjective_eq_weighted_sum hlen hlen,
      witness_onPolicy_eq θ, witness_onPolicy_eq 0,
      witness_J1_eq θ, witness_J1_eq 0, witness_J2_eq θ, witness_J2_eq 0]
    have hle1 : bumpFun θ ≤ bumpFun 0 := by rw [hb0]; exact bumpFun_le_one θ
    have hposθ : 0 < bumpFun θ := bumpFun_pos θ
    have hshape : shapingFun (1 / 2) (1 + (1 / 4) * bumpFun θ) ≤
        shapingFun (1 / 2) (1 + (1 / 4) * bumpFun 0) :=
      (shapingFun_strictMonoOn (by norm_num : (0 : ℝ) < 1 / 2)).monotoneOn
        (show (0 : ℝ) ≤ 1 + (1 / 4) * bumpFun θ by linarith)
        (show (0 : ℝ) ≤ 1 + (1 / 4) * bumpFun 0 by rw [hb0]; norm_num)
        (by linarith)
    have hJ₁_le : (1 / Real.sqrt (3 / 2)) * shapingFun (1 / 2) (1 + (1 / 4) * bumpFun θ) ≤
        (1 / Real.sqrt (3 / 2)) * shapingFun (1 / 2) (1 + (1 / 4) * bumpFun 0) :=
      mul_le_mul_of_nonneg_left hshape (by positivity)
    have hJ₂_le : (-1 / Real.sqrt (3 / 2)) + (1 / (4 * Real.sqrt (3 / 2))) * bumpFun θ ≤
        (-1 / Real.sqrt (3 / 2)) + (1 / (4 * Real.sqrt (3 / 2))) * bumpFun 0 := by
      linarith [mul_le_mul_of_nonneg_left hle1 hc2_pos.le]
    have hl1 : 0 ≤ offPolicyTokenWeight len len := offPolicyTokenWeight_nonneg len len
    have hl2 : 0 ≤ zeroRewardTokenWeight len len := zeroRewardTokenWeight_nonneg len len
    have hpool_le := add_le_add (mul_le_mul_of_nonneg_left hJ₁_le hl1)
      (mul_le_mul_of_nonneg_left hJ₂_le hl2)
    linarith
  have hJ_lt :
      mixedObjective2 len R_pos π_on π_on 1 len len R_pos R_zero
          π_on witnessGuide π_zero witnessGuide 0 (1 / 2) (1 / 2) 1 <
        mixedObjective2 len R_pos π_on π_on 1 len len R_pos R_zero
          π_on witnessGuide π_zero witnessGuide 0 (1 / 2) (1 / 2) 0 := by
    rw [mixedObjective2_def, mixedObjective2_def,
      mixedPoolObjective_eq_weighted_sum hlen hlen, mixedPoolObjective_eq_weighted_sum hlen hlen,
      witness_onPolicy_eq 1, witness_onPolicy_eq 0,
      witness_J1_eq 1, witness_J1_eq 0, witness_J2_eq 1, witness_J2_eq 0]
    have hshape_lt : shapingFun (1 / 2) (1 + (1 / 4) * bumpFun 1) <
        shapingFun (1 / 2) (1 + (1 / 4) * bumpFun 0) :=
      shapingFun_strictMonoOn (by norm_num : (0 : ℝ) < 1 / 2)
        (show (0 : ℝ) ≤ 1 + (1 / 4) * bumpFun 1 by rw [hb1]; norm_num)
        (show (0 : ℝ) ≤ 1 + (1 / 4) * bumpFun 0 by rw [hb0]; norm_num)
        (by rw [hb1, hb0]; norm_num)
    have hJ₁_lt : (1 / Real.sqrt (3 / 2)) * shapingFun (1 / 2) (1 + (1 / 4) * bumpFun 1) <
        (1 / Real.sqrt (3 / 2)) * shapingFun (1 / 2) (1 + (1 / 4) * bumpFun 0) :=
      mul_lt_mul_of_pos_left hshape_lt (by positivity)
    have hJ₂_lt : (-1 / Real.sqrt (3 / 2)) + (1 / (4 * Real.sqrt (3 / 2))) * bumpFun 1 <
        (-1 / Real.sqrt (3 / 2)) + (1 / (4 * Real.sqrt (3 / 2))) * bumpFun 0 := by
      rw [hb1, hb0]; linarith
    have hl1_pos : 0 < offPolicyTokenWeight len len := offPolicyTokenWeight_pos len hlen
    have hl2_pos : 0 < zeroRewardTokenWeight len len := zeroRewardTokenWeight_pos len hlen
    have hpool_lt := add_lt_add (mul_lt_mul_of_pos_left hJ₁_lt hl1_pos)
      (mul_lt_mul_of_pos_left hJ₂_lt hl2_pos)
    rw [hb1, hb0] at hpool_lt ⊢
    linarith
  have hw_mem : ∀ k < 100, (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := fun _ _ ↦ by norm_num
  have hconv := mixedObjective2_min_grad_norm_sq_le (K := 100) (θ₀ := 1) hlen hlen
    h_on_smooth hJ₁_smooth hJ₂_smooth h_on_bdd hJ₁_bdd hJ₂_bdd
    (by norm_num) (by norm_num) hJ_opt (by norm_num) (by norm_num) hw_mem
  refine ⟨witnessPolicy_valid, fun _ _ _ ↦ rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ by simp [witnessGuide]; norm_num,
    fun _ _ ↦ by simp [witnessGuide]; norm_num, rfl,
    hlen, hlen, hlen,
    fun i ↦ by fin_cases i <;> simp [R_pos], by rw [hR_on.2.2.1]; norm_num,
    fun j ↦ by fin_cases j <;> simp [R_pos],
    fun k ↦ by fin_cases k <;> simp [R_zero], by rw [hpool.2.2.1]; exact hsqrt_pos,
    fun k ↦ by rw [hpool.2.2.2.2.2 k]; exact div_neg_of_neg_of_pos (by norm_num) hsqrt_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hw_mem, h_on_smooth, h_on_bdd, hJ₁_smooth, hJ₁_bdd, hJ₂_smooth, hJ₂_bdd,
    hJ_lt, hJ_opt, hconv⟩

end JointWitness

end Papers.arxiv_2507_12931
