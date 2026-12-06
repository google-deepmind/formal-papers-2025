module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Probability.Moments.OrliczPsiNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import PaperLib.Probability.Moments.OrliczCondExp
import Papers.arxiv_2505_11688.SubGaussian

/-!
# Conditional Sub-Gaussian Processes and Directional Vector Orlicz Norms

Conditional $\psi_2$ sub-Gaussianity (`HasCondPsi2`), conditional Azuma-Hoeffding concentration for
adapted magnitude sums, directional $\psi_2$ Orlicz norms (`eVecPsi2Norm`, `vecPsi2Norm`,
`MemVecPsi2`) on `EuclideanSpace ℝ (Fin d)`, sharp $\sqrt{d}$ norm comparison, and an explicit
two-dimensional Rademacher separation witness (`arXiv:2505.11688v3`).

## Main declarations

* `HasCondPsi2`, `hasCondPsi2_iff`, `HasCondPsi2.abs`, `HasCondPsi2.neg`, `HasCondPsi2.neg_iff`,
  `HasCondPsi2.mono_scale`, `HasCondPsi2.of_memOrliczPsi_two`, `HasCondPsi2.integrable`,
  `HasCondPsi2.condExp_abs_le`, `HasCondPsi2.sub_condExp`,
  `HasCondPsi2.condExp_exp_mul_sub_condExp_le`, `HasCondPsi2.hasCondSubgaussianMGF_centered`.
* `measureReal_sum_abs_ge_le_of_hasCondPsi2`: Azuma-Hoeffding tail bound for adapted magnitude sums.
* `eVecPsi2Norm`, `vecPsi2Norm`, `MemVecPsi2`, `memVecPsi2_iff_forall_inner`,
  `psiOrliczNorm_two_inner_le_vecPsi2Norm`, `vecPsi2Norm_le_psiOrliczNorm_norm`,
  `psiOrliczNorm_norm_le_sqrt_mul_vecPsi2Norm`, `exists_fin_two_vecPsi2Norm_lt_psiOrliczNorm_norm`.
* `hasCondPsi2_norm_of_forall_inner`: conditional directional-to-Euclidean norm bridge.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
* `Appendix B`, `Definition B.4`, `Eq. (28)` — `eVecPsi2Norm`, `vecPsi2Norm`,
  `MemVecPsi2`, `memVecPsi2_iff_forall_inner`, `psiOrliczNorm_two_inner_le_vecPsi2Norm`,
  `vecPsi2Norm_le_psiOrliczNorm_norm`, `psiOrliczNorm_norm_le_sqrt_mul_vecPsi2Norm`,
  `exists_fin_two_vecPsi2Norm_lt_psiOrliczNorm_norm`.
* `Assumption 2.6`, `Lemma D.9` — `HasCondPsi2`, `hasCondPsi2_iff`,
  `HasCondPsi2.mono_scale`, `HasCondPsi2.integrable`, `HasCondPsi2.condExp_abs_le`,
  `HasCondPsi2.sub_condExp`, `HasCondPsi2.condExp_exp_mul_sub_condExp_le`,
  `HasCondPsi2.hasCondSubgaussianMGF_centered`, `measureReal_sum_abs_ge_le_of_hasCondPsi2`,
  `hasCondPsi2_norm_of_forall_inner`.

## Formalization notes

* Statement discrepancy in the illustrative remark of `Definition B.4` (line 814): the supremum in
  `Eq. (28)` ranges over deterministic $x \in \mathbb{R}^d$ with $\|x\|_2 \le 1$, whereas
  $w / \|w\|_2$ depends on $\omega$. In general only
  $\|w\|_{\psi_2} \le \||\!|w|\!|_2\|_{\psi_2} \le \sqrt{d}\,\|w\|_{\psi_2}$ holds
  (`vecPsi2Norm_le_psiOrliczNorm_norm`, `psiOrliczNorm_norm_le_sqrt_mul_vecPsi2Norm`); on
  $\mathrm{Bool} \times \mathrm{Bool}$, `exists_fin_two_vecPsi2Norm_lt_psiOrliczNorm_norm` proves
  $\|w\|_{\psi_2} = \sqrt{2 / \log 3} < \sqrt{2 / \log 2} = \||\!|w|\!|_2\|_{\psi_2}$.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

/-! ### Conditional $\psi_2$ sub-Gaussianity (`HasCondPsi2`) and Azuma-Hoeffding -/

section ConditionalPsi2

private lemma psiOrlicz_two_div_eq' (u c : ℝ) :
    psiOrlicz 2 (|u| / c) = Real.exp (u ^ 2 / c ^ 2) - 1 := by
  rw [psiOrlicz_def, Real.rpow_two, div_pow, sq_abs]

private lemma abs_le_half_mul_exp_sq_div' {y σ : ℝ} (hσ : 0 < σ) :
    |y| ≤ (σ / 2) * Real.exp (y ^ 2 / σ ^ 2) := by
  have h1 : 2 * (|y| / σ) ≤ 1 + (|y| / σ) ^ 2 := by nlinarith [sq_nonneg (|y| / σ - 1)]
  have h2 : 1 + (|y| / σ) ^ 2 ≤ Real.exp ((|y| / σ) ^ 2) := by
    linarith [Real.add_one_le_exp ((|y| / σ) ^ 2)]
  rw [div_pow, sq_abs] at h1 h2
  have h4 := mul_le_mul_of_nonneg_left (show |y| / σ ≤ Real.exp (y ^ 2 / σ ^ 2) / 2 by linarith)
    hσ.le
  rwa [mul_div_cancel₀ _ hσ.ne',
    show σ * (Real.exp (y ^ 2 / σ ^ 2) / 2) = (σ / 2) * Real.exp (y ^ 2 / σ ^ 2) by ring] at h4

private lemma exp_le_add_exp_sq' (x : ℝ) : Real.exp x ≤ x + Real.exp (x ^ 2) := by
  by_cases hx : |x| ≤ 1
  · linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2, Real.add_one_le_exp (x ^ 2)]
  · rcases lt_abs.mp (not_le.mp hx) with hx1 | hx1
    · linarith [Real.exp_le_exp.mpr (show x ≤ x ^ 2 by nlinarith)]
    · linarith [Real.exp_le_one_iff.mpr (show x ≤ 0 by linarith),
        show 1 - x ≤ 1 + x ^ 2 by nlinarith, Real.add_one_le_exp (x ^ 2)]

private lemma exp_mul_le_const_mul_exp_sq_div' (t y s : ℝ) (hs : 0 < s) :
    Real.exp (t * y) ≤ Real.exp ((t * s) ^ 2 / 4) * Real.exp (y ^ 2 / s ^ 2) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hid : t * y = (t * s) ^ 2 / 4 + y ^ 2 / s ^ 2 - (y / s - t * s / 2) ^ 2 := by
    field_simp [hs.ne']; ring
  linarith [sq_nonneg (y / s - t * s / 2)]

/-- Conditional $\psi_2$ sub-Gaussianity of a scalar random variable $Y$ with parameter $\sigma > 0$
given a sub-$\sigma$-algebra $m \le m_\Omega$: $\exp(Y^2 / \sigma^2)$ is integrable and
$\mu[\exp(Y^2 / \sigma^2) \mid m] \le 2$ almost everywhere. -/
structure HasCondPsi2 {Ω : Type*} {mΩ : MeasurableSpace Ω} (Y : Ω → ℝ) (σ : ℝ)
    (m : MeasurableSpace Ω) (μ : @Measure Ω mΩ) : Prop where
  /-- The conditioning $\sigma$-algebra is a sub-$\sigma$-algebra of the ambient space. -/
  hm : m ≤ mΩ
  /-- Strict positivity of the conditional $\psi_2$ scale $\sigma$. -/
  σ_pos : 0 < σ
  /-- Almost-everywhere strong measurability of $Y$ under $\mu$. -/
  aestronglyMeasurable : AEStronglyMeasurable[mΩ] Y μ
  /-- Integrability of the quadratic exponential moment $\exp(Y^2 / \sigma^2)$. -/
  integrable_exp_sq : Integrable (fun ω ↦ Real.exp ((Y ω) ^ 2 / σ ^ 2)) μ
  /-- Almost-everywhere bound $\mu[\exp(Y^2 / \sigma^2) \mid m] \le 2$. -/
  condExp_exp_sq_le : μ[fun ω ↦ Real.exp ((Y ω) ^ 2 / σ ^ 2) | m] ≤ᵐ[μ] fun _ ↦ (2 : ℝ)

@[simp, grind =] theorem hasCondPsi2_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {σ : ℝ}
    {m : MeasurableSpace Ω} {μ : @Measure Ω mΩ} :
    HasCondPsi2 Y σ m μ ↔
      m ≤ mΩ ∧ 0 < σ ∧ AEStronglyMeasurable[mΩ] Y μ ∧
        Integrable (fun ω ↦ Real.exp ((Y ω) ^ 2 / σ ^ 2)) μ ∧
        (μ[fun ω ↦ Real.exp ((Y ω) ^ 2 / σ ^ 2) | m] ≤ᵐ[μ] fun _ ↦ (2 : ℝ)) := by
  exact ⟨fun h ↦ ⟨h.hm, h.σ_pos, h.aestronglyMeasurable, h.integrable_exp_sq,
    h.condExp_exp_sq_le⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace HasCondPsi2

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Y : Ω → ℝ} {σ : ℝ}
  {μ : Measure Ω}

/-- Conditional $\psi_2$ sub-Gaussianity is preserved under taking absolute values. -/
theorem abs (h : HasCondPsi2 Y σ m μ) : HasCondPsi2 (fun ω ↦ |Y ω|) σ m μ := by
  exact ⟨h.hm, h.σ_pos, by simpa only [Real.norm_eq_abs] using h.aestronglyMeasurable.norm,
    by simpa only [sq_abs] using h.integrable_exp_sq,
    by simpa only [sq_abs] using h.condExp_exp_sq_le⟩

/-- Conditional $\psi_2$ sub-Gaussianity is preserved under negation. -/
theorem neg (h : HasCondPsi2 Y σ m μ) : HasCondPsi2 (-Y) σ m μ := by
  exact ⟨h.hm, h.σ_pos, h.aestronglyMeasurable.neg,
    by simpa only [Pi.neg_apply, neg_sq] using h.integrable_exp_sq,
    by simpa only [Pi.neg_apply, neg_sq] using h.condExp_exp_sq_le⟩

/-- Negation invariance of `HasCondPsi2`. -/
theorem neg_iff : HasCondPsi2 (-Y) σ m μ ↔ HasCondPsi2 Y σ m μ := by
  exact ⟨fun h ↦ neg_neg Y ▸ h.neg, fun h ↦ h.neg⟩

/-- Scale monotonicity for `HasCondPsi2`: increasing $\sigma$ to $\sigma' \ge \sigma$ preserves
conditional $\psi_2$ sub-Gaussianity. -/
theorem mono_scale {σ' : ℝ} (hσσ' : σ ≤ σ') (h : HasCondPsi2 Y σ m μ) :
    HasCondPsi2 Y σ' m μ := by
  have hpt (ω : Ω) : Real.exp ((Y ω) ^ 2 / σ' ^ 2) ≤ Real.exp ((Y ω) ^ 2 / σ ^ 2) :=
    Real.exp_le_exp.mpr <| div_le_div_of_nonneg_left (sq_nonneg (Y ω)) (pow_pos h.σ_pos 2)
      (pow_le_pow_left₀ h.σ_pos.le hσσ' 2)
  have hint' : Integrable (fun ω ↦ Real.exp ((Y ω) ^ 2 / σ' ^ 2)) μ :=
    h.integrable_exp_sq.mono' ((Real.continuous_exp.comp
      ((continuous_pow 2).div_const (σ' ^ 2))).comp_aestronglyMeasurable h.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
  exact ⟨h.hm, h.σ_pos.trans_le hσσ', h.aestronglyMeasurable, hint',
    (condExp_mono hint' h.integrable_exp_sq (ae_of_all _ hpt)).trans h.condExp_exp_sq_le⟩

/-- Unconditional $L^{\psi_2}(\mu)$ membership with $\|Y\|_{\psi_2} \le \sigma$ ($\sigma > 0$) on
a probability space implies `HasCondPsi2 Y σ ⊥ μ`. -/
theorem of_memOrliczPsi_two [IsProbabilityMeasure μ] (hY : AEStronglyMeasurable Y μ)
    (hmem : MemOrliczPsi 2 Y μ) (hσ : 0 < σ) (hle : psiOrliczNorm 2 Y μ ≤ σ) :
    HasCondPsi2 Y σ ⊥ μ := by
  obtain ⟨hint, hint_le⟩ := (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hY hσ).mp ⟨hmem, hle⟩
  exact ⟨bot_le, hσ, hY, hint, by rw [condExp_bot]; exact ae_of_all _ fun _ ↦ hint_le⟩

/-- Any random variable satisfying `HasCondPsi2 Y σ m μ` is Bochner integrable. -/
theorem integrable (h : HasCondPsi2 Y σ m μ) : Integrable Y μ := by
  exact (h.integrable_exp_sq.const_mul (σ / 2)).mono' h.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_le_half_mul_exp_sq_div' h.σ_pos)

private lemma condExp_const_mul_ae (c : ℝ) (f : Ω → ℝ) :
    μ[fun ω ↦ c * f ω | m] =ᵐ[μ] fun ω ↦ c * μ[f | m] ω := condExp_smul c f m

private lemma condExp_add_ae {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω + g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω + μ[g | m] ω := condExp_add hf hg m

private lemma condExp_sub_ae {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω - g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω - μ[g | m] ω := condExp_sub hf hg m

/-- If `HasCondPsi2 Y σ m μ` holds, then $\mu[|Y| \mid m] \le \sigma$ almost everywhere. -/
theorem condExp_abs_le (h : HasCondPsi2 Y σ m μ) : μ[fun ω ↦ |Y ω| | m] ≤ᵐ[μ] fun _ ↦ σ := by
  have hint_abs : Integrable (fun ω ↦ |Y ω|) μ := by
    simpa only [Real.norm_eq_abs] using h.integrable.norm
  filter_upwards [condExp_mono (m := m) hint_abs (h.integrable_exp_sq.const_mul (σ / 2))
    (ae_of_all _ fun ω ↦ abs_le_half_mul_exp_sq_div' h.σ_pos),
    condExp_const_mul_ae (m := m) (μ := μ) (σ / 2) (fun ω ↦ Real.exp ((Y ω) ^ 2 / σ ^ 2)),
    h.condExp_exp_sq_le] with ω h1 h2 h3
  rw [h2] at h1; nlinarith [half_pos h.σ_pos]

/-- Conditional centering in `HasCondPsi2`: on a probability space, subtracting $\mu[Y \mid m]$
at most doubles the conditional $\psi_2$ scale. -/
theorem sub_condExp [IsProbabilityMeasure μ] (h : HasCondPsi2 Y σ m μ) :
    HasCondPsi2 (fun ω ↦ Y ω - μ[Y | m] ω) (2 * σ) m μ := by
  set φ : ℝ → ℝ := fun u ↦ psiOrlicz 2 (|u| / σ)
  have hφ_conv : ConvexOn ℝ Set.univ φ := convexOn_psiOrlicz_abs one_le_two h.σ_pos
  have hφ_eq : φ ∘ Y = fun ω ↦ Real.exp ((Y ω) ^ 2 / σ ^ 2) - 1 :=
    funext fun ω ↦ psiOrlicz_two_div_eq' (Y ω) σ
  have hjensen := ConvexOn.map_condExp_le_univ (m := m) (μ := μ) h.hm hφ_conv
    (continuous_psiOrlicz_abs zero_lt_two h.σ_pos.le).lowerSemicontinuous h.integrable
    (hφ_eq ▸ h.integrable_exp_sq.sub (integrable_const 1))
  have hce_sub : μ[φ ∘ Y | m] =ᵐ[μ] fun ω ↦
      μ[fun x ↦ Real.exp ((Y x) ^ 2 / σ ^ 2) | m] ω - μ[fun _ : Ω ↦ (1 : ℝ) | m] ω := by
    rw [hφ_eq]; exact condExp_sub_ae h.integrable_exp_sq (integrable_const 1)
  have hce_one : μ[fun _ : Ω ↦ (1 : ℝ) | m] = fun _ ↦ (1 : ℝ) := condExp_const h.hm (1 : ℝ)
  have hdom_ae : ∀ᵐ ω ∂μ, Real.exp ((Y ω - μ[Y | m] ω) ^ 2 / (2 * σ) ^ 2) ≤
      (1 / 2 : ℝ) * Real.exp ((Y ω) ^ 2 / σ ^ 2) + 1 := by
    filter_upwards [hjensen, hce_sub, h.condExp_exp_sq_le] with ω hj hsub h2
    rw [hce_one] at hsub; simp only [Function.comp_apply] at hj
    have hle1 : φ (μ[Y | m] ω) ≤ 1 := by linarith
    have hmid := hφ_conv.2 (mem_univ (Y ω)) (mem_univ (-μ[Y | m] ω))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, φ] at hmid hle1
    have hlhs : |(1 / 2 : ℝ) * Y ω + (1 / 2 : ℝ) * (-μ[Y | m] ω)| / σ =
        |Y ω - μ[Y | m] ω| / (2 * σ) := by
      rw [show (1 / 2 : ℝ) * Y ω + (1 / 2 : ℝ) * (-μ[Y | m] ω) = (Y ω - μ[Y | m] ω) / 2 by ring,
        abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_div, mul_comm 2 σ]
    rw [hlhs, abs_neg, psiOrlicz_two_div_eq', psiOrlicz_two_div_eq', psiOrlicz_two_div_eq'] at hmid
    rw [psiOrlicz_two_div_eq'] at hle1; linarith
  have hdom_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * Real.exp ((Y ω) ^ 2 / σ ^ 2) + 1) μ :=
    (h.integrable_exp_sq.const_mul (1 / 2)).add (integrable_const 1)
  have hZ_meas : AEStronglyMeasurable (fun ω ↦ Y ω - μ[Y | m] ω) μ :=
    h.aestronglyMeasurable.sub (stronglyMeasurable_condExp.aestronglyMeasurable.mono h.hm)
  have hZ_exp_int : Integrable (fun ω ↦ Real.exp ((Y ω - μ[Y | m] ω) ^ 2 / (2 * σ) ^ 2)) μ :=
    hdom_int.mono' ((Real.continuous_exp.comp
      ((continuous_pow 2).div_const ((2 * σ) ^ 2))).comp_aestronglyMeasurable hZ_meas)
      (hdom_ae.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hω)
  refine ⟨h.hm, mul_pos two_pos h.σ_pos, hZ_meas, hZ_exp_int, ?_⟩
  filter_upwards [condExp_mono (m := m) hZ_exp_int hdom_int hdom_ae,
    condExp_add_ae (m := m) (h.integrable_exp_sq.const_mul (1 / 2)) (integrable_const 1),
    condExp_const_mul_ae (m := m) (μ := μ) (1 / 2 : ℝ) (fun ω ↦ Real.exp ((Y ω) ^ 2 / σ ^ 2)),
    h.condExp_exp_sq_le] with ω hm1 hadd hsm h2
  rw [hce_one] at hadd; linarith

private lemma exp_mul_memLp_of_hasCondPsi2 (h : HasCondPsi2 Y σ m μ) (t : ℝ) (p : ℝ≥0) :
    MemLp (fun ω ↦ Real.exp (t * Y ω)) (p : ℝ≥0∞) μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (t * Y ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (h.aestronglyMeasurable.const_mul t)
  rcases eq_zero_or_pos p with rfl | hp
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hm
  · have hint_pt : Integrable (fun ω ↦ Real.exp (((p : ℝ) * t) * Y ω)) μ :=
      (h.integrable_exp_sq.const_mul (Real.exp ((((p : ℝ) * t) * σ) ^ 2 / 4))).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable
          (h.aestronglyMeasurable.const_mul ((p : ℝ) * t)))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact exp_mul_le_const_mul_exp_sq_div' ((p : ℝ) * t) (Y ω) σ h.σ_pos)
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.coe_ne_zero.mpr hp.ne') ENNReal.coe_ne_top hm, ENNReal.coe_toReal]
    have hfin := hint_pt.2; rw [hasFiniteIntegral_def] at hfin
    refine (lintegral_congr fun ω ↦ ?_).trans_lt hfin
    rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _), Real.eNorm_eq_ofReal (Real.exp_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) p.coe_nonneg, ← Real.exp_mul,
      mul_comm _ (p : ℝ), mul_assoc]

private lemma condExp_exp_mul_le_of_condExp_eq_zero [IsProbabilityMeasure μ]
    (h : HasCondPsi2 Y σ m μ) (hmean : μ[Y | m] =ᵐ[μ] 0) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Y ω)) μ ∧
      μ[fun ω ↦ Real.exp (t * Y ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (6 * σ ^ 2 * t ^ 2) := by
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ :=
    memLp_one_iff_integrable.mp (h.exp_mul_memLp_of_hasCondPsi2 t 1)
  refine ⟨hexp_int, ?_⟩
  set lam : ℝ := t * σ
  rw [show 6 * σ ^ 2 * t ^ 2 = 6 * lam ^ 2 by dsimp [lam]; ring]
  by_cases hlam : |lam| ≤ 1
  · have hlam2 : lam ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg lam) hlam 2
    have hpt (ω : Ω) : Real.exp (t * Y ω) ≤
        t * Y ω + 1 + lam ^ 2 * (Real.exp ((Y ω) ^ 2 / σ ^ 2) - 1) := by
      have htw : t * Y ω = lam * (Y ω / σ) := by dsimp [lam]; field_simp [h.σ_pos.ne']
      have h1 := exp_le_add_exp_sq' (lam * (Y ω / σ)); rw [mul_pow, div_pow, ← htw] at h1
      have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ ((Y ω) ^ 2 / σ ^ 2))
        (sub_nonneg.mpr hlam2) (sq_nonneg lam) (sub_add_cancel 1 (lam ^ 2))
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv; linarith
    have hrhs_int : Integrable
        (fun ω ↦ t * Y ω + 1 + lam ^ 2 * (Real.exp ((Y ω) ^ 2 / σ ^ 2) - 1)) μ :=
      ((h.integrable.const_mul t).add (integrable_const 1)).add
        ((h.integrable_exp_sq.sub (integrable_const 1)).const_mul (lam ^ 2))
    have hone : μ[fun _ : Ω ↦ (1 : ℝ) | m] = fun _ ↦ (1 : ℝ) := condExp_const h.hm (1 : ℝ)
    filter_upwards [condExp_mono (m := m) hexp_int hrhs_int (ae_of_all _ hpt),
      condExp_add_ae (m := m) (f := fun ω ↦ t * Y ω + 1)
        (g := fun ω ↦ lam ^ 2 * (Real.exp ((Y ω) ^ 2 / σ ^ 2) - 1))
        ((h.integrable.const_mul t).add (integrable_const 1))
        ((h.integrable_exp_sq.sub (integrable_const 1)).const_mul (lam ^ 2)),
      condExp_add_ae (m := m) (h.integrable.const_mul t) (integrable_const 1),
      condExp_const_mul_ae (m := m) (μ := μ) t Y,
      condExp_const_mul_ae (m := m) (μ := μ) (lam ^ 2)
        (fun ω ↦ Real.exp ((Y ω) ^ 2 / σ ^ 2) - 1),
      condExp_sub_ae (m := m) h.integrable_exp_sq (integrable_const 1), hmean,
      h.condExp_exp_sq_le] with ω hm1 ha1 ha2 hs1 hs2 hsb hz h2
    rw [hone] at ha2 hsb; dsimp only at ha2 hsb; simp only [Pi.zero_apply] at hz
    rw [ha1, ha2, hs1, hz, mul_zero, zero_add, hs2, hsb] at hm1
    have h12 : 1 + lam ^ 2 ≤ Real.exp (6 * lam ^ 2) :=
      (by linarith [Real.add_one_le_exp (lam ^ 2)] : 1 + lam ^ 2 ≤ Real.exp (lam ^ 2)).trans
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam]))
    exact (show μ[fun x ↦ Real.exp (t * Y x) | m] ω ≤ 1 + lam ^ 2 by
      nlinarith [sq_nonneg lam]).trans h12
  · have hlam2 : 1 ≤ lam ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one (not_le.mp hlam).le 2
    filter_upwards [condExp_mono (m := m) hexp_int
      (h.integrable_exp_sq.const_mul (Real.exp (lam ^ 2 / 4)))
      (ae_of_all _ fun ω ↦ exp_mul_le_const_mul_exp_sq_div' t (Y ω) σ h.σ_pos),
      condExp_const_mul_ae (m := m) (μ := μ) (Real.exp (lam ^ 2 / 4))
        (fun ω ↦ Real.exp ((Y ω) ^ 2 / σ ^ 2)),
      h.condExp_exp_sq_le] with ω hm1 hsm h2
    exact (show μ[fun x ↦ Real.exp (t * Y x) | m] ω ≤ Real.exp (lam ^ 2 / 4) * 2 by
      linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (lam ^ 2 / 4))]).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hlam2))
        (Real.exp_nonneg _)).trans
        ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by linarith))))

/-- On any probability space (without Borel assumptions), conditional centering of a
`HasCondPsi2 Y σ m μ` variable yields an integrable exponential moment with
$\mu[\exp(t (Y - \mu[Y \mid m])) \mid m] \le \exp(24 \sigma^2 t^2)$ a.e. for all
$t \in \mathbb{R}$. -/
theorem condExp_exp_mul_sub_condExp_le [IsProbabilityMeasure μ] (h : HasCondPsi2 Y σ m μ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * (Y ω - μ[Y | m] ω))) μ ∧
      μ[fun ω ↦ Real.exp (t * (Y ω - μ[Y | m] ω)) | m] ≤ᵐ[μ]
        fun _ ↦ Real.exp (24 * σ ^ 2 * t ^ 2) := by
  have hmean : μ[Y - μ[Y | m] | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub h.integrable (integrable_condExp (μ := μ) (m := m) (f := Y)) m,
      condExp_condExp_of_le (f := Y) (μ := μ) le_rfl h.hm] with ω h1ω h2ω
    simp only [Pi.sub_apply, Pi.zero_apply] at h1ω ⊢; linarith
  obtain ⟨hint, hle⟩ := h.sub_condExp.condExp_exp_mul_le_of_condExp_eq_zero hmean t
  exact ⟨hint, hle.trans_eq (EventuallyEq.of_eq (funext fun _ ↦ by ring_nf))⟩

/-- On a standard Borel probability space, if `HasCondPsi2 Y σ m μ` holds, then the conditionally
centered variable $Y - \mu[Y \mid m]$ has a conditionally sub-Gaussian MGF given $m$ with
variance proxy $48 \sigma^2$. -/
theorem hasCondSubgaussianMGF_centered [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    (h : HasCondPsi2 Y σ m μ) :
    HasCondSubgaussianMGF m h.hm (fun ω ↦ Y ω - μ[Y | m] ω) ⟨48 * σ ^ 2, by positivity⟩ μ := by
  refine Kernel.HasSubgaussianMGF.of_rat (fun t ↦ ?_) (fun q ↦ ?_)
  · rw [condExpKernel_comp_trim h.hm]; exact (h.condExp_exp_mul_sub_condExp_le t).1
  · obtain ⟨hint_q, hce_q⟩ := h.condExp_exp_mul_sub_condExp_le (q : ℝ)
    filter_upwards [stronglyMeasurable_condExp.ae_le_trim_of_stronglyMeasurable h.hm
      stronglyMeasurable_const hce_q,
      condExp_ae_eq_trim_integral_condExpKernel h.hm hint_q] with ω' hle hkeq
    rw [mgf, ← hkeq]; refine hle.trans_eq ?_
    congr 1; change 24 * σ ^ 2 * (q : ℝ) ^ 2 = (48 * σ ^ 2) * (q : ℝ) ^ 2 / 2; ring

end HasCondPsi2

private lemma hasSubgaussianMGF_sum_centered_abs_of_hasCondPsi2 {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) {N : ℕ}
    (hadapt : ∀ i, i + 1 < N → AEStronglyMeasurable[ℱ (i + 1)] (Y i) μ)
    (hcond : ∀ i < N, HasCondPsi2 (Y i) σ (ℱ i) μ) :
    ∀ n ≤ N, HasSubgaussianMGF
      (fun ω ↦ ∑ i ∈ Finset.range n, (|Y i ω| - μ[fun x ↦ |Y i x| | ℱ i] ω))
      (n • (⟨48 * σ ^ 2, by positivity⟩ : ℝ≥0)) μ := by
  set Z : ℕ → Ω → ℝ := fun i ω ↦ |Y i ω| - μ[fun x ↦ |Y i x| | ℱ i] ω
  set c₀ : ℝ≥0 := ⟨48 * σ ^ 2, by positivity⟩
  have hc_nsmul (k : ℕ) : ((k • c₀ : ℝ≥0) : ℝ) = (k : ℝ) * (48 * σ ^ 2) := by
    rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]; rfl
  intro n hn; induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact zero_smul ℕ c₀ ▸ HasSubgaussianMGF.fun_zero
  | succ n ih =>
    have hSn : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) (n • c₀) μ :=
      ih (Nat.le_of_succ_le hn)
    have hYn : HasCondPsi2 (fun ω ↦ |Y n ω|) σ (ℱ n) μ := (hcond n (Nat.lt_of_succ_le hn)).abs
    have hSn_meas : AEStronglyMeasurable[ℱ n] (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) μ := by
      suffices ∀ k ≤ n, AEStronglyMeasurable[ℱ n] (fun ω ↦ ∑ i ∈ Finset.range k, Z i ω) μ from
        this n le_rfl
      intro k hk; induction k with
      | zero => simp [aestronglyMeasurable_const]
      | succ k ihk =>
        simp_rw [Finset.sum_range_succ]
        exact (ihk (by omega)).add ((continuous_abs.comp_aestronglyMeasurable
          ((hadapt k (by omega)).mono (ℱ.mono (by omega)))).sub
            (stronglyMeasurable_condExp.aestronglyMeasurable.mono (ℱ.mono (by omega))))
    have hsplit (t : ℝ) (ω : Ω) : Real.exp (t * ∑ i ∈ Finset.range (n + 1), Z i ω) =
        Real.exp (t * ∑ i ∈ Finset.range n, Z i ω) * Real.exp (t * Z n ω) := by
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    have hexp_mul_int (t : ℝ) :
        Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range (n + 1), Z i ω)) μ := by
      have h1 : MemLp (fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range n, Z i ω)) 2 μ := by
        simpa using hSn.memLp_exp_mul t 2
      have h2 : MemLp (fun ω ↦ Real.exp (t * Z n ω)) 2 μ := by
        simpa using hYn.sub_condExp.exp_mul_memLp_of_hasCondPsi2 t 2
      exact (MemLp.integrable_mul h1 h2).congr (ae_of_all _ fun ω ↦ (hsplit t ω).symm)
    refine ⟨hexp_mul_int, fun t ↦ ?_⟩; rw [mgf]
    set f : Ω → ℝ := fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range n, Z i ω)
    set g : Ω → ℝ := fun ω ↦ Real.exp (t * Z n ω)
    have hf_meas : AEStronglyMeasurable[ℱ n] f μ :=
      Real.continuous_exp.comp_aestronglyMeasurable (hSn_meas.const_mul t)
    have hfg_int : Integrable (f * g) μ := (hexp_mul_int t).congr (ae_of_all _ (hsplit t))
    obtain ⟨hg_int, hg_ce⟩ := hYn.condExp_exp_mul_sub_condExp_le t
    have hprod_le : μ[f * g | ℱ n] ≤ᵐ[μ] fun ω ↦ f ω * Real.exp (24 * σ ^ 2 * t ^ 2) := by
      filter_upwards [condExp_mul_of_aestronglyMeasurable_left hf_meas hfg_int hg_int,
        hg_ce] with ω hp hle
      rw [hp, Pi.mul_apply]; exact mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    calc ∫ ω, Real.exp (t * ∑ i ∈ Finset.range (n + 1), Z i ω) ∂μ
        = ∫ ω, μ[f * g | ℱ n] ω ∂μ :=
          (integral_congr_ae (ae_of_all _ (hsplit t))).trans (integral_condExp (ℱ.le n)).symm
      _ ≤ mgf (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) μ t * Real.exp (24 * σ ^ 2 * t ^ 2) :=
          (integral_mono_ae integrable_condExp ((hSn.integrable_exp_mul t).mul_const _)
            hprod_le).trans_eq (integral_mul_const _ _)
      _ ≤ Real.exp (↑(n • c₀) * t ^ 2 / 2) * Real.exp (24 * σ ^ 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_right (hSn.mgf_le t) (Real.exp_nonneg _)
      _ = Real.exp (↑((n + 1) • c₀) * t ^ 2 / 2) := by
          rw [← Real.exp_add, hc_nsmul n, hc_nsmul (n + 1)]; congr 1; push_cast; ring

/-- Azuma-Hoeffding tail inequality for sums of magnitudes of conditionally $\psi_2$ random
variables: if $Y_i$ is $\mathcal{F}_{i+1}$-a.e.-strongly-measurable for $i + 1 < N$ and satisfies
`HasCondPsi2 (Y i) σ (ℱ i) μ` for all $i < N$, then for all $t \ge 0$,
$\mu_{\mathbb{R}}\{\sum_{i < N} |Y_i| \ge N\sigma + t\} \le \exp(-t^2 / (96 N \sigma^2))$. -/
theorem measureReal_sum_abs_ge_le_of_hasCondPsi2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}
    {σ : ℝ} {N : ℕ} (hadapt : ∀ i, i + 1 < N → AEStronglyMeasurable[ℱ (i + 1)] (Y i) μ)
    (hcond : ∀ i < N, HasCondPsi2 (Y i) σ (ℱ i) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (N : ℝ) * σ + t ≤ ∑ i ∈ Finset.range N, |Y i ω|} ≤
      Real.exp (-t ^ 2 / (96 * (N : ℝ) * σ ^ 2)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Finset.range_zero, Finset.sum_empty,
      div_zero, Real.exp_zero, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · have hσ : 0 < σ := (hcond 0 hN_pos).σ_pos
    set c₀ : ℝ≥0 := ⟨48 * σ ^ 2, by positivity⟩
    have hsg : HasSubgaussianMGF _ (N • c₀) μ :=
      hasSubgaussianMGF_sum_centered_abs_of_hasCondPsi2 hσ hadapt hcond N le_rfl
    have hce_le : ∀ᵐ ω ∂μ, ∑ i ∈ Finset.range N, μ[fun x ↦ |Y i x| | ℱ i] ω ≤ (N : ℝ) * σ := by
      have hall : ∀ i ∈ Finset.range N, ∀ᵐ ω ∂μ, μ[fun x ↦ |Y i x| | ℱ i] ω ≤ σ :=
        fun i hi ↦ (hcond i (Finset.mem_range.mp hi)).condExp_abs_le
      rw [← eventually_all_finset (Finset.range N)] at hall
      filter_upwards [hall] with ω hω using (Finset.sum_le_sum hω).trans_eq (by simp)
    set E₁ : Set Ω := {ω | (N : ℝ) * σ + t ≤ ∑ i ∈ Finset.range N, |Y i ω|}
    set E₂ : Set Ω := {ω | t ≤ ∑ i ∈ Finset.range N, (|Y i ω| - μ[fun x ↦ |Y i x| | ℱ i] ω)}
    have hnull : μ (E₁ \ E₂) = 0 := by
      refine measure_mono_null
        (t := {ω | ¬ ∑ i ∈ Finset.range N, μ[fun x ↦ |Y i x| | ℱ i] ω ≤ (N : ℝ) * σ})
        (fun ω ⟨h1, h2⟩ hce ↦ h2 ?_) (ae_iff.mp hce_le)
      simp only [E₁, E₂, Set.mem_ofPred_eq, Finset.sum_sub_distrib] at h1 ⊢; linarith
    have hmeas_le : μ E₁ ≤ μ E₂ :=
      (measure_mono fun ω hω ↦ by by_cases h2 : ω ∈ E₂ <;> simp [hω, h2]).trans
        ((measure_union_le E₂ (E₁ \ E₂)).trans_eq (by rw [hnull, add_zero]))
    have hc_coe : ((N • c₀ : ℝ≥0) : ℝ) = (N : ℝ) * (48 * σ ^ 2) := by
      rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]; rfl
    refine (ENNReal.toReal_mono (measure_ne_top μ _) hmeas_le).trans
      ((hsg.measure_ge_le ht).trans_eq ?_)
    rw [hc_coe]; congr 2; ring

end ConditionalPsi2

/-! ### Directional sub-Gaussian norm of Euclidean random vectors and Rademacher sharpness -/

section SubGaussianVectors

private lemma norm_single_one_le {d : ℕ} (i : Fin d) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ ≤ 1 :=
  ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i).le

private lemma inner_single_one_eq {Ω : Type*} {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    (fun ω ↦ @inner ℝ _ _ (w ω) (EuclideanSpace.single i (1 : ℝ))) = fun ω ↦ w ω i := by
  ext ω; simpa using EuclideanSpace.inner_single_right i (1 : ℝ) (w ω)

private lemma norm_eq_sqrt_sum_sq {Ω : Type*} {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) :
    (fun ω ↦ ‖w ω‖) = fun ω ↦ Real.sqrt (∑ i : Fin d, (w ω i) ^ 2) := by
  ext ω; rw [← Real.sqrt_sq (norm_nonneg (w ω)), EuclideanSpace.real_norm_sq_eq]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended directional $\psi_2$ norm $\sup_{\|x\|_2 \le 1} \|\langle w, x \rangle\|_{\psi_2}$ of a
random vector $w : \Omega \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$. -/
noncomputable def eVecPsi2Norm {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (x : EuclideanSpace ℝ (Fin d)) (_ : ‖x‖ ≤ 1), eOrliczPsiNorm 2 (fun ω ↦ @inner ℝ _ _ (w ω) x) μ

lemma eVecPsi2Norm_def {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    eVecPsi2Norm w μ = ⨆ (x : EuclideanSpace ℝ (Fin d)) (_ : ‖x‖ ≤ 1),
      eOrliczPsiNorm 2 (fun ω ↦ @inner ℝ _ _ (w ω) x) μ := by rfl

/-- Real-valued directional $\psi_2$ norm of a random vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecPsi2Norm {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) : ℝ :=
  (eVecPsi2Norm w μ).toReal

lemma vecPsi2Norm_def {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    vecPsi2Norm w μ = (eVecPsi2Norm w μ).toReal := by rfl

/-- Membership of a Euclidean random vector $w$ in the directional sub-Gaussian space. -/
def MemVecPsi2 {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) : Prop :=
  eVecPsi2Norm w μ ≠ ⊤

lemma memVecPsi2_def {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    MemVecPsi2 w μ = (eVecPsi2Norm w μ ≠ ⊤) := by rfl

@[simp, grind =] theorem memVecPsi2_iff {d : ℕ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} : MemVecPsi2 w μ ↔ eVecPsi2Norm w μ ≠ ⊤ := by rfl

/-- Nonnegativity of `vecPsi2Norm`. -/
theorem vecPsi2Norm_nonneg {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    0 ≤ vecPsi2Norm w μ := by exact ENNReal.toReal_nonneg

/-- The zero random vector has extended directional $\psi_2$ norm $0$. -/
@[simp, grind =] theorem eVecPsi2Norm_zero {d : ℕ} (μ : Measure Ω) :
    eVecPsi2Norm (0 : Ω → EuclideanSpace ℝ (Fin d)) μ = 0 := by
  rw [eVecPsi2Norm_def]; refine le_antisymm (iSup₂_le fun x _ ↦ ?_) zero_le
  simp only [Pi.zero_apply, inner_zero_left]; exact (eOrliczPsiNorm_zero zero_lt_two μ).le

/-- The zero random vector has real directional $\psi_2$ norm $0$. -/
@[simp, grind =] theorem vecPsi2Norm_zero {d : ℕ} (μ : Measure Ω) :
    vecPsi2Norm (0 : Ω → EuclideanSpace ℝ (Fin d)) μ = 0 := by simp [vecPsi2Norm_def]

/-- Negation invariance of `eVecPsi2Norm`. -/
@[simp, grind =] theorem eVecPsi2Norm_neg {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) : eVecPsi2Norm (-w) μ = eVecPsi2Norm w μ := by
  simp only [eVecPsi2Norm_def, Pi.neg_apply, inner_neg_left]
  congr 1; funext x; congr 1; funext _; exact eOrliczPsiNorm_neg 2 (fun ω ↦ @inner ℝ _ _ (w ω) x) μ

/-- Negation invariance of `vecPsi2Norm`. -/
@[simp, grind =] theorem vecPsi2Norm_neg {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) : vecPsi2Norm (-w) μ = vecPsi2Norm w μ := by simp [vecPsi2Norm_def]

/-- For every direction $x$ with $\|x\|_2 \le 1$ and $w$ satisfying `MemVecPsi2 w μ`,
$\langle w, x \rangle \in L^{\psi_2}(\mu)$ with
`psiOrliczNorm 2 (fun ω ↦ inner ℝ (w ω) x) μ ≤ vecPsi2Norm w μ`. -/
theorem psiOrliczNorm_two_inner_le_vecPsi2Norm {d : ℕ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} (hmem : MemVecPsi2 w μ) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    MemOrliczPsi 2 (fun ω ↦ @inner ℝ _ _ (w ω) x) μ ∧
      psiOrliczNorm 2 (fun ω ↦ @inner ℝ _ _ (w ω) x) μ ≤ vecPsi2Norm w μ := by
  have hle : eOrliczPsiNorm 2 (fun ω ↦ @inner ℝ _ _ (w ω) x) μ ≤ eVecPsi2Norm w μ := by
    rw [eVecPsi2Norm_def]; exact le_iSup₂ (f := fun (y : EuclideanSpace ℝ (Fin d)) (_ : ‖y‖ ≤ 1) ↦
      eOrliczPsiNorm 2 (fun ω ↦ @inner ℝ _ _ (w ω) y) μ) x hx
  exact ⟨ne_top_of_le_ne_top hmem hle, ENNReal.toReal_mono hmem hle⟩

/-- Cauchy-Schwarz upper bound on `vecPsi2Norm`: if $\|w(\cdot)\|_2 \in L^{\psi_2}(\mu)$, then
`MemVecPsi2 w μ` and `vecPsi2Norm w μ ≤ psiOrliczNorm 2 (fun ω ↦ ‖w ω‖) μ`. -/
theorem vecPsi2Norm_le_psiOrliczNorm_norm {d : ℕ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} (hmem : MemOrliczPsi 2 (fun ω ↦ ‖w ω‖) μ) :
    MemVecPsi2 w μ ∧ vecPsi2Norm w μ ≤ psiOrliczNorm 2 (fun ω ↦ ‖w ω‖) μ := by
  have hle : eVecPsi2Norm w μ ≤ eOrliczPsiNorm 2 (fun ω ↦ ‖w ω‖) μ := by
    rw [eVecPsi2Norm_def]
    refine iSup₂_le fun x hx ↦ eOrliczPsiNorm_mono_ae zero_lt_two (ae_of_all _ fun ω ↦ ?_)
    exact (abs_real_inner_le_norm (w ω) x).trans ((mul_le_mul_of_nonneg_left hx
      (norm_nonneg _)).trans_eq (by rw [mul_one, abs_of_nonneg (norm_nonneg _)]))
  exact ⟨ne_top_of_le_ne_top hmem hle, ENNReal.toReal_mono hmem hle⟩

/-- Dimension-dependent Euclidean norm bound from directional sub-Gaussianity: for any
a.e.-strongly-measurable $w$ satisfying `MemVecPsi2 w μ`, $\|w(\cdot)\|_2 \in L^{\psi_2}(\mu)$
and `psiOrliczNorm 2 (fun ω ↦ ‖w ω‖) μ ≤ √d * vecPsi2Norm w μ`. -/
theorem psiOrliczNorm_norm_le_sqrt_mul_vecPsi2Norm {d : ℕ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} (hw : AEStronglyMeasurable w μ) (hmem : MemVecPsi2 w μ) :
    MemOrliczPsi 2 (fun ω ↦ ‖w ω‖) μ ∧
      psiOrliczNorm 2 (fun ω ↦ ‖w ω‖) μ ≤ Real.sqrt d * vecPsi2Norm w μ := by
  have hcoord_meas (i : Fin d) : AEStronglyMeasurable (fun ω ↦ w ω i) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw
  have hcoord (i : Fin d) : MemOrliczPsi 2 (fun ω ↦ w ω i) μ ∧
      psiOrliczNorm 2 (fun ω ↦ w ω i) μ ≤ vecPsi2Norm w μ := by
    simpa only [inner_single_one_eq w i] using
      psiOrliczNorm_two_inner_le_vecPsi2Norm hmem (norm_single_one_le i)
  obtain ⟨hmem_sqrt, hle_sqrt⟩ := psiOrliczNorm_two_sqrt_sum_sq_le hcoord_meas fun i ↦ (hcoord i).1
  rw [norm_eq_sqrt_sum_sq w]
  refine ⟨hmem_sqrt, hle_sqrt.trans ((Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ μ) (hcoord i).2 2)).trans_eq ?_)⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (vecPsi2Norm_nonneg w μ)]

/-- Equivalence between `MemVecPsi2 w μ` ($\sup_{\|x\|_2 \le 1} \|\langle w, x \rangle\|_{\psi_2}
< \infty$) and directional $\psi_2$ membership of $\langle w, x \rangle$ for every
$x \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$. -/
theorem memVecPsi2_iff_forall_inner {d : ℕ} {w : Ω → EuclideanSpace ℝ (Fin d)} {μ : Measure Ω}
    (hw : AEStronglyMeasurable w μ) :
    MemVecPsi2 w μ ↔
      ∀ x : EuclideanSpace ℝ (Fin d), MemOrliczPsi 2 (fun ω ↦ @inner ℝ _ _ (w ω) x) μ := by
  refine ⟨fun hmem x ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx; simp only [inner_zero_right, memOrliczPsi_iff]
      exact (eOrliczPsiNorm_zero zero_lt_two μ).trans_ne ENNReal.zero_ne_top
    · set u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
      have hu : ‖u‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hscale : (fun ω ↦ @inner ℝ _ _ (w ω) x) = fun ω ↦ ‖x‖ * @inner ℝ _ _ (w ω) u := by
        ext ω; simp [u, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
      rw [hscale]
      exact (psiOrliczNorm_two_inner_le_vecPsi2Norm hmem hu).1.const_mul zero_lt_two ‖x‖
  · obtain ⟨hmem_sqrt, _⟩ := psiOrliczNorm_two_sqrt_sum_sq_le (X := fun i ω ↦ w ω i)
      (fun i : Fin d ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hw)
      (fun i : Fin d ↦ by
        simpa only [inner_single_one_eq w i] using hall (EuclideanSpace.single i (1 : ℝ)))
    exact (vecPsi2Norm_le_psiOrliczNorm_norm ((norm_eq_sqrt_sum_sq w).symm ▸ hmem_sqrt)).1

private lemma exp_add_exp_le_exp_add_one {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.exp (r * a) + Real.exp (r * b) ≤ Real.exp (r * (a + b)) + 1 := by
  by_cases hab : a + b = 0
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have h1 := convexOn_exp.2 (mem_univ (r * (a + b))) (mem_univ (0 : ℝ))
      (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) (by field_simp [hab_pos.ne'])
    have h2 := convexOn_exp.2 (mem_univ (r * (a + b))) (mem_univ (0 : ℝ))
      (div_nonneg hb hab_pos.le) (div_nonneg ha hab_pos.le) (by field_simp [hab_pos.ne']; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h1 h2
    have h1' : Real.exp (r * a) ≤ a / (a + b) * Real.exp (r * (a + b)) + b / (a + b) := by
      simpa only [show a / (a + b) * (r * (a + b)) = r * a by field_simp [hab_pos.ne']] using h1
    have h2' : Real.exp (r * b) ≤ b / (a + b) * Real.exp (r * (a + b)) + a / (a + b) := by
      simpa only [show b / (a + b) * (r * (a + b)) = r * b by field_simp [hab_pos.ne']] using h2
    have hsum : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
    linear_combination h1' + h2' + (Real.exp (r * (a + b)) + 1) * hsum

/-- Rademacher witness in dimension $d = 2$ on $\Omega = \mathrm{Bool} \times \mathrm{Bool}$ under
the uniform probability measure: the vector $w(b_1, b_2) = (\pm 1, \pm 1)$ satisfies
`vecPsi2Norm w μ = √(2 / log 3)` while `psiOrliczNorm 2 (fun ω ↦ ‖w ω‖) μ = √(2 / log 2)`, so
`vecPsi2Norm w μ < psiOrliczNorm 2 (fun ω ↦ ‖w ω‖) μ`. -/
theorem exists_fin_two_vecPsi2Norm_lt_psiOrliczNorm_norm :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (w : Bool × Bool → EuclideanSpace ℝ (Fin 2)),
      (∀ b : Bool × Bool, μ {b} = 1 / 4) ∧
      (∀ b : Bool × Bool, w b 0 = (if b.1 then 1 else -1) ∧ w b 1 = (if b.2 then 1 else -1)) ∧
      Measurable w ∧ MemVecPsi2 w μ ∧ vecPsi2Norm w μ = Real.sqrt (2 / Real.log 3) ∧
      psiOrliczNorm 2 (fun ω ↦ ‖w ω‖) μ = Real.sqrt (2 / Real.log 2) ∧
      vecPsi2Norm w μ < psiOrliczNorm 2 (fun ω ↦ ‖w ω‖) μ := by
  let μ0 : Measure (Bool × Bool) := Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false)
  let μ : Measure (Bool × Bool) := (1 / 4 : ℝ≥0∞) • μ0
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hμ_single : ∀ b : Bool × Bool, μ {b} = 1 / 4 := fun ⟨b1, b2⟩ ↦ by
    cases b1 <;> cases b2 <;>
      simp [μ, μ0, smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, μ0, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul]
    rw [h14, show (1 + 1 + 1 + 1 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num⟩
  let w : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
    WithLp.toLp 2 ![if b.1 then (1 : ℝ) else -1, if b.2 then (1 : ℝ) else -1]
  have hw_norm : (fun ω ↦ ‖w ω‖) = fun _ ↦ Real.sqrt 2 := by
    ext ⟨b1, b2⟩; rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]; cases b1 <;> cases b2 <;> norm_num [w]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hnorm_psi2 : psiOrliczNorm 2 (fun ω ↦ ‖w ω‖) μ = Real.sqrt (2 / Real.log 2) := by
    rw [hw_norm, psiOrliczNorm_const zero_lt_two (Real.sqrt 2) μ,
      abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_eq_rpow, ← Real.sqrt_div zero_le_two]
  have hint_formula (f : (Bool × Bool) → ℝ) : Integrable f μ ∧
      ∫ b, f b ∂μ = (1 / 4 : ℝ) * (f (true, true) + f (true, false) +
        f (false, true) + f (false, false)) := by
    refine ⟨Integrable.of_finite, ?_⟩
    have hfd (p : Bool × Bool) : Integrable f (Measure.dirac p) := integrable_dirac (by simp)
    dsimp only [μ, μ0]
    rw [integral_smul_measure, h14, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      smul_eq_mul,
      integral_add_measure (((hfd _).add_measure (hfd _)).add_measure (hfd _)) (hfd _),
      integral_add_measure ((hfd _).add_measure (hfd _)) (hfd _),
      integral_add_measure (hfd _) (hfd _)]; simp only [integral_dirac]
  set c₀ : ℝ := Real.sqrt (2 / Real.log 3)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (div_pos zero_lt_two hlog3)
  have hc₀_sq : c₀ ^ 2 = 2 / Real.log 3 := Real.sq_sqrt (div_pos zero_lt_two hlog3).le
  have hmem_vec : MemVecPsi2 w μ := (vecPsi2Norm_le_psiOrliczNorm_norm (hw_norm ▸ by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_two]; exact ENNReal.ofReal_ne_top)).1
  have hinner_val (x : EuclideanSpace ℝ (Fin 2)) (b : Bool × Bool) :
      @inner ℝ _ _ (w b) x =
        (if b.1 then (1 : ℝ) else -1) * x 0 + (if b.2 then (1 : ℝ) else -1) * x 1 := by
    rcases b with ⟨b1, b2⟩; rw [PiLp.inner_apply, Fin.sum_univ_two]
    cases b1 <;> cases b2 <;> simp [w, RCLike.inner_apply, mul_comm]
  have hvec_le : vecPsi2Norm w μ ≤ c₀ := by
    rw [vecPsi2Norm_def]; refine ENNReal.toReal_le_of_le_ofReal hc₀_pos.le ?_
    rw [eVecPsi2Norm_def]; refine iSup₂_le fun x hx ↦ ?_
    have hx_sq : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (norm_nonneg x) hx 2
      rwa [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    obtain ⟨hint_x, hval_x⟩ := hint_formula fun b ↦ Real.exp ((@inner ℝ _ _ (w b) x) ^ 2 / c₀ ^ 2)
    have hle2 : ∫ b, Real.exp ((@inner ℝ _ _ (w b) x) ^ 2 / c₀ ^ 2) ∂μ ≤ 2 := by
      rw [hval_x]; simp only [hinner_val x, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      rw [show (-x 0 + -x 1) ^ 2 = (x 0 + x 1) ^ 2 by ring,
        show (-x 0 + x 1) ^ 2 = (x 0 - x 1) ^ 2 by ring,
        show (x 0 + -x 1) ^ 2 = (x 0 - x 1) ^ 2 by ring]
      have hconv := exp_add_exp_le_exp_add_one (a := (x 0 + x 1) ^ 2) (b := (x 0 - x 1) ^ 2)
        (r := 1 / c₀ ^ 2) (sq_nonneg _) (sq_nonneg _)
      simp only [one_div_mul_eq_div] at hconv
      have hexp_ab : Real.exp (((x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2) / c₀ ^ 2) ≤ 3 := by
        rw [hc₀_sq]; refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by norm_num))
        rw [div_div_eq_mul_div, div_le_iff₀ zero_lt_two]; nlinarith
      linarith
    obtain ⟨hmem_x, hpsi_x⟩ := (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two
      (measurable_of_finite _).aestronglyMeasurable hc₀_pos).mpr ⟨hint_x, hle2⟩
    rw [← ENNReal.ofReal_toReal hmem_x, ← psiOrliczNorm_def]
    exact ENNReal.ofReal_le_ofReal hpsi_x
  have hc₀_le : c₀ ≤ vecPsi2Norm w μ := by
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    have hxStar_norm : ‖xStar‖ ≤ 1 := by
      refine le_of_sq_le_sq ?_ zero_le_one
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [xStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    obtain ⟨hmem_xs, hle_xs⟩ := psiOrliczNorm_two_inner_le_vecPsi2Norm hmem_vec hxStar_norm
    refine le_trans ?_ hle_xs; by_contra! hlt
    have hnn := psiOrliczNorm_nonneg 2 (fun ω ↦ @inner ℝ _ _ (w ω) xStar) μ
    set d : ℝ := (psiOrliczNorm 2 (fun ω ↦ @inner ℝ _ _ (w ω) xStar) μ + c₀) / 2
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hd_lt : d < c₀ := by dsimp [d]; linarith
    obtain ⟨_, hd_int_le⟩ := (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two
      (measurable_of_finite _).aestronglyMeasurable hd_pos).mp ⟨hmem_xs, by dsimp [d]; linarith⟩
    rw [(hint_formula _).2] at hd_int_le
    simp only [hinner_val xStar, xStar, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_neg_cancel,
      neg_add_cancel, zero_pow two_ne_zero, zero_div, Real.exp_zero] at hd_int_le
    have h2sq : (1 / Real.sqrt 2 + 1 / Real.sqrt 2) ^ 2 = 2 := by
      rw [show (1 : ℝ) / Real.sqrt 2 + 1 / Real.sqrt 2 = 2 / Real.sqrt 2 by ring, div_pow,
        Real.sq_sqrt zero_le_two]; norm_num
    rw [show (-(1 / Real.sqrt 2) + -(1 / Real.sqrt 2)) ^ 2 =
      (1 / Real.sqrt 2 + 1 / Real.sqrt 2) ^ 2 by ring, h2sq] at hd_int_le
    have hlog_le : 2 / d ^ 2 ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith)
    have hc0_le_d2 : c₀ ^ 2 ≤ d ^ 2 := by
      rw [hc₀_sq, div_le_iff₀ hlog3]; linarith [(div_le_iff₀ (pow_pos hd_pos 2)).mp hlog_le]
    linarith [(sq_lt_sq₀ hd_pos.le hc₀_pos.le).mpr hd_lt]
  have hvec_eq : vecPsi2Norm w μ = c₀ := le_antisymm hvec_le hc₀_le
  exact ⟨μ, hμ_prob, w, hμ_single, fun _ ↦ ⟨rfl, rfl⟩, measurable_of_finite w, hmem_vec, hvec_eq,
    hnorm_psi2, hvec_eq.symm ▸ hnorm_psi2.symm ▸ Real.sqrt_lt_sqrt (div_nonneg zero_le_two hlog3.le)
      (div_lt_div_of_pos_left zero_lt_two hlog2 (Real.log_lt_log zero_lt_two (by norm_num)))⟩

end SubGaussianVectors

section ConditionalVector

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- Conditional directional-to-norm sub-Gaussian bridge: for $d \ge 1$ and an
a.e.-strongly-measurable $w : \Omega \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$,
if every unit-ball projection $\langle w, x \rangle$ ($\|x\|_2 \le 1$) satisfies
`HasCondPsi2 (fun ω ↦ inner ℝ (w ω) x) σ m μ`, then $\|w(\cdot)\|_2$ satisfies
`HasCondPsi2 (fun ω ↦ ‖w ω‖) (√d * σ) m μ`. -/
theorem hasCondPsi2_norm_of_forall_inner {d : ℕ} (hd : 1 ≤ d)
    {w : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} {μ : Measure Ω} (hw : AEStronglyMeasurable w μ)
    (hinner : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 →
      HasCondPsi2 (fun ω ↦ @inner ℝ _ _ (w ω) x) σ m μ) :
    HasCondPsi2 (fun ω ↦ ‖w ω‖) (Real.sqrt d * σ) m μ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hcoord (i : Fin d) : HasCondPsi2 (fun ω ↦ w ω i) σ m μ := by
    simpa only [inner_single_one_eq w i] using
      hinner (EuclideanSpace.single i (1 : ℝ)) (norm_single_one_le i)
  have h0 : HasCondPsi2 (fun ω ↦ w ω ⟨0, by omega⟩) σ m μ := hcoord ⟨0, by omega⟩
  have hpt (ω : Ω) : Real.exp (‖w ω‖ ^ 2 / (Real.sqrt d * σ) ^ 2) ≤
      ∑ i : Fin d, (1 / (d : ℝ)) * Real.exp ((w ω i) ^ 2 / σ ^ 2) := by
    have harg : ‖w ω‖ ^ 2 / (Real.sqrt d * σ) ^ 2 =
        ∑ i : Fin d, (1 / (d : ℝ)) * ((w ω i) ^ 2 / σ ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hd_pos.le]
      simp_rw [← Finset.mul_sum, ← Finset.sum_div]; field_simp [hd_pos.ne', h0.σ_pos.ne']
    have hsum_w : ∑ _i ∈ (Finset.univ : Finset (Fin d)), (1 / (d : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hd_pos.ne']
    rw [harg]; simpa only [smul_eq_mul] using convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ ↦ 1 / (d : ℝ)) (p := fun i ↦ (w ω i) ^ 2 / σ ^ 2) (fun _ _ ↦ by positivity)
      hsum_w (fun _ _ ↦ mem_univ _)
  have hdom_int : Integrable
      (fun ω ↦ ∑ i : Fin d, (1 / (d : ℝ)) * Real.exp ((w ω i) ^ 2 / σ ^ 2)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (hcoord i).integrable_exp_sq.const_mul (1 / (d : ℝ))
  have hexp_int : Integrable (fun ω ↦ Real.exp (‖w ω‖ ^ 2 / (Real.sqrt d * σ) ^ 2)) μ :=
    hdom_int.mono' ((Real.continuous_exp.comp
      ((continuous_pow 2).div_const ((Real.sqrt d * σ) ^ 2))).comp_aestronglyMeasurable hw.norm)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
  refine ⟨h0.hm, mul_pos (Real.sqrt_pos.mpr hd_pos) h0.σ_pos, hw.norm, hexp_int, ?_⟩
  have hfn_sum : (fun ω ↦ ∑ i : Fin d, (1 / (d : ℝ)) * Real.exp ((w ω i) ^ 2 / σ ^ 2)) =
      ∑ i : Fin d, fun ω ↦ (1 / (d : ℝ)) * Real.exp ((w ω i) ^ 2 / σ ^ 2) := by ext ω; simp
  have hce_sum : μ[fun ω ↦ ∑ i : Fin d, (1 / (d : ℝ)) * Real.exp ((w ω i) ^ 2 / σ ^ 2) | m] =ᵐ[μ]
      ∑ i : Fin d, μ[fun ω ↦ (1 / (d : ℝ)) * Real.exp ((w ω i) ^ 2 / σ ^ 2) | m] :=
    hfn_sum ▸ condExp_finsetSum
      (fun i _ ↦ (hcoord i).integrable_exp_sq.const_mul (1 / (d : ℝ))) m
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ᵐ ω ∂μ,
      μ[fun x ↦ (1 / (d : ℝ)) * Real.exp ((w x i) ^ 2 / σ ^ 2) | m] ω ≤ (1 / (d : ℝ)) * 2 :=
    fun i _ ↦ by
      have hsm : μ[fun x ↦ (1 / (d : ℝ)) * Real.exp ((w x i) ^ 2 / σ ^ 2) | m] =ᵐ[μ]
          fun x ↦ (1 / (d : ℝ)) * μ[fun y ↦ Real.exp ((w y i) ^ 2 / σ ^ 2) | m] x :=
        condExp_smul (μ := μ) (1 / (d : ℝ)) (fun x ↦ Real.exp ((w x i) ^ 2 / σ ^ 2)) m
      filter_upwards [hsm, (hcoord i).condExp_exp_sq_le] with ω hsmω h2
      exact hsmω.le.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [← eventually_all_finset Finset.univ] at hall
  filter_upwards [condExp_mono (m := m) hexp_int hdom_int (ae_of_all _ hpt), hce_sum,
    hall] with ω hm1 hsum hle_i
  rw [Finset.sum_apply] at hsum
  refine (hm1.trans_eq hsum).trans ((Finset.sum_le_sum hle_i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel hd_pos.ne', one_mul]

end ConditionalVector

end Papers.arxiv_2505_11688

end
