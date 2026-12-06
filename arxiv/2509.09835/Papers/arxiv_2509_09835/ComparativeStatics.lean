module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Gwee, Mihail Zervos, "A
   Risk-Sensitive Ergodic Singular Stochastic Control Problem", arXiv:2509.09835v1,
   https://arxiv.org/abs/2509.09835v1, DOI: https://doi.org/10.1137/24m166557x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_09835.Formulation
public import Papers.arxiv_2509_09835.HJBExistence
public import Papers.arxiv_2509_09835.HJBSolution
public import Papers.arxiv_2509_09835.SturmLiouville

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Papers.arxiv_2509_09835.Examples

/-!
# Continuity and Comparative Statics in the Risk-Sensitivity Parameter (Lemma 5)

Lean 4 formalization of the continuity of $(\alpha_\star, \beta_\star, \lambda_\star)$ on
$(0, \infty)$ (used in the verification proof of Theorem 4) and Lemma 5 of Gwee and Zervos,
*A Risk-Sensitive Ergodic Singular Stochastic Control Problem* (`arXiv:2509.09835v1`), together
with formal disproofs and sharp repairs for the two mathematical discrepancies in Lemma 5(I)–(II),
under standard Lean axioms.

## Main declarations

- `continuousOn_alphaStar`, `continuousOn_betaStar`, `continuousOn_lambdaStar`: continuity of
  the optimal free boundaries and optimal risk-sensitive rate on $(0, \infty)$ under
  `Assumption1` and `Assumption2` alone.
- `hasDerivAt_lambdaStar`, `deriv_lambdaStar_eq`, `deriv_lambdaStar_pos`,
  `strictMonoOn_lambdaStar`: envelope-theorem derivative identity
  $\lambda_\star'(\theta) = \uplambda_\theta(\alpha_\star(\theta), \beta_\star(\theta), \theta)
  > 0$ and strict monotonicity of $\lambda_\star$ on $(0, \infty)$ (first part of Lemma 5(I)).
- `deriv_lambdaStar_lt_bound`, `exists_deriv_lambdaStar_lt_bound`,
  `not_tendsto_deriv_lambdaStar_atTop`, `example3_deriv_lambdaStar_lt_half`: uniform upper
  bound $\lambda_\star'(\theta) < \frac{1}{2} C K^2$ for all $\theta > 0$, universal disproof of
  $\lim_{\theta \downarrow 0} \lambda_\star'(\theta) = \infty$, and concrete Example 3
  counterexample with $0 < \lambda_\star'(\theta) < \frac{1}{2}$.
- `deriv_lambdaStar_lt_const_bound`, `lambdaStar_sub_half_sq_strictAnti`,
  `strictMonoOn_alphaStar_of_const`, `strictAntiOn_betaStar_of_const`,
  `hasDerivAt_alphaStar_of_const`, `deriv_alphaStar_pos_of_const`,
  `hasDerivAt_betaStar_of_const`, `deriv_betaStar_neg_of_const`,
  `mul_deriv_alphaStar_eq_mul_deriv_betaStar_of_const`,
  `example3_lemma3_II_counterexample`: sharp bound
  $\lambda_\star'(\theta) < \frac{1}{2} \sigma_0^2 K^2$ for constant $\sigma = \sigma_0$ and
  $k_+ = k_- = K$, reversed free-boundary monotonicity ($\alpha_\star$ strictly increasing,
  $\beta_\star$ strictly decreasing) and derivative signs ($\alpha_\star'(\theta) > 0$,
  $\beta_\star'(\theta) < 0$), coupled derivative identity, and concrete Example 3
  counterexample to the paper's reversed inequalities $\alpha_\star'(\theta) < 0$ and
  $\beta_\star'(\theta) > 0$.

## Source correspondence

- `GweeZervos.tex` (`arXiv:2509.09835v1`), Section 4:
  - Continuity of $\lambda_\star$ in the proof of Theorem 4: `continuousOn_alphaStar`,
    `continuousOn_betaStar`, `continuousOn_lambdaStar`.
  - Lemma 5(I): `hasDerivAt_lambdaStar`, `deriv_lambdaStar_pos`, `strictMonoOn_lambdaStar`,
    `deriv_lambdaStar_lt_bound`, `not_tendsto_deriv_lambdaStar_atTop`,
    `example3_deriv_lambdaStar_lt_half`.
  - Lemma 5(II): `deriv_lambdaStar_lt_const_bound`, `lambdaStar_sub_half_sq_strictAnti`,
    `strictMonoOn_alphaStar_of_const`, `strictAntiOn_betaStar_of_const`,
    `hasDerivAt_alphaStar_of_const`, `deriv_alphaStar_pos_of_const`,
    `hasDerivAt_betaStar_of_const`, `deriv_betaStar_neg_of_const`,
    `mul_deriv_alphaStar_eq_mul_deriv_betaStar_of_const`,
    `example3_lemma3_II_counterexample`.

## Formalization Notes

- In Lemma 5(I), the paper claims $\lim_{\theta \downarrow 0} \lambda_\star'(\theta) = \infty$.
  Because $\phi'(y) = \theta w'(y) \phi(y)$ and $|w'(y)| < K$ on $[\alpha_\star, \beta_\star]$,
  normalization of $\phi$ yields $\lambda_\star'(\theta) < \frac{1}{2} C K^2$ for all
  $\theta > 0$ (`deriv_lambdaStar_lt_bound`, `not_tendsto_deriv_lambdaStar_atTop`,
  `example3_deriv_lambdaStar_lt_half`).
- In Lemma 5(II), for constant $\sigma = \sigma_0$ and $k_+ = k_- = K > 0$, the paper claims
  $\alpha_\star'(\theta) < 0$ and $\beta_\star'(\theta) > 0$. Because
  $\lambda_\star'(\theta) < \frac{1}{2}\sigma_0^2 K^2$ (`deriv_lambdaStar_lt_const_bound`), the
  true signs are reversed: $\alpha_\star$ is strictly increasing with $\alpha_\star'(\theta) > 0$
  and $\beta_\star$ is strictly decreasing with $\beta_\star'(\theta) < 0$
  (`strictMonoOn_alphaStar_of_const`, `strictAntiOn_betaStar_of_const`,
  `deriv_alphaStar_pos_of_const`, `deriv_betaStar_neg_of_const`,
  `example3_lemma3_II_counterexample`).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

namespace Papers.arxiv_2509_09835

/-! ### 1. Uniform A Priori Bounds and Continuity of `alphaStar`, `betaStar`, `lambdaStar` -/

section Continuity

private lemma HMinus_mono_theta {b σ h kPos : ℝ → ℝ} (x : ℝ) {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂) :
    HMinus b σ h kPos x θ₁ ≤ HMinus b σ h kPos x θ₂ := by
  simp only [HMinus_apply]
  have hsub : 0 ≤ θ₂ - θ₁ := sub_nonneg.mpr hle
  have hnn : 0 ≤ (1 / 2) * (θ₂ - θ₁) * σ x ^ 2 * kPos x ^ 2 := by positivity
  linarith

private lemma HPlus_mono_theta {b σ h kNeg : ℝ → ℝ} (x : ℝ) {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂) :
    HPlus b σ h kNeg x θ₁ ≤ HPlus b σ h kNeg x θ₂ := by
  simp only [HPlus_apply]
  have hsub : 0 ≤ θ₂ - θ₁ := sub_nonneg.mpr hle
  have hnn : 0 ≤ (1 / 2) * (θ₂ - θ₁) * σ x ^ 2 * kNeg x ^ 2 := by positivity
  linarith

private lemma uniform_bounds_on_Icc {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) :
    ∃ L₀ R₀ δ₀ : ℝ, 0 < δ₀ ∧ ∀ θ ∈ Icc a₀ b₀,
      L₀ ≤ alphaStar b σ h kPos kNeg θ ∧
        betaStar b σ h kPos kNeg θ ≤ R₀ ∧
        δ₀ ≤ betaStar b σ h kPos kNeg θ - alphaStar b σ h kPos kNeg θ := by
  have hf_cont : ContinuousOn (fun θ ↦ slEigenvalue b σ h kPos kNeg (-1) 1 θ) (Icc a₀ b₀) :=
    (h2.slEigenvalue_continuousOn h1).comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun θ hθ ↦ ⟨by norm_num, ha₀.trans_le hθ.1⟩
  obtain ⟨θm, _, hθm⟩ := isCompact_Icc.exists_isMaxOn ⟨a₀, left_mem_Icc.2 hab₀⟩ hf_cont
  let Λ₀ : ℝ := max 1 (slEigenvalue b σ h kPos kNeg (-1) 1 θm)
  have hΛ₀_pos : 0 < Λ₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlam_le : ∀ θ ∈ Icc a₀ b₀, lambdaStar b σ h kPos kNeg θ ≤ Λ₀ := fun θ hθ ↦
    (lambdaStar_le_slEigenvalue h1 h2 (by norm_num) (ha₀.trans_le hθ.1)).trans
      ((hθm hθ).trans (le_max_right _ _))
  obtain ⟨L₀, hL₀⟩ := eventually_atBot.1
    ((h2.tendsto_HMinus_atBot ha₀).eventually (eventually_ge_atTop (Λ₀ + 1)))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    ((h2.tendsto_HPlus_atTop ha₀).eventually (eventually_ge_atTop (Λ₀ + 1)))
  have hα_ge : ∀ θ ∈ Icc a₀ b₀, L₀ ≤ alphaStar b σ h kPos kNeg θ := fun θ hθ ↦ by
    by_contra! hlt
    have h1' : Λ₀ + 1 ≤ HMinus b σ h kPos (alphaStar b σ h kPos kNeg θ) a₀ :=
      hL₀ (alphaStar b σ h kPos kNeg θ) hlt.le
    have h2' := HMinus_mono_theta (b := b) (σ := σ) (h := h) (kPos := kPos)
      (alphaStar b σ h kPos kNeg θ) hθ.1
    have h3' := lambdaStar_eq_HMinus h1 h2 (ha₀.trans_le hθ.1)
    have h4' := hlam_le θ hθ
    linarith
  have hβ_le : ∀ θ ∈ Icc a₀ b₀, betaStar b σ h kPos kNeg θ ≤ R₀ := fun θ hθ ↦ by
    by_contra! hgt
    have h1' : Λ₀ + 1 ≤ HPlus b σ h kNeg (betaStar b σ h kPos kNeg θ) a₀ :=
      hR₀ (betaStar b σ h kPos kNeg θ) hgt.le
    have h2' := HPlus_mono_theta (b := b) (σ := σ) (h := h) (kNeg := kNeg)
      (betaStar b σ h kPos kNeg θ) hθ.1
    have h3' := lambdaStar_eq_HPlus h1 h2 (ha₀.trans_le hθ.1)
    have h4' := hlam_le θ hθ
    linarith
  have hLR : L₀ ≤ R₀ :=
    (hα_ge a₀ (left_mem_Icc.2 hab₀)).trans
      ((alphaStar_lt_betaStar h1 h2 ha₀).le.trans (hβ_le a₀ (left_mem_Icc.2 hab₀)))
  have hne : (Icc L₀ R₀).Nonempty := ⟨L₀, left_mem_Icc.2 hLR⟩
  obtain ⟨xq, _, hq_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_scaleDensity h1).continuousOn
  obtain ⟨xkp, _, hkp_min⟩ :=
    isCompact_Icc.exists_isMinOn hne h2.continuous_kPos.continuousOn
  obtain ⟨xkn, _, hkn_min⟩ :=
    isCompact_Icc.exists_isMinOn hne h2.continuous_kNeg.continuousOn
  obtain ⟨xw, _, hw_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_slWeightDeriv h1).continuousOn
  let qMin := scaleDensity b σ xq
  let kpMin := kPos xkp
  let knMin := kNeg xkn
  let wMax := slWeightDeriv b σ xw
  have hqMin : 0 < qMin := scaleDensity_pos b σ xq
  have hkpMin : 0 < kpMin := h2.kPos_pos xkp
  have hknMin : 0 < knMin := h2.kNeg_pos xkn
  have hwMax : 0 < wMax := by
    rw [show wMax = 2 * scaleDensity b σ xw / σ xw ^ 2 from slWeightDeriv_apply b σ xw]
    exact div_pos (mul_pos two_pos (scaleDensity_pos b σ xw)) (h1.sq_diff_pos xw)
  have hb₀_pos : 0 < b₀ := ha₀.trans_le hab₀
  let δ₀ : ℝ := a₀ * qMin * (kpMin + knMin) / (Λ₀ * (b₀ * wMax))
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨L₀, R₀, δ₀, hδ₀, fun θ hθ ↦ ⟨hα_ge θ hθ, hβ_le θ hθ, ?_⟩⟩
  have hθ_pos : 0 < θ := ha₀.trans_le hθ.1
  let α := alphaStar b σ h kPos kNeg θ
  let β := betaStar b σ h kPos kNeg θ
  have hab : α < β := alphaStar_lt_betaStar h1 h2 hθ_pos
  have hα_mem : α ∈ Icc L₀ R₀ := ⟨hα_ge θ hθ, hab.le.trans (hβ_le θ hθ)⟩
  have hβ_mem : β ∈ Icc L₀ R₀ := ⟨(hα_ge θ hθ).trans hab.le, hβ_le θ hθ⟩
  have hw_le : ∀ x ∈ Icc α β, slWeight b σ θ x ≤ b₀ * wMax := fun x hx ↦ by
    have hx_mem : x ∈ Icc L₀ R₀ := ⟨hα_mem.1.trans hx.1, hx.2.trans hβ_mem.2⟩
    have hwd : slWeightDeriv b σ x ≤ wMax := hw_max hx_mem
    have hwd_pos : 0 ≤ slWeightDeriv b σ x := by
      rw [slWeightDeriv_apply]
      exact div_nonneg (mul_nonneg two_pos.le (scaleDensity_pos b σ x).le) (sq_nonneg _)
    have heq : slWeight b σ θ x = θ * slWeightDeriv b σ x := by
      rw [slWeight_apply, slWeightDeriv_apply]; ring
    rw [heq]
    exact mul_le_mul hθ.2 hwd hwd_pos hb₀_pos.le
  have hshort := short_interval_le_slEigenvalue h1 h2 hab hθ_pos hw_le
  rw [← lambdaStar_apply] at hshort
  have hnum_ge : a₀ * qMin * (kpMin + knMin) ≤
      slKappaLeft b σ kPos θ α + slKappaRight b σ kNeg θ β := by
    rw [slKappaLeft_apply, slKappaRight_apply]
    have hL : a₀ * qMin * kpMin ≤ θ * scaleDensity b σ α * kPos α :=
      mul_le_mul (mul_le_mul hθ.1 (hq_min hα_mem) hqMin.le hθ_pos.le)
        (hkp_min hα_mem) hkpMin.le (mul_nonneg hθ_pos.le (scaleDensity_pos b σ α).le)
    have hR : a₀ * qMin * knMin ≤ θ * scaleDensity b σ β * kNeg β :=
      mul_le_mul (mul_le_mul hθ.1 (hq_min hβ_mem) hqMin.le hθ_pos.le)
        (hkn_min hβ_mem) hknMin.le (mul_nonneg hθ_pos.le (scaleDensity_pos b σ β).le)
    linarith
  have hden_pos : 0 < (β - α) * (b₀ * wMax) := mul_pos (sub_pos.mpr hab) (mul_pos hb₀_pos hwMax)
  have hfrac : a₀ * qMin * (kpMin + knMin) / ((β - α) * (b₀ * wMax)) ≤ Λ₀ :=
    ((div_le_div_of_nonneg_right hnum_ge hden_pos.le).trans hshort).trans (hlam_le θ hθ)
  have hmul : a₀ * qMin * (kpMin + knMin) ≤ Λ₀ * ((β - α) * (b₀ * wMax)) :=
    (div_le_iff₀ hden_pos).mp hfrac
  rw [show δ₀ = a₀ * qMin * (kpMin + knMin) / (Λ₀ * (b₀ * wMax)) from rfl,
    div_le_iff₀ (mul_pos hΛ₀_pos (mul_pos hb₀_pos hwMax))]
  linarith

private lemma eq_alphaStar_betaStar_of_tendsto_seq {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {u : ℕ → ℝ} {θ₀ aL bL : ℝ} (hθ₀ : 0 < θ₀) (hu_pos : ∀ n, 0 < u n)
    (hu : Tendsto u atTop (𝓝 θ₀))
    (hα : Tendsto (fun n ↦ alphaStar b σ h kPos kNeg (u n)) atTop (𝓝 aL))
    (hβ : Tendsto (fun n ↦ betaStar b σ h kPos kNeg (u n)) atTop (𝓝 bL))
    (hαβ : aL < bL) :
    aL = alphaStar b σ h kPos kNeg θ₀ ∧ bL = betaStar b σ h kPos kNeg θ₀ := by
  have hU : IsOpen {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ 0 < q.2.2} :=
    (isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  have hlim_lam : Tendsto (fun n ↦ lambdaStar b σ h kPos kNeg (u n)) atTop
      (𝓝 (slEigenvalue b σ h kPos kNeg aL bL θ₀)) := by
    have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ slEigenvalue b σ h kPos kNeg q.1 q.2.1 q.2.2)
        (aL, bL, θ₀) :=
      (h2.slEigenvalue_continuousOn h1).continuousAt (hU.mem_nhds ⟨hαβ, hθ₀⟩)
    simpa only [Function.comp_def, lambdaStar_apply] using
      hc.tendsto.comp (hα.prodMk_nhds (hβ.prodMk_nhds hu))
  have hlim_Hm : Tendsto (fun n ↦ HMinus b σ h kPos (alphaStar b σ h kPos kNeg (u n)) (u n))
      atTop (𝓝 (HMinus b σ h kPos aL θ₀)) :=
    ((h2.contDiff_HMinus h1).continuous.tendsto (aL, θ₀)).comp (hα.prodMk_nhds hu)
  have hlim_Hp : Tendsto (fun n ↦ HPlus b σ h kNeg (betaStar b σ h kPos kNeg (u n)) (u n))
      atTop (𝓝 (HPlus b σ h kNeg bL θ₀)) :=
    ((h2.contDiff_HPlus h1).continuous.tendsto (bL, θ₀)).comp (hβ.prodMk_nhds hu)
  have heq_Hm : slEigenvalue b σ h kPos kNeg aL bL θ₀ = HMinus b σ h kPos aL θ₀ :=
    tendsto_nhds_unique hlim_lam
      (hlim_Hm.congr fun n ↦ (lambdaStar_eq_HMinus h1 h2 (hu_pos n)).symm)
  have heq_Hp : slEigenvalue b σ h kPos kNeg aL bL θ₀ = HPlus b σ h kNeg bL θ₀ :=
    tendsto_nhds_unique hlim_lam
      (hlim_Hp.congr fun n ↦ (lambdaStar_eq_HPlus h1 h2 (hu_pos n)).symm)
  have hlam_pos : 0 < slEigenvalue b σ h kPos kNeg aL bL θ₀ :=
    slEigenvalue_pos h1 h2 hαβ hθ₀
  have hHm_le : ∀ z < aL, HMinus b σ h kPos aL θ₀ ≤ HMinus b σ h kPos z θ₀ := fun z hz ↦ by
    have hlim_z : Tendsto (fun n ↦ HMinus b σ h kPos z (u n)) atTop
        (𝓝 (HMinus b σ h kPos z θ₀)) :=
      ((h2.contDiff_HMinus h1).continuous.tendsto (z, θ₀)).comp (tendsto_const_nhds.prodMk_nhds hu)
    refine le_of_tendsto_of_tendsto hlim_Hm hlim_z ?_
    filter_upwards [hα.eventually (eventually_gt_nhds hz)] with n hzn
    have hαm := alphaStar_lt_alphaMinus h1 h2 (hu_pos n)
    exact ((isHMinusSplit_alpha h2 (hu_pos n)).strictAntiOn_Iic
      (h2.continuous_HMinus_fst h1 (u n))).antitoneOn
      (hzn.le.trans hαm.le) hαm.le hzn.le
  have hHp_le : ∀ z > bL, HPlus b σ h kNeg bL θ₀ ≤ HPlus b σ h kNeg z θ₀ := fun z hz ↦ by
    have hlim_z : Tendsto (fun n ↦ HPlus b σ h kNeg z (u n)) atTop
        (𝓝 (HPlus b σ h kNeg z θ₀)) :=
      ((h2.contDiff_HPlus h1).continuous.tendsto (z, θ₀)).comp (tendsto_const_nhds.prodMk_nhds hu)
    refine le_of_tendsto_of_tendsto hlim_Hp hlim_z ?_
    filter_upwards [hβ.eventually (eventually_lt_nhds hz)] with n hzn
    have hβp := betaPlus_lt_betaStar h1 h2 (hu_pos n)
    exact ((isHPlusSplit_beta h2 (hu_pos n)).strictMonoOn_Ici
      (h2.continuous_HPlus_fst h1 (u n))).monotoneOn
      hβp.le (hβp.le.trans hzn.le) hzn.le
  have hα_lt : aL < alphaMinus b σ h kPos θ₀ := by
    by_contra! hle
    have hsp := isHMinusSplit_alpha h2 hθ₀
    have hc := h2.continuous_HMinus_fst h1 θ₀
    rcases eq_or_lt_of_le hle with heq | hgt
    · have hlt := HMinus_lt_slEigenvalue_of_eq_alphaMinus h1 h2 heq.symm hαβ hθ₀
      linarith
    · rcases lt_or_ge (alphaPlus b σ h kPos θ₀) aL with hgt_ap | hle_ap
      · let z : ℝ := (alphaPlus b σ h kPos θ₀ + aL) / 2
        have hlt_z : alphaPlus b σ h kPos θ₀ < z := by dsimp [z]; linarith
        have hz_lt : z < aL := by dsimp [z]; linarith
        have hinc : HMinus b σ h kPos z θ₀ < HMinus b σ h kPos aL θ₀ :=
          hsp.strictMonoOn_Ici hc hlt_z.le hgt_ap.le hz_lt
        linarith [hHm_le z hz_lt]
      · rcases eq_or_lt_of_le hle_ap with heq_ap | hlt_ap
        · have h0 := (hsp.eq_zero_of_lt hc (heq_ap ▸ hgt)).2
          rw [← heq_ap] at h0
          linarith
        · have hneg : HMinus b σ h kPos aL θ₀ < 0 :=
            ((isHMinusSplit_iff _ _ _ _ _ _ _).mp hsp).2.2.2.1 aL ⟨hgt, hlt_ap⟩
          linarith
  have hβ_gt : betaPlus b σ h kNeg θ₀ < bL := by
    by_contra! hle
    have hsp := isHPlusSplit_beta h2 hθ₀
    have hc := h2.continuous_HPlus_fst h1 θ₀
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hlt' := HPlus_lt_slEigenvalue_of_eq_betaPlus h1 h2 heq hαβ hθ₀
      linarith
    · rcases lt_or_ge bL (betaMinus b σ h kNeg θ₀) with hlt_bm | hge_bm
      · let z : ℝ := (bL + betaMinus b σ h kNeg θ₀) / 2
        have hβ_lt_z : bL < z := by dsimp [z]; linarith
        have hz_lt_bm : z < betaMinus b σ h kNeg θ₀ := by dsimp [z]; linarith
        have hdec : HPlus b σ h kNeg z θ₀ < HPlus b σ h kNeg bL θ₀ :=
          hsp.strictAntiOn_Iic hc hlt_bm.le hz_lt_bm.le hβ_lt_z
        linarith [hHp_le z hβ_lt_z]
      · rcases eq_or_lt_of_le hge_bm with heq_bm | hgt_bm
        · have h0 := (hsp.eq_zero_of_lt hc (heq_bm ▸ hlt)).1
          rw [heq_bm] at h0
          linarith
        · have hneg : HPlus b σ h kNeg bL θ₀ < 0 :=
            ((isHPlusSplit_iff _ _ _ _ _ _ _).mp hsp).2.2.2.1 bL ⟨hgt_bm, hlt⟩
          linarith
  exact eq_alphaStar_betaStar_of_isHJBFixedPointPair h1 h2 hθ₀
    ((isHJBFixedPointPair_iff _ _ _ _ _ _ _ _).mpr ⟨hα_lt, hβ_gt, hαβ, heq_Hm, heq_Hp⟩)

private lemma continuousOn_alphaStar_betaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) :
    ContinuousOn (fun θ ↦ (alphaStar b σ h kPos kNeg θ, betaStar b σ h kPos kNeg θ)) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro seq a hseq
  have hθ₀ : 0 < a.1 := a.2
  have hseq_val : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 a.1) :=
    (continuous_subtype_val.tendsto a).comp hseq
  refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  have hsub_val : Tendsto (fun k ↦ (seq (ψ k)).1) atTop (𝓝 a.1) := hseq_val.comp hψ
  have hmem : ∀ᶠ k in atTop, (seq (ψ k)).1 ∈ Icc (a.1 / 2) (2 * a.1) :=
    hsub_val.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmem
  obtain ⟨L₀, R₀, δ₀, hδ₀, hbd⟩ :=
    uniform_bounds_on_Icc h1 h2 (half_pos hθ₀) (by linarith : a.1 / 2 ≤ 2 * a.1)
  let u : ℕ → ℝ := fun k ↦ (seq (ψ (k + N))).1
  have hu_mem : ∀ k, u k ∈ Icc (a.1 / 2) (2 * a.1) := fun k ↦ hN (k + N) (Nat.le_add_left N k)
  have hu_pos : ∀ k, 0 < u k := fun k ↦ (half_pos hθ₀).trans_le (hu_mem k).1
  have hu_tend : Tendsto u atTop (𝓝 a.1) :=
    hsub_val.comp (tendsto_add_atTop_nat N)
  have hpair_mem : ∀ k, (alphaStar b σ h kPos kNeg (u k), betaStar b σ h kPos kNeg (u k)) ∈
      Icc L₀ R₀ ×ˢ Icc L₀ R₀ := fun k ↦ by
    obtain ⟨hαL, hβR, hgap⟩ := hbd (u k) (hu_mem k)
    have hab : alphaStar b σ h kPos kNeg (u k) < betaStar b σ h kPos kNeg (u k) := by linarith
    exact ⟨⟨hαL, hab.le.trans hβR⟩, ⟨hαL.trans hab.le, hβR⟩⟩
  obtain ⟨⟨aL, bL⟩, _, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpair_mem
  have hα_lim : Tendsto (fun k ↦ alphaStar b σ h kPos kNeg (u (φ k))) atTop (𝓝 aL) :=
    (continuous_fst.tendsto _).comp hlim
  have hβ_lim : Tendsto (fun k ↦ betaStar b σ h kPos kNeg (u (φ k))) atTop (𝓝 bL) :=
    (continuous_snd.tendsto _).comp hlim
  have hgap_lim : δ₀ ≤ bL - aL :=
    ge_of_tendsto (hβ_lim.sub hα_lim) (Eventually.of_forall fun k ↦ (hbd (u (φ k)) (hu_mem _)).2.2)
  have hαβ : aL < bL := by linarith
  obtain ⟨rfl, rfl⟩ := eq_alphaStar_betaStar_of_tendsto_seq h1 h2 hθ₀
    (fun k ↦ hu_pos (φ k)) (hu_tend.comp hφ.tendsto_atTop) hα_lim hβ_lim hαβ
  exact ⟨fun k ↦ φ k + N, hlim⟩

/-- Continuity of the lower free boundary $\alpha_\star(\theta)$ on $(0, \infty)$. -/
theorem continuousOn_alphaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) :
    ContinuousOn (alphaStar b σ h kPos kNeg) (Ioi 0) :=
  continuous_fst.comp_continuousOn (continuousOn_alphaStar_betaStar h1 h2)

/-- Continuity of the upper free boundary $\beta_\star(\theta)$ on $(0, \infty)$. -/
theorem continuousOn_betaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) :
    ContinuousOn (betaStar b σ h kPos kNeg) (Ioi 0) :=
  continuous_snd.comp_continuousOn (continuousOn_alphaStar_betaStar h1 h2)

/-- Continuity of the optimal risk-sensitive rate $\lambda_\star(\theta)$ on $(0, \infty)$. -/
theorem continuousOn_lambdaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) :
    ContinuousOn (lambdaStar b σ h kPos kNeg) (Ioi 0) := by
  have heq : lambdaStar b σ h kPos kNeg = fun θ ↦
      slEigenvalue b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ)
        (betaStar b σ h kPos kNeg θ) θ := by
    ext θ; rw [lambdaStar_apply]
  rw [heq]
  exact (h2.slEigenvalue_continuousOn h1).comp
    ((continuousOn_alphaStar h1 h2).prodMk
      ((continuousOn_betaStar h1 h2).prodMk continuousOn_id))
    fun θ hθ ↦ ⟨alphaStar_lt_betaStar h1 h2 hθ, hθ⟩

end Continuity

/-! ### 2. Envelope Theorem, Lemma 5(I), and Disproof -/

section Lemma3I

/-- Envelope-theorem derivative of $\lambda_\star(\theta)$ (first part of Lemma 5(I)):
$\lambda_\star'(\theta) = \uplambda_\theta(\alpha_\star(\theta), \beta_\star(\theta), \theta)$
for all $\theta > 0$. -/
theorem hasDerivAt_lambdaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    let α₀ := alphaStar b σ h kPos kNeg θ₀
    let β₀ := betaStar b σ h kPos kNeg θ₀
    HasDerivAt (lambdaStar b σ h kPos kNeg)
      ((1 / θ₀) * ∫ y in α₀..β₀,
        scaleDensity b σ y * deriv (slEigenfun b σ h kPos kNeg α₀ β₀ θ₀) y ^ 2) θ₀ := by
  intro α₀ β₀
  let F : ℝ × ℝ × ℝ → ℝ := fun q ↦ slEigenvalue b σ h kPos kNeg q.1 q.2.1 q.2.2
  let U : Set (ℝ × ℝ × ℝ) := {q | q.1 < q.2.1 ∧ 0 < q.2.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  have hF_c1 : ContDiffOn ℝ 1 F U := h2.slEigenvalue_contDiffOn h1
  let Dθ : ℝ × ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q (0, 0, 1)
  have hDθ_deriv : ∀ q ∈ U,
      HasDerivAt (fun t ↦ slEigenvalue b σ h kPos kNeg q.1 q.2.1 t) (Dθ q) q.2.2 := fun q hq ↦ by
    have hfd : HasFDerivAt F (fderiv ℝ F q) q :=
      ((hF_c1.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hq)).hasFDerivAt
    have hγ : HasDerivAt (fun t : ℝ ↦ (q.1, q.2.1, t)) (0, 0, 1) q.2.2 :=
      (hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
    exact hfd.comp_hasDerivAt q.2.2 hγ
  have hDθ_cont : ContinuousOn Dθ U := by
    have hfw : ContinuousOn (fderivWithin ℝ F U) U :=
      hF_c1.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl
    have heval : ContinuousOn (fun q ↦ fderivWithin ℝ F U q (0, 0, 1)) U :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hfw
    exact heval.congr fun q hq ↦ by
      dsimp only [Dθ]; rw [fderivWithin_of_isOpen hU_open hq]
  have hp₀_mem : (α₀, β₀, θ₀) ∈ U := ⟨alphaStar_lt_betaStar h1 h2 hθ₀, hθ₀⟩
  have hDθ_p₀ : Dθ (α₀, β₀, θ₀) = (1 / θ₀) * ∫ y in α₀..β₀,
      scaleDensity b σ y * deriv (slEigenfun b σ h kPos kNeg α₀ β₀ θ₀) y ^ 2 :=
    (hDθ_deriv (α₀, β₀, θ₀) hp₀_mem).unique
      (hasDerivAt_slEigenvalue_theta h1 h2 (alphaStar_lt_betaStar h1 h2 hθ₀) hθ₀)
  rw [← hDθ_p₀, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hfixed : HasDerivAt (fun t ↦ slEigenvalue b σ h kPos kNeg α₀ β₀ t) (Dθ (α₀, β₀, θ₀)) θ₀ :=
    hDθ_deriv (α₀, β₀, θ₀) hp₀_mem
  have hfixed_ev : ∀ᶠ θ in 𝓝[≠] θ₀,
      |slope (fun t ↦ slEigenvalue b σ h kPos kNeg α₀ β₀ t) θ₀ θ - Dθ (α₀, β₀, θ₀)| < ε := by
    have h := (Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto_slope.1 hfixed)) ε hε
    exact h.mono fun θ hθ ↦ by simpa only [Real.dist_eq] using hθ
  have hDθ_at : ContinuousAt Dθ (α₀, β₀, θ₀) := hDθ_cont.continuousAt (hU_open.mem_nhds hp₀_mem)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.1 hDθ_at ε hε
  have hα_at : ContinuousAt (alphaStar b σ h kPos kNeg) θ₀ :=
    (continuousOn_alphaStar h1 h2).continuousAt (isOpen_Ioi.mem_nhds hθ₀)
  have hβ_at : ContinuousAt (betaStar b σ h kPos kNeg) θ₀ :=
    (continuousOn_betaStar h1 h2).continuousAt (isOpen_Ioi.mem_nhds hθ₀)
  filter_upwards [self_mem_nhdsWithin, hfixed_ev,
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hθ₀),
    nhdsWithin_le_nhds (Metric.ball_mem_nhds θ₀ hη_pos),
    nhdsWithin_le_nhds (hα_at.eventually (Metric.ball_mem_nhds α₀ hη_pos)),
    nhdsWithin_le_nhds (hβ_at.eventually (Metric.ball_mem_nhds β₀ hη_pos))] with
    θ hne hfix hθ_pos hθ_ball hα_ball hβ_ball
  let α := alphaStar b σ h kPos kNeg θ
  let β := betaStar b σ h kPos kNeg θ
  have hab : α < β := alphaStar_lt_betaStar h1 h2 hθ_pos
  have hab₀ : α₀ < β₀ := alphaStar_lt_betaStar h1 h2 hθ₀
  have hle₁ : lambdaStar b σ h kPos kNeg θ ≤ slEigenvalue b σ h kPos kNeg α₀ β₀ θ :=
    lambdaStar_le_slEigenvalue h1 h2 hab₀ hθ_pos
  have hle₂ : lambdaStar b σ h kPos kNeg θ₀ ≤ slEigenvalue b σ h kPos kNeg α β θ₀ :=
    lambdaStar_le_slEigenvalue h1 h2 hab hθ₀
  have hdist_q : ∀ ξ, |ξ - θ₀| < η → |Dθ (α, β, ξ) - Dθ (α₀, β₀, θ₀)| < ε := fun ξ hξ ↦ by
    have hq : dist (α, β, ξ) (α₀, β₀, θ₀) < η := by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      exact ⟨hα_ball, hβ_ball, by simpa only [Real.dist_eq] using hξ⟩
    simpa only [Real.dist_eq] using hη hq
  rw [Real.dist_eq, slope_def_field]
  rw [slope_def_field, ← lambdaStar_apply] at hfix
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t ↦ slEigenvalue b σ h kPos kNeg α β t) (fun t ↦ Dθ (α, β, t)) hlt
      (fun t ht ↦ (hDθ_deriv (α, β, t) ⟨hab, hθ_pos.trans_le ht.1⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hDθ_deriv (α, β, t) ⟨hab, hθ_pos.trans ht.1⟩)
    have hξ_dist : |ξ - θ₀| < η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ_ball
      rw [abs_lt]; exact ⟨by linarith [hξ.1, hθ_ball.1], by linarith [hξ.2]⟩
    have hDξ := hdist_q ξ hξ_dist
    have hden_neg : θ - θ₀ < 0 := sub_neg.mpr hlt
    have hlo : (slEigenvalue b σ h kPos kNeg α₀ β₀ θ - lambdaStar b σ h kPos kNeg θ₀) /
        (θ - θ₀) ≤ (lambdaStar b σ h kPos kNeg θ - lambdaStar b σ h kPos kNeg θ₀) / (θ - θ₀) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (by linarith) (inv_nonpos.mpr hden_neg.le)
    have hhi : (lambdaStar b σ h kPos kNeg θ - lambdaStar b σ h kPos kNeg θ₀) / (θ - θ₀) ≤
        Dθ (α, β, ξ) := by
      have heq_s : (lambdaStar b σ h kPos kNeg θ - slEigenvalue b σ h kPos kNeg α β θ₀) /
          (θ - θ₀) = Dθ (α, β, ξ) := by
        rw [hslope, lambdaStar_apply]
        have hne' : θ₀ - θ ≠ 0 := (sub_pos.mpr hlt).ne'
        have hne'' : θ - θ₀ ≠ 0 := hden_neg.ne
        field_simp [hne', hne'']
        ring
      rw [← heq_s, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (by linarith) (inv_nonpos.mpr hden_neg.le)
    rw [abs_lt] at hfix hDξ ⊢
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t ↦ slEigenvalue b σ h kPos kNeg α β t) (fun t ↦ Dθ (α, β, t)) hgt
      (fun t ht ↦ (hDθ_deriv (α, β, t) ⟨hab, hθ₀.trans_le ht.1⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hDθ_deriv (α, β, t) ⟨hab, hθ₀.trans ht.1⟩)
    have hξ_dist : |ξ - θ₀| < η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ_ball
      rw [abs_lt]; exact ⟨by linarith [hξ.1], by linarith [hξ.2, hθ_ball.2]⟩
    have hDξ := hdist_q ξ hξ_dist
    have hden_pos : 0 < θ - θ₀ := sub_pos.mpr hgt
    have hlo : Dθ (α, β, ξ) ≤
        (lambdaStar b σ h kPos kNeg θ - lambdaStar b σ h kPos kNeg θ₀) / (θ - θ₀) := by
      rw [hslope, ← lambdaStar_apply]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have hhi : (lambdaStar b σ h kPos kNeg θ - lambdaStar b σ h kPos kNeg θ₀) / (θ - θ₀) ≤
        (slEigenvalue b σ h kPos kNeg α₀ β₀ θ - lambdaStar b σ h kPos kNeg θ₀) / (θ - θ₀) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    rw [abs_lt] at hfix hDξ ⊢
    exact ⟨by linarith, by linarith⟩

/-- Explicit derivative identity for `lambdaStar`. -/
theorem deriv_lambdaStar_eq {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    let α := alphaStar b σ h kPos kNeg θ
    let β := betaStar b σ h kPos kNeg θ
    deriv (lambdaStar b σ h kPos kNeg) θ =
      (1 / θ) * ∫ y in α..β,
        scaleDensity b σ y * deriv (slEigenfun b σ h kPos kNeg α β θ) y ^ 2 :=
  (hasDerivAt_lambdaStar h1 h2 hθ).deriv

/-- First part of Lemma 5(I): $\lambda_\star'(\theta) > 0$ for all $\theta > 0$. -/
theorem deriv_lambdaStar_pos {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    0 < deriv (lambdaStar b σ h kPos kNeg) θ := by
  rw [deriv_lambdaStar_eq h1 h2 hθ]
  exact slEigenvalue_theta_deriv_pos h1 h2 (alphaStar_lt_betaStar h1 h2 hθ) hθ

/-- Strict monotonicity of $\lambda_\star$ on $(0, \infty)$. -/
theorem strictMonoOn_lambdaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) :
    StrictMonoOn (lambdaStar b σ h kPos kNeg) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_lambdaStar h1 h2) fun θ hθ ↦
    deriv_lambdaStar_pos h1 h2 (by rwa [interior_Ioi] at hθ)

private lemma deriv_lambdaStar_eq_half_weighted_integral {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    let α := alphaStar b σ h kPos kNeg θ
    let β := betaStar b σ h kPos kNeg θ
    deriv (lambdaStar b σ h kPos kNeg) θ =
      (1 / 2) * ∫ y in α..β,
        ((2 * θ * scaleDensity b σ y / σ y ^ 2) * slEigenfun b σ h kPos kNeg α β θ y ^ 2) *
          (σ y ^ 2 * slValueDeriv b σ h kPos kNeg α β θ y ^ 2) := by
  intro α β
  have hab : α < β := alphaStar_lt_betaStar h1 h2 hθ
  rw [deriv_lambdaStar_eq h1 h2 hθ, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hab.le] at hy
  have hφ_pos : 0 < slEigenfun b σ h kPos kNeg α β θ y := slEigenfun_pos h1 h2 hab hθ y hy
  have hσ_ne : σ y ≠ 0 := h1.diff_ne_zero y
  rw [slValueDeriv_apply]
  dsimp only [α, β] at hφ_pos ⊢
  field_simp [hθ.ne', hφ_pos.ne', hσ_ne]

private lemma deriv_lambdaStar_lt_half_mul {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ M : ℝ} (hθ : 0 < θ)
    (hle : ∀ y ∈ Icc (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ),
      σ y ^ 2 * slValueDeriv b σ h kPos kNeg
        (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ y ^ 2 ≤ M)
    (hlt : ∃ z ∈ Icc (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ),
      σ z ^ 2 * slValueDeriv b σ h kPos kNeg
        (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ z ^ 2 < M) :
    deriv (lambdaStar b σ h kPos kNeg) θ < (1 / 2) * M := by
  let α := alphaStar b σ h kPos kNeg θ
  let β := betaStar b σ h kPos kNeg θ
  let φ := slEigenfun b σ h kPos kNeg α β θ
  let u := slValueDeriv b σ h kPos kNeg α β θ
  let W : ℝ → ℝ := fun y ↦ (2 * θ * scaleDensity b σ y / σ y ^ 2) * φ y ^ 2
  have hab : α < β := alphaStar_lt_betaStar h1 h2 hθ
  have hW_cont : ContinuousOn W (Icc α β) := by
    have hφ_cont : Continuous φ := (contDiff_two_slEigenfun h1 h2 hab hθ).continuous
    exact ((((continuous_const.mul (continuous_scaleDensity h1)).div
      (h1.continuous_diff.pow 2) h1.sq_diff_ne_zero).mul (hφ_cont.pow 2))).continuousOn
  have hW_pos : ∀ y ∈ Icc α β, 0 < W y := fun y hy ↦
    mul_pos (div_pos (mul_pos (mul_pos two_pos hθ) (scaleDensity_pos b σ y)) (h1.sq_diff_pos y))
      (sq_pos_of_ne_zero (slEigenfun_pos h1 h2 hab hθ y hy).ne')
  have hu_cont : ContinuousOn u (Icc α β) := (slValueDeriv_contDiffOn h1 h2 hab hθ).continuousOn
  have hdiff_cont : ContinuousOn (fun y ↦ W y * (M - σ y ^ 2 * u y ^ 2)) (Icc α β) :=
    hW_cont.mul
      (continuousOn_const.sub ((h1.continuous_diff.pow 2).continuousOn.mul (hu_cont.pow 2)))
  obtain ⟨z, hz, hz_lt⟩ := hlt
  have hpos : 0 < ∫ y in α..β, W y * (M - σ y ^ 2 * u y ^ 2) :=
    intervalIntegral.integral_pos hab hdiff_cont
      (fun y hy ↦ mul_nonneg (hW_pos y (Ioc_subset_Icc_self hy)).le
        (sub_nonneg.mpr (hle y (Ioc_subset_Icc_self hy))))
      ⟨z, hz, mul_pos (hW_pos z hz) (sub_pos.mpr hz_lt)⟩
  have h1i : IntervalIntegrable (fun y ↦ W y * M) volume α β :=
    (hW_cont.mul continuousOn_const).intervalIntegrable_of_Icc hab.le
  have h2i : IntervalIntegrable (fun y ↦ W y * (σ y ^ 2 * u y ^ 2)) volume α β :=
    (hW_cont.mul ((h1.continuous_diff.pow 2).continuousOn.mul
      (hu_cont.pow 2))).intervalIntegrable_of_Icc hab.le
  have hsplit : (∫ y in α..β, W y * (M - σ y ^ 2 * u y ^ 2)) =
      (∫ y in α..β, W y * M) - ∫ y in α..β, W y * (σ y ^ 2 * u y ^ 2) := by
    have heq : (fun y ↦ W y * (M - σ y ^ 2 * u y ^ 2)) =
        fun y ↦ W y * M - W y * (σ y ^ 2 * u y ^ 2) := by
      ext y; ring
    rw [heq, intervalIntegral.integral_sub h1i h2i]
  have hWM : (∫ y in α..β, W y * M) = M := by
    rw [intervalIntegral.integral_mul_const, slEigenfun_norm_eq_one h1 h2 hab hθ, one_mul]
  rw [deriv_lambdaStar_eq_half_weighted_integral h1 h2 hθ]
  change (1 / 2) * ∫ y in α..β, W y * (σ y ^ 2 * u y ^ 2) < (1 / 2) * M
  linarith

/-- Uniform strict upper bound on $\lambda_\star'(\theta)$: if $\sigma(x)^2 < C$ and
$k_\pm(x) < K$ everywhere, then $\lambda_\star'(\theta) < \frac{1}{2} C K^2$ for every
$\theta > 0$. -/
theorem deriv_lambdaStar_lt_bound {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {C K θ : ℝ} (hK : 0 < K)
    (hσ_lt : ∀ x : ℝ, σ x ^ 2 < C) (hk_lt : ∀ x : ℝ, kPos x < K ∧ kNeg x < K) (hθ : 0 < θ) :
    deriv (lambdaStar b σ h kPos kNeg) θ < (1 / 2) * C * K ^ 2 := by
  have hab := alphaStar_lt_betaStar h1 h2 hθ
  have hstrict : ∀ y ∈ Icc (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ),
      σ y ^ 2 * slValueDeriv b σ h kPos kNeg
        (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ y ^ 2 < C * K ^ 2 := by
    intro y hy
    have hgrad := optimalValueDeriv_mem_Icc h1 h2 hθ y
    rw [optimalValueDeriv_of_mem_Icc h1 h2 hθ hy] at hgrad
    have hu_sq : slValueDeriv b σ h kPos kNeg
        (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ y ^ 2 < K ^ 2 := by
      have hlo : -K < slValueDeriv b σ h kPos kNeg
          (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ y := by
        linarith [hgrad.1, (hk_lt y).1]
      have hhi : slValueDeriv b σ h kPos kNeg
          (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ y < K :=
        hgrad.2.trans_lt (hk_lt y).2
      nlinarith
    have hσ_pos : 0 < σ y ^ 2 := h1.sq_diff_pos y
    exact (mul_lt_mul_of_pos_left hu_sq hσ_pos).trans
      (mul_lt_mul_of_pos_right (hσ_lt y) (sq_pos_of_pos hK))
  have hlt := deriv_lambdaStar_lt_half_mul h1 h2 hθ (M := C * K ^ 2)
    (fun y hy ↦ (hstrict y hy).le)
    ⟨(alphaStar b σ h kPos kNeg θ + betaStar b σ h kPos kNeg θ) / 2,
      ⟨by linarith, by linarith⟩, hstrict _ ⟨by linarith, by linarith⟩⟩
  linarith

/-- Existential uniform upper bound on $\lambda_\star'(\theta)$ under `Assumption1` and
`Assumption2`. -/
theorem exists_deriv_lambdaStar_lt_bound {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) :
    ∃ B : ℝ, ∀ θ : ℝ, 0 < θ → deriv (lambdaStar b σ h kPos kNeg) θ < B := by
  obtain ⟨C, _, hσ⟩ := h1.exists_sq_bound
  obtain ⟨K, hK, hk⟩ := h2.exists_k_bound
  exact ⟨(1 / 2) * C * K ^ 2, fun θ hθ ↦
    deriv_lambdaStar_lt_bound h1 h2 hK (fun x ↦ (hσ x).2)
      (fun x ↦ ⟨(hk x).2.1, (hk x).2.2.2⟩) hθ⟩

/-- Universal disproof of the second claim in Lemma 5(I)
($\lim_{\theta \downarrow 0} \lambda_\star'(\theta) = \infty$): under `Assumption1` and
`Assumption2`, `deriv lambdaStar` is uniformly bounded above on $(0, \infty)$ and therefore
never tends to $+\infty$ as $\theta \downarrow 0$. -/
theorem not_tendsto_deriv_lambdaStar_atTop {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) :
    ¬ Tendsto (deriv (lambdaStar b σ h kPos kNeg)) (𝓝[>] 0) atTop := by
  intro htend
  obtain ⟨B, hB⟩ := exists_deriv_lambdaStar_lt_bound h1 h2
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ ∧ B ≤ deriv (lambdaStar b σ h kPos kNeg) θ :=
    Filter.Eventually.and self_mem_nhdsWithin (htend.eventually (eventually_ge_atTop B))
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨θ, hθ_pos, hθ_ge⟩ := hev.exists
  linarith [hB θ hθ_pos]

end Lemma3I

/-! ### 3. Lemma 5(II): Reversed Monotonicity, Derivatives, and Counterexamples -/

section Lemma3II

/-- Sharp strict bound $\lambda_\star'(\theta) < \frac{1}{2} \sigma_0^2 K^2$ when the diffusion
$\sigma \equiv \sigma_0 \ne 0$ and proportional costs $k_+ \equiv k_- \equiv K > 0$ are
constant. -/
theorem deriv_lambdaStar_lt_const_bound {b h : ℝ → ℝ} {σ₀ K θ : ℝ} (hσ₀ : σ₀ ≠ 0) (hK : 0 < K)
    (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) (hθ : 0 < θ) :
    deriv (lambdaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) θ <
      (1 / 2) * σ₀ ^ 2 * K ^ 2 := by
  let α := alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ
  let β := betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ
  let u := slValueDeriv b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) α β θ
  have hab : α < β := alphaStar_lt_betaStar h1 h2 hθ
  have hu_left : u α = -K := slValueDeriv_left h1 h2 hab hθ
  have hu_right : u β = K := slValueDeriv_right h1 h2 hab hθ
  have hu_cont : ContinuousOn u (Icc α β) := (slValueDeriv_contDiffOn h1 h2 hab hθ).continuousOn
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc hab.le hu_cont
    (show (0 : ℝ) ∈ Icc (u α) (u β) by rw [hu_left, hu_right]; exact ⟨by linarith, hK.le⟩)
  have hlt := deriv_lambdaStar_lt_half_mul h1 h2 hθ (M := σ₀ ^ 2 * K ^ 2)
    (fun y hy ↦ by
      have hgrad := optimalValueDeriv_mem_Icc h1 h2 hθ y
      rw [optimalValueDeriv_of_mem_Icc h1 h2 hθ hy] at hgrad
      have hu_sq : u y ^ 2 ≤ K ^ 2 := by nlinarith [hgrad.1, hgrad.2]
      exact mul_le_mul_of_nonneg_left hu_sq (sq_nonneg σ₀))
    ⟨z, hz_mem, by
      change σ₀ ^ 2 * u z ^ 2 < σ₀ ^ 2 * K ^ 2
      rw [hz0, zero_pow two_ne_zero, mul_zero]
      exact mul_pos (sq_pos_of_ne_zero hσ₀) (sq_pos_of_pos hK)⟩
  linarith

/-- Concrete Example 3 counterexample to the second claim of Lemma 5(I): for Brownian motion
($b = 0, \sigma = 1$), $h(x) = x^2$, and $k_+ = k_- = 1$, `Assumption1` and `Assumption2` hold,
$0 < \lambda_\star'(\theta) < \frac{1}{2}$ for every $\theta > 0$, and
$\lambda_\star'(\theta) \not\to \infty$ as $\theta \downarrow 0$. -/
theorem example3_deriv_lambdaStar_lt_half :
    let b : ℝ → ℝ := fun _ ↦ 0
    let σ : ℝ → ℝ := fun _ ↦ 1
    let h : ℝ → ℝ := fun x ↦ x ^ 2
    let kPos : ℝ → ℝ := fun _ ↦ 1
    let kNeg : ℝ → ℝ := fun _ ↦ 1
    Assumption1 b σ ∧ Assumption2 b σ h kPos kNeg ∧
      (∀ θ : ℝ, 0 < θ →
        0 < deriv (lambdaStar b σ h kPos kNeg) θ ∧
          deriv (lambdaStar b σ h kPos kNeg) θ < 1 / 2) ∧
      ¬ Tendsto (deriv (lambdaStar b σ h kPos kNeg)) (𝓝[>] 0) atTop := by
  intro b σ h kPos kNeg
  obtain ⟨h1, h2⟩ := assumption1_and_assumption2_quadratic_witness
  refine ⟨h1, h2, fun θ hθ ↦ ⟨deriv_lambdaStar_pos h1 h2 hθ, ?_⟩,
    not_tendsto_deriv_lambdaStar_atTop h1 h2⟩
  have hlt := deriv_lambdaStar_lt_const_bound one_ne_zero one_pos h1 h2 hθ
  linarith

private lemma hasDerivAt_lambdaStar_sub_half_sq {b h : ℝ → ℝ} {σ₀ K θ : ℝ}
    (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) (hθ : 0 < θ) :
    HasDerivAt
      (fun t ↦ lambdaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) t -
        (1 / 2) * t * σ₀ ^ 2 * K ^ 2)
      (deriv (lambdaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) θ -
        (1 / 2) * σ₀ ^ 2 * K ^ 2) θ := by
  have hd_lam := (hasDerivAt_lambdaStar h1 h2 hθ).differentiableAt.hasDerivAt
  have hd_lin : HasDerivAt (fun t : ℝ ↦ (1 / 2) * t * σ₀ ^ 2 * K ^ 2)
      ((1 / 2) * σ₀ ^ 2 * K ^ 2) θ := by
    have hlin : (fun t : ℝ ↦ (1 / 2) * t * σ₀ ^ 2 * K ^ 2) =
        fun t ↦ t * ((1 / 2) * σ₀ ^ 2 * K ^ 2) := by
      ext t; ring
    rw [hlin]
    simpa only [id_eq, one_mul] using (hasDerivAt_id θ).mul_const ((1 / 2) * σ₀ ^ 2 * K ^ 2)
  exact hd_lam.sub hd_lin

/-- Under constant $\sigma \equiv \sigma_0 \ne 0$ and $k_+ \equiv k_- \equiv K > 0$, the shifted
value $\theta \mapsto \lambda_\star(\theta) - \frac{1}{2}\theta \sigma_0^2 K^2$ is strictly
decreasing on $(0, \infty)$. -/
theorem lambdaStar_sub_half_sq_strictAnti {b h : ℝ → ℝ} {σ₀ K : ℝ} (hσ₀ : σ₀ ≠ 0) (hK : 0 < K)
    (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) :
    StrictAntiOn
      (fun θ ↦ lambdaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ -
        (1 / 2) * θ * σ₀ ^ 2 * K ^ 2) (Ioi 0) := by
  have hcont : ContinuousOn
      (fun θ ↦ lambdaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ -
        (1 / 2) * θ * σ₀ ^ 2 * K ^ 2) (Ioi 0) :=
    (continuousOn_lambdaStar h1 h2).sub
      (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul continuousOn_const)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun θ hθ ↦ ?_
  rw [interior_Ioi] at hθ
  rw [(hasDerivAt_lambdaStar_sub_half_sq h1 h2 hθ).deriv]
  linarith [deriv_lambdaStar_lt_const_bound hσ₀ hK h1 h2 hθ]

private lemma HMinus_sub_half_sq_eq {b h : ℝ → ℝ} (σ₀ K x θ : ℝ) :
    HMinus b (fun _ ↦ σ₀) h (fun _ ↦ K) x θ - (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 =
      -b x * K + h x := by
  simp only [HMinus_apply, deriv_const', mul_zero, sub_zero]
  ring

private lemma HPlus_sub_half_sq_eq {b h : ℝ → ℝ} (σ₀ K x θ : ℝ) :
    HPlus b (fun _ ↦ σ₀) h (fun _ ↦ K) x θ - (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 =
      b x * K + h x := by
  simp only [HPlus_apply, deriv_const', mul_zero, add_zero]
  ring

/-- When $\sigma \equiv \sigma_0 \ne 0$ and $k_+ \equiv k_- \equiv K > 0$, the lower optimal free
boundary $\alpha_\star$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_alphaStar_of_const {b h : ℝ → ℝ} {σ₀ K : ℝ} (hσ₀ : σ₀ ≠ 0) (hK : 0 < K)
    (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) :
    StrictMonoOn (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) (Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hdec := lambdaStar_sub_half_sq_strictAnti hσ₀ hK h1 h2 hθ₁ hθ₂ hlt
  dsimp only at hdec
  rw [lambdaStar_eq_HMinus h1 h2 hθ₁, lambdaStar_eq_HMinus h1 h2 hθ₂,
    HMinus_sub_half_sq_eq, HMinus_sub_half_sq_eq] at hdec
  have hH_lt : HMinus b (fun _ ↦ σ₀) h (fun _ ↦ K)
      (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₂) θ₁ <
      HMinus b (fun _ ↦ σ₀) h (fun _ ↦ K)
        (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₁) θ₁ := by
    have h1' := HMinus_sub_half_sq_eq (b := b) (h := h) σ₀ K
      (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₁) θ₁
    have h2' := HMinus_sub_half_sq_eq (b := b) (h := h) σ₀ K
      (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₂) θ₁
    linarith
  by_contra! hle
  have hα₁ := (alphaStar_lt_alphaMinus h1 h2 hθ₁).le
  have hanti := (isHMinusSplit_alpha h2 hθ₁).strictAntiOn_Iic (h2.continuous_HMinus_fst h1 θ₁)
  have hge := hanti.antitoneOn (hle.trans hα₁) hα₁ hle
  linarith

/-- When $\sigma \equiv \sigma_0 \ne 0$ and $k_+ \equiv k_- \equiv K > 0$, the upper optimal free
boundary $\beta_\star$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_betaStar_of_const {b h : ℝ → ℝ} {σ₀ K : ℝ} (hσ₀ : σ₀ ≠ 0) (hK : 0 < K)
    (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) :
    StrictAntiOn (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) (Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hdec := lambdaStar_sub_half_sq_strictAnti hσ₀ hK h1 h2 hθ₁ hθ₂ hlt
  dsimp only at hdec
  rw [lambdaStar_eq_HPlus h1 h2 hθ₁, lambdaStar_eq_HPlus h1 h2 hθ₂,
    HPlus_sub_half_sq_eq, HPlus_sub_half_sq_eq] at hdec
  have hH_lt : HPlus b (fun _ ↦ σ₀) h (fun _ ↦ K)
      (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₂) θ₁ <
      HPlus b (fun _ ↦ σ₀) h (fun _ ↦ K)
        (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₁) θ₁ := by
    have h1' := HPlus_sub_half_sq_eq (b := b) (h := h) σ₀ K
      (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₁) θ₁
    have h2' := HPlus_sub_half_sq_eq (b := b) (h := h) σ₀ K
      (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₂) θ₁
    linarith
  by_contra! hle
  have hβ₁ := (betaPlus_lt_betaStar h1 h2 hθ₁).le
  have hmono := (isHPlusSplit_beta h2 hθ₁).strictMonoOn_Ici (h2.continuous_HPlus_fst h1 θ₁)
  have hge := hmono.monotoneOn hβ₁ (hβ₁.trans hle) hle
  linarith

private lemma hasDerivAt_of_implicit_slope {γ H ψ : ℝ → ℝ} {θ₀ dH dψ : ℝ} (hθ₀ : 0 < θ₀)
    (hγ_cont : ContinuousOn γ (Ioi 0)) (hγ_inj : InjOn γ (Ioi 0))
    (hH : HasDerivAt H dH (γ θ₀)) (hdH : dH ≠ 0) (hψ : HasDerivAt ψ dψ θ₀)
    (hdiff : ∀ θ : ℝ, 0 < θ → H (γ θ) - H (γ θ₀) = ψ θ - ψ θ₀) :
    HasDerivAt γ (dψ / dH) θ₀ := by
  have hγ_tend : Tendsto γ (𝓝[≠] θ₀) (𝓝[≠] (γ θ₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (hγ_cont.continuousAt (isOpen_Ioi.mem_nhds hθ₀)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hθ₀)] with
        θ (hne : θ ≠ θ₀) (hθ_pos : 0 < θ)
      exact hγ_inj.ne hθ_pos hθ₀ hne
  have hH_slope : Tendsto (fun θ ↦ slope H (γ θ₀) (γ θ)) (𝓝[≠] θ₀) (𝓝 dH) :=
    (hasDerivAt_iff_tendsto_slope.1 hH).comp hγ_tend
  have hψ_slope : Tendsto (slope ψ θ₀) (𝓝[≠] θ₀) (𝓝 dψ) := hasDerivAt_iff_tendsto_slope.1 hψ
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hψ_slope.div hH_slope hdH).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hθ₀),
    hH_slope.eventually_ne hdH] with θ (hne : θ ≠ θ₀) (hθ_pos : 0 < θ) hHne
  have hγ_ne : γ θ ≠ γ θ₀ := hγ_inj.ne hθ_pos hθ₀ hne
  have hdiff_eq : H (γ θ) - H (γ θ₀) = ψ θ - ψ θ₀ := hdiff θ hθ_pos
  change slope ψ θ₀ θ / slope H (γ θ₀) (γ θ) = slope γ θ₀ θ
  rw [slope_def_field, hdiff_eq] at hHne
  rw [slope_def_field, slope_def_field, slope_def_field, hdiff_eq]
  have hsub_θ : θ - θ₀ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_γ : γ θ - γ θ₀ ≠ 0 := sub_ne_zero.mpr hγ_ne
  have hsub_ψ : ψ θ - ψ θ₀ ≠ 0 := fun h0 ↦ hHne (by rw [h0, zero_div])
  field_simp [hsub_θ, hsub_γ, hsub_ψ]

/-- Derivative formula for $\alpha_\star$ under constant $\sigma \equiv \sigma_0 \ne 0$ and
$k_+ \equiv k_- \equiv K > 0$ at any nondegenerate point where
$\partial_x H_-(\alpha_\star(\theta_0), \theta_0) = dH_- < 0$. -/
theorem hasDerivAt_alphaStar_of_const {b h : ℝ → ℝ} {σ₀ K θ₀ dHMinus : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hK : 0 < K) (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) (hθ₀ : 0 < θ₀)
    (hH : HasDerivAt (fun x ↦ HMinus b (fun _ ↦ σ₀) h (fun _ ↦ K) x θ₀) dHMinus
      (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₀))
    (hd : dHMinus < 0) :
    HasDerivAt (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K))
      ((deriv (lambdaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) θ₀ -
        (1 / 2) * σ₀ ^ 2 * K ^ 2) / dHMinus) θ₀ :=
  hasDerivAt_of_implicit_slope hθ₀ (continuousOn_alphaStar h1 h2)
    (strictMonoOn_alphaStar_of_const hσ₀ hK h1 h2).injOn hH hd.ne
    (hasDerivAt_lambdaStar_sub_half_sq h1 h2 hθ₀) fun θ hθ_pos ↦ by
      rw [lambdaStar_eq_HMinus h1 h2 hθ_pos, lambdaStar_eq_HMinus h1 h2 hθ₀]
      have h1' := HMinus_sub_half_sq_eq (b := b) (h := h) σ₀ K
        (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ) θ₀
      have h2' := HMinus_sub_half_sq_eq (b := b) (h := h) σ₀ K
        (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ) θ
      have h3' := HMinus_sub_half_sq_eq (b := b) (h := h) σ₀ K
        (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₀) θ₀
      linarith

/-- Positivity of $\alpha_\star'(\theta_0) > 0$ under constant $\sigma \equiv \sigma_0 \ne 0$,
$k_+ \equiv k_- \equiv K > 0$, and $\partial_x H_-(\alpha_\star(\theta_0), \theta_0) < 0$. -/
theorem deriv_alphaStar_pos_of_const {b h : ℝ → ℝ} {σ₀ K θ₀ dHMinus : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hK : 0 < K) (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) (hθ₀ : 0 < θ₀)
    (hH : HasDerivAt (fun x ↦ HMinus b (fun _ ↦ σ₀) h (fun _ ↦ K) x θ₀) dHMinus
      (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₀))
    (hd : dHMinus < 0) :
    0 < deriv (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) θ₀ := by
  rw [(hasDerivAt_alphaStar_of_const hσ₀ hK h1 h2 hθ₀ hH hd).deriv]
  exact div_pos_of_neg_of_neg
    (sub_neg.mpr (deriv_lambdaStar_lt_const_bound hσ₀ hK h1 h2 hθ₀)) hd

/-- Derivative formula for $\beta_\star$ under constant $\sigma \equiv \sigma_0 \ne 0$ and
$k_+ \equiv k_- \equiv K > 0$ at any nondegenerate point where
$\partial_x H_+(\beta_\star(\theta_0), \theta_0) = dH_+ > 0$. -/
theorem hasDerivAt_betaStar_of_const {b h : ℝ → ℝ} {σ₀ K θ₀ dHPlus : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hK : 0 < K) (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) (hθ₀ : 0 < θ₀)
    (hH : HasDerivAt (fun x ↦ HPlus b (fun _ ↦ σ₀) h (fun _ ↦ K) x θ₀) dHPlus
      (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₀))
    (hd : 0 < dHPlus) :
    HasDerivAt (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K))
      ((deriv (lambdaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) θ₀ -
        (1 / 2) * σ₀ ^ 2 * K ^ 2) / dHPlus) θ₀ :=
  hasDerivAt_of_implicit_slope hθ₀ (continuousOn_betaStar h1 h2)
    (strictAntiOn_betaStar_of_const hσ₀ hK h1 h2).injOn hH hd.ne'
    (hasDerivAt_lambdaStar_sub_half_sq h1 h2 hθ₀) fun θ hθ_pos ↦ by
      rw [lambdaStar_eq_HPlus h1 h2 hθ_pos, lambdaStar_eq_HPlus h1 h2 hθ₀]
      have h1' := HPlus_sub_half_sq_eq (b := b) (h := h) σ₀ K
        (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ) θ₀
      have h2' := HPlus_sub_half_sq_eq (b := b) (h := h) σ₀ K
        (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ) θ
      have h3' := HPlus_sub_half_sq_eq (b := b) (h := h) σ₀ K
        (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₀) θ₀
      linarith

/-- Negativity of $\beta_\star'(\theta_0) < 0$ under constant $\sigma \equiv \sigma_0 \ne 0$,
$k_+ \equiv k_- \equiv K > 0$, and $\partial_x H_+(\beta_\star(\theta_0), \theta_0) > 0$. -/
theorem deriv_betaStar_neg_of_const {b h : ℝ → ℝ} {σ₀ K θ₀ dHPlus : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hK : 0 < K) (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) (hθ₀ : 0 < θ₀)
    (hH : HasDerivAt (fun x ↦ HPlus b (fun _ ↦ σ₀) h (fun _ ↦ K) x θ₀) dHPlus
      (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₀))
    (hd : 0 < dHPlus) :
    deriv (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) θ₀ < 0 := by
  rw [(hasDerivAt_betaStar_of_const hσ₀ hK h1 h2 hθ₀ hH hd).deriv]
  exact div_neg_of_neg_of_pos
    (sub_neg.mpr (deriv_lambdaStar_lt_const_bound hσ₀ hK h1 h2 hθ₀)) hd

/-- Coupled free-boundary derivative identity under constant $\sigma \equiv \sigma_0 \ne 0$ and
$k_+ \equiv k_- \equiv K > 0$: both products $\partial_x H_-(\alpha_\star, \theta_0)
\alpha_\star'(\theta_0)$ and $\partial_x H_+(\beta_\star, \theta_0)\beta_\star'(\theta_0)$ equal
the strictly negative quantity $\lambda_\star'(\theta_0) - \frac{1}{2}\sigma_0^2 K^2$. -/
theorem mul_deriv_alphaStar_eq_mul_deriv_betaStar_of_const {b h : ℝ → ℝ}
    {σ₀ K θ₀ dHMinus dHPlus : ℝ} (hσ₀ : σ₀ ≠ 0) (hK : 0 < K)
    (h1 : Assumption1 b (fun _ ↦ σ₀))
    (h2 : Assumption2 b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) (hθ₀ : 0 < θ₀)
    (hHm : HasDerivAt (fun x ↦ HMinus b (fun _ ↦ σ₀) h (fun _ ↦ K) x θ₀) dHMinus
      (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₀)) (hdm : dHMinus < 0)
    (hHp : HasDerivAt (fun x ↦ HPlus b (fun _ ↦ σ₀) h (fun _ ↦ K) x θ₀) dHPlus
      (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K) θ₀)) (hdp : 0 < dHPlus) :
    dHMinus * deriv (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) θ₀ =
        dHPlus * deriv (betaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) θ₀ ∧
      dHMinus * deriv (alphaStar b (fun _ ↦ σ₀) h (fun _ ↦ K) (fun _ ↦ K)) θ₀ < 0 := by
  rw [(hasDerivAt_alphaStar_of_const hσ₀ hK h1 h2 hθ₀ hHm hdm).deriv,
    (hasDerivAt_betaStar_of_const hσ₀ hK h1 h2 hθ₀ hHp hdp).deriv,
    mul_div_cancel₀ _ hdm.ne, mul_div_cancel₀ _ hdp.ne']
  exact ⟨rfl, sub_neg.mpr (deriv_lambdaStar_lt_const_bound hσ₀ hK h1 h2 hθ₀)⟩

/-- Concrete Example 3 counterexample to Lemma 5(II): for any $\sigma_0 \ne 0$, $c > 0$, $K > 0$,
and $\theta > 0$, Brownian dynamics with $h(y) = c y^2$ and $k_+ = k_- = K$ satisfy `Assumption1`
and `Assumption2`, with $\alpha_\star$ strictly increasing, $\beta_\star$ strictly decreasing,
$\alpha_\star'(\theta) > 0$, and $\beta_\star'(\theta) < 0$, directly disproving the paper's
claimed inequalities $\alpha_\star'(\theta) < 0$ and $\beta_\star'(\theta) > 0$. -/
theorem example3_lemma3_II_counterexample {σ₀ c K θ : ℝ} (hσ₀ : σ₀ ≠ 0) (hc : 0 < c) (hK : 0 < K)
    (hθ : 0 < θ) :
    let b : ℝ → ℝ := fun _ ↦ 0
    let σ : ℝ → ℝ := fun _ ↦ σ₀
    let h : ℝ → ℝ := fun y ↦ c * y ^ 2
    let kPos : ℝ → ℝ := fun _ ↦ K
    let kNeg : ℝ → ℝ := fun _ ↦ K
    Assumption1 b σ ∧ Assumption2 b σ h kPos kNeg ∧
      StrictMonoOn (alphaStar b σ h kPos kNeg) (Ioi 0) ∧
      StrictAntiOn (betaStar b σ h kPos kNeg) (Ioi 0) ∧
      0 < deriv (alphaStar b σ h kPos kNeg) θ ∧
      deriv (betaStar b σ h kPos kNeg) θ < 0 := by
  intro b σ h kPos kNeg
  obtain ⟨h1, h2⟩ := assumption1_and_assumption2_ex3 hσ₀ hc hK
  have hα_neg : alphaStar b σ h kPos kNeg θ < 0 := by
    have hlt := alphaStar_lt_alphaMinus h1 h2 hθ
    rwa [alphaMinus_ex3 hc hK σ₀ hθ] at hlt
  have hβ_pos : 0 < betaStar b σ h kPos kNeg θ := by
    have hlt := betaPlus_lt_betaStar h1 h2 hθ
    rwa [betaPlus_ex3 hc hK σ₀ hθ] at hlt
  have hHMinus_deriv : HasDerivAt (fun x ↦ HMinus b σ h kPos x θ)
      (2 * c * alphaStar b σ h kPos kNeg θ) (alphaStar b σ h kPos kNeg θ) := by
    have heq : (fun x ↦ HMinus b σ h kPos x θ) =
        fun x ↦ c * x ^ 2 + (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 := by
      ext x; exact HMinus_ex3 σ₀ c K x θ
    rw [heq]
    have hd := (((hasDerivAt_pow 2 (alphaStar b σ h kPos kNeg θ)).const_mul c).add_const
      ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2))
    exact hd.congr_deriv (by ring)
  have hHPlus_deriv : HasDerivAt (fun x ↦ HPlus b σ h kNeg x θ)
      (2 * c * betaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) := by
    have heq : (fun x ↦ HPlus b σ h kNeg x θ) =
        fun x ↦ c * x ^ 2 + (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 := by
      ext x; exact HPlus_ex3 σ₀ c K x θ
    rw [heq]
    have hd := (((hasDerivAt_pow 2 (betaStar b σ h kPos kNeg θ)).const_mul c).add_const
      ((1 / 2) * θ * σ₀ ^ 2 * K ^ 2))
    exact hd.congr_deriv (by ring)
  exact ⟨h1, h2,
    strictMonoOn_alphaStar_of_const hσ₀ hK h1 h2,
    strictAntiOn_betaStar_of_const hσ₀ hK h1 h2,
    deriv_alphaStar_pos_of_const hσ₀ hK h1 h2 hθ hHMinus_deriv (by nlinarith),
    deriv_betaStar_neg_of_const hσ₀ hK h1 h2 hθ hHPlus_deriv (by nlinarith)⟩

end Lemma3II

end Papers.arxiv_2509_09835
