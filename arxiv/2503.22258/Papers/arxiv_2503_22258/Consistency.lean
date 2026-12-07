/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Martin
   Zach, Thomas Pock, "Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau
   Envelopes [journal paper]", arXiv:2503.22258v3, https://arxiv.org/abs/2503.22258. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import Papers.arxiv_2503_22258.MoreauRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.SubFinite
import Papers.arxiv_2503_22258.ProximalAsymptotics
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Consistency of Diffusion at Absolute Zero (`arXiv:2503.22258v3`, §4.2)

Formalizes Section 4.2 (Consistency of DAZ) and Remark 4.23 of Habring, Falk, Zach, and Pock
(*Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau Envelopes*,
`arXiv:2503.22258v3`):

1. **Time differentiability & Hamilton–Jacobi PDE** (Lemma 4.18 and Remark 4.19,
   `main.tex:853-862`, `1782-1798`): $t \mapsto M_G^t(x)$ has derivative
   $-\frac{1}{2t^2}\|x - \mathrm{prox}_{tG}(x)\|^2$ on $(0, 1/\rho_G)$ and solves
   $\partial_t M_G^t(x) + \frac{1}{2}\|\nabla M_G^t(x)\|^2 = 0$.
2. **Time Lipschitz continuity of $M_G^t$ and $Z_t$** (Proposition 4.20, Corollary 4.21,
   `main.tex:864-899`, `1799-1811`): $|M_G^t(x) - M_G^s(x)| \le
   \frac{1}{2}\phi(\|x\|)^2 |t - s|$ and $|Z_s - Z_t| \le \frac{\mathcal{I}}{2}|s - t|$ on
   $[0, t_{\max})$.
3. **Total-variation Lipschitz and $W_p$-Hölder continuity of $(\pi^t)_{t \in [0, t_{\max})}$**
   (Proposition 4.22, `main.tex:900-925`). Here Mathlib's `tvDist` uses the $L^1$ / signed-measure
   normalization $2 \sup_A |\mu(A) - \nu(A)| = \int |\mathrm{d}(\mu - \nu)|$ matching
   `main.tex:908` (hence strictly stronger by a factor of $2$ than $\sup_A |\mu(A) - \nu(A)|$ at
   `main.tex:246`, made explicit in `gibbsMeasure_lipschitz_event_tv`).
4. **Gaussian case study** (Remark 4.23, `main.tex:926-934`, correcting the paper's normalization
   exponent and second-moment arithmetic for $G(x) = \|x\|^2 / 2$).

## Main declarations

* `Papers.«arxiv-2503.22258».moreauEnv_hasDerivAt_time`,
  `Papers.«arxiv-2503.22258».moreauEnv_hamilton_jacobi` (Lemma 4.18 and Remark 4.19).
* `Papers.«arxiv-2503.22258».moreauEnv_lipschitz_time` (Proposition 4.20).
* `Papers.«arxiv-2503.22258».gibbsNormalizer_lipschitz_time` (Corollary 4.21).
* `Papers.«arxiv-2503.22258».gibbsMeasure_lipschitz_tvDist`,
  `Papers.«arxiv-2503.22258».gibbsMeasure_lipschitz_event_tv`,
  `Papers.«arxiv-2503.22258».gibbsMeasure_holder_generalWassersteinDist` (Proposition 4.22).
* `Papers.«arxiv-2503.22258».moreauEnv_half_norm_sq`,
  `Papers.«arxiv-2503.22258».gibbsNormalizer_half_norm_sq`,
  `Papers.«arxiv-2503.22258».phiBound_half_norm_sq`,
  `Papers.«arxiv-2503.22258».integral_phiBound_sq_half_norm_sq`,
  `Papers.«arxiv-2503.22258».lipschitzConstant_half_norm_sq` (Remark 4.23).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Time Differentiability of the Moreau Envelope (`lemma:moreau_diffble`) -/

section TimeDifferentiability

/-- **Time differentiability of the Moreau envelope** (`lemma:moreau_diffble`, `main.tex:853-855`,
`1782-1798`): for $\rho_G$-weakly convex $G : \mathbb{R}^d \to \mathbb{R}$, $x \in \mathbb{R}^d$,
and $t > 0$ with $\rho_G t < 1$, $s \mapsto M_G^s(x)$ has derivative
$-\frac{1}{2 t^2} \|x - \mathrm{prox}_{tG}(x)\|^2$ at $t$. -/
theorem moreauEnv_hasDerivAt_time {d : ℕ} {ρG t : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (ht0 : 0 < t)
    (hρt : 0 < 1 - ρG * t) (x : Euc(d)) :
    HasDerivAt (fun s ↦ moreauEnv G s x) (-(‖x - proxSel G t x‖ ^ 2) / (2 * t ^ 2)) t := by
  let ρG' : ℝ := max ρG (1 / (2 * t))
  have hρG' : 0 < ρG' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hG' : NonsmoothOptimization.IsWeaklyConvex ρG' G := hG.mono (le_max_left _ _)
  have hρG't : ρG' * t < 1 := by
    rw [max_mul_of_nonneg _ _ ht0.le]
    exact max_lt (by linarith) (by rw [show (1 / (2 * t)) * t = 1 / 2 by field_simp]; norm_num)
  have ht_lt : t < 1 / ρG' := (lt_div_iff₀' hρG').2 hρG't
  have hnhds : Set.Ioo (0 : ℝ) (1 / ρG') ∈ 𝓝 t := Ioo_mem_nhds ht0 ht_lt
  have hpt : proxSel G t x ∈ proxSet G t x := by
    rw [proxSet_eq_singleton_small_t hG ht0 hρt x]; exact mem_singleton _
  have hm_t := moreauEnv_eq_of_mem_proxSet ht0 hpt
  have hcont_t : ContinuousAt (fun s ↦ proxSel G s x) t := by
    have hcw : ContinuousWithinAt (fun s ↦ proxSel G s x) (Set.Ioo (0 : ℝ) (1 / ρG')) t :=
      ((continuousOn_proxSel_small_t hρG' hG') (x, t) ⟨mem_univ x, ht0, ht_lt⟩).comp
        (continuous_const.prodMk continuous_id).continuousWithinAt fun _ hs ↦ ⟨mem_univ x, hs⟩
    exact hcw.continuousAt hnhds
  let lo : ℝ → ℝ := fun s ↦ min (-(‖x - proxSel G s x‖ ^ 2 / (2 * s * t)))
    (-(‖x - proxSel G t x‖ ^ 2 / (2 * s * t)))
  let hi : ℝ → ℝ := fun s ↦ max (-(‖x - proxSel G s x‖ ^ 2 / (2 * s * t)))
    (-(‖x - proxSel G t x‖ ^ 2 / (2 * s * t)))
  have hbd : ∀ᶠ s in 𝓝[≠] t, lo s ≤ slope (fun r ↦ moreauEnv G r x) t s ∧
      slope (fun r ↦ moreauEnv G r x) t s ≤ hi s := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnhds, self_mem_nhdsWithin] with
      s hs hne
    have hs0 : 0 < s := hs.1
    have hρs : 0 < 1 - ρG' * s := sub_pos.2 ((lt_div_iff₀' hρG').1 hs.2)
    have hps : proxSel G s x ∈ proxSet G s x := by
      rw [proxSet_eq_singleton_small_t hG' hs0 hρs x]; exact mem_singleton _
    have hm_s := moreauEnv_eq_of_mem_proxSet hs0 hps
    have hdiff : ∀ z : Euc(d), ‖x - z‖ ^ 2 / (2 * s) - ‖x - z‖ ^ 2 / (2 * t) =
        ‖x - z‖ ^ 2 * (t - s) / (2 * s * t) := fun z ↦ by field_simp
    have hup : moreauEnv G s x - moreauEnv G t x ≤
        ‖x - proxSel G t x‖ ^ 2 * (t - s) / (2 * s * t) := by
      linarith [add_div_le_of_mem_proxSet hs0 hps (proxSel G t x), hdiff (proxSel G t x)]
    have hlo : ‖x - proxSel G s x‖ ^ 2 * (t - s) / (2 * s * t) ≤
        moreauEnv G s x - moreauEnv G t x := by
      linarith [add_div_le_of_mem_proxSet ht0 hpt (proxSel G s x), hdiff (proxSel G s x)]
    have hts : ∀ z : Euc(d), ‖x - z‖ ^ 2 * (t - s) / (2 * s * t) / (s - t) =
        -(‖x - z‖ ^ 2 / (2 * s * t)) := fun z ↦ by
      have : s - t ≠ 0 := sub_ne_zero.2 hne; field_simp; ring
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hst | hts_gt
    · have hnd : ∀ {a b : ℝ}, a ≤ b → b / (s - t) ≤ a / (s - t) := fun {a b} hab ↦ by
        rw [← neg_div_neg_eq b, ← neg_div_neg_eq a]
        exact div_le_div_of_nonneg_right (neg_le_neg hab) (neg_nonneg.2 (sub_neg.2 hst).le)
      exact ⟨(min_le_right _ _).trans ((hts (proxSel G t x)) ▸ hnd hup),
        ((hts (proxSel G s x)) ▸ hnd hlo).trans (le_max_left _ _)⟩
    · have hpos : 0 ≤ s - t := (sub_pos.2 hts_gt).le
      exact ⟨(min_le_left _ _).trans ((hts (proxSel G s x)) ▸ div_le_div_of_nonneg_right hlo hpos),
        ((hts (proxSel G t x)) ▸ div_le_div_of_nonneg_right hup hpos).trans (le_max_right _ _)⟩
  have hlim_val : -(‖x - proxSel G t x‖ ^ 2 / (2 * t * t)) =
      -(‖x - proxSel G t x‖ ^ 2) / (2 * t ^ 2) := by ring
  have hden : 2 * t * t ≠ 0 := by positivity
  have hlim1 : Tendsto (fun s ↦ -(‖x - proxSel G s x‖ ^ 2 / (2 * s * t))) (𝓝 t)
      (𝓝 (-(‖x - proxSel G t x‖ ^ 2) / (2 * t ^ 2))) := hlim_val ▸
    (((continuousAt_const.sub hcont_t).norm.pow 2).div
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const) hden).neg
  have hlim2 : Tendsto (fun s ↦ -(‖x - proxSel G t x‖ ^ 2 / (2 * s * t))) (𝓝 t)
      (𝓝 (-(‖x - proxSel G t x‖ ^ 2) / (2 * t ^ 2))) := hlim_val ▸
    (continuousAt_const.div
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const) hden).neg
  rw [hasDerivAt_iff_tendsto_slope]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [lo, min_self] using (hlim1.min hlim2).mono_left nhdsWithin_le_nhds)
    (by simpa only [hi, max_self] using (hlim1.max hlim2).mono_left nhdsWithin_le_nhds)
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)

/-- **Hamilton–Jacobi equation for the Moreau envelope** (Remark after `lemma:moreau_diffble`,
`main.tex:858-862`): without assuming Lipschitz continuity of $G$,
$\partial_t M_G^t(x) + \frac{1}{2} \|\nabla M_G^t(x)\|^2 = 0$ for $t > 0$ with $\rho_G t < 1$. -/
theorem moreauEnv_hamilton_jacobi {d : ℕ} {ρG t : ℝ} {G : Euc(d) → ℝ}
    (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (ht0 : 0 < t)
    (hρt : 0 < 1 - ρG * t) (x : Euc(d)) :
    deriv (fun s ↦ moreauEnv G s x) t + (1 / 2) * ‖gradient (moreauEnv G t) x‖ ^ 2 = 0 := by
  rw [(moreauEnv_hasDerivAt_time hG ht0 hρt x).deriv,
    (hasGradientAt_moreauEnv_small_t hG ht0 hρt x).gradient,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), mul_pow]
  field_simp; ring

end TimeDifferentiability

/-! ### 2. Time-Lipschitz Continuity of $M_G^t$ and $Z_t$ (`prop:Moreau_cont`,
`cor:cont_normalization`) -/

section TimeLipschitz

private lemma moreauEnv_sub_le_of_pos_lt {d : ℕ} {ρG c tmax a b : ℝ} {G : Euc(d) → ℝ}
    (hρG : 0 < ρG) (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (hc : ∀ y, c ≤ G y)
    (htmax : tmax < 1 / ρG) (ha : 0 < a) (hab : a ≤ b) (hb : b < tmax) (x : Euc(d)) :
    |moreauEnv G b x - moreauEnv G a x| ≤ phiBound G tmax ‖x‖ ^ 2 / 2 * (b - a) := by
  have hbdd := bddAbove_phiBound hG hc tmax ‖x‖
  have hderiv : ∀ τ ∈ Set.Icc a b,
      HasDerivWithinAt (fun s ↦ moreauEnv G s x) (-(‖x - proxSel G τ x‖ ^ 2) / (2 * τ ^ 2))
        (Set.Icc a b) τ := fun τ hτ ↦ by
    have hρτ : 0 < 1 - ρG * τ := sub_pos.2 ((lt_div_iff₀' hρG).1 ((hτ.2.trans_lt hb).trans htmax))
    exact (moreauEnv_hasDerivAt_time hG (ha.trans_le hτ.1) hρτ x).hasDerivWithinAt
  have hbound : ∀ τ ∈ Set.Ico a b,
      ‖-(‖x - proxSel G τ x‖ ^ 2) / (2 * τ ^ 2)‖ ≤ phiBound G tmax ‖x‖ ^ 2 / 2 := by
    intro τ hτ
    have hτ0 : 0 < τ := ha.trans_le hτ.1
    have hρτ : 0 < 1 - ρG * τ := sub_pos.2 ((lt_div_iff₀' hρG).1 ((hτ.2.trans hb).trans htmax))
    have hpτ : proxSel G τ x ∈ proxSet G τ x := by
      rw [proxSet_eq_singleton_small_t hG hτ0 hρτ x]; exact mem_singleton _
    have hv_le : ‖τ⁻¹ • (x - proxSel G τ x)‖ ≤ phiBound G tmax ‖x‖ := by
      rw [phiBound_def]
      exact le_csSup hbdd ⟨x, τ, proxSel G τ x, τ⁻¹ • (x - proxSel G τ x),
        le_rfl, hτ0, (hτ.2.trans hb).le, hpτ, smul_sub_mem_regSubdiff_of_mem_proxSet hτ0 hpτ, rfl⟩
    have hv_norm : ‖τ⁻¹ • (x - proxSel G τ x)‖ ^ 2 / 2 =
        ‖-(‖x - proxSel G τ x‖ ^ 2) / (2 * τ ^ 2)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ0.le), Real.norm_eq_abs, abs_div,
        abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
      field_simp
    rw [← hv_norm]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv_le 2) zero_le_two
  simpa only [Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b (right_mem_Icc.2 hab)

/-- **Time Lipschitz continuity of the Moreau envelope** (`prop:Moreau_cont`, `main.tex:864-871`,
`1799-1811`): for $\rho_G$-weakly convex ($\rho_G > 0$), bounded-below $G$, and
$t_{\max} < 1 / \rho_G$, $|M_G^t(x) - M_G^s(x)| \le \frac{1}{2} \phi(\|x\|)^2 |t - s|$ for all
$s, t \in [0, t_{\max})$ and $x \in \mathbb{R}^d$. -/
theorem moreauEnv_lipschitz_time {d : ℕ} {ρG c tmax s t : ℝ} {G : Euc(d) → ℝ}
    (hρG : 0 < ρG) (hG : NonsmoothOptimization.IsWeaklyConvex ρG G) (hc : ∀ y, c ≤ G y)
    (htmax : tmax < 1 / ρG) (hs : s ∈ Set.Ico (0 : ℝ) tmax) (ht : t ∈ Set.Ico (0 : ℝ) tmax)
    (x : Euc(d)) :
    |moreauEnv G t x - moreauEnv G s x| ≤ phiBound G tmax ‖x‖ ^ 2 / 2 * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (moreauEnv G t x), abs_sub_comm t s]; exact this ht hs (le_of_not_ge hst)
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have htend := tendsto_moreauEnv_zero_of_continuous_bddBelow
      (continuous_of_isWeaklyConvex hG) hc x
    have hlim_lhs : Tendsto (fun a ↦ |moreauEnv G t x - moreauEnv G a x|)
        (𝓝[>] 0) (𝓝 |moreauEnv G t x - moreauEnv G 0 x|) := by
      rw [moreauEnv_of_nonpos G le_rfl x]; exact (tendsto_const_nhds.sub htend).abs
    have hlim_rhs : Tendsto (fun a ↦ phiBound G tmax ‖x‖ ^ 2 / 2 * (t - a))
        (𝓝[>] 0) (𝓝 (phiBound G tmax ‖x‖ ^ 2 / 2 * |t - 0|)) := by
      rw [sub_zero, abs_of_pos hlt]
      have hsub_t : Tendsto (fun a : ℝ ↦ t - a) (𝓝 0) (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).sub
          (tendsto_id : Tendsto (fun a : ℝ ↦ a) (𝓝 0) (𝓝 0))
      exact (tendsto_const_nhds.mul hsub_t).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ a in 𝓝[>] 0, |moreauEnv G t x - moreauEnv G a x| ≤
        phiBound G tmax ‖x‖ ^ 2 / 2 * (t - a) := by
      filter_upwards [Ioo_mem_nhdsGT hlt] with a ha
      exact moreauEnv_sub_le_of_pos_lt hρG hG hc htmax ha.1 ha.2.le ht.2 x
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  · rw [abs_of_pos (sub_pos.2 hlt)]
    exact moreauEnv_sub_le_of_pos_lt hρG hG hc htmax hs0 hst ht.2 x

private lemma abs_exp_neg_dazPotential_sub_le {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax s t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (hs : s ∈ Set.Ico (0 : ℝ) tmax) (ht : t ∈ Set.Ico (0 : ℝ) tmax) (x : Euc(d)) :
    |Real.exp (-dazPotential F G s x) - Real.exp (-dazPotential F G t x)| ≤
      phiBound G tmax ‖x‖ ^ 2 / 2 * |s - t| * Real.exp (-dazPotential F G tmax x) := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (Real.exp (-dazPotential F G s x)), abs_sub_comm s t]
    exact this ht hs (le_of_not_ge hst)
  rcases hStand with ⟨_, hG0, _⟩
  rcases hAss with ⟨_, ⟨hρG, hG_wc⟩, _, _, _, htmax_lt, _⟩
  have hU_st := antitone_dazPotential F hG0 x hst
  have hexp_tmax : Real.exp (-dazPotential F G t x) ≤ Real.exp (-dazPotential F G tmax x) :=
    Real.exp_le_exp.2 (neg_le_neg (antitone_dazPotential F hG0 x ht.2.le))
  have hrew : |Real.exp (-dazPotential F G s x) - Real.exp (-dazPotential F G t x)| =
      (1 - Real.exp (-(dazPotential F G s x - dazPotential F G t x))) *
        Real.exp (-dazPotential F G t x) := by
    rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (neg_le_neg hU_st))), neg_sub, sub_mul,
      one_mul, ← Real.exp_add, show -(dazPotential F G s x - dazPotential F G t x) +
        -dazPotential F G t x = -dazPotential F G s x by ring]
  have h1exp : 1 - Real.exp (-(dazPotential F G s x - dazPotential F G t x)) ≤
      dazPotential F G s x - dazPotential F G t x := by
    linarith [Real.add_one_le_exp (-(dazPotential F G s x - dazPotential F G t x))]
  have hM_diff : dazPotential F G s x - dazPotential F G t x =
      |moreauEnv G t x - moreauEnv G s x| := by
    rw [dazPotential_def, dazPotential_def,
      abs_of_nonpos (sub_nonpos.2 (antitone_moreauEnv hG0 x hst))]; ring
  have hM_lip := moreauEnv_lipschitz_time hρG hG_wc hG0 htmax_lt hs ht x
  rw [abs_sub_comm t s] at hM_lip
  rw [hrew]
  exact mul_le_mul (h1exp.trans (hM_diff ▸ hM_lip)) hexp_tmax (Real.exp_pos _).le
    (mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (abs_nonneg _))

/-- **Time Lipschitz continuity of the Gibbs normalizer** (`cor:cont_normalization`,
`main.tex:883-899`): under `StandingPotential` and `RegularAssumptions`, the normalizer
$Z_t = \int \exp(-U^t(y))\,\mathrm{d}y$ is Lipschitz continuous on $[0, t_{\max})$ with
Lipschitz constant $\frac{1}{2} \int \phi(\|x\|)^2 \exp(-U^{t_{\max}}(x))\,\mathrm{d}x$. -/
theorem gibbsNormalizer_lipschitz_time {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax s t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (hs : s ∈ Set.Ico (0 : ℝ) tmax) (ht : t ∈ Set.Ico (0 : ℝ) tmax) :
    |gibbsNormalizer (dazPotential F G s) - gibbsNormalizer (dazPotential F G t)| ≤
      (∫ x, phiBound G tmax ‖x‖ ^ 2 * Real.exp (-dazPotential F G tmax x)) / 2 * |s - t| := by
  have hs_int := integrable_exp_neg_dazPotential hStand hAss hs.1
  have ht_int := integrable_exp_neg_dazPotential hStand hAss ht.1
  have hphi_int := hAss.2.2.2.2.2.2
  rw [gibbsNormalizer_def, gibbsNormalizer_def, ← integral_sub hs_int ht_int]
  refine (abs_integral_le_integral_abs.trans (integral_mono (hs_int.sub ht_int).abs
    (hphi_int.const_mul (|s - t| / 2)) fun x ↦ ?_)).trans_eq (by rw [integral_const_mul]; ring)
  change |Real.exp (-dazPotential F G s x) - Real.exp (-dazPotential F G t x)| ≤ _
  exact (abs_exp_neg_dazPotential_sub_le hStand hAss hs ht x).trans_eq (by ring)

end TimeLipschitz

/-! ### 3. Curve Continuity in Total Variation and Wasserstein-$p$ (`prop:curve_lipschitz`) -/

section CurveContinuity

private lemma continuous_dazPotential {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax) (ht : 0 ≤ t) :
    Continuous (dazPotential F G t) := by
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.2 fun x ↦ (hAss.1.choose_spec.1 x).continuousAt
  have hG_cont : Continuous G := continuous_of_isWeaklyConvex hAss.2.1.2
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · convert hF_cont.add hG_cont using 1; ext x; exact dazPotential_of_nonpos F G le_rfl x
  · exact hF_cont.add (continuous_moreauEnv_of_continuous_bddBelow hG_cont hStand.2.1 ht_pos)

private lemma gibbsNormalizer_dazPotential_le {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax s t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t) :
    gibbsNormalizer (dazPotential F G s) ≤ gibbsNormalizer (dazPotential F G t) := by
  rw [gibbsNormalizer_def, gibbsNormalizer_def]
  exact integral_mono (integrable_exp_neg_dazPotential hStand hAss hs)
    (integrable_exp_neg_dazPotential hStand hAss ht) fun x ↦
      Real.exp_le_exp.2 (neg_le_neg (antitone_dazPotential F hStand.2.1 x hst))

private lemma tvDist_lebesgueDensityMeasure_le {d : ℕ} {p q : Euc(d) → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p volume) (hq_int : Integrable q volume)
    (hp_pos : 0 < ∫ y, p y) (hq_pos : 0 < ∫ y, q y)
    [IsFiniteMeasure (lebesgueDensityMeasure p)] [IsFiniteMeasure (lebesgueDensityMeasure q)] :
    tvDist (lebesgueDensityMeasure p) (lebesgueDensityMeasure q) ≤
      ∫ x, |(∫ y, p y)⁻¹ * p x - (∫ y, q y)⁻¹ * q x| := by
  let p' : Euc(d) → ℝ := fun x ↦ (∫ y, p y)⁻¹ * p x
  let q' : Euc(d) → ℝ := fun x ↦ (∫ y, q y)⁻¹ * q x
  have hp'_nn : ∀ x, 0 ≤ p' x := fun x ↦ mul_nonneg (inv_nonneg.2 hp_pos.le) (hp0 x)
  have hq'_nn : ∀ x, 0 ≤ q' x := fun x ↦ mul_nonneg (inv_nonneg.2 hq_pos.le) (hq0 x)
  rw [← weightedTVDist_one]
  refine (weightedTVDist_le_iff (integrable_const 1) (integrable_const 1)
    (integral_nonneg fun _ ↦ abs_nonneg _)).2 fun h hm hle ↦ ?_
  have hI : ∀ {r : Euc(d) → ℝ} (hrm : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
      (hr_int : Integrable r volume) (hr_pos : 0 < ∫ y, r y),
      ∫ x, h x ∂lebesgueDensityMeasure r = ∫ x, ((∫ y, r y)⁻¹ * r x) * h x := by
    intro r hrm hr0 hr_int hr_pos
    rw [lebesgueDensityMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (hrm.const_mul _).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hr_pos.le) (hr0 x)), smul_eq_mul]
  have hbd : ∀ {r' : Euc(d) → ℝ} (hr'_meas : Measurable r') (hr'_nn : ∀ x, 0 ≤ r' x)
      (hr'_int : Integrable r' volume), Integrable (fun x ↦ r' x * h x) volume :=
    fun hr'_meas hr'_nn hr'_int ↦ hr'_int.mono' (hr'_meas.mul hm).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr'_nn x)]
        exact mul_le_of_le_one_right (hr'_nn x) (hle x))
  have hp_h := hbd (hp_meas.const_mul _) hp'_nn (hp_int.const_mul _)
  have hq_h := hbd (hq_meas.const_mul _) hq'_nn (hq_int.const_mul _)
  rw [hI hp_meas hp0 hp_int hp_pos, hI hq_meas hq0 hq_int hq_pos, ← integral_sub hp_h hq_h]
  refine abs_integral_le_integral_abs.trans (integral_mono (hp_h.sub hq_h).abs
    ((hp_int.const_mul _).sub (hq_int.const_mul _)).abs fun x ↦ ?_)
  change |p' x * h x - q' x * h x| ≤ |p' x - q' x|
  rw [show p' x * h x - q' x * h x = (p' x - q' x) * h x by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hle x)

private lemma integral_mul_abs_dazDensity_sub_le {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax s t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (hs : s ∈ Set.Ico (0 : ℝ) tmax) (ht : t ∈ Set.Ico (0 : ℝ) tmax)
    {g : Euc(d) → ℝ} (hg_meas : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hg_phi : Integrable (fun x ↦ g x * phiBound G tmax ‖x‖ ^ 2 *
      Real.exp (-dazPotential F G tmax x)) volume)
    (hg_exp : Integrable (fun x ↦ g x * Real.exp (-dazPotential F G tmax x)) volume) :
    ∫ x, g x * |(gibbsNormalizer (dazPotential F G s))⁻¹ * Real.exp (-dazPotential F G s x) -
        (gibbsNormalizer (dazPotential F G t))⁻¹ * Real.exp (-dazPotential F G t x)| ≤
      (|s - t| / (2 * gibbsNormalizer (dazPotential F G 0))) *
        (∫ x, g x * phiBound G tmax ‖x‖ ^ 2 * Real.exp (-dazPotential F G tmax x)) +
      ((∫ y, phiBound G tmax ‖y‖ ^ 2 * Real.exp (-dazPotential F G tmax y)) /
          (2 * gibbsNormalizer (dazPotential F G 0) ^ 2) * |s - t|) *
        (∫ x, g x * Real.exp (-dazPotential F G tmax x)) := by
  let Z0 := gibbsNormalizer (dazPotential F G 0)
  let Zs := gibbsNormalizer (dazPotential F G s)
  let Zt := gibbsNormalizer (dazPotential F G t)
  let Iphi := ∫ y, phiBound G tmax ‖y‖ ^ 2 * Real.exp (-dazPotential F G tmax y)
  have hZ0_pos : 0 < Z0 := gibbsNormalizer_dazPotential_pos hStand hAss le_rfl
  have hZs_pos : 0 < Zs := gibbsNormalizer_dazPotential_pos hStand hAss hs.1
  have hZt_pos : 0 < Zt := gibbsNormalizer_dazPotential_pos hStand hAss ht.1
  have hZ_diff : |Zs⁻¹ - Zt⁻¹| ≤ Iphi / (2 * Z0 ^ 2) * |s - t| := by
    rw [inv_sub_inv hZs_pos.ne' hZt_pos.ne', abs_div, abs_sub_comm Zt Zs,
      abs_of_pos (mul_pos hZs_pos hZt_pos)]
    have hZ0s := gibbsNormalizer_dazPotential_le hStand hAss le_rfl hs.1 hs.1
    have hZ0t := gibbsNormalizer_dazPotential_le hStand hAss le_rfl ht.1 ht.1
    calc |Zs - Zt| / (Zs * Zt)
        ≤ (Iphi / 2 * |s - t|) / (Z0 ^ 2) := div_le_div₀ (by positivity)
          (gibbsNormalizer_lipschitz_time hStand hAss hs ht) (sq_pos_of_pos hZ0_pos) (by nlinarith)
      _ = Iphi / (2 * Z0 ^ 2) * |s - t| := by ring
  have hpt : ∀ x : Euc(d),
      g x * |Zs⁻¹ * Real.exp (-dazPotential F G s x) - Zt⁻¹ * Real.exp (-dazPotential F G t x)| ≤
        (|s - t| / (2 * Z0)) * (g x * phiBound G tmax ‖x‖ ^ 2 *
          Real.exp (-dazPotential F G tmax x)) +
        (Iphi / (2 * Z0 ^ 2) * |s - t|) * (g x * Real.exp (-dazPotential F G tmax x)) := by
    intro x
    have htri : |Zs⁻¹ * Real.exp (-dazPotential F G s x) -
        Zt⁻¹ * Real.exp (-dazPotential F G t x)| ≤
        Zs⁻¹ * |Real.exp (-dazPotential F G s x) - Real.exp (-dazPotential F G t x)| +
          |Zs⁻¹ - Zt⁻¹| * Real.exp (-dazPotential F G t x) := by
      rw [show Zs⁻¹ * Real.exp (-dazPotential F G s x) - Zt⁻¹ * Real.exp (-dazPotential F G t x) =
        Zs⁻¹ * (Real.exp (-dazPotential F G s x) - Real.exp (-dazPotential F G t x)) +
          (Zs⁻¹ - Zt⁻¹) * Real.exp (-dazPotential F G t x) by ring]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_pos (inv_pos.2 hZs_pos), abs_mul, abs_of_pos (Real.exp_pos _)]
    have ht1 : Zs⁻¹ * |Real.exp (-dazPotential F G s x) - Real.exp (-dazPotential F G t x)| ≤
        (|s - t| / (2 * Z0)) * (phiBound G tmax ‖x‖ ^ 2 * Real.exp (-dazPotential F G tmax x)) :=
      (mul_le_mul (inv_anti₀ hZ0_pos (gibbsNormalizer_dazPotential_le hStand hAss le_rfl hs.1 hs.1))
        (abs_exp_neg_dazPotential_sub_le hStand hAss hs ht x) (abs_nonneg _)
        (inv_nonneg.2 hZ0_pos.le)).trans_eq (by ring)
    have ht2 : |Zs⁻¹ - Zt⁻¹| * Real.exp (-dazPotential F G t x) ≤
        (Iphi / (2 * Z0 ^ 2) * |s - t|) * Real.exp (-dazPotential F G tmax x) :=
      mul_le_mul hZ_diff (Real.exp_le_exp.2 (neg_le_neg (antitone_dazPotential F hStand.2.1 x
        ht.2.le))) (Real.exp_pos _).le (by
          have : 0 ≤ Iphi := integral_nonneg fun _ ↦ by positivity
          positivity)
    exact (mul_le_mul_of_nonneg_left (htri.trans (add_le_add ht1 ht2)) (hg0 x)).trans_eq (by ring)
  have hcs := continuous_dazPotential hStand hAss hs.1
  have hct := continuous_dazPotential hStand hAss ht.1
  have hcont_abs : Continuous fun x : Euc(d) ↦
      |Zs⁻¹ * Real.exp (-dazPotential F G s x) - Zt⁻¹ * Real.exp (-dazPotential F G t x)| := by
    fun_prop
  have hlhs_meas : AEStronglyMeasurable (fun x : Euc(d) ↦
      g x * |Zs⁻¹ * Real.exp (-dazPotential F G s x) -
        Zt⁻¹ * Real.exp (-dazPotential F G t x)|) volume :=
    (hg_meas.mul hcont_abs.measurable).aestronglyMeasurable
  have hrhs_int := (hg_phi.const_mul (|s - t| / (2 * Z0))).add
    (hg_exp.const_mul (Iphi / (2 * Z0 ^ 2) * |s - t|))
  have hlhs_int := hrhs_int.mono' hlhs_meas (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (abs_nonneg _))]; exact hpt x)
  have hadd := integral_add (hg_phi.const_mul (|s - t| / (2 * Z0)))
    (hg_exp.const_mul (Iphi / (2 * Z0 ^ 2) * |s - t|))
  simp only [integral_const_mul] at hadd
  exact (integral_mono hlhs_int hrhs_int hpt).trans_eq (by simpa only [Pi.add_apply] using hadd)

/-- **Total-variation Lipschitz continuity of the regularized Gibbs curve** (Proposition 4.22,
Part 1, `main.tex:900-923`): under `StandingPotential` and `RegularAssumptions`,
`t ↦ gibbsMeasure (dazPotential F G t)` is Lipschitz on `[0, tmax)` in Mathlib's `tvDist`
($2\sup_A |\mu(A) - \nu(A)| = \int |\mathrm{d}(\mu - \nu)|$, matching `main.tex:908`) with constant
$\frac{\mathcal{I}}{2 Z_0} \left(1 + \frac{Z_{t_{\max}}}{Z_0}\right)$. -/
theorem gibbsMeasure_lipschitz_tvDist {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax s t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (hs : s ∈ Set.Ico (0 : ℝ) tmax) (ht : t ∈ Set.Ico (0 : ℝ) tmax) :
    tvDist (gibbsMeasure (dazPotential F G s)) (gibbsMeasure (dazPotential F G t)) ≤
      ((∫ x, phiBound G tmax ‖x‖ ^ 2 * Real.exp (-dazPotential F G tmax x)) /
          (2 * gibbsNormalizer (dazPotential F G 0))) *
        (1 + gibbsNormalizer (dazPotential F G tmax) / gibbsNormalizer (dazPotential F G 0)) *
        |s - t| := by
  have hps := isProbabilityMeasure_gibbsMeasure_dazPotential hStand hAss hs.1
  have hpt := isProbabilityMeasure_gibbsMeasure_dazPotential hStand hAss ht.1
  simp only [gibbsMeasure_def] at hps hpt ⊢
  have : IsProbabilityMeasure
      (lebesgueDensityMeasure (fun y ↦ Real.exp (-dazPotential F G s y))) := hps
  have : IsProbabilityMeasure
      (lebesgueDensityMeasure (fun y ↦ Real.exp (-dazPotential F G t y))) := hpt
  have hcs := continuous_dazPotential hStand hAss hs.1
  have hct := continuous_dazPotential hStand hAss ht.1
  have hm_s : Measurable (fun y : Euc(d) ↦ Real.exp (-dazPotential F G s y)) := by fun_prop
  have hm_t : Measurable (fun y : Euc(d) ↦ Real.exp (-dazPotential F G t y)) := by fun_prop
  have htv := tvDist_lebesgueDensityMeasure_le hm_s hm_t
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_dazPotential hStand hAss hs.1)
    (integrable_exp_neg_dazPotential hStand hAss ht.1)
    (gibbsNormalizer_dazPotential_pos hStand hAss hs.1)
    (gibbsNormalizer_dazPotential_pos hStand hAss ht.1)
  have h1 := integral_mul_abs_dazDensity_sub_le hStand hAss hs ht (g := fun _ ↦ 1) measurable_const
    (fun _ ↦ zero_le_one) (by simpa only [one_mul] using hAss.2.2.2.2.2.2)
    (by simpa only [one_mul] using
      integrable_exp_neg_dazPotential hStand hAss (hs.1.trans_lt hs.2).le)
  simp only [one_mul] at h1
  rw [← gibbsNormalizer_def (dazPotential F G s), ← gibbsNormalizer_def (dazPotential F G t)] at htv
  refine htv.trans (h1.trans_eq ?_)
  rw [← gibbsNormalizer_def (dazPotential F G tmax)]
  have hZ0_ne := (gibbsNormalizer_dazPotential_pos hStand hAss le_rfl).ne'
  field_simp

/-- **Eventwise ($\sup_A$) TV Lipschitz corollary of `gibbsMeasure_lipschitz_tvDist`**: under the
$\sup_A |\mu(A) - \nu(A)|$ normalization of `main.tex:246`, the Lipschitz constant halves to
$\frac{1}{2} \cdot \frac{\mathcal{I}}{2 Z_0} \left(1 + \frac{Z_{t_{\max}}}{Z_0}\right)$. -/
theorem gibbsMeasure_lipschitz_event_tv {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax s t : ℝ}
    (hStand : StandingPotential F G) (hAss : RegularAssumptions F G ρG M tmax)
    (hs : s ∈ Set.Ico (0 : ℝ) tmax) (ht : t ∈ Set.Ico (0 : ℝ) tmax)
    {A : Set (Euc(d))} (hA : MeasurableSet A) :
    |(gibbsMeasure (dazPotential F G s)).real A - (gibbsMeasure (dazPotential F G t)).real A| ≤
      (1 / 2 : ℝ) *
        (((∫ x, phiBound G tmax ‖x‖ ^ 2 * Real.exp (-dazPotential F G tmax x)) /
            (2 * gibbsNormalizer (dazPotential F G 0))) *
          (1 + gibbsNormalizer (dazPotential F G tmax) / gibbsNormalizer (dazPotential F G 0)) *
          |s - t|) := by
  have hps := isProbabilityMeasure_gibbsMeasure_dazPotential hStand hAss hs.1
  have hpt := isProbabilityMeasure_gibbsMeasure_dazPotential hStand hAss ht.1
  set μ := gibbsMeasure (dazPotential F G s)
  set ν := gibbsMeasure (dazPotential F G t)
  have hle : ∀ {p q : Measure (Euc(d))} [IsProbabilityMeasure p] [IsProbabilityMeasure q],
      p.real A - q.real A ≤ tvDist p q / 2 := fun {p q} _ _ ↦ by
    have h_eq : etvDist p q ≤ 2 * ENNReal.ofReal (tvDist p q / 2) := le_of_eq <| by
      calc etvDist p q = ENNReal.ofReal (tvDist p q) := (ofReal_tvDist p q).symm
        _ = ENNReal.ofReal (2 * (tvDist p q / 2)) := by ring_nf
        _ = 2 * ENNReal.ofReal (tvDist p q / 2) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hA_le := (etvDist_le_two_mul_iff (by simp : p univ = q univ)).1 h_eq A hA
    have hreal : p.real A ≤ q.real A + tvDist p q / 2 := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top q A,
        ENNReal.ofReal_ne_top⟩) hA_le
      rwa [ENNReal.toReal_add (measure_ne_top q A) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg zero_le_two)] at h1
    linarith
  have h1 := hle (p := μ) (q := ν)
  have h2 := hle (p := ν) (q := μ)
  rw [tvDist_comm] at h2
  have htv := gibbsMeasure_lipschitz_tvDist hStand hAss hs ht
  rw [abs_le]
  constructor <;> linarith

private lemma totalVariation_withDensity_sub_le {d : ℕ} {μ ν : Measure (Euc(d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p' q' : Euc(d) → ℝ}
    (hp_meas : Measurable p') (hq_meas : Measurable q')
    (hp0 : ∀ x, 0 ≤ p' x) (hq0 : ∀ x, 0 ≤ q' x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (p' x)))
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (q' x))) :
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation ≤
      volume.withDensity (fun x ↦ ENNReal.ofReal |p' x - q' x|) := by
  let σ := volume.withDensity (fun x ↦ ENNReal.ofReal (min (p' x) (q' x)))
  have hσ_le_μ : σ ≤ μ := hμ ▸ withDensity_mono (.of_forall fun _ ↦
    ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hσ_le_ν : σ ≤ ν := hν ▸ withDensity_mono (.of_forall fun _ ↦
    ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hσ_le_inf : σ ≤ μ ⊓ ν := le_inf hσ_le_μ hσ_le_ν
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ hσ_le_μ
  have hsub_wd : ∀ {a b : Euc(d) → ℝ}, Measurable a → Measurable b → (∀ x, 0 ≤ a x) →
      (∀ x, 0 ≤ b x) →
      [IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (min (a x) (b x))))] →
      volume.withDensity (fun x ↦ ENNReal.ofReal (a x)) -
          volume.withDensity (fun x ↦ ENNReal.ofReal (min (a x) (b x))) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (max (a x - b x) 0)) := by
    intro a b ha hb ha0 hb0 _
    rw [← Measure.withDensity_sub_of_le (ha.min hb).ennreal_ofReal
      (.of_forall fun x ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))]
    refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Pi.sub_apply, ← ENNReal.ofReal_sub _ (le_min (ha0 x) (hb0 x))]
    congr 1
    rcases le_total (a x) (b x) with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.2 h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
  have hμ_sub : μ - σ = volume.withDensity (fun x ↦ ENNReal.ofReal (max (p' x - q' x) 0)) := by
    rw [hμ]; exact hsub_wd hp_meas hq_meas hp0 hq0
  have hν_sub : ν - σ = volume.withDensity (fun x ↦ ENNReal.ofReal (max (q' x - p' x) 0)) := by
    have hσ_eq : σ = volume.withDensity (fun x ↦ ENNReal.ofReal (min (q' x) (p' x))) := by
      simp only [σ, min_comm]
    have : IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (min (q' x) (p' x)))) := by
      rwa [← hσ_eq]
    rw [hν, hσ_eq]
    exact hsub_wd hq_meas hp_meas hq0 hp0
  have hpos_le :
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart ≤ μ - σ := by
    rw [← ProbabilityTheory.sub_inf_eq_toJordanDecomposition_posPart]
    exact Measure.sub_le_of_le_add ((Measure.sub_add_cancel_of_le hσ_le_μ).symm.trans_le
      (by gcongr))
  have hneg_le :
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart ≤ ν - σ := by
    rw [← ProbabilityTheory.sub_inf_left_eq_toJordanDecomposition_negPart]
    exact Measure.sub_le_of_le_add ((Measure.sub_add_cancel_of_le hσ_le_ν).symm.trans_le
      (by gcongr))
  rw [SignedMeasure.totalVariation]
  refine (add_le_add hpos_le hneg_le).trans_eq ?_
  have hm_pq : Measurable (fun x ↦ ENNReal.ofReal (max (p' x - q' x) 0)) := by fun_prop
  rw [hμ_sub, hν_sub, ← withDensity_add_left hm_pq]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Pi.add_apply, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  congr 1
  rcases le_total (p' x) (q' x) with h | h
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h), zero_add,
      abs_of_nonpos (sub_nonpos.2 h), neg_sub]
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h), add_zero,
      abs_of_nonneg (sub_nonneg.2 h)]

private lemma integrable_norm_rpow_mul_exp_neg_dazPotential {d : ℕ} {F G : Euc(d) → ℝ}
    {ρG M tmax p : ℝ} (hStand : StandingPotential F G)
    (hAss : RegularAssumptions F G ρG M tmax) (hp : 0 ≤ p) :
    Integrable (fun x : Euc(d) ↦ ‖x‖ ^ p * Real.exp (-dazPotential F G tmax x)) volume := by
  have htmax0 : 0 < tmax := hAss.2.2.2.2.1
  have hU_cont := continuous_dazPotential hStand hAss htmax0.le
  have hU_int := integrable_exp_neg_dazPotential hStand hAss htmax0.le
  obtain ⟨RU, hRUM, hU_conv⟩ := convexOutsideBall_dazPotential hStand hAss htmax0
  have hbdd : ∀ r : ℝ, BddAbove (dazPotential F G tmax '' Metric.closedBall (0 : Euc(d)) r) :=
    fun r ↦ (isCompact_closedBall (0 : Euc(d)) r).bddAbove_image hU_cont.continuousOn
  obtain ⟨C₀, hC₀, R₀, _, hlin⟩ :=
    linear_growth_of_convexOutsideBall (hAss.2.2.2.1.1.trans_le hRUM) hbdd hU_conv hU_int
  let N : ℕ := Nat.ceil p
  have hpow_le : ∀ u : ℝ, 0 ≤ u → u ^ p ≤ 1 + u ^ N := fun u hu ↦ by
    rcases le_or_gt u 1 with hu1 | hu1
    · exact (Real.rpow_le_one hu hu1 hp).trans (le_add_of_nonneg_right (pow_nonneg hu N))
    · linarith [(Real.rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil p)).trans_eq
        (Real.rpow_natCast u N)]
  let K : ℝ := if N = 0 then 1 else (2 * (N : ℝ) / C₀) ^ N
  have hexp_pow : ∀ u : ℝ, 0 ≤ u →
      u ^ N * Real.exp (-C₀ * u) ≤ K * Real.exp (-((C₀ / 2) * u)) := fun u hu ↦ by
    by_cases hN0 : N = 0
    · simp only [hN0, pow_zero, one_mul, ↓reduceIte, K]
      exact Real.exp_le_exp.2 (by nlinarith)
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
      let y : ℝ := (C₀ / (2 * (N : ℝ))) * u
      have hy_exp : (C₀ / (2 * (N : ℝ))) ^ N * u ^ N ≤ Real.exp ((C₀ / 2) * u) := by
        have h1 : y ^ N ≤ (Real.exp y) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) N
        rw [← mul_pow]
        refine h1.trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1; dsimp [y]; field_simp
      have hbd : u ^ N ≤ (2 * (N : ℝ) / C₀) ^ N * Real.exp ((C₀ / 2) * u) := by
        calc u ^ N = (2 * (N : ℝ) / C₀) ^ N * ((C₀ / (2 * (N : ℝ))) ^ N * u ^ N) := by
              rw [← mul_assoc, ← mul_pow, show 2 * (N : ℝ) / C₀ * (C₀ / (2 * (N : ℝ))) = 1 by
                field_simp, one_pow, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left hy_exp (by positivity)
      have hK_eq : K = (2 * (N : ℝ) / C₀) ^ N := ite_eq_right_iff.2 fun h ↦ absurd h hN0
      rw [hK_eq]
      calc u ^ N * Real.exp (-C₀ * u)
          ≤ ((2 * (N : ℝ) / C₀) ^ N * Real.exp ((C₀ / 2) * u)) * Real.exp (-C₀ * u) :=
            mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
        _ = (2 * (N : ℝ) / C₀) ^ N * Real.exp (-((C₀ / 2) * u)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let M_dom : ℝ := max (1 + K) ((max R₀ 0) ^ p * Real.exp ((C₀ / 2) * max R₀ 0))
  have hexp_int := TauCeti.integrable_exp_neg_mul_norm (E := Euc(d)) volume (half_pos hC₀)
  have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
      ‖x‖ ^ p * Real.exp (-dazPotential F G tmax x)) volume :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hp).mul
      (Real.continuous_exp.comp hU_cont.neg)).aestronglyMeasurable
  refine (hexp_int.const_mul M_dom).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.exp_pos _).le)]
  by_cases hx : R₀ ≤ ‖x‖
  · have hexp_U : Real.exp (-dazPotential F G tmax x) ≤ Real.exp (-C₀ * ‖x‖) :=
      Real.exp_le_exp.2 (by linarith [hlin x hx])
    have h1 : 1 * Real.exp (-C₀ * ‖x‖) ≤ 1 * Real.exp (-((C₀ / 2) * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [norm_nonneg x])) zero_le_one
    calc ‖x‖ ^ p * Real.exp (-dazPotential F G tmax x)
        ≤ (1 + ‖x‖ ^ N) * Real.exp (-C₀ * ‖x‖) :=
          mul_le_mul (hpow_le ‖x‖ (norm_nonneg x)) hexp_U (Real.exp_pos _).le (by positivity)
      _ = 1 * Real.exp (-C₀ * ‖x‖) + ‖x‖ ^ N * Real.exp (-C₀ * ‖x‖) := by ring
      _ ≤ 1 * Real.exp (-((C₀ / 2) * ‖x‖)) + K * Real.exp (-((C₀ / 2) * ‖x‖)) :=
          add_le_add h1 (hexp_pow ‖x‖ (norm_nonneg x))
      _ = (1 + K) * Real.exp (-((C₀ / 2) * ‖x‖)) := by ring
      _ ≤ M_dom * Real.exp (-((C₀ / 2) * ‖x‖)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hx
    have hU_nn : 0 ≤ dazPotential F G tmax x := by
      rw [dazPotential_def]; exact add_nonneg (hStand.1 x) (le_moreauEnv hStand.2.1 tmax x)
    calc ‖x‖ ^ p * Real.exp (-dazPotential F G tmax x)
        ≤ (max R₀ 0) ^ p * 1 := mul_le_mul
          (Real.rpow_le_rpow (norm_nonneg x) (hx.le.trans (le_max_left R₀ 0)) hp)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 hU_nn)) (Real.exp_pos _).le
          (Real.rpow_nonneg (le_max_right _ _) p)
      _ = (max R₀ 0) ^ p * Real.exp ((C₀ / 2) * ‖x‖) * Real.exp (-((C₀ / 2) * ‖x‖)) := by
          rw [mul_one, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (max R₀ 0) ^ p * Real.exp ((C₀ / 2) * max R₀ 0) * Real.exp (-((C₀ / 2) * ‖x‖)) := by
          gcongr; exact hx.le.trans (le_max_left R₀ 0)
      _ ≤ M_dom * Real.exp (-((C₀ / 2) * ‖x‖)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **$L^p$-Wasserstein Hölder continuity of the regularized Gibbs curve** (`prop:curve_lipschitz`
Part 2, `main.tex:901-925`): if $p \in [1, \infty)$ and
$\int \|x\|^p \phi(\|x\|)^2 \exp(-U^{t_{\max}}(x))\,\mathrm{d}x < \infty$, then $t \mapsto \pi^t$
is $1/p$-Hölder continuous on $[0, t_{\max})$ in `generalWassersteinDist p`. -/
theorem gibbsMeasure_holder_generalWassersteinDist {d : ℕ} {F G : Euc(d) → ℝ}
    {ρG M tmax p : ℝ} (hStand : StandingPotential F G)
    (hAss : RegularAssumptions F G ρG M tmax) (hp : 1 ≤ p)
    (hp_int : Integrable (fun x : Euc(d) ↦
      ‖x‖ ^ p * phiBound G tmax ‖x‖ ^ 2 * Real.exp (-dazPotential F G tmax x)) volume) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ Set.Ico (0 : ℝ) tmax, ∀ t ∈ Set.Ico (0 : ℝ) tmax,
      generalWassersteinDist p (gibbsMeasure (dazPotential F G s))
        (gibbsMeasure (dazPotential F G t)) ≤ C * |s - t| ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_exp_int := integrable_norm_rpow_mul_exp_neg_dazPotential hStand hAss hp_pos.le
  let Z0 := gibbsNormalizer (dazPotential F G 0)
  let Iphi := ∫ y, phiBound G tmax ‖y‖ ^ 2 * Real.exp (-dazPotential F G tmax y)
  let C₀ : ℝ := (∫ x, ‖x‖ ^ p * phiBound G tmax ‖x‖ ^ 2 *
      Real.exp (-dazPotential F G tmax x)) / (2 * Z0) +
    Iphi / (2 * Z0 ^ 2) * (∫ x, ‖x‖ ^ p * Real.exp (-dazPotential F G tmax x))
  have hZ0_pos : 0 < Z0 := gibbsNormalizer_dazPotential_pos hStand hAss le_rfl
  have hC₀_nn : 0 ≤ C₀ := by
    have h1 : 0 ≤ ∫ x : Euc(d), ‖x‖ ^ p * phiBound G tmax ‖x‖ ^ 2 *
        Real.exp (-dazPotential F G tmax x) := integral_nonneg fun _ ↦ by positivity
    have h2 : 0 ≤ Iphi := integral_nonneg fun _ ↦ by positivity
    have h3 : 0 ≤ ∫ x : Euc(d), ‖x‖ ^ p * Real.exp (-dazPotential F G tmax x) :=
      integral_nonneg fun _ ↦ by positivity
    dsimp [C₀]; positivity
  refine ⟨(2 ^ (p - 1) * C₀) ^ (1 / p), Real.rpow_nonneg (by positivity) _, fun s hs t ht ↦ ?_⟩
  have hps := isProbabilityMeasure_gibbsMeasure_dazPotential hStand hAss hs.1
  have hpt := isProbabilityMeasure_gibbsMeasure_dazPotential hStand hAss ht.1
  have hmass : gibbsMeasure (dazPotential F G s) Set.univ =
      gibbsMeasure (dazPotential F G t) Set.univ := by simp
  let p' : Euc(d) → ℝ := fun x ↦
    (gibbsNormalizer (dazPotential F G s))⁻¹ * Real.exp (-dazPotential F G s x)
  let q' : Euc(d) → ℝ := fun x ↦
    (gibbsNormalizer (dazPotential F G t))⁻¹ * Real.exp (-dazPotential F G t x)
  have hp'_meas : Measurable p' := (measurable_const.mul
    (Real.continuous_exp.comp (continuous_dazPotential hStand hAss hs.1).neg).measurable)
  have hq'_meas : Measurable q' := (measurable_const.mul
    (Real.continuous_exp.comp (continuous_dazPotential hStand hAss ht.1).neg).measurable)
  have hp'_nn : ∀ x, 0 ≤ p' x := fun _ ↦ mul_nonneg
    (inv_nonneg.2 (gibbsNormalizer_dazPotential_pos hStand hAss hs.1).le) (Real.exp_pos _).le
  have hq'_nn : ∀ x, 0 ≤ q' x := fun _ ↦ mul_nonneg
    (inv_nonneg.2 (gibbsNormalizer_dazPotential_pos hStand hAss ht.1).le) (Real.exp_pos _).le
  let σ : Measure (Euc(d)) := volume.withDensity (fun x ↦ ENNReal.ofReal |p' x - q' x|)
  have htv_le : ((gibbsMeasure (dazPotential F G s)).toSignedMeasure -
      (gibbsMeasure (dazPotential F G t)).toSignedMeasure).totalVariation ≤ σ :=
    totalVariation_withDensity_sub_le hp'_meas hq'_meas hp'_nn hq'_nn
      (by dsimp only [p']; rw [gibbsMeasure_def, ProbabilityTheory.lebesgueDensityMeasure_def,
        gibbsNormalizer_def])
      (by dsimp only [q']; rw [gibbsMeasure_def, ProbabilityTheory.lebesgueDensityMeasure_def,
        gibbsNormalizer_def])
  have h_dens_bound : ∀ x, |p' x - q' x| ≤ 2 * Z0⁻¹ * Real.exp (-dazPotential F G tmax x) := by
    intro x
    have hub : ∀ {r : ℝ}, r ∈ Set.Ico (0 : ℝ) tmax → (gibbsNormalizer (dazPotential F G r))⁻¹ *
        Real.exp (-dazPotential F G r x) ≤ Z0⁻¹ * Real.exp (-dazPotential F G tmax x) :=
      fun hr ↦ mul_le_mul (inv_anti₀ hZ0_pos (gibbsNormalizer_dazPotential_le hStand hAss le_rfl
        hr.1 hr.1)) (Real.exp_le_exp.2 (neg_le_neg (antitone_dazPotential F hStand.2.1 x
        hr.2.le))) (Real.exp_pos _).le (inv_nonneg.2 hZ0_pos.le)
    rw [abs_le]
    exact ⟨by linarith [hp'_nn x, hq'_nn x, hub ht], by linarith [hp'_nn x, hq'_nn x, hub hs]⟩
  have hm_abs : Measurable (fun x ↦ |p' x - q' x|) := by fun_prop
  have hm_prod : Measurable (fun x : Euc(d) ↦ |p' x - q' x| * ‖x‖ ^ p) := by fun_prop
  have hdist_σ_int : Integrable (fun x : Euc(d) ↦ dist x 0 ^ p) σ := by
    rw [integrable_withDensity_iff_integrable_smul' hm_abs.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hp_exp_int.const_mul (2 * Z0⁻¹)).mono'
      (hm_prod.aestronglyMeasurable.congr (.of_forall fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, dist_zero_right]))
      (.of_forall fun x ↦ ?_)
    rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, dist_zero_right,
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) p))]
    exact (mul_le_mul_of_nonneg_right (h_dens_bound x)
      (Real.rpow_nonneg (norm_nonneg _) p)).trans_eq (by ring)
  have hW_le := generalWassersteinDist_rpow_max_one_le_integral_totalVariation hp_pos hmass
    (0 : Euc(d)) (hdist_σ_int.mono_measure htv_le)
  have hτ_le_σ := integral_mono_measure htv_le
    (.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg p) hdist_σ_int
  have hσ_eq : ∫ x, dist x 0 ^ p ∂σ = ∫ x, ‖x‖ ^ p * |p' x - q' x| := by
    rw [integral_withDensity_eq_integral_toReal_smul hm_abs.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, dist_zero_right, mul_comm]
  have hweighted := integral_mul_abs_dazDensity_sub_le hStand hAss hs ht (g := fun x ↦ ‖x‖ ^ p)
    (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable
    (fun x ↦ Real.rpow_nonneg (norm_nonneg x) p) hp_int hp_exp_int
  have hpow_le : generalWassersteinDist p (gibbsMeasure (dazPotential F G s))
      (gibbsMeasure (dazPotential F G t)) ^ p ≤ (2 ^ (p - 1) * C₀) * |s - t| := by
    rw [max_eq_left hp] at hW_le
    exact hW_le.trans ((mul_le_mul_of_nonneg_left (hτ_le_σ.trans (hσ_eq ▸ hweighted))
      (Real.rpow_nonneg zero_le_two _)).trans_eq (by dsimp [C₀, Z0, Iphi, p', q']; ring))
  have hW_nn : 0 ≤ generalWassersteinDist p (gibbsMeasure (dazPotential F G s))
      (gibbsMeasure (dazPotential F G t)) := ENNReal.toReal_nonneg
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg hW_nn p) hpow_le (div_nonneg zero_le_one hp_pos.le)
  rw [one_div, Real.rpow_rpow_inv hW_nn hp_pos.ne',
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) hC₀_nn) (abs_nonneg _),
    ← one_div] at hrpow
  exact hrpow

end CurveContinuity

/-! ### 4. Gaussian Case Study (Remark 4.23) -/

section GaussianCaseStudy

/-- Explicit Moreau envelope of $G(x) = \frac{1}{2} \|x\|^2$ for $t \ge 0$ (Remark 4.23,
`main.tex:929`): $M_G^t(x) = \frac{\|x\|^2}{2(1+t)}$. -/
theorem moreauEnv_half_norm_sq {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    moreauEnv (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) t x = ‖x‖ ^ 2 / (2 * (1 + t)) := by
  rw [moreauEnv_def, TauCeti.moreauEnvelope_half_norm_sq, Real.coe_toNNReal t ht]

/-- Exact Gibbs normalizer for $M_G^t(x) = \frac{\|x\|^2}{2(1+t)}$ (Remark 4.23,
`main.tex:929`, correcting $(2\pi(1+t)^2)^{d/2}$ to $(2\pi(1+t))^{d/2}$):
$Z_t = (2 \pi (1 + t))^{d / 2}$ for all $d \in \mathbb{N}$ and $t \ge 0$. -/
theorem gibbsNormalizer_half_norm_sq {d : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    gibbsNormalizer (moreauEnv (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) t) =
      (2 * Real.pi * (1 + t)) ^ ((d : ℝ) / 2) := by
  rw [gibbsNormalizer_def]
  have hcongr : ∫ y : Euc(d), Real.exp (-moreauEnv (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) t y) =
      ∫ y : Euc(d), Real.exp (-(‖y‖ ^ 2 / (2 * (1 + t)))) :=
    integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [moreauEnv_half_norm_sq ht y])
  have hemp := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [hcongr, ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp hemp
    (fun y : Euc(d) ↦ Real.exp (-(‖y‖ ^ 2 / (2 * (1 + t)))))]
  let b : ℝ := (2 * (1 + t))⁻¹
  have hprod : ∫ x : Fin d → ℝ,
      Real.exp (-(‖WithLp.toLp 2 x‖ ^ 2 / (2 * (1 + t)))) =
      ∫ x : Fin d → ℝ, ∏ i : Fin d, Real.exp (-b * (x i) ^ 2) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : -((∑ i : Fin d, (WithLp.toLp 2 x i) ^ 2) / (2 * (1 + t))) =
        ∑ i : Fin d, -b * (x i) ^ 2 := by
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [b]; ring
    rw [hsum, Real.exp_sum]
  rw [hprod, integral_fintype_prod_volume_eq_pow (fun u : ℝ ↦ Real.exp (-b * u ^ 2)),
    Fintype.card_fin, integral_gaussian,
    show Real.pi / b = 2 * Real.pi * (1 + t) by dsimp [b]; field_simp,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Exact proximal gradient envelope $\phi(s)$ for $G(x) = \frac{1}{2} \|x\|^2$ (`main.tex:402`,
`929`): for $t_{\max} > 0$, $\phi(s) = \max(s, 0)$ when $d > 0$ (and $0$ when $d = 0$). -/
theorem phiBound_half_norm_sq {d : ℕ} {tmax : ℝ} (htmax : 0 < tmax) (s : ℝ) :
    phiBound (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) tmax s = if 0 < d then max s 0 else 0 := by
  let G : Euc(d) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  have hprox : ∀ (t : ℝ) (x : Euc(d)), 0 < t → proxSet G t x = {(1 + t)⁻¹ • x} := fun t x ht ↦ by
    rw [proxSet_def, TauCeti.moreauYosidaResolvent_half_norm_sq, Real.coe_toNNReal t ht.le]
  have hsub : ∀ q : Euc(d), regSubdiff G q = {q} := fun q ↦ by
    have hgrad : HasGradientAt G q q := by
      have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := Euc(d)) 1 0 q
      rw [one_div, one_smul] at h
      convert h using 1; ext y; ring
    exact regSubdiff_eq_singleton_of_hasGradientAt hgrad
  have hset_char : ∀ r : ℝ, r ∈ {r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)),
      ‖x‖ ≤ s ∧ 0 < t ∧ t ≤ tmax ∧ q ∈ proxSet G t x ∧ p ∈ regSubdiff G q ∧ r = ‖p‖} ↔
      ∃ (x : Euc(d)) (t : ℝ), ‖x‖ ≤ s ∧ 0 < t ∧ t ≤ tmax ∧ r = (1 + t)⁻¹ * ‖x‖ := fun r ↦ by
    constructor
    · rintro ⟨x, t, q, p, hx, ht0, htt, hq, hp, rfl⟩
      rw [hprox t x ht0, mem_singleton_iff] at hq; subst hq
      rw [hsub _, mem_singleton_iff] at hp; subst hp
      exact ⟨x, t, hx, ht0, htt,
        by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]⟩
    · rintro ⟨x, t, hx, ht0, htt, rfl⟩
      refine ⟨x, t, (1 + t)⁻¹ • x, (1 + t)⁻¹ • x, hx, ht0, htt, ?_, ?_, ?_⟩
      · rw [hprox t x ht0, mem_singleton_iff]
      · rw [hsub _, mem_singleton_iff]
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [lt_self_iff_false, ↓reduceIte, phiBound_def]
    refine le_antisymm (Real.sSup_le (fun r hr ↦ ?_) le_rfl)
      (Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _)
    rcases (hset_char r).1 hr with ⟨x, _, _, _, _, rfl⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    simp only [hd_pos, ↓reduceIte, phiBound_def]
    by_cases hs0 : s < 0
    · rw [max_eq_right hs0.le]
      have hemp : {r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)),
          ‖x‖ ≤ s ∧ 0 < t ∧ t ≤ tmax ∧ q ∈ proxSet G t x ∧ p ∈ regSubdiff G q ∧ r = ‖p‖} =
          ∅ := by
        ext r; simp only [mem_empty_iff_false, iff_false]
        rintro ⟨x, _, _, _, hx, _⟩; linarith [norm_nonneg x]
      rw [hemp, Real.sSup_empty]
    · push Not at hs0
      rw [max_eq_left hs0]
      have hbd : ∀ r ∈ {r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)), ‖x‖ ≤ s ∧ 0 < t ∧
          t ≤ tmax ∧ q ∈ proxSet G t x ∧ p ∈ regSubdiff G q ∧ r = ‖p‖}, r ≤ s := fun r hr ↦ by
        rcases (hset_char r).1 hr with ⟨x, t, hx, ht0, _, rfl⟩
        exact (mul_le_of_le_one_left (norm_nonneg x) (inv_le_one_of_one_le₀ (by linarith))).trans hx
      refine le_antisymm (Real.sSup_le hbd hs0) ?_
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let x₀ : Euc(d) := EuclideanSpace.single ⟨0, hd_pos⟩ s
        have hx₀ : ‖x₀‖ = s := by
          simp [x₀, EuclideanSpace.single, PiLp.norm_single, abs_of_pos hs_pos]
        let t₀ : ℝ := min tmax (ε / (2 * s))
        have ht₀_pos : 0 < t₀ := lt_min htmax (by positivity)
        have hle_sup := le_csSup ⟨s, hbd⟩ ((hset_char ((1 + t₀)⁻¹ * s)).2
          ⟨x₀, t₀, hx₀.le, ht₀_pos, min_le_left _ _, by rw [hx₀]⟩)
        have h1t : 0 < 1 + t₀ := by linarith
        have hst : s * t₀ ≤ ε / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
          hs_pos.le).trans_eq (by field_simp)
        have hgap : s - (1 + t₀)⁻¹ * s = (s * t₀) / (1 + t₀) := by field_simp; ring
        have hdiv : (s * t₀) / (1 + t₀) ≤ s * t₀ :=
          div_le_self (mul_nonneg hs_pos.le ht₀_pos.le) (by linarith)
        linarith

/-- Exact consistency-integral constant $\mathcal{I} = \int_{\mathbb{R}^d} \phi(\|x\|)^2
\exp(-M_G^{t_{\max}}(x))\,\mathrm{d}x$ for $G(x) = \frac{1}{2}\|x\|^2$ (Remark 4.23,
`main.tex:929`, correcting $\mathcal{I} = Z_{t_{\max}}$ to $\mathcal{I} = d (1 + t_{\max})
Z_{t_{\max}}$). -/
theorem integral_phiBound_sq_half_norm_sq {d : ℕ} {tmax : ℝ} (htmax : 0 < tmax) :
    ∫ x : Euc(d), phiBound (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) tmax ‖x‖ ^ 2 *
        Real.exp (-moreauEnv (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) tmax x) =
      (d : ℝ) * (1 + tmax) * (2 * Real.pi * (1 + tmax)) ^ ((d : ℝ) / 2) := by
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : ∀ x : Euc(0), phiBound (fun y : Euc(0) ↦ ‖y‖ ^ 2 / 2) tmax ‖x‖ ^ 2 *
        Real.exp (-moreauEnv (fun y : Euc(0) ↦ ‖y‖ ^ 2 / 2) tmax x) = 0 := fun x ↦ by
      simp [phiBound_half_norm_sq htmax ‖x‖]
    simp_rw [h0]
    simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hcongr : ∫ x : Euc(d), phiBound (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) tmax ‖x‖ ^ 2 *
        Real.exp (-moreauEnv (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) tmax x) =
      ∫ x : Euc(d), ‖x‖ ^ 2 * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + tmax)))) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    simp only [phiBound_half_norm_sq htmax ‖x‖, hd_pos, ↓reduceIte,
      max_eq_left (norm_nonneg x), moreauEnv_half_norm_sq htmax.le x]
  have hemp := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [hcongr, ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp hemp
    (fun x : Euc(d) ↦ ‖x‖ ^ 2 * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + tmax)))))]
  let b : ℝ := (2 * (1 + tmax))⁻¹
  have hb : 0 < b := by positivity
  let g : ℝ → ℝ := fun u ↦ Real.exp (-b * u ^ 2)
  have hrewrite : (fun x : Fin d → ℝ ↦
      ‖WithLp.toLp 2 x‖ ^ 2 * Real.exp (-(‖WithLp.toLp 2 x‖ ^ 2 / (2 * (1 + tmax))))) =
      fun x : Fin d → ℝ ↦ ∑ i : Fin d, ∏ j : Fin d,
        (if j = i then (x j) ^ 2 * g (x j) else g (x j)) := by
    ext x
    rw [EuclideanSpace.real_norm_sq_eq]
    have hnorm_x : ∑ j : Fin d, (WithLp.toLp 2 x j) ^ 2 = ∑ j : Fin d, (x j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.toLp_apply]
    have hexp_prod : Real.exp (-((∑ j : Fin d, (x j) ^ 2) / (2 * (1 + tmax)))) =
        ∏ j : Fin d, g (x j) := by
      have hsum : -((∑ j : Fin d, (x j) ^ 2) / (2 * (1 + tmax))) =
          ∑ j : Fin d, -b * (x j) ^ 2 := by
        rw [Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [b]; ring
      rw [hsum, Real.exp_sum]
    rw [hnorm_x, hexp_prod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ if j = i then (x j) ^ 2 * g (x j) else g (x j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ g (x j)) (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        (if j = i then (x j) ^ 2 * g (x j) else g (x j)) =
        ∏ j ∈ Finset.univ.erase i, g (x j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.1 hj).1]
    rw [hrest]; ring
  have hg_int : Integrable g volume := integrable_exp_neg_mul_sq hb
  have hx2g_int : Integrable (fun u : ℝ ↦ u ^ 2 * g u) volume := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hint_term : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦
      ∏ j : Fin d, (if j = i then (x j) ^ 2 * g (x j) else g (x j))) volume := fun i ↦
    Integrable.fintype_prod (f := fun j u ↦ if j = i then u ^ 2 * g u else g u)
      (μ := fun _ ↦ volume) fun j ↦ by
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte]; exact hx2g_int
        · simp only [hji, ↓reduceIte]; exact hg_int
  have h1d_g : ∫ u : ℝ, g u = √(2 * Real.pi * (1 + tmax)) := by
    rw [show g = fun u ↦ Real.exp (-b * u ^ 2) from rfl, integral_gaussian,
      show Real.pi / b = 2 * Real.pi * (1 + tmax) by dsimp [b]; field_simp]
  have h1d_x2g : ∫ u : ℝ, u ^ 2 * g u = (1 + tmax) * √(2 * Real.pi * (1 + tmax)) := by
    let v : ℝ≥0 := ⟨(2 * b)⁻¹, by positivity⟩
    have hv_coe : (v : ℝ) = 1 + tmax := by
      change (2 * b)⁻¹ = 1 + tmax
      dsimp [b]; field_simp
    have hv : v ≠ 0 := by rw [← NNReal.coe_ne_zero, hv_coe]; positivity
    have hmom := TauCeti.Probability.integral_sq_gaussianReal 0 v
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv] at hmom
    have hpdf_eq : ∀ u : ℝ, gaussianPDFReal 0 v u • u ^ 2 =
        (√(2 * Real.pi * (1 + tmax)))⁻¹ * (u ^ 2 * g u) := fun u ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_def]
      dsimp only
      rw [sub_zero, smul_eq_mul, hv_coe,
        show -(u ^ 2) / (2 * (1 + tmax)) = -b * u ^ 2 by dsimp [b]; ring]
      ring
    simp_rw [hpdf_eq, integral_const_mul] at hmom
    rw [hv_coe, zero_pow two_ne_zero, add_zero] at hmom
    have hsqrt_pos : 0 < √(2 * Real.pi * (1 + tmax)) := by positivity
    calc ∫ u : ℝ, u ^ 2 * g u
        = √(2 * Real.pi * (1 + tmax)) *
            ((√(2 * Real.pi * (1 + tmax)))⁻¹ * ∫ u : ℝ, u ^ 2 * g u) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
      _ = (1 + tmax) * √(2 * Real.pi * (1 + tmax)) := by rw [hmom, mul_comm]
  rw [hrewrite, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  have hterm_val : ∀ i : Fin d,
      (∫ x : Fin d → ℝ, ∏ j : Fin d, (if j = i then (x j) ^ 2 * g (x j) else g (x j))) =
        (1 + tmax) * (2 * Real.pi * (1 + tmax)) ^ ((d : ℝ) / 2) := fun i ↦ by
    rw [integral_fintype_prod_volume_eq_prod (fun j u ↦ if j = i then u ^ 2 * g u else g u)]
    have hprod_eval : (∏ j : Fin d, ∫ u : ℝ, if j = i then u ^ 2 * g u else g u) =
        ∏ j : Fin d, if j = i then (1 + tmax) * √(2 * Real.pi * (1 + tmax)) else
          √(2 * Real.pi * (1 + tmax)) :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, h1d_x2g]
        · simp only [hji, ↓reduceIte, h1d_g]
    rw [hprod_eval, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        if j = i then (1 + tmax) * √(2 * Real.pi * (1 + tmax)) else
          √(2 * Real.pi * (1 + tmax))) =
        ∏ _ ∈ Finset.univ.erase i, √(2 * Real.pi * (1 + tmax)) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.1 hj).1]
    rw [hrest, mul_assoc (1 + tmax),
      Finset.mul_prod_erase Finset.univ (fun _ ↦ √(2 * Real.pi * (1 + tmax))) (Finset.mem_univ i),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity)]
    rw [show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]
  simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Exact TV Lipschitz constant in Remark 4.23 (`main.tex:929-931`, correcting the arithmetic to
$\frac{d}{2}(1+t_{\max})^{d/2+1}(1+(1+t_{\max})^{d/2})$) for $F \equiv 0$,
$G(x) = \frac{1}{2}\|x\|^2$. -/
theorem lipschitzConstant_half_norm_sq {d : ℕ} {tmax : ℝ} (htmax : 0 < tmax) :
    ((∫ x : Euc(d), phiBound (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) tmax ‖x‖ ^ 2 *
        Real.exp (-moreauEnv (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) tmax x)) /
        (2 * gibbsNormalizer (moreauEnv (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) 0))) *
      (1 + gibbsNormalizer (moreauEnv (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) tmax) /
        gibbsNormalizer (moreauEnv (fun y : Euc(d) ↦ ‖y‖ ^ 2 / 2) 0)) =
      (d : ℝ) / 2 * (1 + tmax) ^ ((d : ℝ) / 2 + 1) * (1 + (1 + tmax) ^ ((d : ℝ) / 2)) := by
  rw [integral_phiBound_sq_half_norm_sq htmax, gibbsNormalizer_half_norm_sq htmax.le,
    gibbsNormalizer_half_norm_sq le_rfl]
  simp only [add_zero, mul_one]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h1t_pos : 0 < 1 + tmax := by linarith
  have hmul : (2 * Real.pi * (1 + tmax)) ^ ((d : ℝ) / 2) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) * (1 + tmax) ^ ((d : ℝ) / 2) :=
    Real.mul_rpow h2pi_pos.le h1t_pos.le
  have h2pi_ne : (2 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi_pos _).ne'
  rw [hmul]
  have h1 : (d : ℝ) * (1 + tmax) *
      ((2 * Real.pi) ^ ((d : ℝ) / 2) * (1 + tmax) ^ ((d : ℝ) / 2)) /
      (2 * (2 * Real.pi) ^ ((d : ℝ) / 2)) =
      (d : ℝ) / 2 * ((1 + tmax) * (1 + tmax) ^ ((d : ℝ) / 2)) := by
    rw [show (d : ℝ) * (1 + tmax) *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) * (1 + tmax) ^ ((d : ℝ) / 2)) =
        (d : ℝ) * ((1 + tmax) * (1 + tmax) ^ ((d : ℝ) / 2)) *
          (2 * Real.pi) ^ ((d : ℝ) / 2) by ring,
      mul_div_mul_right ((d : ℝ) * ((1 + tmax) * (1 + tmax) ^ ((d : ℝ) / 2))) 2 h2pi_ne]
    ring
  have h2 : (2 * Real.pi) ^ ((d : ℝ) / 2) * (1 + tmax) ^ ((d : ℝ) / 2) /
      (2 * Real.pi) ^ ((d : ℝ) / 2) = (1 + tmax) ^ ((d : ℝ) / 2) :=
    mul_div_cancel_left₀ _ h2pi_ne
  rw [h1, h2, Real.rpow_add h1t_pos, Real.rpow_one, mul_comm ((1 + tmax) ^ ((d : ℝ) / 2)) _]

end GaussianCaseStudy

end Papers.arxiv_2503_22258
