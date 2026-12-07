module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Linde, "An improved bound for the
   ground state of a Schrödinger operator on a loop", arXiv:2504.20229 (v2),
   https://arxiv.org/abs/2504.20229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2504_20229.Defs
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

/-!
# Total Variation Lower Bound and Dual Use Corollary

This module formalizes Section 3.3 and Section 6 of Helmut Linde's paper *An improved bound for
the ground state energy of a Schrödinger operator on a loop* (`arXiv:2504.20229v2`):

1. **Lemma 3.2** (`lower_bound_variation_f` and its Sobolev $W^{1,1}$ wrapper
   `lower_bound_variation_w1p`): sharp lower bound on the total variation `totalVariation f` of an
   absolutely continuous $\pi$-anti-periodic function $f$ satisfying vanishing first Fourier
   coefficients and sign/lower-bound conditions on $[0, \pi]$. The proof follows the four-step
   reduction $t_x \to f_1 \to f_2 \to f_3 \to f_4$ of Section 6.
2. **Corollary 3.1** (`relaxed_lower_bound_variation_f`): relaxed bound depending only on the
   interval width $\tau_2 - \tau_1$, via the exact trigonometric identity
   `sin_half_add_sub_sin_half_sub`.
3. **Corollary 3.2** (`dual_use_corollary`): combining the upper bound `totalVariation f ≤ 2π`
   with the relaxed lower bound yields $\delta < (\pi - 2\nu) G(\Delta)$ for
   $\tau_2 - \tau_1 \le \Delta \le \pi / 2$.
4. **Source erratum & non-vacuity**: `erratum_lower_bound_closed_interval_unsatisfiable` records
   that the literal closed-left-endpoint condition `∀ t ∈ Ico τ₂ (π/2), 0 < f t` in Lemma 3.2
   contradicts `f τ₂ = 0`, while `exists_witness_lower_bound_variation_f` exhibits an explicit
   smooth trigonometric polynomial satisfying all repaired hypotheses together with
   `totalVariation f ≤ 2π`.

## Main declarations

* `Papers.arxiv_2504_20229.lower_bound_variation_f`
* `Papers.arxiv_2504_20229.lower_bound_variation_w1p`
* `Papers.arxiv_2504_20229.sin_half_add_sub_sin_half_sub`
* `Papers.arxiv_2504_20229.relaxed_lower_bound_variation_f`
* `Papers.arxiv_2504_20229.dual_use_corollary`
* `Papers.arxiv_2504_20229.erratum_lower_bound_closed_interval_unsatisfiable`
* `Papers.arxiv_2504_20229.exists_witness_lower_bound_variation_f`

## Source correspondence

* `main.tex` (`arXiv:2504.20229v2`):
  * Lemma 3.2 (`lem:lower_bounb_variation_f`, Section 3.3 & Section 6): `lower_bound_variation_f`,
    `lower_bound_variation_w1p`.
  * Corollary 3.1 (`cor:relaxed_bound_variation_f`): `sin_half_add_sub_sin_half_sub`,
    `relaxed_lower_bound_variation_f`.
  * Corollary 3.2 (`cor:dual_use`): `dual_use_corollary`.

## Formalization Notes

In `arXiv:2504.20229v2` (`main.tex:213-214`), Lemma 3.2 simultaneously requires $\hat f(\tau_2) = 0$
and $\hat f(t) > 0$ on $[\tau_2, \pi/2)$ (closed left endpoint), which is mutually inconsistent
(`erratum_lower_bound_closed_interval_unsatisfiable`); the proof at `main.tex:899` uses the open
left endpoint $(\tau_2, \pi/2)$, as formalized in `lower_bound_variation_f` and witnessed in
`exists_witness_lower_bound_variation_f`. See `README.md#formalization-notes`.
-/

public section

open Real Set MeasureTheory Filter Topology

namespace Papers.arxiv_2504_20229

/-! ### 1. Elementary Integral, Rearrangement, and Linear-System Helpers -/

private lemma cont_pos_part {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ max (f t) 0) s :=
  hf.sup continuousOn_const

private lemma cont_neg_part {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ max (-f t) 0) s :=
  hf.neg.sup continuousOn_const

private lemma cont_neg_cos (s : Set ℝ) : ContinuousOn (fun t ↦ -Real.cos t) s :=
  Real.continuous_cos.neg.continuousOn

private lemma ii_of_cont (c d : ℝ) {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable g volume c d :=
  (hg.mono (Icc_subset_Icc hac hdb)).intervalIntegrable_of_Icc hcd

private lemma ii_mul (c d : ℝ) {g w : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable (fun t ↦ g t * w t) volume c d :=
  ((hg.mono (Icc_subset_Icc hac hdb)).mul
    (hw.mono (Icc_subset_Icc hac hdb))).intervalIntegrable_of_Icc hcd

private lemma integral_eq_zero_of_eq_zero_on {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ∀ t ∈ Ioc a b, g t = 0) : ∫ t in a..b, g t = 0 := by
  rw [← intervalIntegral.integral_zero (a := a) (b := b)]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  rw [uIoc_of_le hab] at ht
  exact hz t ht

private lemma sin_le_sin_half_pi {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi / 2) : Real.sin x ≤ Real.sin y :=
  Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [Real.pi_pos], hy⟩ hxy

private lemma sin_lt_sin_half_pi {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi / 2) : Real.sin x < Real.sin y :=
  Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [Real.pi_pos], hy⟩ hxy

private lemma cos_le_cos_pi {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi) : Real.cos y ≤ Real.cos x :=
  Real.strictAntiOn_cos.antitoneOn ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy

private lemma cos_lt_cos_pi {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi) : Real.cos y < Real.cos x :=
  Real.strictAntiOn_cos ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy

private lemma integral_pos_of_continuousOn_nonneg {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hge : ∀ t ∈ Icc a b, 0 ≤ g t) (hc : c ∈ Icc a b) (hpos : 0 < g c) :
    0 < ∫ t in a..b, g t := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab continuousOn_const hg (fun x hx ↦ hge x (Ioc_subset_Icc_self hx)) ⟨c, hc, hpos⟩
  simpa only [intervalIntegral.integral_zero] using h

private lemma integral_zero_two_pi_eq_two_mul_of_pi_periodic {g : ℝ → ℝ}
    (hper : ∀ t : ℝ, g (t + Real.pi) = g t)
    (hint₁ : IntervalIntegrable g volume 0 Real.pi)
    (hint₂ : IntervalIntegrable g volume Real.pi (2 * Real.pi)) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 2 * ∫ t in (0 : ℝ)..Real.pi, g t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  have hshift : ∫ t in Real.pi..(2 * Real.pi), g t = ∫ t in (0 : ℝ)..Real.pi, g t := by
    have h1 := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun t _ ↦ hper t
  rw [hshift]; ring

private lemma totalVariation_eq_two_mul_pi {f : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval f 0 (2 * Real.pi))
    (hanti : ∀ t : ℝ, f (t + Real.pi) = -f t) :
    totalVariation f = 2 * ∫ t in (0 : ℝ)..Real.pi, |deriv f t| := by
  rw [totalVariation_def]
  have hint : IntervalIntegrable (fun t ↦ |deriv f t|) volume 0 (2 * Real.pi) :=
    hac.intervalIntegrable_deriv.abs
  have hsub₁ : uIcc (0 : ℝ) Real.pi ⊆ uIcc 0 (2 * Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le (by positivity)]
    exact Icc_subset_Icc_right (by linarith [Real.pi_pos])
  have hsub₂ : uIcc Real.pi (2 * Real.pi) ⊆ uIcc 0 (2 * Real.pi) := by
    rw [uIcc_of_le (by linarith [Real.pi_pos]), uIcc_of_le (by positivity)]
    exact Icc_subset_Icc_left Real.pi_pos.le
  refine integral_zero_two_pi_eq_two_mul_of_pi_periodic (fun t ↦ ?_)
    (hint.mono_set hsub₁) (hint.mono_set hsub₂)
  have h1 : (fun u ↦ f (u + Real.pi)) = -f := funext hanti
  have h2 : deriv (fun u ↦ f (u + Real.pi)) t = deriv f (t + Real.pi) :=
    deriv_comp_add_const f Real.pi t
  rw [← h2, h1, deriv.neg, abs_neg]

private lemma fourier_zero_pi_of_anti {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hanti : ∀ t : ℝ, f (t + Real.pi) = -f t)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin t = 0)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos t = 0) :
    (∫ t in (0 : ℝ)..Real.pi, f t * Real.sin t = 0) ∧
    (∫ t in (0 : ℝ)..Real.pi, f t * Real.cos t = 0) := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have h2pi : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hsin' := integral_zero_two_pi_eq_two_mul_of_pi_periodic (g := fun t ↦ f t * Real.sin t)
    (fun t ↦ by rw [hanti, Real.sin_add_pi]; ring)
    (ii_mul 0 Real.pi hcont Real.continuous_sin.continuousOn le_rfl hpi h2pi)
    (ii_mul Real.pi (2 * Real.pi) hcont Real.continuous_sin.continuousOn hpi h2pi le_rfl)
  have hcos' := integral_zero_two_pi_eq_two_mul_of_pi_periodic (g := fun t ↦ f t * Real.cos t)
    (fun t ↦ by rw [hanti, Real.cos_add_pi]; ring)
    (ii_mul 0 Real.pi hcont Real.continuous_cos.continuousOn le_rfl hpi h2pi)
    (ii_mul Real.pi (2 * Real.pi) hcont Real.continuous_cos.continuousOn hpi h2pi le_rfl)
  constructor <;> linarith

private lemma abs_sub_le_integral_abs_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hac : AbsolutelyContinuousOnInterval f 0 (2 * Real.pi))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    |f b - f a| ≤ ∫ t in a..b, |deriv f t| := by
  have hsub : uIcc a b ⊆ uIcc 0 (2 * Real.pi) := by
    rw [uIcc_of_le hab, uIcc_of_le (by positivity)]
    exact Icc_subset_Icc ha hb
  rw [← (hac.mono hsub).integral_deriv_eq_sub]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := deriv f) hab

private lemma solve_2x2_unit_square {a_s b_s c_s a_c b_c c_c : ℝ}
    (ha_s : 0 ≤ a_s) (hc_s : 0 < c_s) (hb_c : 0 ≤ b_c) (hc_c : 0 < c_c)
    (hs11 : a_s - b_s + c_s < 0) (hc11 : 0 < a_c - b_c - c_c) :
    ∃ ν₁ ν₂ : ℝ, 0 < ν₁ ∧ ν₁ < 1 ∧ 0 < ν₂ ∧ ν₂ < 1 ∧
      ν₁ * a_s - ν₂ * b_s + c_s = 0 ∧ ν₁ * a_c - ν₂ * b_c - c_c = 0 := by
  have hbs : 0 < b_s := by linarith
  have hac : 0 < a_c := by linarith
  set det := b_s * a_c - a_s * b_c
  have hdet : 0 < det := by dsimp [det]; nlinarith
  refine ⟨(b_c * c_s + b_s * c_c) / det, (a_c * c_s + a_s * c_c) / det,
    div_pos (by nlinarith) hdet, (div_lt_one hdet).2 (by dsimp [det]; nlinarith),
    div_pos (by nlinarith) hdet, (div_lt_one hdet).2 (by dsimp [det]; nlinarith),
    ?_, ?_⟩ <;> (field_simp [hdet.ne']; dsimp [det]; ring)

private lemma weighted_balance_lt {g₁ g₂ w : ℝ → ℝ} {a c b : ℝ}
    (hac : a < c) (hcb : c < b)
    (hg₁ : ContinuousOn g₁ (Icc a c)) (hg₂ : ContinuousOn g₂ (Icc c b))
    (hw : ContinuousOn w (Icc a b))
    (hg₁_nn : ∀ t ∈ Icc a c, 0 ≤ g₁ t) (hg₂_nn : ∀ t ∈ Icc c b, 0 ≤ g₂ t)
    (hg₁a : 0 < g₁ a) (heq : ∫ t in a..c, g₁ t = ∫ t in c..b, g₂ t)
    (hw₁ : ∀ t ∈ Icc a c, w t ≤ w c) (hwa : w a < w c) (hw₂ : ∀ t ∈ Icc c b, w c ≤ w t) :
    ∫ t in a..c, g₁ t * w t < ∫ t in c..b, g₂ t * w t := by
  have hi1 : IntervalIntegrable g₁ volume a c := hg₁.intervalIntegrable_of_Icc hac.le
  have hi2 : IntervalIntegrable g₂ volume c b := hg₂.intervalIntegrable_of_Icc hcb.le
  have hiw1 := ii_mul a c hg₁ (hw.mono (Icc_subset_Icc_right hcb.le)) le_rfl hac.le le_rfl
  have hiw2 := ii_mul c b hg₂ (hw.mono (Icc_subset_Icc_left hac.le)) le_rfl hcb.le le_rfl
  have hdiff : (∫ t in c..b, g₂ t * w t) - (∫ t in a..c, g₁ t * w t) =
      (∫ t in c..b, g₂ t * (w t - w c)) + (∫ t in a..c, g₁ t * (w c - w t)) := by
    rw [show (fun t ↦ g₂ t * (w t - w c)) = fun t ↦ g₂ t * w t - w c * g₂ t by ext t; ring,
      show (fun t ↦ g₁ t * (w c - w t)) = fun t ↦ w c * g₁ t - g₁ t * w t by ext t; ring,
      intervalIntegral.integral_sub hiw2 (hi2.const_mul _),
      intervalIntegral.integral_sub (hi1.const_mul _) hiw1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, heq]
    ring
  have hp1 : 0 ≤ ∫ t in c..b, g₂ t * (w t - w c) :=
    intervalIntegral.integral_nonneg hcb.le fun t ht ↦
      mul_nonneg (hg₂_nn t ht) (sub_nonneg.2 (hw₂ t ht))
  have hp2 : 0 < ∫ t in a..c, g₁ t * (w c - w t) :=
    integral_pos_of_continuousOn_nonneg hac
      (hg₁.mul (continuousOn_const.sub (hw.mono (Icc_subset_Icc_right hcb.le))))
      (fun t ht ↦ mul_nonneg (hg₁_nn t ht) (sub_nonneg.2 (hw₁ t ht)))
      ⟨le_rfl, hac.le⟩ (mul_pos hg₁a (sub_pos.2 hwa))
  linarith

private lemma rearrangement_left_lt {g w : ℝ → ℝ} {a c b M : ℝ}
    (hac : a < c) (hcb : c < b)
    (hg : ContinuousOn g (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hg0 : ∀ t ∈ Icc a b, 0 ≤ g t) (hgM : ∀ t ∈ Icc a b, g t ≤ M)
    (hga : g a = 0) (hM : 0 < M) (heq : M * (c - a) = ∫ t in a..b, g t)
    (hw₁ : ∀ t ∈ Icc a c, w t ≤ w c) (hwa : w a < w c) (hw₂ : ∀ t ∈ Icc c b, w c ≤ w t) :
    ∫ t in a..c, M * w t < ∫ t in a..b, g t * w t := by
  have hg₁ := ii_of_cont a c hg le_rfl hac.le hcb.le
  have hg₂ := ii_of_cont c b hg hac.le hcb.le le_rfl
  have hgw₁ := ii_mul a c hg hw le_rfl hac.le hcb.le
  have hgw₂ := ii_mul c b hg hw hac.le hcb.le le_rfl
  have hsplit_g := (intervalIntegral.integral_add_adjacent_intervals hg₁ hg₂).symm
  have hsplit_gw := (intervalIntegral.integral_add_adjacent_intervals hgw₁ hgw₂).symm
  have hbal : ∫ t in a..c, (M - g t) = ∫ t in c..b, g t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hg₁,
      intervalIntegral.integral_const, smul_eq_mul]
    linarith [heq, hsplit_g]
  have hMg : ContinuousOn (fun t ↦ M - g t) (Icc a c) :=
    continuousOn_const.sub (hg.mono (Icc_subset_Icc_right hcb.le))
  have hlt := weighted_balance_lt hac hcb hMg (hg.mono (Icc_subset_Icc_left hac.le)) hw
    (fun t ht ↦ sub_nonneg.2 (hgM t ⟨ht.1, ht.2.trans hcb.le⟩))
    (fun t ht ↦ hg0 t ⟨hac.le.trans ht.1, ht.2⟩)
    (by simp [hga, hM]) hbal hw₁ hwa hw₂
  have hsub : ∫ t in a..c, (M - g t) * w t =
      (∫ t in a..c, M * w t) - ∫ t in a..c, g t * w t := by
    rw [show (fun t ↦ (M - g t) * w t) = fun t ↦ M * w t - g t * w t by ext t; ring]
    exact intervalIntegral.integral_sub ((ii_of_cont a c hw le_rfl hac.le hcb.le).const_mul M) hgw₁
  linarith [hsub, hlt, hsplit_gw]

private lemma rearrangement_right_le {g w : ℝ → ℝ} {a c b M : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hg0 : ∀ t ∈ Icc a b, 0 ≤ g t) (hgM : ∀ t ∈ Icc a b, g t ≤ M)
    (heq : M * (b - c) = ∫ t in a..b, g t)
    (hw₁ : ∀ t ∈ Icc a c, w t ≤ w c) (hw₂ : ∀ t ∈ Icc c b, w c ≤ w t) :
    ∫ t in a..b, g t * w t ≤ ∫ t in c..b, M * w t := by
  have hg₁ := ii_of_cont a c hg le_rfl hac hcb
  have hg₂ := ii_of_cont c b hg hac hcb le_rfl
  have hgw₁ := ii_mul a c hg hw le_rfl hac hcb
  have hgw₂ := ii_mul c b hg hw hac hcb le_rfl
  have hsplit_g := (intervalIntegral.integral_add_adjacent_intervals hg₁ hg₂).symm
  have hsplit_gw := (intervalIntegral.integral_add_adjacent_intervals hgw₁ hgw₂).symm
  have h1 : ∫ t in a..c, g t * w t ≤ w c * ∫ t in a..c, g t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hac hgw₁ (hg₁.const_mul _) fun t ht ↦ by
      have := hg0 t ⟨ht.1, ht.2.trans hcb⟩; have := hw₁ t ht; nlinarith
  have hMg : ContinuousOn (fun t ↦ M - g t) (Icc c b) :=
    continuousOn_const.sub (hg.mono (Icc_subset_Icc_left hac))
  have h2 : w c * ∫ t in c..b, (M - g t) ≤ ∫ t in c..b, (M - g t) * w t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hcb ((intervalIntegrable_const.sub hg₂).const_mul _)
      (ii_mul c b hMg (hw.mono (Icc_subset_Icc_left hac)) le_rfl hcb le_rfl) fun t ht ↦ by
        have := hgM t ⟨hac.trans ht.1, ht.2⟩; have := hw₂ t ht; nlinarith
  have hsub1 : ∫ t in c..b, (M - g t) = ∫ t in a..c, g t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hg₂,
      intervalIntegral.integral_const, smul_eq_mul]
    linarith [heq, hsplit_g]
  have hsub2 : ∫ t in c..b, (M - g t) * w t =
      (∫ t in c..b, M * w t) - ∫ t in c..b, g t * w t := by
    rw [show (fun t ↦ (M - g t) * w t) = fun t ↦ M * w t - g t * w t by ext t; ring]
    exact intervalIntegral.integral_sub ((ii_of_cont c b hw hac hcb le_rfl).const_mul M) hgw₂
  rw [hsub1] at h2
  linarith [h1, h2, hsub2, hsplit_gw]

private lemma integral_sin_pi_div_two_pi :
    ∫ t in (Real.pi / 2)..Real.pi, Real.sin t = 1 := by
  rw [integral_sin, Real.cos_pi_div_two, Real.cos_pi]; ring

private lemma integral_neg_cos_pi_div_two_pi :
    ∫ t in (Real.pi / 2)..Real.pi, (-Real.cos t) = 1 := by
  rw [intervalIntegral.integral_neg, integral_cos, Real.sin_pi, Real.sin_pi_div_two]; ring

/-! ### 2. Section 6 Reduction Steps for Lemma 3.2 -/

private lemma exists_balance_point {f : ℝ → ℝ} {τ₁ τ₂ δ : ℝ}
    (hcont : ContinuousOn f (Icc 0 Real.pi))
    (hsin_pi : ∫ t in (0 : ℝ)..Real.pi, f t * Real.sin t = 0)
    (hcos_pi : ∫ t in (0 : ℝ)..Real.pi, f t * Real.cos t = 0)
    (hτ : 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < Real.pi / 2) (hδ : 0 < δ)
    (hneg : ∀ t ∈ Icc 0 τ₁, f t ≤ 0)
    (hpos : ∀ t ∈ Icc τ₂ (Real.pi / 2), 0 ≤ f t)
    (hge : ∀ t ∈ Icc (Real.pi / 2) Real.pi, δ ≤ f t) :
    ∃ t_x : ℝ, τ₁ < t_x ∧ t_x < τ₂ ∧
      ∫ t in (0 : ℝ)..t_x, max (-f t) 0 = ∫ t in t_x..(Real.pi / 2), max (f t) 0 := by
  obtain ⟨hτ₁, hτ₁₂, hτ₂⟩ := hτ
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hpi2_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  let fPos : ℝ → ℝ := fun t ↦ max (f t) 0
  let fNeg : ℝ → ℝ := fun t ↦ max (-f t) 0
  have hfP : ContinuousOn fPos (Icc 0 (Real.pi / 2)) :=
    cont_pos_part (hcont.mono (Icc_subset_Icc_right hpi2_le))
  have hfN : ContinuousOn fNeg (Icc 0 (Real.pi / 2)) :=
    cont_neg_part (hcont.mono (Icc_subset_Icc_right hpi2_le))
  let h : ℝ → ℝ := fun x ↦ (∫ t in (0 : ℝ)..x, fNeg t) - ∫ t in x..(Real.pi / 2), fPos t
  have hh_cont : ContinuousOn h (Icc 0 (Real.pi / 2)) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 0) (b := Real.pi / 2) (uIcc_of_le hpi2 ▸ hfN.integrableOn_Icc)
    have h2 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := Real.pi / 2) (b := 0) (by rw [uIcc_comm, uIcc_of_le hpi2]; exact hfP.integrableOn_Icc)
    rw [uIcc_of_le hpi2] at h1; rw [uIcc_comm, uIcc_of_le hpi2] at h2
    exact h1.sub (h2.neg.congr fun x _ ↦ by
      simp only [Pi.neg_apply, intervalIntegral.integral_symm x (Real.pi / 2), neg_neg])
  have hh0 : h 0 ≤ 0 := by
    dsimp [h]; rw [intervalIntegral.integral_same, zero_sub, neg_nonpos]
    exact intervalIntegral.integral_nonneg hpi2 fun _ _ ↦ le_max_right _ _
  have hhpi : 0 ≤ h (Real.pi / 2) := by
    dsimp [h]; rw [intervalIntegral.integral_same, sub_zero]
    exact intervalIntegral.integral_nonneg hpi2 fun _ _ ↦ le_max_right _ _
  obtain ⟨t_x, htx_mem, htx_zero⟩ := intermediate_value_Icc hpi2 hh_cont ⟨hh0, hhpi⟩
  have htx_eq : ∫ t in (0 : ℝ)..t_x, fNeg t = ∫ t in t_x..(Real.pi / 2), fPos t :=
    sub_eq_zero.1 htx_zero
  have hτ₁_lt : τ₁ < t_x := by
    by_contra hnot; push Not at hnot
    have h1 : ∫ t in (0 : ℝ)..t_x, fNeg t ≤ ∫ t in (0 : ℝ)..τ₁, fNeg t := by
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (ii_of_cont 0 t_x hfN le_rfl htx_mem.1 htx_mem.2)
        (ii_of_cont t_x τ₁ hfN htx_mem.1 hnot (by linarith))
      linarith [intervalIntegral.integral_nonneg (μ := volume) hnot
        (f := fNeg) fun _ _ ↦ le_max_right _ _]
    have h2 : ∫ t in τ₁..(Real.pi / 2), fPos t = ∫ t in t_x..(Real.pi / 2), fPos t := by
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (ii_of_cont t_x τ₁ hfP htx_mem.1 hnot (by linarith))
        (ii_of_cont τ₁ (Real.pi / 2) hfP hτ₁.le (by linarith) le_rfl)
      have hz := integral_eq_zero_of_eq_zero_on hnot fun t ht ↦
        max_eq_right (hneg t ⟨htx_mem.1.trans ht.1.le, ht.2⟩)
      linarith
    have hI1 : ∫ t in (0 : ℝ)..τ₁, f t * Real.cos t ≤
        -Real.cos τ₁ * ∫ t in (0 : ℝ)..τ₁, fNeg t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hτ₁.le
        (ii_mul 0 τ₁ hcont Real.continuous_cos.continuousOn le_rfl hτ₁.le (by linarith))
        ((ii_of_cont 0 τ₁ hfN le_rfl hτ₁.le (by linarith)).const_mul _) fun t ht ↦ ?_
      have hft : f t = -fNeg t := by
        dsimp [fNeg]; rw [max_eq_left (neg_nonneg.2 (hneg t ht)), neg_neg]
      rw [hft]; nlinarith [cos_le_cos_pi ht.1 ht.2 (by linarith), le_max_right (-f t) 0]
    have hI2 : ∫ t in τ₁..(Real.pi / 2), f t * Real.cos t ≤
        Real.cos τ₁ * ∫ t in τ₁..(Real.pi / 2), fPos t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        (ii_mul τ₁ (Real.pi / 2) hcont Real.continuous_cos.continuousOn
          hτ₁.le (by linarith) hpi2_le)
        ((ii_of_cont τ₁ (Real.pi / 2) hfP hτ₁.le (by linarith) le_rfl).const_mul _) fun t ht ↦ ?_
      nlinarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩,
        cos_le_cos_pi hτ₁.le ht.1 (by linarith [ht.2]), le_max_right (f t) 0, le_max_left (f t) 0]
    have hI3 : ∫ t in (Real.pi / 2)..Real.pi, f t * Real.cos t ≤ -δ := by
      rw [show -δ = ∫ t in (Real.pi / 2)..Real.pi, δ * Real.cos t by
        rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi, Real.sin_pi_div_two]
        ring]
      refine intervalIntegral.integral_mono_on hpi2_le
        (ii_mul (Real.pi / 2) Real.pi hcont Real.continuous_cos.continuousOn hpi2 hpi2_le le_rfl)
        ((Real.continuous_cos.continuousOn.intervalIntegrable_of_Icc hpi2_le).const_mul δ)
        fun t ht ↦ by
          nlinarith [hge t ht, Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])]
    have hcp : 0 < Real.cos τ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have ht1 := intervalIntegral.integral_add_adjacent_intervals
      (ii_mul 0 τ₁ hcont Real.continuous_cos.continuousOn le_rfl hτ₁.le (by linarith))
      (ii_mul τ₁ (Real.pi / 2) hcont Real.continuous_cos.continuousOn hτ₁.le (by linarith) hpi2_le)
    have ht2 := intervalIntegral.integral_add_adjacent_intervals
      (ii_mul 0 (Real.pi / 2) hcont Real.continuous_cos.continuousOn le_rfl hpi2 hpi2_le)
      (ii_mul (Real.pi / 2) Real.pi hcont Real.continuous_cos.continuousOn hpi2 hpi2_le le_rfl)
    nlinarith [hcos_pi, ht1, ht2, hI1, hI2, hI3, htx_eq, h1, h2]
  have hlt_τ₂ : t_x < τ₂ := by
    by_contra hnot; push Not at hnot
    have h1 : ∫ t in t_x..(Real.pi / 2), fPos t ≤ ∫ t in τ₂..(Real.pi / 2), fPos t := by
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (ii_of_cont τ₂ t_x hfP (by linarith) hnot htx_mem.2)
        (ii_of_cont t_x (Real.pi / 2) hfP htx_mem.1 htx_mem.2 le_rfl)
      linarith [intervalIntegral.integral_nonneg (μ := volume) hnot
        (f := fPos) fun _ _ ↦ le_max_right _ _]
    have h2 : ∫ t in (0 : ℝ)..τ₂, fNeg t = ∫ t in (0 : ℝ)..t_x, fNeg t := by
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (ii_of_cont 0 τ₂ hfN le_rfl (by linarith) hτ₂.le)
        (ii_of_cont τ₂ t_x hfN (by linarith) hnot htx_mem.2)
      have hz := integral_eq_zero_of_eq_zero_on hnot fun t ht ↦
        max_eq_right (neg_nonpos.2 (hpos t ⟨ht.1.le, ht.2.trans htx_mem.2⟩))
      linarith
    have hI1 : -Real.sin τ₂ * (∫ t in (0 : ℝ)..τ₂, fNeg t) ≤
        ∫ t in (0 : ℝ)..τ₂, f t * Real.sin t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((ii_of_cont 0 τ₂ hfN le_rfl (by linarith) hτ₂.le).const_mul _)
        (ii_mul 0 τ₂ hcont Real.continuous_sin.continuousOn le_rfl (by linarith) (by linarith))
        fun t ht ↦ by nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]),
          sin_le_sin_half_pi ht.1 ht.2 hτ₂.le, le_max_right (-f t) 0, le_max_left (-f t) 0]
    have hI2 : Real.sin τ₂ * (∫ t in τ₂..(Real.pi / 2), fPos t) ≤
        ∫ t in τ₂..(Real.pi / 2), f t * Real.sin t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hτ₂.le
        ((ii_of_cont τ₂ (Real.pi / 2) hfP (by linarith) hτ₂.le le_rfl).const_mul _)
        (ii_mul τ₂ (Real.pi / 2) hcont Real.continuous_sin.continuousOn
          (by linarith) hτ₂.le hpi2_le) fun t ht ↦ ?_
      rw [(max_eq_left (hpos t ht)).symm]
      nlinarith [sin_le_sin_half_pi (by linarith) ht.1 ht.2, le_max_right (f t) 0]
    have hI3 : δ ≤ ∫ t in (Real.pi / 2)..Real.pi, f t * Real.sin t := by
      rw [show δ = ∫ t in (Real.pi / 2)..Real.pi, δ * Real.sin t by
        rw [intervalIntegral.integral_const_mul, integral_sin_pi_div_two_pi, mul_one]]
      refine intervalIntegral.integral_mono_on hpi2_le
        ((Real.continuous_sin.continuousOn.intervalIntegrable_of_Icc hpi2_le).const_mul δ)
        (ii_mul (Real.pi / 2) Real.pi hcont Real.continuous_sin.continuousOn hpi2 hpi2_le le_rfl)
        fun t ht ↦ by
          nlinarith [hge t ht, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2]
    have hsp : 0 < Real.sin τ₂ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have ht1 := intervalIntegral.integral_add_adjacent_intervals
      (ii_mul 0 τ₂ hcont Real.continuous_sin.continuousOn le_rfl (by linarith) (by linarith))
      (ii_mul τ₂ (Real.pi / 2) hcont Real.continuous_sin.continuousOn (by linarith) hτ₂.le hpi2_le)
    have ht2 := intervalIntegral.integral_add_adjacent_intervals
      (ii_mul 0 (Real.pi / 2) hcont Real.continuous_sin.continuousOn le_rfl hpi2 hpi2_le)
      (ii_mul (Real.pi / 2) Real.pi hcont Real.continuous_sin.continuousOn hpi2 hpi2_le le_rfl)
    nlinarith [hsin_pi, ht1, ht2, hI1, hI2, hI3, htx_eq, h1, h2]
  exact ⟨t_x, hτ₁_lt, hlt_τ₂, htx_eq⟩

private lemma step1_balance_f1 {f : ℝ → ℝ} {τ₁ τ₂ δ t_x : ℝ}
    (hcont : ContinuousOn f (Icc 0 Real.pi))
    (hanti0 : f 0 = -f Real.pi)
    (hsin_pi : ∫ t in (0 : ℝ)..Real.pi, f t * Real.sin t = 0)
    (hcos_pi : ∫ t in (0 : ℝ)..Real.pi, f t * Real.cos t = 0)
    (hτ : 0 < τ₁ ∧ τ₁ < t_x ∧ t_x < τ₂ ∧ τ₂ < Real.pi / 2) (hδ : 0 < δ)
    (hneg : ∀ t ∈ Icc 0 τ₁, f t ≤ 0)
    (hpos : ∀ t ∈ Icc τ₂ (Real.pi / 2), 0 ≤ f t)
    (hge : ∀ t ∈ Icc (Real.pi / 2) Real.pi, δ ≤ f t)
    (htx_eq : ∫ t in (0 : ℝ)..t_x, max (-f t) 0 = ∫ t in t_x..(Real.pi / 2), max (f t) 0) :
    ∃ (ν₁ ν₂ M_p M_m x_p x_m : ℝ),
      0 < ν₁ ∧ ν₁ < 1 ∧ 0 < ν₂ ∧ ν₂ < 1 ∧ 0 < M_p ∧ 0 < M_m ∧
      x_p ∈ Icc τ₁ t_x ∧ f x_p = M_p ∧ (∀ t ∈ Icc τ₁ t_x, max (f t) 0 ≤ M_p) ∧
      x_m ∈ Icc t_x τ₂ ∧ f x_m = -M_m ∧ (∀ t ∈ Icc t_x τ₂, max (-f t) 0 ≤ M_m) ∧
      0 < ∫ t in τ₁..t_x, max (f t) 0 ∧ 0 < ∫ t in t_x..τ₂, max (-f t) 0 ∧
      ν₁ * (∫ t in τ₁..t_x, max (f t) 0 * Real.sin t) -
        ν₂ * (∫ t in t_x..τ₂, max (-f t) 0 * Real.sin t) + δ ≤ 0 ∧
      0 ≤ ν₁ * (∫ t in τ₁..t_x, max (f t) 0 * Real.cos t) -
        ν₂ * (∫ t in t_x..τ₂, max (-f t) 0 * Real.cos t) - δ := by
  obtain ⟨hτ₁, hτ₁x, hxτ₂, hτ₂⟩ := hτ
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hpi2_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  let fPos : ℝ → ℝ := fun t ↦ max (f t) 0
  let fNeg : ℝ → ℝ := fun t ↦ max (-f t) 0
  have hfP : ContinuousOn fPos (Icc 0 (Real.pi / 2)) :=
    cont_pos_part (hcont.mono (Icc_subset_Icc_right hpi2_le))
  have hfN : ContinuousOn fNeg (Icc 0 (Real.pi / 2)) :=
    cont_neg_part (hcont.mono (Icc_subset_Icc_right hpi2_le))
  have hsub : ∀ t, f t = fPos t - fNeg t := fun t ↦ by
    dsimp [fPos, fNeg]
    rcases le_total (f t) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  set A_s := ∫ t in (0 : ℝ)..t_x, fPos t * Real.sin t
  set B_s := ∫ t in t_x..(Real.pi / 2), fNeg t * Real.sin t
  set C_s := ∫ t in (Real.pi / 2)..Real.pi, f t * Real.sin t
  set A_c := ∫ t in (0 : ℝ)..t_x, fPos t * Real.cos t
  set B_c := ∫ t in t_x..(Real.pi / 2), fNeg t * Real.cos t
  set C_c := ∫ t in (Real.pi / 2)..Real.pi, f t * (-Real.cos t)
  have hAs_nn : 0 ≤ A_s := intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
    mul_nonneg (le_max_right _ _) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))
  have hBc_nn : 0 ≤ B_c := intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
    mul_nonneg (le_max_right _ _) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩)
  have hCs_ge : δ ≤ C_s := by
    rw [show δ = ∫ t in (Real.pi / 2)..Real.pi, δ * Real.sin t by
      rw [intervalIntegral.integral_const_mul, integral_sin_pi_div_two_pi, mul_one]]
    refine intervalIntegral.integral_mono_on hpi2_le
      ((Real.continuous_sin.continuousOn.intervalIntegrable_of_Icc hpi2_le).const_mul δ)
      (ii_mul (Real.pi / 2) Real.pi hcont Real.continuous_sin.continuousOn hpi2 hpi2_le le_rfl)
      fun t ht ↦ ?_
    have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2
    nlinarith [hge t ht]
  have hCc_ge : δ ≤ C_c := by
    rw [show δ = ∫ t in (Real.pi / 2)..Real.pi, δ * (-Real.cos t) by
      rw [intervalIntegral.integral_const_mul, integral_neg_cos_pi_div_two_pi, mul_one]]
    refine intervalIntegral.integral_mono_on hpi2_le
      ((Real.continuous_cos.neg.continuousOn.intervalIntegrable_of_Icc hpi2_le).const_mul δ)
      (ii_mul (Real.pi / 2) Real.pi hcont Real.continuous_cos.neg.continuousOn hpi2 hpi2_le le_rfl)
      fun t ht ↦ ?_
    have : 0 ≤ -Real.cos t :=
      neg_nonneg.2 (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
    nlinarith [hge t ht]
  have hfNeg0 : 0 < fNeg 0 := by
    dsimp [fNeg]; rw [hanti0, neg_neg]
    exact lt_of_lt_of_le hδ ((hge Real.pi ⟨hpi2_le, le_rfl⟩).trans (le_max_left _ _))
  have hsplit_w : ∀ w : ℝ → ℝ, Continuous w →
      ∫ t in (0 : ℝ)..(Real.pi / 2), f t * w t =
        (∫ t in (0 : ℝ)..t_x, fPos t * w t) - (∫ t in t_x..(Real.pi / 2), fNeg t * w t) +
        ((∫ t in t_x..(Real.pi / 2), fPos t * w t) - (∫ t in (0 : ℝ)..t_x, fNeg t * w t)) :=
    fun w hw ↦ by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (ii_mul 0 t_x hcont hw.continuousOn le_rfl (by linarith) (by linarith))
        (ii_mul t_x (Real.pi / 2) hcont hw.continuousOn (by linarith) (by linarith) hpi2_le)
      have ha : ∫ t in (0 : ℝ)..t_x, f t * w t =
          (∫ t in (0 : ℝ)..t_x, fPos t * w t) - ∫ t in (0 : ℝ)..t_x, fNeg t * w t := by
        rw [show (fun t ↦ f t * w t) = fun t ↦ fPos t * w t - fNeg t * w t by
          ext t; rw [hsub t]; ring]
        exact intervalIntegral.integral_sub
          (ii_mul 0 t_x hfP hw.continuousOn le_rfl (by linarith) (by linarith))
          (ii_mul 0 t_x hfN hw.continuousOn le_rfl (by linarith) (by linarith))
      have hb : ∫ t in t_x..(Real.pi / 2), f t * w t =
          (∫ t in t_x..(Real.pi / 2), fPos t * w t) - ∫ t in t_x..(Real.pi / 2), fNeg t * w t := by
        rw [show (fun t ↦ f t * w t) = fun t ↦ fPos t * w t - fNeg t * w t by
          ext t; rw [hsub t]; ring]
        exact intervalIntegral.integral_sub
          (ii_mul t_x (Real.pi / 2) hfP hw.continuousOn (by linarith) (by linarith) le_rfl)
          (ii_mul t_x (Real.pi / 2) hfN hw.continuousOn (by linarith) (by linarith) le_rfl)
      linarith
  have hs11 : A_s - B_s + C_s < 0 := by
    have hlt := weighted_balance_lt (by linarith : (0 : ℝ) < t_x) (by linarith : t_x < Real.pi / 2)
      (hfN.mono (Icc_subset_Icc_right (by linarith)))
      (hfP.mono (Icc_subset_Icc_left (by linarith))) Real.continuous_sin.continuousOn
      (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _) hfNeg0 htx_eq
      (fun t ht ↦ sin_le_sin_half_pi ht.1 ht.2 (by linarith))
      (sin_lt_sin_half_pi le_rfl (by linarith) (by linarith))
      (fun t ht ↦ sin_le_sin_half_pi (by linarith) ht.1 ht.2)
    have htot := intervalIntegral.integral_add_adjacent_intervals
      (ii_mul 0 (Real.pi / 2) hcont Real.continuous_sin.continuousOn le_rfl hpi2 hpi2_le)
      (ii_mul (Real.pi / 2) Real.pi hcont Real.continuous_sin.continuousOn hpi2 hpi2_le le_rfl)
    linarith [hsin_pi, htot, hsplit_w Real.sin Real.continuous_sin, hlt]
  have hc11 : 0 < A_c - B_c - C_c := by
    have hlt := weighted_balance_lt (by linarith : (0 : ℝ) < t_x) (by linarith : t_x < Real.pi / 2)
      (hfN.mono (Icc_subset_Icc_right (by linarith)))
      (hfP.mono (Icc_subset_Icc_left (by linarith))) (cont_neg_cos _)
      (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _) hfNeg0 htx_eq
      (fun t ht ↦ neg_le_neg (cos_le_cos_pi ht.1 ht.2 (by linarith)))
      (neg_lt_neg (cos_lt_cos_pi le_rfl (by linarith) (by linarith)))
      (fun t ht ↦ neg_le_neg (cos_le_cos_pi (by linarith) ht.1 (by linarith [ht.2])))
    have hneg : ∀ (g : ℝ → ℝ) (a b : ℝ),
        ∫ t in a..b, g t * (-Real.cos t) = -(∫ t in a..b, g t * Real.cos t) := fun g a b ↦ by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have htot := intervalIntegral.integral_add_adjacent_intervals
      (ii_mul 0 (Real.pi / 2) hcont Real.continuous_cos.continuousOn le_rfl hpi2 hpi2_le)
      (ii_mul (Real.pi / 2) Real.pi hcont Real.continuous_cos.continuousOn hpi2 hpi2_le le_rfl)
    rw [hneg fNeg 0 t_x, hneg fPos t_x (Real.pi / 2)] at hlt
    linarith [hcos_pi, htot, hsplit_w Real.cos Real.continuous_cos, hlt,
      hneg f (Real.pi / 2) Real.pi]
  obtain ⟨ν₁, ν₂, hν₁0, hν₁1, hν₂0, hν₂1, hs1_eq, hc1_eq⟩ :=
    solve_2x2_unit_square hAs_nn (hδ.trans_le hCs_ge) hBc_nn (hδ.trans_le hCc_ge) hs11 hc11
  have hrestrict_P : ∀ w : ℝ → ℝ, Continuous w →
      ∫ t in (0 : ℝ)..t_x, fPos t * w t = ∫ t in τ₁..t_x, fPos t * w t := fun w hw ↦ by
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (ii_mul 0 τ₁ hfP hw.continuousOn le_rfl hτ₁.le (by linarith))
      (ii_mul τ₁ t_x hfP hw.continuousOn hτ₁.le hτ₁x.le (by linarith))
    have hz : ∫ t in (0 : ℝ)..τ₁, fPos t * w t = 0 := integral_eq_zero_of_eq_zero_on hτ₁.le
      fun t ht ↦ by simp [fPos, max_eq_right (hneg t ⟨ht.1.le, ht.2⟩)]
    linarith
  have hrestrict_N : ∀ w : ℝ → ℝ, Continuous w →
      ∫ t in t_x..(Real.pi / 2), fNeg t * w t = ∫ t in t_x..τ₂, fNeg t * w t := fun w hw ↦ by
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (ii_mul t_x τ₂ hfN hw.continuousOn (by linarith) hxτ₂.le hτ₂.le)
      (ii_mul τ₂ (Real.pi / 2) hfN hw.continuousOn (by linarith) hτ₂.le le_rfl)
    have hz : ∫ t in τ₂..(Real.pi / 2), fNeg t * w t = 0 := integral_eq_zero_of_eq_zero_on hτ₂.le
      fun t ht ↦ by simp [fNeg, max_eq_right (neg_nonpos.2 (hpos t ⟨ht.1.le, ht.2⟩))]
    linarith
  obtain ⟨x_p, hxp_mem, hxp_max⟩ := isCompact_Icc.exists_isMaxOn ⟨τ₁, le_rfl, hτ₁x.le⟩
    (hfP.mono (Icc_subset_Icc hτ₁.le (by linarith)))
  obtain ⟨x_m, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t_x, le_rfl, hxτ₂.le⟩
    (hfN.mono (Icc_subset_Icc (by linarith) hτ₂.le))
  set M_p := fPos x_p
  set M_m := fNeg x_m
  have hIp_pos : 0 < ∫ t in τ₁..t_x, fPos t := by
    have hle : A_c ≤ ∫ t in τ₁..t_x, fPos t := by
      rw [show A_c = ∫ t in τ₁..t_x, fPos t * Real.cos t from
        hrestrict_P Real.cos Real.continuous_cos]
      exact intervalIntegral.integral_mono_on hτ₁x.le
        (ii_mul τ₁ t_x hfP Real.continuous_cos.continuousOn hτ₁.le hτ₁x.le (by linarith))
        (ii_of_cont τ₁ t_x hfP hτ₁.le hτ₁x.le (by linarith))
        fun t _ ↦ mul_le_of_le_one_right (le_max_right _ _) (Real.cos_le_one t)
    linarith
  have hIm_pos : 0 < ∫ t in t_x..τ₂, fNeg t := by
    have hle : B_s ≤ ∫ t in t_x..τ₂, fNeg t := by
      rw [show B_s = ∫ t in t_x..τ₂, fNeg t * Real.sin t from
        hrestrict_N Real.sin Real.continuous_sin]
      exact intervalIntegral.integral_mono_on hxτ₂.le
        (ii_mul t_x τ₂ hfN Real.continuous_sin.continuousOn (by linarith) hxτ₂.le hτ₂.le)
        (ii_of_cont t_x τ₂ hfN (by linarith) hxτ₂.le hτ₂.le)
        fun t _ ↦ mul_le_of_le_one_right (le_max_right _ _) (Real.sin_le_one t)
    linarith
  have hMp_pos : 0 < M_p := by
    have hle : ∫ t in τ₁..t_x, fPos t ≤ M_p * (t_x - τ₁) := by
      rw [show M_p * (t_x - τ₁) = ∫ _ in τ₁..t_x, M_p by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_on hτ₁x.le
        (ii_of_cont τ₁ t_x hfP hτ₁.le hτ₁x.le (by linarith)) intervalIntegrable_const hxp_max
    nlinarith only [hIp_pos, hle, hτ₁x]
  have hMm_pos : 0 < M_m := by
    have hle : ∫ t in t_x..τ₂, fNeg t ≤ M_m * (τ₂ - t_x) := by
      rw [show M_m * (τ₂ - t_x) = ∫ _ in t_x..τ₂, M_m by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_on hxτ₂.le
        (ii_of_cont t_x τ₂ hfN (by linarith) hxτ₂.le hτ₂.le) intervalIntegrable_const hxm_max
    nlinarith only [hIm_pos, hle, hxτ₂]
  have hfxp : f x_p = M_p := by
    rcases max_choice (f x_p) 0 with h | h <;> dsimp [M_p, fPos] <;> linarith
  have hfxm : f x_m = -M_m := by
    rcases max_choice (-f x_m) 0 with h | h <;> dsimp [M_m, fNeg] <;> linarith
  refine ⟨ν₁, ν₂, M_p, M_m, x_p, x_m, hν₁0, hν₁1, hν₂0, hν₂1, hMp_pos, hMm_pos,
    hxp_mem, hfxp, hxp_max, hxm_mem, hfxm, hxm_max, hIp_pos, hIm_pos, ?_, ?_⟩
  · rw [← hrestrict_P Real.sin Real.continuous_sin, ← hrestrict_N Real.sin Real.continuous_sin]
    linarith [hs1_eq, hCs_ge]
  · rw [← hrestrict_P Real.cos Real.continuous_cos, ← hrestrict_N Real.cos Real.continuous_cos]
    linarith [hc1_eq, hCc_ge]

private lemma step2_balance_f2 {f : ℝ → ℝ} {τ₁ t_x τ₂ δ ν₁ ν₂ M_p M_m : ℝ}
    (hcont : ContinuousOn f (Icc 0 (Real.pi / 2)))
    (hτ : 0 < τ₁ ∧ τ₁ < t_x ∧ t_x < τ₂ ∧ τ₂ < Real.pi / 2)
    (hδ : 0 < δ) (hν₁ : 0 < ν₁ ∧ ν₁ < 1) (hν₂ : 0 < ν₂ ∧ ν₂ < 1)
    (hMp : 0 < M_p) (hMm : 0 < M_m) (hzero₁ : f τ₁ = 0) (hzero₂ : f τ₂ = 0)
    (hMp_max : ∀ t ∈ Icc τ₁ t_x, max (f t) 0 ≤ M_p)
    (hMm_max : ∀ t ∈ Icc t_x τ₂, max (-f t) 0 ≤ M_m)
    (hIp_pos : 0 < ∫ t in τ₁..t_x, max (f t) 0)
    (hIm_pos : 0 < ∫ t in t_x..τ₂, max (-f t) 0)
    (hs1_le : ν₁ * (∫ t in τ₁..t_x, max (f t) 0 * Real.sin t) -
        ν₂ * (∫ t in t_x..τ₂, max (-f t) 0 * Real.sin t) + δ ≤ 0)
    (hc1_ge : 0 ≤ ν₁ * (∫ t in τ₁..t_x, max (f t) 0 * Real.cos t) -
        ν₂ * (∫ t in t_x..τ₂, max (-f t) 0 * Real.cos t) - δ) :
    ∃ (l r A B : ℝ), τ₁ < l ∧ l < t_x ∧ t_x < r ∧ r < τ₂ ∧
      0 < A ∧ A < M_p ∧ 0 < B ∧ B < M_m ∧
      A * (Real.cos τ₁ - Real.cos l) - B * (Real.cos r - Real.cos τ₂) + δ = 0 ∧
      A * (Real.sin l - Real.sin τ₁) - B * (Real.sin τ₂ - Real.sin r) - δ = 0 := by
  obtain ⟨hτ₁, hτ₁x, hxτ₂, hτ₂⟩ := hτ
  let fPos : ℝ → ℝ := fun t ↦ max (f t) 0
  let fNeg : ℝ → ℝ := fun t ↦ max (-f t) 0
  have hfP : ContinuousOn fPos (Icc τ₁ t_x) :=
    cont_pos_part (hcont.mono (Icc_subset_Icc hτ₁.le (by linarith)))
  have hfN : ContinuousOn fNeg (Icc t_x τ₂) :=
    cont_neg_part (hcont.mono (Icc_subset_Icc (by linarith) hτ₂.le))
  have hνP : ContinuousOn (fun t ↦ ν₁ * fPos t) (Icc τ₁ t_x) := continuousOn_const.mul hfP
  have hνN : ContinuousOn (fun t ↦ ν₂ * fNeg t) (Icc t_x τ₂) := continuousOn_const.mul hfN
  set M1_p := ν₁ * M_p
  set M1_m := ν₂ * M_m
  have hM1p : 0 < M1_p := mul_pos hν₁.1 hMp
  have hM1m : 0 < M1_m := mul_pos hν₂.1 hMm
  set l := τ₁ + (∫ t in τ₁..t_x, fPos t) / M_p
  set r := τ₂ - (∫ t in t_x..τ₂, fNeg t) / M_m
  have hτ₁l : τ₁ < l := by dsimp [l]; linarith [div_pos hIp_pos hMp]
  have hlx : l < t_x := by
    have hpos_int : 0 < ∫ t in τ₁..t_x, (M_p - fPos t) :=
      integral_pos_of_continuousOn_nonneg hτ₁x (continuousOn_const.sub hfP)
        (fun t ht ↦ sub_nonneg.2 (hMp_max t ht)) ⟨le_rfl, hτ₁x.le⟩
        (by simp [fPos, hzero₁, hMp])
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hfP.intervalIntegrable_of_Icc hτ₁x.le),
      intervalIntegral.integral_const, smul_eq_mul] at hpos_int
    have : (∫ t in τ₁..t_x, fPos t) / M_p < t_x - τ₁ := (div_lt_iff₀ hMp).2 (by linarith)
    dsimp [l]; linarith
  have hrτ₂ : r < τ₂ := by dsimp [r]; linarith [div_pos hIm_pos hMm]
  have hxr : t_x < r := by
    have hpos_int : 0 < ∫ t in t_x..τ₂, (M_m - fNeg t) :=
      integral_pos_of_continuousOn_nonneg hxτ₂ (continuousOn_const.sub hfN)
        (fun t ht ↦ sub_nonneg.2 (hMm_max t ht)) ⟨hxτ₂.le, le_rfl⟩
        (by simp [fNeg, hzero₂, hMm])
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hfN.intervalIntegrable_of_Icc hxτ₂.le),
      intervalIntegral.integral_const, smul_eq_mul] at hpos_int
    have : (∫ t in t_x..τ₂, fNeg t) / M_m < τ₂ - t_x := (div_lt_iff₀ hMm).2 (by linarith)
    dsimp [r]; linarith
  have hl_area : M1_p * (l - τ₁) = ∫ t in τ₁..t_x, ν₁ * fPos t := by
    rw [intervalIntegral.integral_const_mul]; dsimp [M1_p, l]; field_simp [hMp.ne']; ring
  have hr_area : M1_m * (τ₂ - r) = ∫ t in t_x..τ₂, ν₂ * fNeg t := by
    rw [intervalIntegral.integral_const_mul]; dsimp [M1_m, r]; field_simp [hMm.ne']; ring
  have hνP_le : ∀ t ∈ Icc τ₁ t_x, ν₁ * fPos t ≤ M1_p := fun t ht ↦
    mul_le_mul_of_nonneg_left (hMp_max t ht) hν₁.1.le
  have hνN_le : ∀ t ∈ Icc t_x τ₂, ν₂ * fNeg t ≤ M1_m := fun t ht ↦
    mul_le_mul_of_nonneg_left (hMm_max t ht) hν₂.1.le
  set A2_s := M1_p * (Real.cos τ₁ - Real.cos l)
  set B2_s := M1_m * (Real.cos r - Real.cos τ₂)
  set A2_c := M1_p * (Real.sin l - Real.sin τ₁)
  set B2_c := M1_m * (Real.sin τ₂ - Real.sin r)
  have hA2s_nn : 0 ≤ A2_s :=
    mul_nonneg hM1p.le (sub_nonneg.2 (cos_le_cos_pi hτ₁.le hτ₁l.le (by linarith)))
  have hB2c_nn : 0 ≤ B2_c :=
    mul_nonneg hM1m.le (sub_nonneg.2 (sin_le_sin_half_pi (by linarith) hrτ₂.le hτ₂.le))
  have hmul_out : ∀ (c : ℝ) (g w : ℝ → ℝ) (a b : ℝ),
      ∫ t in a..b, (c * g t) * w t = c * ∫ t in a..b, g t * w t := fun c g w a b ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hmul_neg : ∀ (c : ℝ) (g : ℝ → ℝ) (a b : ℝ),
      ∫ t in a..b, (c * g t) * (-Real.cos t) = -(c * ∫ t in a..b, g t * Real.cos t) :=
    fun c g a b ↦ by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hconst_neg : ∀ (c a b : ℝ),
      ∫ t in a..b, c * (-Real.cos t) = -(c * (Real.sin b - Real.sin a)) := fun c a b ↦ by
    rw [show (fun t ↦ c * (-Real.cos t)) = fun t ↦ -(c * Real.cos t) by ext t; ring,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_cos]
  have hA2s_lt : A2_s < ν₁ * ∫ t in τ₁..t_x, fPos t * Real.sin t := by
    have hlt := rearrangement_left_lt hτ₁l hlx hνP Real.continuous_sin.continuousOn
      (fun _ _ ↦ mul_nonneg hν₁.1.le (le_max_right _ _)) hνP_le (by simp [fPos, hzero₁]) hM1p
      hl_area (fun t ht ↦ sin_le_sin_half_pi (by linarith [ht.1]) ht.2 (by linarith))
      (sin_lt_sin_half_pi hτ₁.le hτ₁l (by linarith))
      (fun t ht ↦ sin_le_sin_half_pi (by linarith) ht.1 (by linarith [ht.2]))
    rw [intervalIntegral.integral_const_mul, integral_sin, hmul_out] at hlt
    linarith
  have hB2s_ge : ν₂ * ∫ t in t_x..τ₂, fNeg t * Real.sin t ≤ B2_s := by
    have hle := rearrangement_right_le hxr.le hrτ₂.le hνN Real.continuous_sin.continuousOn
      (fun _ _ ↦ mul_nonneg hν₂.1.le (le_max_right _ _)) hνN_le hr_area
      (fun t ht ↦ sin_le_sin_half_pi (by linarith [ht.1]) ht.2 (by linarith))
      (fun t ht ↦ sin_le_sin_half_pi (by linarith) ht.1 (by linarith [ht.2]))
    rw [intervalIntegral.integral_const_mul, integral_sin, hmul_out] at hle
    linarith
  have hA2c_gt : ν₁ * ∫ t in τ₁..t_x, fPos t * Real.cos t < A2_c := by
    have hlt := rearrangement_left_lt hτ₁l hlx hνP (cont_neg_cos _)
      (fun _ _ ↦ mul_nonneg hν₁.1.le (le_max_right _ _)) hνP_le (by simp [fPos, hzero₁]) hM1p
      hl_area (fun t ht ↦ neg_le_neg (cos_le_cos_pi (by linarith [ht.1]) ht.2 (by linarith)))
      (neg_lt_neg (cos_lt_cos_pi hτ₁.le hτ₁l (by linarith)))
      (fun t ht ↦ neg_le_neg (cos_le_cos_pi (by linarith) ht.1 (by linarith [ht.2])))
    rw [hconst_neg, hmul_neg] at hlt; dsimp [A2_c]; linarith
  have hB2c_le : B2_c ≤ ν₂ * ∫ t in t_x..τ₂, fNeg t * Real.cos t := by
    have hle := rearrangement_right_le hxr.le hrτ₂.le hνN (cont_neg_cos _)
      (fun _ _ ↦ mul_nonneg hν₂.1.le (le_max_right _ _)) hνN_le hr_area
      (fun t ht ↦ neg_le_neg (cos_le_cos_pi (by linarith [ht.1]) ht.2 (by linarith)))
      (fun t ht ↦ neg_le_neg (cos_le_cos_pi (by linarith) ht.1 (by linarith [ht.2])))
    rw [hconst_neg, hmul_neg] at hle; dsimp [B2_c]; linarith
  obtain ⟨ν₃, ν₄, hν₃0, hν₃1, hν₄0, hν₄1, hs2, hc2⟩ :=
    solve_2x2_unit_square (b_s := B2_s) (a_c := A2_c) hA2s_nn hδ hB2c_nn hδ
      (by linarith [hs1_le, hA2s_lt, hB2s_ge]) (by linarith [hc1_ge, hA2c_gt, hB2c_le])
  refine ⟨l, r, ν₃ * M1_p, ν₄ * M1_m, hτ₁l, hlx, hxr, hrτ₂, mul_pos hν₃0 hM1p,
    (mul_lt_of_lt_one_left hM1p hν₃1).trans (mul_lt_of_lt_one_left hMp hν₁.2),
    mul_pos hν₄0 hM1m,
    (mul_lt_of_lt_one_left hM1m hν₄1).trans (mul_lt_of_lt_one_left hMm hν₂.2), ?_, ?_⟩
  · dsimp [A2_s, B2_s] at hs2; linarith
  · dsimp [A2_c, B2_c] at hc2; linarith

private lemma step3_balance_f3 {τ₁ l r τ₂ A B δ : ℝ}
    (hord : 0 < τ₁ ∧ τ₁ < l ∧ l < r ∧ r < τ₂ ∧ τ₂ < Real.pi / 2)
    (hA : 0 < A) (hB : 0 < B) (hδ : 0 < δ)
    (hs2 : A * (Real.cos τ₁ - Real.cos l) - B * (Real.cos r - Real.cos τ₂) + δ = 0)
    (hc2 : A * (Real.sin l - Real.sin τ₁) - B * (Real.sin τ₂ - Real.sin r) - δ = 0) :
    ∃ m β γ : ℝ, l < m ∧ m < r ∧ 0 < β ∧ β < A ∧ 0 < γ ∧ γ < B ∧
      β * (Real.cos τ₁ - Real.cos m) + γ * (Real.cos τ₂ - Real.cos m) + δ = 0 ∧
      β * (Real.sin m - Real.sin τ₁) - γ * (Real.sin τ₂ - Real.sin m) - δ = 0 := by
  obtain ⟨hτ₁, hτ₁l, hlr, hrτ₂, hτ₂⟩ := hord
  let P : ℝ → ℝ := fun x ↦ A * (Real.cos τ₁ - Real.cos x) + B * (Real.cos τ₂ - Real.cos x)
  let Q : ℝ → ℝ := fun x ↦ A * (Real.sin x - Real.sin τ₁) - B * (Real.sin τ₂ - Real.sin x)
  have hP_mono : StrictMonoOn P (Icc 0 (Real.pi / 2)) := fun x hx y hy hxy ↦ by
    have hc := cos_lt_cos_pi hx.1 hxy (by linarith [hy.2])
    dsimp [P]; nlinarith only [hA, hB, hc]
  have hQ_mono : StrictMonoOn Q (Icc 0 (Real.pi / 2)) := fun x hx y hy hxy ↦ by
    have hs := sin_lt_sin_half_pi hx.1 hxy hy.2
    dsimp [Q]; nlinarith only [hA, hB, hs]
  have hcos_lr := cos_lt_cos_pi (by linarith) hlr (by linarith)
  have hsin_lr := sin_lt_sin_half_pi (by linarith) hlr (by linarith)
  have hPl : P l + δ < 0 := by dsimp [P]; nlinarith only [hs2, hB, hcos_lr]
  have hQl : Q l - δ < 0 := by dsimp [Q]; nlinarith only [hc2, hB, hsin_lr]
  have hPr : 0 < P r + δ := by dsimp [P]; nlinarith only [hs2, hA, hcos_lr]
  have hQr : 0 < Q r - δ := by dsimp [Q]; nlinarith only [hc2, hA, hsin_lr]
  set t_a := (A * l + B * r) / (A + B)
  have hl_ta : l < t_a := by dsimp [t_a]; rw [lt_div_iff₀ (by linarith)]; nlinarith only [hB, hlr]
  have hta_r : t_a < r := by dsimp [t_a]; rw [div_lt_iff₀ (by linarith)]; nlinarith only [hA, hlr]
  have hta_bal : A * (t_a - l) = B * (r - t_a) := by
    dsimp [t_a]; field_simp [(by linarith : A + B ≠ 0)]; ring
  have hK_pos : 0 < B * (r - t_a) := mul_pos hB (by linarith)
  have hPta : P t_a + δ < 0 := by
    obtain ⟨c₁, hc₁, hmv₁⟩ := exists_deriv_eq_slope Real.cos hl_ta
      Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
    obtain ⟨c₂, hc₂, hmv₂⟩ := exists_deriv_eq_slope Real.cos hta_r
      Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
    rw [Real.deriv_cos] at hmv₁ hmv₂
    have h1 : Real.cos l - Real.cos t_a = (t_a - l) * Real.sin c₁ := by
      have := (eq_div_iff (by linarith : t_a - l ≠ 0)).1 hmv₁; linarith
    have h2 : Real.cos t_a - Real.cos r = (r - t_a) * Real.sin c₂ := by
      have := (eq_div_iff (by linarith : r - t_a ≠ 0)).1 hmv₂; linarith
    have hs1 := sin_lt_sin_half_pi (by linarith [hc₁.1]) hc₁.2 (by linarith)
    have hs2' := sin_lt_sin_half_pi (by linarith) hc₂.1 (by linarith [hc₂.2])
    have hdiff : P t_a + δ = A * (Real.cos l - Real.cos t_a) -
        B * (Real.cos t_a - Real.cos r) := by dsimp [P]; linarith [hs2]
    rw [hdiff, h1, h2, ← mul_assoc, ← mul_assoc, hta_bal]
    nlinarith only [hK_pos, hs1, hs2']
  have hQta : 0 < Q t_a - δ := by
    obtain ⟨d₁, hd₁, hmv₁⟩ := exists_deriv_eq_slope Real.sin hl_ta
      Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
    obtain ⟨d₂, hd₂, hmv₂⟩ := exists_deriv_eq_slope Real.sin hta_r
      Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
    rw [Real.deriv_sin] at hmv₁ hmv₂
    have h1 : Real.sin t_a - Real.sin l = (t_a - l) * Real.cos d₁ := by
      have := (eq_div_iff (by linarith : t_a - l ≠ 0)).1 hmv₁; linarith
    have h2 : Real.sin r - Real.sin t_a = (r - t_a) * Real.cos d₂ := by
      have := (eq_div_iff (by linarith : r - t_a ≠ 0)).1 hmv₂; linarith
    have hc1 := cos_lt_cos_pi (by linarith [hd₁.1]) hd₁.2 (by linarith)
    have hc2' := cos_lt_cos_pi (by linarith) hd₂.1 (by linarith [hd₂.2])
    have hdiff : Q t_a - δ = A * (Real.sin t_a - Real.sin l) -
        B * (Real.sin r - Real.sin t_a) := by dsimp [Q]; linarith [hc2]
    rw [hdiff, h1, h2, ← mul_assoc, ← mul_assoc, hta_bal]
    nlinarith only [hK_pos, hc1, hc2']
  have hPQ_cont : ContinuousOn (fun x ↦ P x + Q x) (Icc l r) := by
    refine Continuous.continuousOn ?_; dsimp [P, Q]; fun_prop
  have h0_mem : (0 : ℝ) ∈ Icc (P l + Q l) (P r + Q r) := ⟨by linarith, by linarith⟩
  obtain ⟨m, hm_mem, hm_zero⟩ := intermediate_value_Icc hlr.le hPQ_cont h0_mem
  have hl_m : l < m := lt_of_le_of_ne hm_mem.1 (by rintro rfl; linarith)
  have hm_r : m < r := lt_of_le_of_ne hm_mem.2 (by rintro rfl; linarith)
  have hQm_gt : δ < Q m := by
    by_contra hle; push Not at hle
    have hm_lt_ta : m < t_a := by
      by_contra hge; push Not at hge
      have := hQ_mono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hge
      linarith
    have := hP_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hm_lt_ta
    linarith
  set ν₅ := δ / Q m
  have hν₅0 : 0 < ν₅ := div_pos hδ (hδ.trans hQm_gt)
  have hν₅1 : ν₅ < 1 := (div_lt_one (hδ.trans hQm_gt)).2 hQm_gt
  refine ⟨m, ν₅ * A, ν₅ * B, hl_m, hm_r, mul_pos hν₅0 hA, by nlinarith only [hν₅1, hA],
    mul_pos hν₅0 hB, by nlinarith only [hν₅1, hB], ?_, ?_⟩
  · have hPm : P m = -Q m := by linarith
    have hlhs : (ν₅ * A) * (Real.cos τ₁ - Real.cos m) +
        (ν₅ * B) * (Real.cos τ₂ - Real.cos m) + δ = ν₅ * P m + δ := by dsimp [P]; ring
    rw [hlhs, hPm]; dsimp [ν₅]; field_simp [(hδ.trans hQm_gt).ne']; ring
  · have hlhs : (ν₅ * A) * (Real.sin m - Real.sin τ₁) -
        (ν₅ * B) * (Real.sin τ₂ - Real.sin m) - δ = ν₅ * Q m - δ := by dsimp [Q]; ring
    rw [hlhs]; dsimp [ν₅]; field_simp [(hδ.trans hQm_gt).ne']; ring

private lemma step4_min_sum_bound {τ₁ m τ₂ δ β γ : ℝ}
    (hord : 0 < τ₁ ∧ τ₁ < m ∧ m < τ₂ ∧ τ₂ < Real.pi / 2) (hδ : 0 < δ)
    (heq1 : β * (Real.cos τ₁ - Real.cos m) + γ * (Real.cos τ₂ - Real.cos m) + δ = 0)
    (heq2 : β * (Real.sin m - Real.sin τ₁) - γ * (Real.sin τ₂ - Real.sin m) - δ = 0) :
    Real.sqrt 2 * δ * Real.sin ((τ₁ + τ₂) / 2 + Real.pi / 4) /
        (2 * Real.sin ((τ₂ - τ₁) / 4) ^ 2) ≤ β + γ := by
  obtain ⟨hτ₁, hτ₁m, hmτ₂, hτ₂⟩ := hord
  set u := (τ₂ - τ₁) / 2
  set v := m - (τ₁ + τ₂) / 2
  set s := (τ₁ + τ₂) / 2
  set D := Real.sin (τ₂ - m) + Real.sin (m - τ₁) - Real.sin (τ₂ - τ₁)
  set N := Real.sin τ₂ - Real.sin τ₁ + Real.cos τ₁ - Real.cos τ₂
  have hlin : (β + γ) * D = δ * N := by
    have hcomb :
        ((Real.sin m - Real.sin τ₂) - (Real.sin m - Real.sin τ₁)) *
          (β * (Real.cos τ₁ - Real.cos m) + γ * (Real.cos τ₂ - Real.cos m) + δ) +
        ((Real.cos τ₁ - Real.cos m) - (Real.cos τ₂ - Real.cos m)) *
          (β * (Real.sin m - Real.sin τ₁) - γ * (Real.sin τ₂ - Real.sin m) - δ) = 0 := by
      rw [heq1, heq2]; ring
    have hD : D = (Real.cos τ₁ - Real.cos m) * (Real.sin m - Real.sin τ₂) -
        (Real.cos τ₂ - Real.cos m) * (Real.sin m - Real.sin τ₁) := by
      dsimp [D]; rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    dsimp [N]; rw [hD]; linarith [hcomb]
  have hD_eq : D = 2 * Real.sin u * (Real.cos v - Real.cos u) := by
    dsimp [D]
    rw [show τ₂ - m = u - v by dsimp [u, v]; ring, show m - τ₁ = u + v by dsimp [u, v]; ring,
      show τ₂ - τ₁ = 2 * u by dsimp [u]; ring, Real.sin_sub, Real.sin_add, Real.sin_two_mul]
    ring
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hv_abs : |v| < u := abs_lt.2 ⟨by dsimp [u, v]; linarith, by dsimp [u, v]; linarith⟩
  have hsin_u_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by dsimp [u]; linarith)
  have hcos_gt : Real.cos u < Real.cos v := by
    rw [← Real.cos_abs v]; exact cos_lt_cos_pi (abs_nonneg v) hv_abs (by dsimp [u]; linarith)
  have hD_pos : 0 < D := by rw [hD_eq]; exact mul_pos (by linarith) (sub_pos.2 hcos_gt)
  have hD_le : D ≤ 4 * Real.sin u * Real.sin (u / 2) ^ 2 := by
    have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    have := Real.cos_le_one v
    rw [hD_eq]; nlinarith [h1, hsin_u_pos]
  have hN_eq : N = 2 * Real.sqrt 2 * Real.sin (s + Real.pi / 4) * Real.sin u := by
    have hsqrt : Real.sqrt 2 * Real.sin (s + Real.pi / 4) = Real.sin s + Real.cos s := by
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
      linear_combination (Real.sin s + Real.cos s) / 2 * hsq
    dsimp [N]
    rw [show τ₂ = s + u by dsimp [s, u]; ring, show τ₁ = s - u by dsimp [s, u]; ring,
      Real.sin_add, Real.sin_sub, Real.cos_sub, Real.cos_add]
    nlinarith [hsqrt]
  have hsin_s_pos : 0 < Real.sin (s + Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [s]; linarith [Real.pi_pos])
      (by dsimp [s]; linarith [Real.pi_pos])
  have hsin_q_pos : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by dsimp [u]; linarith)
  rw [show (τ₂ - τ₁) / 4 = u / 2 by dsimp [u]; ring, div_le_iff₀ (by positivity)]
  have hbg_nn : 0 ≤ β + γ := by
    have hN_pos : 0 < N := by rw [hN_eq]; positivity
    nlinarith [hlin, hD_pos, hδ]
  have hstep1 : (β + γ) * D ≤ (β + γ) * (4 * Real.sin u * Real.sin (u / 2) ^ 2) :=
    mul_le_mul_of_nonneg_left hD_le hbg_nn
  rw [hlin, hN_eq] at hstep1
  nlinarith [hsin_u_pos]

private lemma totalVariation_ge_four_mul_sum {f : ℝ → ℝ} {τ₁ x_p x_m τ₂ x_max M_p M_m ν δ : ℝ}
    (hac : AbsolutelyContinuousOnInterval f 0 (2 * Real.pi))
    (hanti : ∀ t : ℝ, f (t + Real.pi) = -f t)
    (hord : 0 ≤ τ₁ ∧ τ₁ ≤ x_p ∧ x_p ≤ x_m ∧ x_m ≤ τ₂ ∧ τ₂ ≤ x_max ∧ x_max ≤ Real.pi)
    (hMp : 0 < M_p) (hMm : 0 < M_m) (hδ : 0 < δ)
    (hzero₁ : f τ₁ = 0) (hzero₂ : f τ₂ = 0)
    (hfxp : f x_p = M_p) (hfxm : f x_m = -M_m)
    (hfxmax : f x_max = ν + δ) (hfpi_ge : δ ≤ f Real.pi) (hfpi_le : f Real.pi ≤ ν + δ) :
    4 * (ν + δ + M_p + M_m) ≤ totalVariation f := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hord
  rw [totalVariation_eq_two_mul_pi hac hanti]
  have hi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      IntervalIntegrable (fun t ↦ |deriv f t|) volume a b := fun a b ha hab hb ↦
    hac.intervalIntegrable_deriv.abs.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (by positivity)]
      exact Icc_subset_Icc ha (by linarith [Real.pi_pos]))
  have s1 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 τ₁ le_rfl h0 (by linarith)) (hi τ₁ Real.pi h0 (by linarith) le_rfl)
  have s2 := intervalIntegral.integral_add_adjacent_intervals
    (hi τ₁ x_p h0 h1 (by linarith)) (hi x_p Real.pi (by linarith) (by linarith) le_rfl)
  have s3 := intervalIntegral.integral_add_adjacent_intervals
    (hi x_p x_m (by linarith) h2 (by linarith)) (hi x_m Real.pi (by linarith) (by linarith) le_rfl)
  have s4 := intervalIntegral.integral_add_adjacent_intervals
    (hi x_m τ₂ (by linarith) h3 (by linarith)) (hi τ₂ Real.pi (by linarith) (by linarith) le_rfl)
  have s5 := intervalIntegral.integral_add_adjacent_intervals
    (hi τ₂ x_max (by linarith) h4 h5) (hi x_max Real.pi (by linarith) h5 le_rfl)
  have b1 := abs_sub_le_integral_abs_deriv hac le_rfl h0 (by linarith)
  have b2 := abs_sub_le_integral_abs_deriv hac h0 h1 (by linarith)
  have b3 := abs_sub_le_integral_abs_deriv hac (by linarith) h2 (by linarith)
  have b4 := abs_sub_le_integral_abs_deriv hac (by linarith) h3 (by linarith)
  have b5 := abs_sub_le_integral_abs_deriv hac (by linarith) h4 (by linarith)
  have b6 := abs_sub_le_integral_abs_deriv hac (by linarith) h5 (by linarith [Real.pi_pos])
  have hf0 : f 0 = -f Real.pi := by have := hanti 0; rw [zero_add] at this; linarith
  have e1 : |f τ₁ - f 0| = f Real.pi := by
    rw [hzero₁, hf0, zero_sub, neg_neg, abs_of_pos (hδ.trans_le hfpi_ge)]
  have e2 : |f x_p - f τ₁| = M_p := by rw [hfxp, hzero₁, sub_zero, abs_of_pos hMp]
  have e3 : |f x_m - f x_p| = M_p + M_m := by
    rw [hfxm, hfxp, show -M_m - M_p = -(M_p + M_m) by ring, abs_neg, abs_of_pos (by linarith)]
  have e4 : |f τ₂ - f x_m| = M_m := by rw [hzero₂, hfxm, zero_sub, neg_neg, abs_of_pos hMm]
  have e5 : |f x_max - f τ₂| = ν + δ := by rw [hfxmax, hzero₂, sub_zero, abs_of_pos (by linarith)]
  have e6 : |f Real.pi - f x_max| = ν + δ - f Real.pi := by
    rw [hfxmax, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith [s1, s2, s3, s4, s5, b1, b2, b3, b4, b5, b6, e1, e2, e3, e4, e5, e6]

/-! ### 3. Main Theorems: Lemma 3.2, Corollary 3.1, and Corollary 3.2 -/

/-- Sharp lower bound on the total variation `totalVariation f` of an absolutely continuous
$\pi$-anti-periodic function $f$ on $[0, 2\pi]$ with vanishing first Fourier coefficients,
negative on $[0, \tau_1)$, vanishing at $\tau_1$ and $\tau_2$, positive on $(\tau_2, \pi/2)$,
and bounded below by $\delta > 0$ on $[\pi/2, \pi]$ with $\nu = \sup_{[\pi/2, \pi]} f - \delta$. -/
theorem lower_bound_variation_f {f : ℝ → ℝ} {τ₁ τ₂ δ ν : ℝ}
    (hac : AbsolutelyContinuousOnInterval f 0 (2 * Real.pi))
    (hanti : ∀ t : ℝ, f (t + Real.pi) = -f t)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin t = 0)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos t = 0)
    (hτ : 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < Real.pi / 2)
    (hδ : 0 < δ)
    (hneg : ∀ t ∈ Ico 0 τ₁, f t < 0)
    (hzero₁ : f τ₁ = 0) (hzero₂ : f τ₂ = 0)
    (hpos : ∀ t ∈ Ioo τ₂ (Real.pi / 2), 0 < f t)
    (hge : ∀ t ∈ Icc (Real.pi / 2) Real.pi, δ ≤ f t)
    (hν : ν = sSup (f '' Icc (Real.pi / 2) Real.pi) - δ) :
    4 * (ν + δ) + 2 * Real.sqrt 2 * δ *
      Real.sin ((τ₁ + τ₂) / 2 + Real.pi / 4) / Real.sin ((τ₂ - τ₁) / 4) ^ 2 <
    totalVariation f := by
  have hpi2_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont2 : ContinuousOn f (Icc 0 (2 * Real.pi)) := by
    simpa only [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hac.continuousOn
  have hcont : ContinuousOn f (Icc 0 Real.pi) :=
    hcont2.mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))
  obtain ⟨hsin_pi, hcos_pi⟩ := fourier_zero_pi_of_anti hcont2 hanti hsin hcos
  have hneg_cc : ∀ t ∈ Icc 0 τ₁, f t ≤ 0 := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact hzero₁.le
    · exact (hneg t ⟨ht.1, hlt⟩).le
  have hpos_cc : ∀ t ∈ Icc τ₂ (Real.pi / 2), 0 ≤ f t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt1
    · exact hzero₂.ge
    · rcases ht.2.eq_or_lt with rfl | hlt2
      · exact hδ.le.trans (hge (Real.pi / 2) ⟨le_rfl, hpi2_le⟩)
      · exact (hpos t ⟨hlt1, hlt2⟩).le
  obtain ⟨t_x, hτ₁x, hxτ₂, htx_eq⟩ :=
    exists_balance_point hcont hsin_pi hcos_pi hτ hδ hneg_cc hpos_cc hge
  have hanti0 : f 0 = -f Real.pi := by have := hanti 0; rw [zero_add] at this; linarith
  obtain ⟨ν₁, ν₂, M_p, M_m, x_p, x_m, hν₁0, hν₁1, hν₂0, hν₂1, hMp, hMm,
      hxp_mem, hfxp, hMp_max, hxm_mem, hfxm, hMm_max, hIp, hIm, hs1_le, hc1_ge⟩ :=
    step1_balance_f1 hcont hanti0 hsin_pi hcos_pi ⟨hτ.1, hτ₁x, hxτ₂, hτ.2.2⟩
      hδ hneg_cc hpos_cc hge htx_eq
  obtain ⟨l, r, A, B, hτ₁l, hlx, hxr, hrτ₂, hA0, hAMp, hB0, hBMm, hs2, hc2⟩ :=
    step2_balance_f2 (hcont.mono (Icc_subset_Icc_right hpi2_le)) ⟨hτ.1, hτ₁x, hxτ₂, hτ.2.2⟩
      hδ ⟨hν₁0, hν₁1⟩ ⟨hν₂0, hν₂1⟩ hMp hMm hzero₁ hzero₂ hMp_max hMm_max hIp hIm hs1_le hc1_ge
  obtain ⟨m, β, γ, hlm, hmr, _, hβA, _, hγB, heq1, heq2⟩ :=
    step3_balance_f3 ⟨hτ.1, hτ₁l, hlx.trans hxr, hrτ₂, hτ.2.2⟩ hA0 hB0 hδ hs2 hc2
  have hstep4 := step4_min_sum_bound
    ⟨hτ.1, hτ₁l.trans hlm, hmr.trans hrτ₂, hτ.2.2⟩ hδ heq1 heq2
  obtain ⟨x_max, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨Real.pi / 2, le_rfl, hpi2_le⟩ (hcont.mono (Icc_subset_Icc_left (by positivity)))
  have hsup_eq : sSup (f '' Icc (Real.pi / 2) Real.pi) = f x_max :=
    IsGreatest.csSup_eq ⟨⟨x_max, hxmax_mem, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact hxmax ht⟩
  have hfxmax : f x_max = ν + δ := by linarith [hν, hsup_eq]
  have hfpi_le : f Real.pi ≤ ν + δ := by rw [← hfxmax]; exact hxmax ⟨hpi2_le, le_rfl⟩
  have htv_ge := totalVariation_ge_four_mul_sum hac hanti
    ⟨hτ.1.le, hxp_mem.1, hxp_mem.2.trans hxm_mem.1, hxm_mem.2,
      hτ.2.2.le.trans hxmax_mem.1, hxmax_mem.2⟩
    hMp hMm hδ hzero₁ hzero₂ hfxp hfxm hfxmax (hge Real.pi ⟨hpi2_le, le_rfl⟩) hfpi_le
  have hscale : 4 * (Real.sqrt 2 * δ * Real.sin ((τ₁ + τ₂) / 2 + Real.pi / 4) /
      (2 * Real.sin ((τ₂ - τ₁) / 4) ^ 2)) =
      2 * Real.sqrt 2 * δ * Real.sin ((τ₁ + τ₂) / 2 + Real.pi / 4) /
        Real.sin ((τ₂ - τ₁) / 4) ^ 2 := by ring
  linarith [htv_ge, hstep4, hscale, hβA.trans hAMp, hγB.trans hBMm]

/-- Sobolev $W^{1,1}((0, 2\pi), \mathbb{R})$ formulation of `lower_bound_variation_f`: if `f` is a
continuous representative of `u : TauCeti.W1p volume ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩ 1`
satisfying the sign, anti-periodicity, and Fourier-orthogonality hypotheses, then the $L^1$ norm
of the weak derivative `TauCeti.W1p.gradient u` obeys the same strict lower bound. -/
theorem lower_bound_variation_w1p
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) (2 * Real.pi), isOpen_Ioo⟩ 1)
    {f : ℝ → ℝ} {τ₁ τ₂ δ ν : ℝ}
    (hcont : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hrep : TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))] f)
    (hanti : ∀ t : ℝ, f (t + Real.pi) = -f t)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin t = 0)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos t = 0)
    (hτ : 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < Real.pi / 2)
    (hδ : 0 < δ)
    (hneg : ∀ t ∈ Ico 0 τ₁, f t < 0)
    (hzero₁ : f τ₁ = 0) (hzero₂ : f τ₂ = 0)
    (hpos : ∀ t ∈ Ioo τ₂ (Real.pi / 2), 0 < f t)
    (hge : ∀ t ∈ Icc (Real.pi / 2) Real.pi, δ ≤ f t)
    (hν : ν = sSup (f '' Icc (Real.pi / 2) Real.pi) - δ) :
    4 * (ν + δ) + 2 * Real.sqrt 2 * δ *
      Real.sin ((τ₁ + τ₂) / 2 + Real.pi / 4) / Real.sin ((τ₂ - τ₁) / 4) ^ 2 <
    ∫ t in (0 : ℝ)..(2 * Real.pi), |TauCeti.W1p.gradient u t| := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let w : C(Icc (0 : ℝ) (2 * Real.pi), ℝ) := ⟨fun t ↦ f t, hcont.domRestrict⟩
  have hw_eq : TauCeti.W1p.intervalRepresentativeL h2pi u = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff h2pi u w).2
    filter_upwards [hrep, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem h2pi.le (Ioo_subset_Icc_self hmem)]
    exact ht
  let g : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL h2pi u (projIcc 0 (2 * Real.pi) h2pi.le t)
  have hgf : EqOn g f (uIcc 0 (2 * Real.pi)) := fun t ht ↦ by
    rw [uIcc_of_le h2pi.le] at ht
    simp only [g, hw_eq, projIcc_of_mem h2pi.le ht]
    rfl
  have hac : AbsolutelyContinuousOnInterval f 0 (2 * Real.pi) :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL h2pi u).congr hgf
  have htv_eq : totalVariation f =
      ∫ t in (0 : ℝ)..(2 * Real.pi), |TauCeti.W1p.gradient u t| := by
    rw [totalVariation_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hae := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL h2pi u
    have hneq : ∀ᵐ t : ℝ, t ≠ 2 * Real.pi := by
      rw [ae_iff]; simp
    filter_upwards [hae, hneq] with t ht hne hmem
    rw [uIoc_of_le h2pi.le] at hmem
    have hnhds : g =ᶠ[𝓝 t] f := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩] with s hs
      exact hgf (uIcc_of_le h2pi.le ▸ Ioo_subset_Icc_self hs)
    rw [((ht (uIoc_of_le h2pi.le ▸ hmem)).congr_of_eventuallyEq hnhds.symm).deriv]
  rw [← htv_eq]
  exact lower_bound_variation_f hac hanti hsin hcos hτ hδ hneg hzero₁ hzero₂ hpos hge hν

/-- Trigonometric sum-to-product identity
$\sin((\tau_1 + \tau_2)/2 + \pi/4) - \sin((\tau_2 - \tau_1)/2 + \pi/4)
  = 2 \cos(\tau_2/2 + \pi/4) \sin(\tau_1/2)$. -/
theorem sin_half_add_sub_sin_half_sub (τ₁ τ₂ : ℝ) :
    Real.sin ((τ₁ + τ₂) / 2 + Real.pi / 4) - Real.sin ((τ₂ - τ₁) / 2 + Real.pi / 4) =
      2 * Real.cos (τ₂ / 2 + Real.pi / 4) * Real.sin (τ₁ / 2) := by
  rw [show (τ₁ + τ₂) / 2 + Real.pi / 4 = (τ₂ / 2 + Real.pi / 4) + τ₁ / 2 by ring,
    show (τ₂ - τ₁) / 2 + Real.pi / 4 = (τ₂ / 2 + Real.pi / 4) - τ₁ / 2 by ring,
    Real.sin_add, Real.sin_sub]
  ring

/-- Relaxed lower bound on `totalVariation f` depending on $\tau_1, \tau_2$ only through the
difference $\tau_2 - \tau_1$. -/
theorem relaxed_lower_bound_variation_f {f : ℝ → ℝ} {τ₁ τ₂ δ ν : ℝ}
    (hac : AbsolutelyContinuousOnInterval f 0 (2 * Real.pi))
    (hanti : ∀ t : ℝ, f (t + Real.pi) = -f t)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin t = 0)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos t = 0)
    (hτ : 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < Real.pi / 2)
    (hδ : 0 < δ)
    (hneg : ∀ t ∈ Ico 0 τ₁, f t < 0)
    (hzero₁ : f τ₁ = 0) (hzero₂ : f τ₂ = 0)
    (hpos : ∀ t ∈ Ioo τ₂ (Real.pi / 2), 0 < f t)
    (hge : ∀ t ∈ Icc (Real.pi / 2) Real.pi, δ ≤ f t)
    (hν : ν = sSup (f '' Icc (Real.pi / 2) Real.pi) - δ) :
    4 * (ν + δ) + 2 * Real.sqrt 2 * δ *
      Real.sin ((τ₂ - τ₁) / 2 + Real.pi / 4) / Real.sin ((τ₂ - τ₁) / 4) ^ 2 <
    totalVariation f := by
  have hbase := lower_bound_variation_f hac hanti hsin hcos hτ hδ hneg hzero₁ hzero₂ hpos hge hν
  have hcos_pos : 0 < Real.cos (τ₂ / 2 + Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, hτ.2.1, Real.pi_pos], by linarith [hτ.2.2]⟩
  have hsin_pos : 0 < Real.sin (τ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2.1, hτ.2.2])
  have hsin_le : Real.sin ((τ₂ - τ₁) / 2 + Real.pi / 4) ≤
      Real.sin ((τ₁ + τ₂) / 2 + Real.pi / 4) := by
    have := sin_half_add_sub_sin_half_sub τ₁ τ₂; nlinarith
  have hs_pos : 0 < Real.sin ((τ₂ - τ₁) / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hτ.2.1]) (by linarith [hτ.1, hτ.2.2])
  have hfrac := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsin_le (by positivity : 0 ≤ 2 * Real.sqrt 2 * δ))
    (sq_nonneg (Real.sin ((τ₂ - τ₁) / 4)))
  linarith

private lemma four_add_two_sqrt_two_mul_sin_div_sin_sq {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 2 * Real.pi) :
    4 + 2 * Real.sqrt 2 * Real.sin (x / 2 + Real.pi / 4) / Real.sin (x / 4) ^ 2 = 2 / G x := by
  have hsin_pos : 0 < Real.sin (x / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htan : (Real.tan (x / 4))⁻¹ = Real.cos (x / 4) / Real.sin (x / 4) := by
    rw [Real.tan_eq_sin_div_cos, inv_div]
  rw [G_eq_inv_sq, div_inv_eq_mul, htan]
  have hnum : Real.sqrt 2 * Real.sin (x / 2 + Real.pi / 4) =
      2 * Real.sin (x / 4) * Real.cos (x / 4) + Real.cos (x / 4) ^ 2 - Real.sin (x / 4) ^ 2 := by
    rw [show x / 2 = 2 * (x / 4) by ring, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four,
      Real.sin_two_mul, Real.cos_two_mul']
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    linear_combination
      (2 * Real.sin (x / 4) * Real.cos (x / 4) + Real.cos (x / 4) ^ 2 - Real.sin (x / 4) ^ 2) / 2 *
        hsq
  rw [show 2 * Real.sqrt 2 * Real.sin (x / 2 + Real.pi / 4) =
      2 * (Real.sqrt 2 * Real.sin (x / 2 + Real.pi / 4)) by ring, hnum]
  field_simp [hsin_pos.ne']
  ring

private lemma G_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * Real.pi) : 0 < G x := by
  rw [G_eq_inv_sq]
  have := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith : x / 4 < Real.pi / 2)
  positivity

private lemma G_mono_of_mem_Ioo {x y : ℝ}
    (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 2 * Real.pi) : G x ≤ G y := by
  rw [G_eq_inv_sq, G_eq_inv_sq]
  have htx := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith : x / 4 < Real.pi / 2)
  have hty := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith : y / 4 < Real.pi / 2)
  have hinv_le : (Real.tan (y / 4))⁻¹ ≤ (Real.tan (x / 4))⁻¹ := inv_anti₀ htx
    (Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith))
  have h1 : 0 < 1 + (Real.tan (y / 4))⁻¹ := by positivity
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- Dual-use bound: combining `totalVariation f ≤ 2π` with `relaxed_lower_bound_variation_f`
yields $\delta < (\pi - 2\nu) G(\Delta)$ for every $\Delta \in [\tau_2 - \tau_1, \pi/2]$. -/
theorem dual_use_corollary {f : ℝ → ℝ} {τ₁ τ₂ δ ν Δ : ℝ}
    (hac : AbsolutelyContinuousOnInterval f 0 (2 * Real.pi))
    (hanti : ∀ t : ℝ, f (t + Real.pi) = -f t)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin t = 0)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos t = 0)
    (hτ : 0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < Real.pi / 2)
    (hδ : 0 < δ)
    (hneg : ∀ t ∈ Ico 0 τ₁, f t < 0)
    (hzero₁ : f τ₁ = 0) (hzero₂ : f τ₂ = 0)
    (hpos : ∀ t ∈ Ioo τ₂ (Real.pi / 2), 0 < f t)
    (hge : ∀ t ∈ Icc (Real.pi / 2) Real.pi, δ ≤ f t)
    (hν : ν = sSup (f '' Icc (Real.pi / 2) Real.pi) - δ)
    (htv : totalVariation f ≤ 2 * Real.pi)
    (hΔ₁ : τ₂ - τ₁ ≤ Δ) (hΔ₂ : Δ ≤ Real.pi / 2) :
    δ < (Real.pi - 2 * ν) * G Δ := by
  have hrel := relaxed_lower_bound_variation_f hac hanti hsin hcos hτ hδ
    hneg hzero₁ hzero₂ hpos hge hν
  have hd0 : 0 < τ₂ - τ₁ := by linarith [hτ.2.1]
  have hd1 : τ₂ - τ₁ < 2 * Real.pi := by linarith [hτ.1, hτ.2.2, Real.pi_pos]
  have hΔ_lt : Δ < 2 * Real.pi := by linarith [Real.pi_pos]
  have hGd_pos : 0 < G (τ₂ - τ₁) := G_pos_of_mem_Ioo hd0 hd1
  have hGΔ_pos : 0 < G Δ := G_pos_of_mem_Ioo (hd0.trans_le hΔ₁) hΔ_lt
  have hrew : 4 * (ν + δ) + 2 * Real.sqrt 2 * δ *
      Real.sin ((τ₂ - τ₁) / 2 + Real.pi / 4) / Real.sin ((τ₂ - τ₁) / 4) ^ 2 =
      4 * ν + δ * (4 + 2 * Real.sqrt 2 * Real.sin ((τ₂ - τ₁) / 2 + Real.pi / 4) /
        Real.sin ((τ₂ - τ₁) / 4) ^ 2) := by ring
  rw [hrew, four_add_two_sqrt_two_mul_sin_div_sin_sq hd0 hd1] at hrel
  have hdiv_le : 2 / G Δ ≤ 2 / G (τ₂ - τ₁) :=
    div_le_div_of_nonneg_left (by norm_num) hGd_pos (G_mono_of_mem_Ioo hd0 hΔ₁ hΔ_lt)
  have h2 := mul_lt_mul_of_pos_right
    (by nlinarith : δ * (2 / G Δ) < 2 * (Real.pi - 2 * ν)) (by positivity : 0 < G Δ / 2)
  have hsimp : δ * (2 / G Δ) * (G Δ / 2) = δ := by field_simp [hGΔ_pos.ne']
  linarith [h2, hsimp]

/-! ### 4. Source Erratum Counterexample and Repaired Non-Vacuity Witness -/

/-- Counterexample showing mutual inconsistency of requiring $f(\tau_2) = 0$ simultaneously with
strict positivity $f(t) > 0$ on the left-closed interval $[\tau_2, \pi/2)$ when $\tau_2 < \pi/2$,
since $\tau_2 \in [\tau_2, \pi/2)$. -/
theorem erratum_lower_bound_closed_interval_unsatisfiable (f : ℝ → ℝ) {τ₂ : ℝ}
    (hτ₂ : τ₂ < Real.pi / 2)
    (hzero₂ : f τ₂ = 0)
    (hpos_closed : ∀ t ∈ Ico τ₂ (Real.pi / 2), 0 < f t) : False := by
  linarith [hpos_closed τ₂ ⟨le_rfl, hτ₂⟩]

private lemma integral_cos_int_mul_add_eq_zero (n : ℤ) (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t + φ) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ Real.sin ((n : ℝ) * x + φ) / (n : ℝ))
        (Real.cos ((n : ℝ) * t + φ)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x + φ) (n : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).add_const φ
    have h2 : HasDerivAt (fun x ↦ Real.sin ((n : ℝ) * x + φ))
        (Real.cos ((n : ℝ) * t + φ) * (n : ℝ)) t := (Real.hasDerivAt_sin _).comp t h1
    convert h2.div_const (n : ℝ) using 1
    field_simp [hn']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _)]
  have hper : Real.sin ((n : ℝ) * (2 * Real.pi) + φ) = Real.sin ((n : ℝ) * 0 + φ) := by
    rw [mul_zero, zero_add, add_comm]
    simpa [mul_comm, mul_assoc] using Real.sin_add_int_mul_two_pi φ n
  rw [hper, sub_self]

private lemma integral_sin_odd_shift_mul_trig_eq_zero (k : ℤ) (hk1 : k - 1 ≠ 0) (hk2 : k + 1 ≠ 0)
    (φ : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * t + φ) * Real.sin t = 0) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * t + φ) * Real.cos t = 0) := by
  have hsin0 : ∀ n : ℤ, n ≠ 0 → ∀ ψ : ℝ,
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * t + ψ) = 0 := fun n hn ψ ↦ by
    rw [show (fun t ↦ Real.sin ((n : ℝ) * t + ψ)) =
        fun t ↦ Real.cos ((n : ℝ) * t + (ψ - Real.pi / 2)) by
      ext t; rw [show (n : ℝ) * t + (ψ - Real.pi / 2) = ((n : ℝ) * t + ψ) - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two]]
    exact integral_cos_int_mul_add_eq_zero n hn _
  have hic : ∀ n : ℤ, IntervalIntegrable (fun t ↦ Real.cos ((n : ℝ) * t + φ))
      volume 0 (2 * Real.pi) := fun n ↦
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  have his : ∀ n : ℤ, IntervalIntegrable (fun t ↦ Real.sin ((n : ℝ) * t + φ))
      volume 0 (2 * Real.pi) := fun n ↦
    (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  constructor
  · rw [show (fun t ↦ Real.sin ((k : ℝ) * t + φ) * Real.sin t) =
        fun t ↦ (1 / 2 : ℝ) * Real.cos (((k - 1 : ℤ) : ℝ) * t + φ) -
          (1 / 2 : ℝ) * Real.cos (((k + 1 : ℤ) : ℝ) * t + φ) by
        ext t; push_cast
        have h1 := Real.cos_sub ((k : ℝ) * t + φ) t
        have h2 := Real.cos_add ((k : ℝ) * t + φ) t
        rw [show ((k : ℝ) - 1) * t + φ = ((k : ℝ) * t + φ) - t by ring,
          show ((k : ℝ) + 1) * t + φ = ((k : ℝ) * t + φ) + t by ring, h1, h2]
        ring,
      intervalIntegral.integral_sub ((hic (k - 1)).const_mul _) ((hic (k + 1)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_int_mul_add_eq_zero (k - 1) hk1 φ,
      integral_cos_int_mul_add_eq_zero (k + 1) hk2 φ]
    ring
  · rw [show (fun t ↦ Real.sin ((k : ℝ) * t + φ) * Real.cos t) =
        fun t ↦ (1 / 2 : ℝ) * Real.sin (((k + 1 : ℤ) : ℝ) * t + φ) +
          (1 / 2 : ℝ) * Real.sin (((k - 1 : ℤ) : ℝ) * t + φ) by
        ext t; push_cast
        have h1 := Real.sin_add ((k : ℝ) * t + φ) t
        have h2 := Real.sin_sub ((k : ℝ) * t + φ) t
        rw [show ((k : ℝ) + 1) * t + φ = ((k : ℝ) * t + φ) + t by ring,
          show ((k : ℝ) - 1) * t + φ = ((k : ℝ) * t + φ) - t by ring, h1, h2]
        ring,
      intervalIntegral.integral_add ((his (k + 1)).const_mul _) ((his (k - 1)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hsin0 (k + 1) hk2 φ, hsin0 (k - 1) hk1 φ]
    ring

private lemma trig_poly_factorization (s : ℝ) :
    -(3 * Real.sin (3 * s) + 3 * Real.sin (5 * s) + Real.sin (7 * s)) =
      Real.sin s * (1 + 32 * (2 * Real.sin s ^ 2 - 1) * (Real.sin s ^ 2 - 1) ^ 2) := by
  have hcs : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  have h3 := Real.sin_three_mul s
  have hc2 : Real.cos (2 * s) = 1 - 2 * Real.sin s ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq s]
  have hc3 : Real.cos (3 * s) = Real.cos s * (1 - 4 * Real.sin s ^ 2) := by
    rw [Real.cos_three_mul]; linear_combination 4 * Real.cos s * hcs
  have h5 : Real.sin (5 * s) = 5 * Real.sin s - 20 * Real.sin s ^ 3 + 16 * Real.sin s ^ 5 := by
    rw [show 5 * s = 3 * s + 2 * s by ring, Real.sin_add, h3, hc2, hc3, Real.sin_two_mul]
    linear_combination 2 * Real.sin s * (1 - 4 * Real.sin s ^ 2) * hcs
  have hc5 : Real.cos (5 * s) = Real.cos s * (1 - 12 * Real.sin s ^ 2 + 16 * Real.sin s ^ 4) := by
    rw [show 5 * s = 3 * s + 2 * s by ring, Real.cos_add, h3, hc2, hc3, Real.sin_two_mul]; ring
  have h7 : Real.sin (7 * s) =
      7 * Real.sin s - 56 * Real.sin s ^ 3 + 112 * Real.sin s ^ 5 - 64 * Real.sin s ^ 7 := by
    rw [show 7 * s = 5 * s + 2 * s by ring, Real.sin_add, h5, hc2, hc5, Real.sin_two_mul]
    linear_combination 2 * Real.sin s * (1 - 12 * Real.sin s ^ 2 + 16 * Real.sin s ^ 4) * hcs
  rw [h3, h5, h7]; ring

/-- Joint non-vacuity witness for the hypotheses of `lower_bound_variation_f`,
`relaxed_lower_bound_variation_f`, and `dual_use_corollary`: the odd-harmonic trigonometric
polynomial $f(t) = -\frac{1}{100}(3\sin(3(t-\pi/4)) + 3\sin(5(t-\pi/4)) + \sin(7(t-\pi/4)))$
satisfies all sign, zero, Fourier, and total-variation hypotheses jointly. -/
theorem exists_witness_lower_bound_variation_f :
    ∃ (f : ℝ → ℝ) (τ₁ τ₂ δ : ℝ),
      AbsolutelyContinuousOnInterval f 0 (2 * Real.pi) ∧
      (∀ t : ℝ, f (t + Real.pi) = -f t) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin t = 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos t = 0) ∧
      (0 < τ₁ ∧ τ₁ < τ₂ ∧ τ₂ < Real.pi / 2) ∧
      0 < δ ∧
      (∀ t ∈ Ico 0 τ₁, f t < 0) ∧
      f τ₁ = 0 ∧ f τ₂ = 0 ∧
      (∀ t ∈ Ioo τ₂ (Real.pi / 2), 0 < f t) ∧
      (∀ t ∈ Icc (Real.pi / 2) Real.pi, δ ≤ f t) ∧
      totalVariation f ≤ 2 * Real.pi := by
  let f : ℝ → ℝ := fun t ↦
    -(1 / 100 : ℝ) * (3 * Real.sin (3 * (t - Real.pi / 4)) +
      3 * Real.sin (5 * (t - Real.pi / 4)) + Real.sin (7 * (t - Real.pi / 4)))
  let f' : ℝ → ℝ := fun t ↦
    -(1 / 100 : ℝ) * (9 * Real.cos (3 * (t - Real.pi / 4)) +
      15 * Real.cos (5 * (t - Real.pi / 4)) + 7 * Real.cos (7 * (t - Real.pi / 4)))
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - Real.pi / 4) 1 t :=
      (hasDerivAt_id t).sub_const (Real.pi / 4)
    have hk : ∀ c : ℝ, HasDerivAt (fun x ↦ Real.sin (c * (x - Real.pi / 4)))
        (Real.cos (c * (t - Real.pi / 4)) * (c * 1)) t := fun c ↦
      (Real.hasDerivAt_sin _).comp t (hsub.const_mul c)
    convert (((hk 3 |>.const_mul 3).add (hk 5 |>.const_mul 3)).add (hk 7)).const_mul
      (-(1 / 100 : ℝ)) using 1
    dsimp [f']; ring
  have hf'_cont : Continuous f' := by dsimp [f']; fun_prop
  have hac : AbsolutelyContinuousOnInterval f 0 (2 * Real.pi) := by
    have hint : IntervalIntegrable f' volume 0 (2 * Real.pi) :=
      hf'_cont.intervalIntegrable 0 (2 * Real.pi)
    have hprim := hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f 0) 0 (2 * Real.pi) :=
      (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hconst.add hprim).congr fun t _ ↦ ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hderiv x) (hf'_cont.intervalIntegrable 0 t)
    simp only [Pi.add_apply]; linarith
  have hanti : ∀ t : ℝ, f (t + Real.pi) = -f t := fun t ↦ by
    dsimp [f]
    have e3 : 3 * (t + Real.pi - Real.pi / 4) =
        3 * (t - Real.pi / 4) + 2 * Real.pi + Real.pi := by ring
    have e5 : 5 * (t + Real.pi - Real.pi / 4) =
        5 * (t - Real.pi / 4) + ((2 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi := by norm_num; ring
    have e7 : 7 * (t + Real.pi - Real.pi / 4) =
        7 * (t - Real.pi / 4) + ((3 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi := by norm_num; ring
    rw [e3, Real.sin_add_pi, Real.sin_add_two_pi, e5, Real.sin_add_pi,
      Real.sin_add_nat_mul_two_pi, e7, Real.sin_add_pi, Real.sin_add_nat_mul_two_pi]
    ring
  have hfourier : ∀ w : ℝ → ℝ, Continuous w →
      (∀ k : ℤ, k - 1 ≠ 0 → k + 1 ≠ 0 → ∀ φ : ℝ,
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * t + φ) * w t = 0) →
      ∫ t in (0 : ℝ)..(2 * Real.pi), f t * w t = 0 := fun w hw h0 ↦ by
    have hi : ∀ k : ℤ, ∀ φ : ℝ,
        IntervalIntegrable (fun t ↦ Real.sin ((k : ℝ) * t + φ) * w t)
          volume 0 (2 * Real.pi) := fun k φ ↦
      ((Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).add continuous_const)).mul hw).intervalIntegrable _ _
    rw [show (fun t ↦ f t * w t) = fun t ↦
        -(3 / 100 : ℝ) * (Real.sin ((3 : ℤ) * t + (-3 * Real.pi / 4)) * w t) +
        -(3 / 100 : ℝ) * (Real.sin ((5 : ℤ) * t + (-5 * Real.pi / 4)) * w t) +
        -(1 / 100 : ℝ) * (Real.sin ((7 : ℤ) * t + (-7 * Real.pi / 4)) * w t) by
        ext t; dsimp [f]; push_cast
        rw [show 3 * (t - Real.pi / 4) = 3 * t + -3 * Real.pi / 4 by ring,
          show 5 * (t - Real.pi / 4) = 5 * t + -5 * Real.pi / 4 by ring,
          show 7 * (t - Real.pi / 4) = 7 * t + -7 * Real.pi / 4 by ring]; ring,
      intervalIntegral.integral_add (((hi 3 _).const_mul _).add ((hi 5 _).const_mul _))
        ((hi 7 _).const_mul _),
      intervalIntegral.integral_add ((hi 3 _).const_mul _) ((hi 5 _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      h0 3 (by decide) (by decide) _, h0 5 (by decide) (by decide) _,
      h0 7 (by decide) (by decide) _]
    ring
  have hsin := hfourier Real.sin Real.continuous_sin
    fun k h1 h2 φ ↦ (integral_sin_odd_shift_mul_trig_eq_zero k h1 h2 φ).1
  have hcos := hfourier Real.cos Real.continuous_cos
    fun k h1 h2 φ ↦ (integral_sin_odd_shift_mul_trig_eq_zero k h1 h2 φ).2
  let Q : ℝ → ℝ := fun u ↦ 1 + 32 * (2 * u - 1) * (u - 1) ^ 2
  have hf_eq : ∀ t : ℝ, f t = (1 / 100 : ℝ) * Real.sin (t - Real.pi / 4) *
      Q (Real.sin (t - Real.pi / 4) ^ 2) := fun t ↦ by
    dsimp [f, Q]; linarith [trig_poly_factorization (t - Real.pi / 4)]
  have hQ0 : Q 0 < 0 := by dsimp [Q]; norm_num
  have hQhalf : 0 < Q (1 / 2) := by dsimp [Q]; norm_num
  obtain ⟨u₀, hu₀_mem, hu₀_zero⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by dsimp [Q]; fun_prop : ContinuousOn Q (Icc 0 (1 / 2))) ⟨hQ0.le, hQhalf.le⟩
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_mem.1 (by rintro rfl; linarith)
  have hu₀_lt : u₀ < 1 / 2 := lt_of_le_of_ne hu₀_mem.2 (by rintro rfl; linarith)
  have hQ_mono : StrictMonoOn Q (Icc 0 (1 / 2)) := fun a ha b hb hab ↦ by
    dsimp [Q]
    have hsq : (1 - b) ^ 2 < (1 - a) ^ 2 := by nlinarith [ha.1, hb.2]
    nlinarith [hb.2]
  set x₀ := Real.sqrt u₀
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.2 hu₀_pos
  have hx₀_sq : x₀ ^ 2 = u₀ := Real.sq_sqrt hu₀_pos.le
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hx₀_lt : x₀ < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have hlt := Real.sqrt_lt_sqrt hu₀_pos.le hu₀_lt
    have h2 : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']; nlinarith
    linarith
  set s₀ := Real.arcsin x₀
  have hs₀_pos : 0 < s₀ := Real.arcsin_pos.2 hx₀_pos
  have hs₀_lt : s₀ < Real.pi / 4 := by
    have h1 := Real.arcsin_lt_arcsin (by linarith) hx₀_lt (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
  have hsin_s₀ : Real.sin s₀ = x₀ :=
    Real.sin_arcsin (by linarith) (hx₀_lt.le.trans (Real.sin_le_one _))
  set τ₁ := Real.pi / 4 - s₀
  set τ₂ := Real.pi / 4 + s₀
  set δ := (1 / 100 : ℝ) * (Real.sqrt 2 / 2)
  refine ⟨f, τ₁, τ₂, δ, hac, hanti, hsin, hcos,
    ⟨by dsimp [τ₁]; linarith, by dsimp [τ₁, τ₂]; linarith, by dsimp [τ₂]; linarith⟩,
    by dsimp [δ]; positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; rw [hf_eq t]
    have hst : t - Real.pi / 4 < -s₀ := by dsimp [τ₁] at ht; linarith [ht.2]
    have hsin_lt : Real.sin (t - Real.pi / 4) < -x₀ := by
      simpa [Real.sin_neg, hsin_s₀] using Real.strictMonoOn_sin
        ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ hst
    have hsin_ge : -(Real.sqrt 2 / 2) ≤ Real.sin (t - Real.pi / 4) := by
      simpa [Real.sin_neg, Real.sin_pi_div_four] using Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩ (by linarith [ht.1] : -(Real.pi / 4) ≤ _)
    have hQ_pos : 0 < Q (Real.sin (t - Real.pi / 4) ^ 2) := hu₀_zero ▸
      hQ_mono ⟨hu₀_pos.le, hu₀_lt.le⟩ ⟨by positivity, by nlinarith⟩ (by nlinarith [hx₀_sq])
    nlinarith
  · rw [hf_eq τ₁, show τ₁ - Real.pi / 4 = -s₀ by dsimp [τ₁]; ring,
      Real.sin_neg, hsin_s₀, neg_sq, hx₀_sq, hu₀_zero, mul_zero]
  · rw [hf_eq τ₂, show τ₂ - Real.pi / 4 = s₀ by dsimp [τ₂]; ring,
      hsin_s₀, hx₀_sq, hu₀_zero, mul_zero]
  · intro t ht; rw [hf_eq t]
    have hst : s₀ < t - Real.pi / 4 := by dsimp [τ₂] at ht; linarith [ht.1]
    have hsin_gt : x₀ < Real.sin (t - Real.pi / 4) := by
      simpa [hsin_s₀] using Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [ht.2]⟩ hst
    have hsin_le : Real.sin (t - Real.pi / 4) ≤ Real.sqrt 2 / 2 := by
      simpa [Real.sin_pi_div_four] using Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [ht.2]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [ht.2] : t - Real.pi / 4 ≤ Real.pi / 4)
    have hQ_pos : 0 < Q (Real.sin (t - Real.pi / 4) ^ 2) := hu₀_zero ▸
      hQ_mono ⟨hu₀_pos.le, hu₀_lt.le⟩ ⟨by positivity, by nlinarith⟩ (by nlinarith [hx₀_sq])
    nlinarith
  · intro t ht; rw [hf_eq t]
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin (t - Real.pi / 4) := by
      rcases le_total (t - Real.pi / 4) (Real.pi / 2) with hle | hge'
      · simpa [Real.sin_pi_div_four] using
          sin_le_sin_half_pi (by positivity) (by linarith [ht.1] : Real.pi / 4 ≤ _) hle
      · rw [← Real.sin_pi_sub (t - Real.pi / 4)]
        simpa [Real.sin_pi_div_four] using sin_le_sin_half_pi (by positivity)
          (by linarith [ht.2] : Real.pi / 4 ≤ Real.pi - (t - Real.pi / 4)) (by linarith)
    have hu_ge : 1 / 2 ≤ Real.sin (t - Real.pi / 4) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hQ_ge : 1 ≤ Q (Real.sin (t - Real.pi / 4) ^ 2) := by
      dsimp [Q]; nlinarith [sq_nonneg (Real.sin (t - Real.pi / 4) ^ 2 - 1)]
    dsimp [δ]; nlinarith [Real.sqrt_nonneg 2]
  · rw [totalVariation_def]
    calc ∫ t in (0 : ℝ)..(2 * Real.pi), |deriv f t|
        ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by positivity)
            hac.intervalIntegrable_deriv.abs intervalIntegrable_const fun t _ ↦ by
              rw [(hderiv t).deriv]; dsimp [f']
              rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
              have h3 := Real.abs_cos_le_one (3 * (t - Real.pi / 4))
              have h5 := Real.abs_cos_le_one (5 * (t - Real.pi / 4))
              have h7 := Real.abs_cos_le_one (7 * (t - Real.pi / 4))
              have ht1 := abs_add_le
                (9 * Real.cos (3 * (t - Real.pi / 4)) + 15 * Real.cos (5 * (t - Real.pi / 4)))
                (7 * Real.cos (7 * (t - Real.pi / 4)))
              have ht2 := abs_add_le
                (9 * Real.cos (3 * (t - Real.pi / 4))) (15 * Real.cos (5 * (t - Real.pi / 4)))
              simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9),
                abs_of_pos (by norm_num : (0 : ℝ) < 15),
                abs_of_pos (by norm_num : (0 : ℝ) < 7)] at ht1 ht2
              linarith
      _ = 2 * Real.pi := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

end Papers.arxiv_2504_20229
