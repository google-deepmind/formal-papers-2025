module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.AlphaStableTailBounds

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Convergence Toward $\alpha$-Stable Laws in Dimension $1$ (Section 4.2)

Formalizes the Riemann-sum convergence and main weak-convergence theorem of Section 4.2
(lines 647–819 of `main.tex`) of Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.lemma_riemann_f_alpha`: Riemann-sum convergence of
  $r^{-1} \sum_{x \in \mathbb{Z}} |f'(x / r)|^\alpha$ to $\int_{\mathbb{R}} |f'(x)|^\alpha$.
- `Papers.arxiv_2503_02627.thm_cv_alpha_stable`,
  `Papers.arxiv_2503_02627.thm_cv_alpha_stable_dim_one`: convergence in distribution toward the
  symmetric $\alpha$-stable law on $\mathbb{R}$ and on `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

- `main.tex`:
  - Lemma 4.4 (lines 741–765): `lemma_riemann_f_alpha`.
  - Theorem 4.2 (lines 651–655, 768–818): `thm_cv_alpha_stable`,
    `thm_cv_alpha_stable_dim_one`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real SchwartzMap Topology

/-! ### 1. Riemann Sum Convergence for $|f'|^\alpha$ -/

private lemma integrable_abs_schwartz_rpow (g : 𝓢(ℝ, ℝ)) {α : ℝ} (hα : 1 < α) :
    Integrable (fun y : ℝ ↦ |g y| ^ α) volume := by
  let M := SchwartzMap.seminorm ℝ 0 0 g
  refine (g.integrable.norm.const_mul (M ^ (α - 1))).mono'
    ((continuous_abs.comp g.continuous).rpow_const fun _ ↦
      Or.inr (zero_lt_one.trans hα).le).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α), Real.norm_eq_abs]
  by_cases hg0 : g y = 0
  · simp [hg0, Real.zero_rpow (zero_lt_one.trans hα).ne']
  · have hp : 0 < |g y| := abs_pos.mpr hg0
    have hle : |g y| ≤ M := by simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ g y
    have hpow : |g y| ^ α = |g y| ^ (α - 1) * |g y| := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hle (sub_pos.mpr hα).le) hp.le

private lemma tendsto_schwartz_rpow_tail_zero (g : 𝓢(ℝ, ℝ)) {α q : ℝ} (hα : 1 < α) (hq : 1 < q) :
    Tendsto (fun r : ℝ ↦ r⁻¹ * ∑' x : ℤ,
      if x ∈ truncLattice1D (r ^ q) then 0 else |g ((x : ℝ) / r)| ^ α) atTop (𝓝 0) := by
  let M := SchwartzMap.seminorm ℝ 0 0 g; let S₂ := SchwartzMap.seminorm ℝ 2 0 g
  have hM_nn : 0 ≤ M := apply_nonneg _ g; have hS₂_nn : 0 ≤ S₂ := apply_nonneg _ g
  have hupper : Tendsto (fun r : ℝ ↦ (M ^ (α - 1) * S₂ * 4) * r ^ (1 - q)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul (M ^ (α - 1) * S₂ * 4)).congr
      fun _ ↦ by rw [show -(q - 1) = 1 - q by ring]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ mul_nonneg
      (inv_nonneg.mpr (zero_le_one.trans hr))
      (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)) ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with r hr
  have hr_pos : 0 < r := zero_lt_two.trans hr
  have hrq : 2 < r ^ q := (by norm_num : (2 : ℝ) = 2 ^ (1 : ℝ)).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq).trans
      (Real.rpow_lt_rpow two_pos.le hr (zero_lt_one.trans hq)))
  have hs2 := summable_tail_one_div_int_abs_rpow (r ^ q) one_lt_two
  have hterm : ∀ x : ℤ, (if x ∈ truncLattice1D (r ^ q) then (0 : ℝ) else |g ((x : ℝ) / r)| ^ α) ≤
      (M ^ (α - 1) * S₂ * r ^ 2) *
        (if x ∈ truncLattice1D (r ^ q) then 0 else 1 / |(x : ℝ)| ^ (2 : ℝ)) := fun x ↦ by
    by_cases hx : x ∈ truncLattice1D (r ^ q)
    · simp only [hx, ↓reduceIte, mul_zero, le_rfl]
    · simp only [hx, ↓reduceIte]
      have hx0 : x ≠ 0 := fun h0 ↦ hx (by simp [h0, (zero_lt_two.trans hrq).le])
      have hx_pos : 0 < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx0)
      have hsem : |((x : ℝ) / r)| ^ 2 * |g ((x : ℝ) / r)| ≤ S₂ := by
        simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm' ℝ 2 0 g ((x : ℝ) / r)
      rw [abs_div, abs_of_pos hr_pos, div_pow, div_mul_eq_mul_div,
        div_le_iff₀ (pow_pos hr_pos 2)] at hsem
      have hg_decay : |g ((x : ℝ) / r)| ≤ S₂ * r ^ 2 / |(x : ℝ)| ^ 2 :=
        (le_div_iff₀ (pow_pos hx_pos 2)).mpr (by linarith)
      have hg_M : |g ((x : ℝ) / r)| ≤ M := by
        simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ g ((x : ℝ) / r)
      by_cases hg0 : g ((x : ℝ) / r) = 0
      · rw [hg0, abs_zero, Real.zero_rpow (zero_lt_one.trans hα).ne']; positivity
      · have hp : 0 < |g ((x : ℝ) / r)| := abs_pos.mpr hg0
        calc |g ((x : ℝ) / r)| ^ α = |g ((x : ℝ) / r)| ^ (α - 1) * |g ((x : ℝ) / r)| := by
              rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
          _ ≤ M ^ (α - 1) * (S₂ * r ^ 2 / |(x : ℝ)| ^ 2) :=
              mul_le_mul (Real.rpow_le_rpow hp.le hg_M (sub_pos.mpr hα).le) hg_decay hp.le
                (Real.rpow_nonneg hM_nn _)
          _ = (M ^ (α - 1) * S₂ * r ^ 2) * (1 / |(x : ℝ)| ^ (2 : ℝ)) := by
              rw [Real.rpow_two]; ring
  have hsum_f : Summable (fun x : ℤ ↦ if x ∈ truncLattice1D (r ^ q) then (0 : ℝ)
      else |g ((x : ℝ) / r)| ^ α) :=
    (hs2.mul_left _).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hterm
  have htsum_le :
      (∑' x : ℤ, if x ∈ truncLattice1D (r ^ q) then (0 : ℝ) else |g ((x : ℝ) / r)| ^ α) ≤
      (M ^ (α - 1) * S₂ * r ^ 2) * ((2 ^ (2 : ℝ) / (2 - 1)) * (r ^ q) ^ (1 - (2 : ℝ))) := by
    refine (hsum_f.tsum_le_tsum hterm (hs2.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_int_tail_rpow_le hrq one_lt_two) (by positivity)
  calc r⁻¹ * (∑' x : ℤ, if x ∈ truncLattice1D (r ^ q) then 0 else |g ((x : ℝ) / r)| ^ α)
      ≤ r⁻¹ * ((M ^ (α - 1) * S₂ * r ^ 2) *
          ((2 ^ (2 : ℝ) / (2 - 1)) * (r ^ q) ^ (1 - (2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr hr_pos.le)
    _ = (M ^ (α - 1) * S₂ * 4) * r ^ (1 - q) := by
        rw [show (2 : ℝ) ^ (2 : ℝ) / (2 - 1) = 4 by norm_num,
          show (1 : ℝ) - 2 = -1 by norm_num, ← Real.rpow_mul hr_pos.le, mul_neg_one,
          ← Real.rpow_neg_one r, ← Real.rpow_two r]
        calc r ^ (-1 : ℝ) * ((M ^ (α - 1) * S₂ * r ^ (2 : ℝ)) * (4 * r ^ (-q)))
            = (M ^ (α - 1) * S₂ * 4) * (r ^ (-1 : ℝ) * r ^ (2 : ℝ) * r ^ (-q)) := by ring
          _ = (M ^ (α - 1) * S₂ * 4) * r ^ (1 - q) := by
              rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 2; ring

/-- Riemann-sum convergence $\lim_{r \to \infty} r^{-1} \sum_{x \in \mathbb{Z}} |f'(x / r)|^\alpha
= \int_{\mathbb{R}} |f'(x)|^\alpha\,\mathrm{d}x$ for $\alpha > 1$ and
$f \in \mathcal{S}(\mathbb{R})$. -/
theorem lemma_riemann_f_alpha {α : ℝ} (hα : 1 < α) (f : 𝓢(ℝ, ℝ)) :
    Tendsto (fun r : ℝ ↦ r⁻¹ * ∑' x : ℤ, |deriv f ((x : ℝ) / r)| ^ α)
      atTop (𝓝 (∫ x : ℝ, |deriv f x| ^ α)) := by
  let g : 𝓢(ℝ, ℝ) := SchwartzMap.derivCLM ℝ ℝ f
  have hg_eq : (g : ℝ → ℝ) = deriv f := funext (SchwartzMap.derivCLM_apply ℝ f)
  simp_rw [← hg_eq]
  have htail := tendsto_schwartz_rpow_tail_zero g hα (by norm_num : (1 : ℝ) < 3 / 2)
  suffices hmain : Tendsto
      (fun r : ℝ ↦ r⁻¹ * ∑ x ∈ truncLattice1D (r ^ (3 / 2 : ℝ)), |g ((x : ℝ) / r)| ^ α)
      atTop (𝓝 (∫ x : ℝ, |g x| ^ α)) by
    have hadd := hmain.add htail
    rw [add_zero] at hadd
    refine hadd.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ ?_)
    dsimp only
    have hsum : Summable (fun x : ℤ ↦ |g ((x : ℝ) / r)| ^ α) := by
      simpa [Real.norm_eq_abs] using summable_schwartz_div_rpow g hα.le hr
    rw [← mul_add, ← hsum.sum_add_tsum_compl (s := truncLattice1D (r ^ (3 / 2 : ℝ)))]
    congr 2
    have hcompl := tsum_subtype ((truncLattice1D (r ^ (3 / 2 : ℝ)) : Set ℤ)ᶜ)
      fun x ↦ |g ((x : ℝ) / r)| ^ α
    have hcompl' : (∑' x : ↥(truncLattice1D (r ^ (3 / 2 : ℝ)) : Set ℤ)ᶜ, |g ((x : ℝ) / r)| ^ α) =
        ∑' x : ℤ, if x ∈ truncLattice1D (r ^ (3 / 2 : ℝ)) then 0 else |g ((x : ℝ) / r)| ^ α :=
      hcompl.trans (tsum_congr fun x ↦ by
        by_cases hx : x ∈ truncLattice1D (r ^ (3 / 2 : ℝ)) <;> simp [hx])
    exact hcompl'.symm
  let M₁ := SchwartzMap.seminorm ℝ 0 0 g; let M₂ := SchwartzMap.seminorm ℝ 0 1 g
  have hM₁_nn : 0 ≤ M₁ := apply_nonneg _ g; have hM₂_nn : 0 ≤ M₂ := apply_nonneg _ g
  have hg_int : Integrable (fun y : ℝ ↦ |g y| ^ α) volume := integrable_abs_schwartz_rpow g hα
  have h_lip_pow : ∀ u v : ℝ, 0 ≤ u → u ≤ M₁ → 0 ≤ v → v ≤ M₁ →
      |u ^ α - v ^ α| ≤ α * M₁ ^ (α - 1) * |u - v| := fun u v hu0 huM hv0 hvM ↦ by
    have hd : ∀ w ∈ Icc (0 : ℝ) M₁, HasDerivAt (fun t : ℝ ↦ t ^ α) (α * w ^ (α - 1)) w :=
      fun _ _ ↦ Real.hasDerivAt_rpow_const (Or.inr hα.le)
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) M₁)
      (fun w hw ↦ (hd w hw).differentiableAt) (fun w hw ↦ by
        rw [(hd w hw).deriv, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (zero_lt_one.trans hα).le (Real.rpow_nonneg hw.1 _))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.1 hw.2 (sub_pos.mpr hα).le)
          (zero_lt_one.trans hα).le)
      (convex_Icc 0 M₁) ⟨hv0, hvM⟩ ⟨hu0, huM⟩
  have hg_lip : ∀ u v : ℝ, |g u - g v| ≤ M₂ * |u - v| := fun u v ↦ by
    have hd : ∀ w : ℝ, HasDerivAt g (deriv g w) w := fun _ ↦
      ((g.smooth 1).differentiable one_ne_zero).differentiableAt.hasDerivAt
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun w _ ↦ (hd w).differentiableAt) (fun w _ ↦ by
        rw [(hd w).deriv]
        simpa [Real.norm_eq_abs, iteratedDeriv_one] using SchwartzMap.le_seminorm' ℝ 0 1 g w)
      convex_univ (mem_univ v) (mem_univ u)
  let a_lo : ℝ → ℝ := fun r ↦ (-(⌊r ^ (3 / 2 : ℝ)⌋ : ℝ)) / r
  let b_hi : ℝ → ℝ := fun r ↦ ((⌊r ^ (3 / 2 : ℝ)⌋ : ℝ) + 1) / r
  have ha_bot : Tendsto a_lo atTop atBot := tendsto_atBot_mono' atTop
    (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ by
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hdiv : a_lo r ≤ (1 - r ^ (3 / 2 : ℝ)) / r :=
        div_le_div_of_nonneg_right
          (by linarith [(Int.sub_one_lt_floor (r ^ (3 / 2 : ℝ))).le]) hr_pos.le
      rw [sub_div, show r ^ (3 / 2 : ℝ) / r = r ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_sub_one hr_pos.ne']; congr 1; norm_num] at hdiv
      have hinv : 1 / r ≤ 1 := by simpa [one_div] using inv_le_one_of_one_le₀ hr
      change a_lo r ≤ -r ^ (1 / 2 : ℝ) + 1
      linarith)
    ((tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))).atBot_add
      tendsto_const_nhds)
  have hb_top : Tendsto b_hi atTop atTop := tendsto_atTop_mono' atTop
    (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ by
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hdiv : r ^ (3 / 2 : ℝ) / r ≤ b_hi r :=
        div_le_div_of_nonneg_right (Int.lt_floor_add_one _).le hr_pos.le
      rwa [← Real.rpow_sub_one hr_pos.ne', show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hdiv)
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hint_lim := intervalIntegral_tendsto_integral hg_int ha_bot hb_top
  have hdiff_lim : Tendsto (fun r : ℝ ↦
      (r⁻¹ * ∑ x ∈ truncLattice1D (r ^ (3 / 2 : ℝ)), |g ((x : ℝ) / r)| ^ α) -
        ∫ y in a_lo r..b_hi r, |g y| ^ α) atTop (𝓝 0) := by
    let L : ℝ := α * M₁ ^ (α - 1) * M₂; have hL_nn : 0 ≤ L := by dsimp [L]; positivity
    refine squeeze_zero_norm' (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ ?_)
      (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (3 * L))
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    let M : ℕ := ⌊r ^ (3 / 2 : ℝ)⌋.toNat
    have hM_cast : (M : ℤ) = ⌊r ^ (3 / 2 : ℝ)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (Real.rpow_nonneg hr_pos.le _))
    have hsum_int : (∫ y in a_lo r..b_hi r, |g y| ^ α) =
        ∑ x ∈ truncLattice1D (r ^ (3 / 2 : ℝ)),
          ∫ y in ((x : ℝ) / r)..(((x : ℝ) + 1) / r), |g y| ^ α := by
      let pts : ℕ → ℝ := fun j ↦ ((-(M : ℤ) + (j : ℤ) : ℤ) : ℝ) / r
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := fun y : ℝ ↦ |g y| ^ α)
        (μ := volume) (a := pts) (n := 2 * M + 1) fun _ _ ↦ hg_int.intervalIntegrable
      rw [show a_lo r = pts 0 by simp [pts, a_lo, hM_cast],
        show b_hi r = pts (2 * M + 1) by
          dsimp [pts, b_hi]; rw [← hM_cast]; push_cast; ring, ← hadj]
      refine Finset.sum_nbij (fun j : ℕ ↦ -(M : ℤ) + (j : ℤ))
        (fun j hj ↦ by
          rw [truncLattice1D_def, Finset.mem_Icc, ← hM_cast]
          have := Finset.mem_range.mp hj; omega)
        (fun j₁ _ j₂ _ h ↦ by
          have hj : (j₁ : ℤ) = (j₂ : ℤ) := Int.add_left_cancel h
          exact Int.ofNat.inj hj)
        (fun x hx ↦ by
          have hx' : -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ) := by
            have := Finset.mem_Icc.mp (truncLattice1D_def _ ▸ hx); rwa [← hM_cast] at this
          have h1 : 0 ≤ x + (M : ℤ) := by omega
          have h2 : ((x + (M : ℤ)).toNat : ℤ) = x + (M : ℤ) := Int.toNat_of_nonneg h1
          refine ⟨(x + (M : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
          · exact Int.ofNat_lt.mp (by rw [h2]; push_cast; omega)
          · change -(M : ℤ) + ((x + (M : ℤ)).toNat : ℤ) = x
            rw [h2]; ring)
        fun j _ ↦ by dsimp [pts]; congr 2; push_cast; ring
    have hsum_const : r⁻¹ * ∑ x ∈ truncLattice1D (r ^ (3 / 2 : ℝ)), |g ((x : ℝ) / r)| ^ α =
        ∑ x ∈ truncLattice1D (r ^ (3 / 2 : ℝ)),
          ∫ _y in ((x : ℝ) / r)..(((x : ℝ) + 1) / r), |g ((x : ℝ) / r)| ^ α := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((x : ℝ) + 1) / r - (x : ℝ) / r = r⁻¹ by ring]
    rw [hsum_const, hsum_int, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    have hterm_le : ∀ x ∈ truncLattice1D (r ^ (3 / 2 : ℝ)),
        |(∫ _y in ((x : ℝ) / r)..(((x : ℝ) + 1) / r), |g ((x : ℝ) / r)| ^ α) -
          ∫ y in ((x : ℝ) / r)..(((x : ℝ) + 1) / r), |g y| ^ α| ≤ L / r ^ 2 := fun x _ ↦ by
      have hle_ab : (x : ℝ) / r ≤ ((x : ℝ) + 1) / r :=
        div_le_div_of_nonneg_right (by linarith) hr_pos.le
      rw [← intervalIntegral.integral_sub intervalIntegrable_const hg_int.intervalIntegrable]
      refine (intervalIntegral.abs_integral_le_integral_abs hle_ab).trans ?_
      have hsub_int : IntervalIntegrable (fun y : ℝ ↦ |(|g ((x : ℝ) / r)| ^ α - |g y| ^ α)|)
          volume ((x : ℝ) / r) (((x : ℝ) + 1) / r) :=
        (intervalIntegrable_const.sub hg_int.intervalIntegrable).abs
      have hpt_bd : ∀ y ∈ Icc ((x : ℝ) / r) (((x : ℝ) + 1) / r),
          |(|g ((x : ℝ) / r)| ^ α - |g y| ^ α)| ≤ L * r⁻¹ := fun y hy ↦ by
        have hg1 : |g ((x : ℝ) / r)| ≤ M₁ := by
          simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ g ((x : ℝ) / r)
        have hg2 : |g y| ≤ M₁ := by
          simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ g y
        have h1 := h_lip_pow |g ((x : ℝ) / r)| |g y| (abs_nonneg _) hg1 (abs_nonneg _) hg2
        have h2 : |(|g ((x : ℝ) / r)| - |g y|)| ≤ M₂ * |(x : ℝ) / r - y| :=
          (abs_abs_sub_abs_le _ _).trans (hg_lip _ _)
        have hdist : |(x : ℝ) / r - y| ≤ r⁻¹ := abs_le.mpr
          ⟨by have h2' : y - (x : ℝ) / r ≤ r⁻¹ := by
                calc y - (x : ℝ) / r ≤ ((x : ℝ) + 1) / r - (x : ℝ) / r := sub_le_sub_right hy.2 _
                  _ = r⁻¹ := by ring
              linarith,
            by have hr_inv : (0 : ℝ) ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
               linarith [hy.1, hr_inv]⟩
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans
          (by calc α * M₁ ^ (α - 1) * (M₂ * |(x : ℝ) / r - y|)
                = L * |(x : ℝ) / r - y| := by dsimp [L]; ring
              _ ≤ L * r⁻¹ := mul_le_mul_of_nonneg_left hdist hL_nn)
      refine (intervalIntegral.integral_mono_on hle_ab hsub_int intervalIntegrable_const
        hpt_bd).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((x : ℝ) + 1) / r - (x : ℝ) / r = r⁻¹ by ring]
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_le).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (card_truncLattice1D_le (Real.one_le_rpow hr (by norm_num)))
      (by positivity)).trans_eq ?_
    calc 3 * r ^ (3 / 2 : ℝ) * (L / r ^ 2)
        = 3 * L * (r ^ (3 / 2 : ℝ) * (r ^ (2 : ℝ))⁻¹) := by
          rw [Real.rpow_two, div_eq_mul_inv]; ring
      _ = 3 * L * (r ^ (3 / 2 : ℝ) * r ^ (-(2 : ℝ))) := by rw [Real.rpow_neg hr_pos.le]
      _ = 3 * L * r ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
      _ = 3 * L * r ^ (-2⁻¹ : ℝ) := by congr 2; norm_num
  have hcomb := hdiff_lim.add hint_lim
  rw [zero_add] at hcomb
  exact hcomb.congr fun _ ↦ sub_add_cancel _ _

/-! ### 2. Main Convergence Theorem Toward $\alpha$-Stable Laws -/

private lemma tendsto_truncated_mean_sub_integral (f : 𝓢(ℝ, ℝ)) {α γ : ℝ} (hα : 1 < α)
    (hγ : 1 < γ) :
    Tendsto (fun r : ℝ ↦ r ^ ((α - 1) / α) *
      ((∑ x ∈ truncLattice1D (r ^ γ), f ((x : ℝ) / r)) - r * ∫ x : ℝ, f x)) atTop (𝓝 0) := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 (toComplexSchwartz f)
  have hF_eval : ∀ (r : ℝ) (hr : 0 < r) (n : ℤ),
      𝓕 ((toComplexSchwartz (dilateSchwartz f hr.ne') : 𝓢(ℝ, ℂ)) : ℝ → ℂ) n =
        (r : ℂ) * F (r * n) := fun r hr n ↦ by
    rw [Real.fourier_real_eq, SchwartzMap.fourier_coe, Real.fourier_real_eq]
    have hcomp : (fun x : ℝ ↦ Real.fourierChar (-(x * (n : ℝ))) •
        toComplexSchwartz (dilateSchwartz f hr.ne') x) =
        fun x : ℝ ↦ Real.fourierChar (-((x / r) * (r * (n : ℝ)))) • (f (x / r) : ℂ) := by
      ext x; simp only [toComplexSchwartz_apply, dilateSchwartz_apply, smul_eq_mul]
      rw [show r⁻¹ * x = x / r by ring, show x / r * (r * (n : ℝ)) = x * (n : ℝ) by
        field_simp [hr.ne']]
    rw [hcomp, Measure.integral_comp_div (fun y : ℝ ↦ Real.fourierChar (-(y * (r * (n : ℝ)))) •
      (f y : ℂ)) r, abs_of_pos hr, Complex.real_smul]
    simp only [toComplexSchwartz_apply]
  have hpois_lim : Tendsto (fun r : ℝ ↦
      r ^ ((α - 1) / α) * ((∑' x : ℤ, f ((x : ℝ) / r)) - r * ∫ x : ℝ, f x)) atTop (𝓝 0) := by
    let S₃ := SchwartzMap.seminorm ℝ 3 0 F; have hS₃_nn : 0 ≤ S₃ := apply_nonneg _ F
    have hsum2 := summable_one_div_int_abs_rpow (p := 3) (by norm_num)
    let C := S₃ * ∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / |(n : ℝ)| ^ (3 : ℝ)
    have hC_nn : 0 ≤ C := mul_nonneg hS₃_nn (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
    refine squeeze_zero_norm' (eventually_gt_atTop (1 : ℝ) |>.mono fun r hr ↦ ?_)
      (by simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 + 1 / α by
        have : 0 < α := zero_lt_one.trans hα; positivity)).const_mul C)
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hps := SchwartzMap.tsum_eq_tsum_fourier
      (toComplexSchwartz (dilateSchwartz f hr_pos.ne')) 0
    simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hps
    have hps_eval : (∑' n : ℤ, (f (r⁻¹ * (n : ℝ)) : ℂ)) = ∑' n : ℤ, (r : ℂ) * F (r * n) := by
      refine (tsum_congr fun n ↦ ?_).trans (hps.trans (tsum_congr fun n ↦ hF_eval r hr_pos n))
      simp [toComplexSchwartz_apply, dilateSchwartz_apply]
    have hsum_f : Summable (fun x : ℤ ↦ f ((x : ℝ) / r)) :=
      Summable.of_norm (by simpa [Real.rpow_one] using summable_schwartz_div_rpow f le_rfl hr_pos)
    have hsum_F : Summable (fun n : ℤ ↦ F (r * n)) := by
      have hs := summable_schwartz_div_rpow F le_rfl (inv_pos.mpr hr_pos)
      exact Summable.of_norm (hs.congr fun n ↦ by rw [div_inv_eq_mul, mul_comm, Real.rpow_one])
    have hF0 : F 0 = ((∫ x : ℝ, f x : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
      simp [toComplexSchwartz_apply, integral_complex_ofReal]
    have hdiff_eq : ((∑' x : ℤ, f ((x : ℝ) / r) - r * ∫ x : ℝ, f x : ℝ) : ℂ) =
        (r : ℂ) * ∑' n : ℤ, if n = 0 then (0 : ℂ) else F (r * n) := by
      have h1 : (∑' x : ℤ, (f (r⁻¹ * (x : ℝ)) : ℂ)) = ((∑' x : ℤ, f ((x : ℝ) / r) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]; exact tsum_congr fun x ↦ by rw [div_eq_inv_mul]
      rw [h1, tsum_mul_left, hsum_F.tsum_eq_add_tsum_ite 0, Int.cast_zero, mul_zero,
        hF0] at hps_eval
      rw [Complex.ofReal_sub, Complex.ofReal_mul, hps_eval]; ring
    have hsum_nz : Summable (fun n : ℤ ↦ if n = 0 then (0 : ℂ) else F (r * n)) :=
      hsum_F.congr_cofinite (Filter.eventuallyEq_iff_exists_mem.mpr ⟨({0} : Set ℤ)ᶜ,
        (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite,
        fun _ hn ↦ by simp [Set.mem_compl_singleton_iff.mp hn]⟩)
    have hnorm_sum : ‖∑' n : ℤ, if n = 0 then (0 : ℂ) else F (r * n)‖ ≤ C / r ^ 3 := by
      have hmaj : Summable (fun n : ℤ ↦ (S₃ / r ^ 3) *
          if n = 0 then (0 : ℝ) else 1 / |(n : ℝ)| ^ (3 : ℝ)) :=
        (hsum2.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun _ ↦ by
          split_ifs
          · exact div_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
          · rfl).mul_left _
      have hpt : ∀ n : ℤ, ‖if n = 0 then (0 : ℂ) else F (r * n)‖ ≤
          (S₃ / r ^ 3) * if n = 0 then (0 : ℝ) else 1 / |(n : ℝ)| ^ (3 : ℝ) := fun n ↦ by
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp only [hn0, ↓reduceIte]
          have hsem := SchwartzMap.le_seminorm' ℝ 3 0 F (r * n)
          have hpos : 0 < (r * |(n : ℝ)|) ^ 3 := by
            have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
            have h_abs_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr hnR
            positivity
          rw [iteratedDeriv_zero, abs_mul, abs_of_pos hr_pos] at hsem
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc ‖F (r * n)‖ = ((r * |(n : ℝ)|) ^ 3 * ‖F (r * n)‖) / (r * |(n : ℝ)|) ^ 3 := by
                field_simp [hpos.ne']
            _ ≤ S₃ / (r * |(n : ℝ)|) ^ 3 := div_le_div_of_nonneg_right hsem hpos.le
            _ = (S₃ / r ^ 3) * (1 / |(n : ℝ)| ^ 3) := by rw [mul_pow]; ring
      refine (norm_tsum_le_tsum_norm hsum_nz.norm).trans
        (((hsum_nz.norm).tsum_le_tsum hpt hmaj).trans_eq ?_)
      rw [tsum_mul_left]; dsimp [C]; ring
    have habs_diff : |(∑' x : ℤ, f ((x : ℝ) / r)) - r * ∫ x : ℝ, f x| ≤ r * (C / r ^ 3) := by
      have h := congrArg norm hdiff_eq
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le] at h
      rw [h]; exact mul_le_mul_of_nonneg_left hnorm_sum hr_pos.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
    refine (mul_le_mul_of_nonneg_left habs_diff (Real.rpow_nonneg hr_pos.le _)).trans_eq ?_
    calc r ^ ((α - 1) / α) * (r * (C / r ^ 3))
        = C * (r ^ ((α - 1) / α) * r ^ (1 : ℝ) * (r ^ (3 : ℝ))⁻¹) := by
          rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            div_eq_mul_inv]
          ring
      _ = C * (r ^ ((α - 1) / α) * r ^ (1 : ℝ) * r ^ (-(3 : ℝ))) := by
          rw [Real.rpow_neg hr_pos.le]
      _ = C * r ^ (-(1 + 1 / α)) := by
          rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
          congr 2; field_simp [(zero_lt_one.trans hα).ne']; ring
      _ = C * r ^ (-α⁻¹ + -1) := by congr 2; simp [one_div]
  have htail_lim : Tendsto (fun r : ℝ ↦ r ^ ((α - 1) / α) *
      ∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0 else f ((x : ℝ) / r)) atTop (𝓝 0) := by
    let k : ℕ := max 2 ⌈(γ + 1) / (γ - 1)⌉₊
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by
      exact_mod_cast (by omega : 1 < max 2 ⌈(γ + 1) / (γ - 1)⌉₊)
    let S_k := SchwartzMap.seminorm ℝ k 0 f; have hSk_nn : 0 ≤ S_k := apply_nonneg _ f
    let C := S_k * (2 ^ (k : ℝ) / ((k : ℝ) - 1))
    have hk1_pos : 0 < (k : ℝ) - 1 := sub_pos.mpr hk_gt1
    refine squeeze_zero_norm' (eventually_gt_atTop (2 : ℝ) |>.mono fun r hr ↦ ?_)
      (by simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / α by
        have : 0 < α := zero_lt_one.trans hα; positivity)).const_mul C)
    have hr_pos : 0 < r := zero_lt_two.trans hr; have hr_gt1 : 1 < r := one_lt_two.trans hr
    have hrγ : 2 < r ^ γ := (by norm_num : (2 : ℝ) = 2 ^ (1 : ℝ)).trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ).trans
        (Real.rpow_lt_rpow two_pos.le hr (zero_lt_one.trans hγ)))
    have hsk := summable_tail_one_div_int_abs_rpow (r ^ γ) hk_gt1
    have hpt : ∀ x : ℤ, |if x ∈ truncLattice1D (r ^ γ) then 0 else f ((x : ℝ) / r)| ≤
        (S_k * r ^ k) *
          if x ∈ truncLattice1D (r ^ γ) then 0 else 1 / |(x : ℝ)| ^ (k : ℝ) := fun x ↦ by
      by_cases hx : x ∈ truncLattice1D (r ^ γ)
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have hx0 : x ≠ 0 := fun h0 ↦ hx (by simp [h0, (zero_lt_two.trans hrγ).le])
        have hx_pos : 0 < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx0)
        have hsem : |((x : ℝ) / r)| ^ k * |f ((x : ℝ) / r)| ≤ S_k := by
          simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm' ℝ k 0 f ((x : ℝ) / r)
        rw [abs_div, abs_of_pos hr_pos, div_pow, div_mul_eq_mul_div,
          div_le_iff₀ (pow_pos hr_pos k)] at hsem
        rw [Real.rpow_natCast]
        calc |f ((x : ℝ) / r)| = (|(x : ℝ)| ^ k * |f ((x : ℝ) / r)|) / |(x : ℝ)| ^ k := by
              field_simp [(pow_pos hx_pos k).ne']
          _ ≤ (S_k * r ^ k) / |(x : ℝ)| ^ k :=
              div_le_div_of_nonneg_right hsem (pow_pos hx_pos k).le
          _ = (S_k * r ^ k) * (1 / |(x : ℝ)| ^ k) := by ring
    have hsum_t : Summable (fun x : ℤ ↦
        if x ∈ truncLattice1D (r ^ γ) then 0 else f ((x : ℝ) / r)) :=
      Summable.of_norm ((hsk.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun x ↦ by simpa [Real.norm_eq_abs] using hpt x))
    have hle : |∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0 else f ((x : ℝ) / r)| ≤
        (S_k * r ^ k) * ((2 ^ (k : ℝ) / ((k : ℝ) - 1)) * (r ^ γ) ^ (1 - (k : ℝ))) := by
      have h1 : ‖∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0 else f ((x : ℝ) / r)‖ ≤
          (S_k * r ^ k) * ((2 ^ (k : ℝ) / ((k : ℝ) - 1)) * (r ^ γ) ^ (1 - (k : ℝ))) := by
        refine (norm_tsum_le_tsum_norm hsum_t.norm).trans
          ((hsum_t.norm.tsum_le_tsum (fun x ↦ by simpa [Real.norm_eq_abs] using hpt x)
            (hsk.mul_left _)).trans ?_)
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_int_tail_rpow_le hrγ hk_gt1) (by positivity)
      simpa [Real.norm_eq_abs] using h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
    refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr_pos.le _)).trans ?_
    have hk_bd : (γ + 1) / (γ - 1) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hexp : r ^ ((α - 1) / α) * (r ^ k * (r ^ γ) ^ (1 - (k : ℝ))) ≤ r ^ (-(1 / α)) := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos,
        ← Real.rpow_add hr_pos]
      refine Real.rpow_le_rpow_of_exponent_le hr_gt1.le ?_
      have hmul := (div_le_iff₀ (sub_pos.mpr hγ)).mp hk_bd
      have hα_id : (α - 1) / α + 1 / α = 1 := by field_simp [(zero_lt_one.trans hα).ne']; ring
      linarith
    calc r ^ ((α - 1) / α) *
            (S_k * r ^ k * (2 ^ (k : ℝ) / ((k : ℝ) - 1) * (r ^ γ) ^ (1 - (k : ℝ))))
        = C * (r ^ ((α - 1) / α) * (r ^ k * (r ^ γ) ^ (1 - (k : ℝ)))) := by
          dsimp [C]; ring
      _ ≤ C * r ^ (-(1 / α)) := mul_le_mul_of_nonneg_left hexp (by dsimp [C]; positivity)
      _ = C * r ^ (-α⁻¹) := by simp [one_div]
  have hsub := hpois_lim.sub htail_lim
  rw [sub_zero] at hsub
  refine hsub.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ ?_)
  have hsum_f : Summable (fun x : ℤ ↦ f ((x : ℝ) / r)) :=
    Summable.of_norm (by simpa [Real.rpow_one] using summable_schwartz_div_rpow f le_rfl hr)
  have hsplit := hsum_f.sum_add_tsum_compl (s := truncLattice1D (r ^ γ))
  have hcompl := tsum_subtype ((truncLattice1D (r ^ γ) : Set ℤ)ᶜ) fun x ↦ f ((x : ℝ) / r)
  have hcompl' : (∑' x : ↥(truncLattice1D (r ^ γ) : Set ℤ)ᶜ, f ((x : ℝ) / r)) =
      ∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0 else f ((x : ℝ) / r) :=
    hcompl.trans (tsum_congr fun x ↦ by
      by_cases hx : x ∈ truncLattice1D (r ^ γ) <;> simp [hx])
  dsimp only; rw [← hsplit, hcompl']; ring

private lemma tendsto_prod_charFun_deriv {φ : ℝ → ℂ} {α c γ : ℝ} (hα : 1 < α) (hc : 0 < c)
    (hγ : 1 < γ) (hφ0 : φ 0 = 1) (hφ_le : ∀ k : ℝ, ‖φ k‖ ≤ 1)
    (hφ : HasCharFun1DAsymptotic φ α c) (t : ℝ) (f : 𝓢(ℝ, ℝ)) :
    Tendsto (fun r : ℝ ↦ ∏ x ∈ truncLattice1D (r ^ γ),
      φ (t * deriv f ((x : ℝ) / r) / r ^ (1 / α)))
      atTop (𝓝 (Complex.exp (-((c * |t| ^ α * ∫ x : ℝ, |deriv f x| ^ α : ℝ) : ℂ)))) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let g : 𝓢(ℝ, ℝ) := SchwartzMap.derivCLM ℝ ℝ f
  have hg_eq : (g : ℝ → ℝ) = deriv f := funext (SchwartzMap.derivCLM_apply ℝ f)
  let M₁ := SchwartzMap.seminorm ℝ 0 0 g; have hM₁_nn : 0 ≤ M₁ := apply_nonneg _ g
  have hriem_trunc : Tendsto (fun r : ℝ ↦ r⁻¹ *
      ∑ x ∈ truncLattice1D (r ^ γ), |deriv f ((x : ℝ) / r)| ^ α)
      atTop (𝓝 (∫ x : ℝ, |deriv f x| ^ α)) := by
    have hsub := (lemma_riemann_f_alpha hα f).sub (tendsto_schwartz_rpow_tail_zero g hα hγ)
    rw [sub_zero] at hsub
    refine hsub.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ ?_)
    have hsum : Summable (fun x : ℤ ↦ |g ((x : ℝ) / r)| ^ α) := by
      simpa [Real.norm_eq_abs] using summable_schwartz_div_rpow g hα.le hr
    have hsplit := hsum.sum_add_tsum_compl (s := truncLattice1D (r ^ γ))
    have hcompl := tsum_subtype ((truncLattice1D (r ^ γ) : Set ℤ)ᶜ) fun x ↦ |g ((x : ℝ) / r)| ^ α
    have hcompl' : (∑' x : ↥(truncLattice1D (r ^ γ) : Set ℤ)ᶜ, |g ((x : ℝ) / r)| ^ α) =
        ∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0 else |g ((x : ℝ) / r)| ^ α :=
      hcompl.trans (tsum_congr fun x ↦ by
        by_cases hx : x ∈ truncLattice1D (r ^ γ) <;> simp [hx])
    dsimp only; simp_rw [← hg_eq]; rw [← hsplit, hcompl']; ring
  let w : ℝ → ℤ → ℝ := fun r x ↦ c * |t| ^ α * |deriv f ((x : ℝ) / r)| ^ α / r
  have hexp_lim : Tendsto (fun r : ℝ ↦ ∏ x ∈ truncLattice1D (r ^ γ),
      Complex.exp (-(w r x : ℂ))) atTop
      (𝓝 (Complex.exp (-((c * |t| ^ α * ∫ x : ℝ, |deriv f x| ^ α : ℝ) : ℂ)))) := by
    have hsum_lim : Tendsto (fun r : ℝ ↦ ∑ x ∈ truncLattice1D (r ^ γ), w r x)
        atTop (𝓝 (c * |t| ^ α * ∫ x : ℝ, |deriv f x| ^ α)) :=
      (hriem_trunc.const_mul (c * |t| ^ α)).congr fun r ↦ by
        dsimp [w]; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ((Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp hsum_lim |>.neg)).congr fun r ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Complex.exp_sum]
    congr 1; push_cast; simp [Finset.sum_neg_distrib]
  suffices hdiff : Tendsto (fun r : ℝ ↦
      (∏ x ∈ truncLattice1D (r ^ γ), φ (t * deriv f ((x : ℝ) / r) / r ^ (1 / α))) -
        ∏ x ∈ truncLattice1D (r ^ γ), Complex.exp (-(w r x : ℂ))) atTop (𝓝 0) by
    have hcomb := hdiff.add hexp_lim; rw [zero_add] at hcomb
    exact hcomb.congr fun _ ↦ sub_add_cancel _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  let I : ℝ := ∫ x : ℝ, |deriv f x| ^ α
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α
  let B : ℝ := c * |t| ^ α * (I + 1) + 1; have hB_pos : 0 < B := by dsimp [B]; positivity
  let η : ℝ := ε / (2 * B); have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_bound_of_hasCharFun1DAsymptotic hα_pos hc hφ0 hφ
    (half_pos hη_pos)
  have hlim_k : Tendsto (fun r : ℝ ↦ |t| * M₁ / r ^ (1 / α)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (one_div_pos.mpr hα_pos)).const_mul (|t| * M₁)
    rw [mul_zero] at h
    exact h.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ by
      dsimp only; rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, one_div])
  have hlim_w : Tendsto (fun r : ℝ ↦ c * |t| ^ α * M₁ ^ α / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (c * |t| ^ α * M₁ ^ α)
  have hmin_pos : 0 < min 1 (η / 2) := lt_min zero_lt_one (half_pos hη_pos)
  have hev := (eventually_gt_atTop (0 : ℝ)).and
    ((hlim_k.eventually (gt_mem_nhds hδ_pos)).and
    ((hlim_w.eventually (gt_mem_nhds hmin_pos)).and
    (hriem_trunc.eventually (gt_mem_nhds (lt_add_one I)))))
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  refine ⟨R, fun r hr ↦ ?_⟩
  obtain ⟨hr_pos, hk_lt, hw_lt, hriem_lt⟩ := hR r hr
  rw [dist_zero_right]
  have hw_nn : ∀ x, 0 ≤ w r x := fun _ ↦ by dsimp [w]; positivity
  have hcexp_le1 : ∀ x ∈ truncLattice1D (r ^ γ), ‖Complex.exp (-(w r x : ℂ))‖ ≤ 1 := fun x _ ↦ by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw_nn x))
  have hsum_bound := TauCeti.norm_prod_sub_prod_le_sum_norm_sub (truncLattice1D (r ^ γ))
    (a := fun x ↦ φ (t * deriv f ((x : ℝ) / r) / r ^ (1 / α)))
    (b := fun x ↦ Complex.exp (-(w r x : ℂ)))
    (fun x _ ↦ hφ_le _) hcexp_le1
  have hterm : ∀ x ∈ truncLattice1D (r ^ γ),
      ‖φ (t * deriv f ((x : ℝ) / r) / r ^ (1 / α)) - Complex.exp (-(w r x : ℂ))‖ ≤ η * w r x := by
    intro x _
    let k_x : ℝ := t * deriv f ((x : ℝ) / r) / r ^ (1 / α)
    have hdf_le : |deriv f ((x : ℝ) / r)| ≤ M₁ := by
      rw [← hg_eq]; simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ g ((x : ℝ) / r)
    have hkx_lt : |k_x| < δ := by
      calc |k_x| = |t| * |deriv f ((x : ℝ) / r)| / r ^ (1 / α) := by
            dsimp [k_x]; rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        _ ≤ |t| * M₁ / r ^ (1 / α) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdf_le (abs_nonneg t))
              (Real.rpow_nonneg hr_pos.le _)
        _ < δ := hk_lt
    have hcw_eq : c * |k_x| ^ α = w r x := by
      dsimp [k_x, w]
      rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
        Real.div_rpow (by positivity) (Real.rpow_nonneg hr_pos.le _),
        Real.mul_rpow (abs_nonneg t) (abs_nonneg _), ← Real.rpow_mul hr_pos.le,
        one_div_mul_cancel hα_pos.ne', Real.rpow_one]; ring
    have h1 : ‖φ k_x - (1 - (w r x : ℂ))‖ ≤ (η / 2) * w r x := by
      have := hδ k_x hkx_lt; rwa [hcw_eq] at this
    have hwx_le : w r x ≤ c * |t| ^ α * M₁ ^ α / r := by
      dsimp [w]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hdf_le hα_pos.le) (by positivity)) hr_pos.le
    have hwx_lt1 : w r x ≤ 1 := hwx_le.trans (hw_lt.le.trans (min_le_left _ _))
    have hwx_ltη : w r x ≤ η / 2 := hwx_le.trans (hw_lt.le.trans (min_le_right _ _))
    have h2 : ‖(1 - (w r x : ℂ)) - Complex.exp (-(w r x : ℂ))‖ ≤ w r x ^ 2 := by
      have hb := Complex.exp_bound_sq (0 : ℂ) (-(w r x : ℂ)) (by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hw_nn x)]; exact hwx_lt1)
      simp only [zero_add, Complex.exp_zero, smul_eq_mul, mul_one, norm_one, one_mul, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg (hw_nn x)] at hb
      rw [show (1 - (w r x : ℂ)) - Complex.exp (-(w r x : ℂ)) =
        -(Complex.exp (-(w r x : ℂ)) - 1 - (-(w r x : ℂ))) by ring, norm_neg]
      exact hb
    calc ‖φ k_x - Complex.exp (-(w r x : ℂ))‖
        ≤ ‖φ k_x - (1 - (w r x : ℂ))‖ + ‖(1 - (w r x : ℂ)) - Complex.exp (-(w r x : ℂ))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (η / 2) * w r x + w r x ^ 2 := add_le_add h1 h2
      _ ≤ (η / 2) * w r x + (η / 2) * w r x :=
          add_le_add le_rfl (by rw [sq]; exact mul_le_mul_of_nonneg_right hwx_ltη (hw_nn x))
      _ = η * w r x := by ring
  have hsum_w_le : (∑ x ∈ truncLattice1D (r ^ γ), w r x) ≤ B := by
    have hrew : (∑ x ∈ truncLattice1D (r ^ γ), w r x) =
        c * |t| ^ α * (r⁻¹ * ∑ x ∈ truncLattice1D (r ^ γ), |deriv f ((x : ℝ) / r)| ^ α) := by
      dsimp [w]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]; dsimp [B]
    linarith [mul_le_mul_of_nonneg_left hriem_lt.le (show 0 ≤ c * |t| ^ α by positivity)]
  calc ‖(∏ x ∈ truncLattice1D (r ^ γ), φ (t * deriv f ((x : ℝ) / r) / r ^ (1 / α))) -
          ∏ x ∈ truncLattice1D (r ^ γ), Complex.exp (-(w r x : ℂ))‖
      ≤ ∑ x ∈ truncLattice1D (r ^ γ), (η * w r x) := hsum_bound.trans (Finset.sum_le_sum hterm)
    _ = η * ∑ x ∈ truncLattice1D (r ^ γ), w r x := (Finset.mul_sum _ _ _).symm
    _ ≤ η * B := mul_le_mul_of_nonneg_left hsum_w_le hη_pos.le
    _ = ε / 2 := by dsimp [η]; field_simp [hB_pos.ne']
    _ < ε := half_lt_self hε

/-- Convergence in distribution of the rescaled one-dimensional non-stationary perturbed lattice
linear statistic toward a symmetric $\alpha$-stable law. -/
theorem thm_cv_alpha_stable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℤ → Ω → ℝ} (hindep : iIndepFun ξ P) (hξ : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {α c : ℝ} (hα : α ∈ Ioc 1 2) (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) α c)
    (f : 𝓢(ℝ, ℝ)) {S : Ω' → ℝ} (hS : HasLaw S (paperStableMeasure α 1) P') :
    TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) * (nonStatLinearStat1D f ξ r ω - r * ∫ x : ℝ, f x))
      atTop (fun ω' ↦ (c * ∫ x : ℝ, |deriv f x| ^ α) ^ (1 / α) * S ω') (fun _ ↦ P) P' := by
  have hα1 : 1 < α := hα.1; have hα_pos : 0 < α := zero_lt_one.trans hα1
  obtain ⟨γ, hγ, p, hp, β, hβ, hpα, hγp, _, hβα, hγβ⟩ := lemma_numero hα1
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hint_β : Integrable (fun ω ↦ |ξ 0 ω| ^ β) P :=
    hφ.integrable_abs_rpow (hξ 0).aemeasurable_fst hc (zero_le_one.trans hβ.le) hβα
  let s : ℝ := (c * ∫ x : ℝ, |deriv f x| ^ α) ^ (1 / α)
  have hs_nn : 0 ≤ s := Real.rpow_nonneg (mul_nonneg hc.le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α)) _
  let Y : ℝ → Ω → ℝ := fun r ω ↦
    r ^ ((α - 1) / α) * (nonStatLinearStat1D f ξ r ω - r * ∫ x : ℝ, f x)
  let M : ℝ → Ω → ℝ := fun r ω ↦ r ^ ((α - 1) / α) *
    ((∑ x ∈ truncLattice1D (r ^ γ), f (((x : ℝ) + ξ x ω) / r)) - r * ∫ x : ℝ, f x)
  let R_rem : ℝ → Ω → ℝ := fun r ω ↦ r ^ ((α - 1) / α) *
    ∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0 else f (((x : ℝ) + ξ x ω) / r)
  have hM_meas : ∀ r : ℝ, AEMeasurable (M r) P := fun r ↦
    ((Finset.aestronglyMeasurable_fun_sum (truncLattice1D (r ^ γ)) fun (z : ℤ) _ ↦
      (f.continuous.comp (by fun_prop : Continuous fun u : ℝ ↦
        ((z : ℝ) + u) / r)).aestronglyMeasurable.comp_aemeasurable
          (hξ z).aemeasurable_fst).sub aestronglyMeasurable_const).const_mul _ |>.aemeasurable
  have hY_meas_pos : ∀ r : ℝ, r ≠ 0 →
      (∀ᵐ ω ∂P, Summable (fun x : ℤ ↦ f (((x : ℝ) + ξ x ω) / r))) ∧ AEMeasurable (Y r) P := by
    intro r hr
    have hgt : ∀ x : ℤ, Integrable (fun ω ↦ f (((x : ℝ) + ξ x ω) / r)) P := fun x ↦
      Integrable.of_bound ((f.continuous.comp (by fun_prop : Continuous fun u : ℝ ↦
        ((x : ℝ) + u) / r)).aestronglyMeasurable.comp_aemeasurable (hξ x).aemeasurable_fst)
        (SchwartzMap.seminorm ℝ 0 0 f) (Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f (((x : ℝ) + ξ x ω) / r))
    have hsum_int : Summable (fun x : ℤ ↦ ∫ ω, |f (((x : ℝ) + ξ x ω) / r)| ∂P) := by
      let S₂ := SchwartzMap.seminorm ℝ 2 0 f; let M₀ := SchwartzMap.seminorm ℝ 0 0 f
      let A₁ : ℝ := S₂ * 2 ^ 2 * |r| ^ 2
      let A₂ : ℝ := M₀ * 2 ^ β * ∫ ω, |ξ 0 ω| ^ β ∂P
      have hmaj : Summable (fun x : ℤ ↦ if x = 0 then M₀
          else A₁ * (1 / |(x : ℝ)| ^ (2 : ℝ)) + A₂ * (1 / |(x : ℝ)| ^ β)) :=
        (((summable_one_div_int_abs_rpow one_lt_two).mul_left A₁).add
          ((summable_one_div_int_abs_rpow hβ).mul_left A₂)).congr_cofinite
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨({0} : Set ℤ)ᶜ,
            (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite,
            fun _ hx ↦ by simp [Set.mem_compl_singleton_iff.mp hx]⟩)
      refine hmaj.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun x ↦ ?_
      by_cases hx0 : x = 0
      · subst hx0; simp only [↓reduceIte]
        exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const M₀) (Filter.Eventually.of_forall fun ω ↦ by
            simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f _)).trans_eq (by simp)
      · simp only [hx0, ↓reduceIte]
        have hid_β : IdentDistrib (fun ω ↦ |ξ x ω| ^ β) (fun ω ↦ |ξ 0 ω| ^ β) P P :=
          (hξ x).comp
            (continuous_abs.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hβ).le).measurable
        have hint_x := hid_β.integrable_iff.mpr hint_β
        let c1 : ℝ := A₁ * (1 / |(x : ℝ)| ^ (2 : ℝ))
        let c2 : ℝ := 1 / |(x : ℝ)| ^ β
        have hint_rhs : Integrable (fun ω ↦ c1 + M₀ * 2 ^ β * |ξ x ω| ^ β * c2) P :=
          (integrable_const c1).add ((hint_x.const_mul (M₀ * 2 ^ β)).mul_const c2)
        refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          hint_rhs (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq ?_
        · simpa [c1, c2, A₁] using
            abs_schwartz_shifted_div_le f hr hx0 (ξ x ω) 2 (zero_lt_one.trans hβ)
        · rw [integral_add (integrable_const c1) ((hint_x.const_mul _).mul_const c2),
            integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul,
            hid_β.integral_eq]
    have hres := summable_ae_and_integral_abs_tsum_le hgt hsum_int
    refine ⟨hres.1, ?_⟩
    have hY_eq : Y r = fun ω ↦ r ^ ((α - 1) / α) *
        ((∑' x : ℤ, f (((x : ℝ) + ξ x ω) / r)) - r * ∫ x : ℝ, f x) := by
      ext ω; dsimp only [Y]; rw [nonStatLinearStat1D_def]
    rw [hY_eq]
    exact ((hres.2.1.1.sub aestronglyMeasurable_const).const_mul (r ^ ((α - 1) / α))).aemeasurable
  have hY_meas : ∀ r : ℝ, AEMeasurable (Y r) P := fun r ↦ by
    by_cases hr : r = 0
    · subst hr
      have hY0 : Y 0 = fun _ ↦ 0 ^ ((α - 1) / α) * (∑' _ : ℤ, f 0 - 0 * ∫ x : ℝ, f x) := by
        ext ω; dsimp only [Y]; rw [nonStatLinearStat1D_def]; simp
      rw [hY0]; exact (aestronglyMeasurable_const).aemeasurable
    · exact (hY_meas_pos r hr).2
  have hZ_meas : AEMeasurable (fun ω' ↦ s * S ω') P' :=
    (continuous_const.mul continuous_id).measurable.comp_aemeasurable hS.aemeasurable
  have hM_dist : TendstoInDistribution M atTop (fun ω' ↦ s * S ω') (fun _ ↦ P) P' := by
    refine ⟨hM_meas, hZ_meas, Filter.tendsto_iff_seq_tendsto.mpr fun rseq hrseq ↦ ?_⟩
    have hchar_lim : ∀ u : ℝ, Tendsto (fun n : ℕ ↦
        charFun (P.map (M (rseq n))) u) atTop (𝓝 (charFun (P'.map (fun ω' ↦ s * S ω')) u)) := by
      intro u; let t : ℝ := u / (2 * Real.pi)
      have h2pi_t : 2 * Real.pi * t = u := mul_div_cancel₀ u Real.two_pi_pos.ne'
      have htarget : charFun (P'.map (fun ω' ↦ s * S ω')) u =
          Complex.exp (-((c * |t| ^ α * ∫ x : ℝ, |deriv f x| ^ α : ℝ) : ℂ)) := by
        rw [← h2pi_t, ← perturbationCharFun1D_eq_charFun hZ_meas t, perturbationCharFun1D_def]
        have heq : (∫ ω', Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * ((s * S ω' : ℝ) : ℂ)))
            ∂P') = perturbationCharFun1D S P' (s * t) := by
          rw [perturbationCharFun1D_def]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            dsimp only; congr 1; push_cast; ring)
        rw [heq, perturbationCharFun1D_eq_charFun hS.aemeasurable, hS.map_eq,
          ← Measure.map_id (μ := paperStableMeasure α 1),
          ← perturbationCharFun1D_eq_charFun aemeasurable_id,
          perturbationCharFun1D_id_paperStableMeasure ⟨hα_pos, hα.2⟩ 1 (s * t)]
        congr 2; rw [NNReal.coe_one, one_mul, abs_mul, abs_of_nonneg hs_nn,
          Real.mul_rpow hs_nn (abs_nonneg t)]
        have hs_α : s ^ α = c * ∫ x : ℝ, |deriv f x| ^ α := by
          dsimp [s]; rw [← Real.rpow_mul (mul_nonneg hc.le
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α)),
            one_div_mul_cancel hα_pos.ne', Real.rpow_one]
        rw [hs_α]; push_cast; ring
      suffices hphi_r : Tendsto (fun r : ℝ ↦ perturbationCharFun1D (M r) P t) atTop
          (𝓝 (Complex.exp (-((c * |t| ^ α * ∫ x : ℝ, |deriv f x| ^ α : ℝ) : ℂ)))) by
        rw [htarget]
        exact (hphi_r.comp hrseq).congr fun n ↦ by
          dsimp only [Function.comp_apply]
          rw [perturbationCharFun1D_eq_charFun (hM_meas (rseq n)), h2pi_t]
      let phase : ℝ → ℂ := fun r ↦ Complex.exp
        (2 * Real.pi * Complex.I * ((t * r ^ ((α - 1) / α) *
          ((∑ x ∈ truncLattice1D (r ^ γ), f ((x : ℝ) / r)) - r * ∫ x : ℝ, f x) : ℝ) : ℂ))
      let P_lin : ℝ → ℂ := fun r ↦ ∏ x ∈ truncLattice1D (r ^ γ),
        perturbationCharFun1D (ξ 0) P (t * deriv f ((x : ℝ) / r) / r ^ (1 / α))
      have hphase_lim : Tendsto phase atTop (𝓝 1) := by
        have h0 : Tendsto (fun r : ℝ ↦ t * (r ^ ((α - 1) / α) *
            ((∑ x ∈ truncLattice1D (r ^ γ), f ((x : ℝ) / r)) - r * ∫ x : ℝ, f x)))
            atTop (𝓝 0) := by
          simpa using (tendsto_truncated_mean_sub_integral f hα1 hγ).const_mul t
        have h1' : Tendsto (fun r : ℝ ↦ ((t * (r ^ ((α - 1) / α) *
            ((∑ x ∈ truncLattice1D (r ^ γ), f ((x : ℝ) / r)) - r * ∫ x : ℝ, f x)) : ℝ) : ℂ))
            atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
        have h2' : Tendsto (fun r : ℝ ↦ 2 * Real.pi * Complex.I * ((t * (r ^ ((α - 1) / α) *
            ((∑ x ∈ truncLattice1D (r ^ γ), f ((x : ℝ) / r)) - r * ∫ x : ℝ, f x)) : ℝ) : ℂ))
            atTop (𝓝 0) := by
          have := h1'.const_mul (2 * Real.pi * Complex.I)
          rwa [mul_zero] at this
        have h := (Complex.continuous_exp.tendsto 0).comp h2'
        rw [Complex.exp_zero] at h
        exact h.congr fun r ↦ by
          dsimp [phase, Function.comp_apply]; congr 2; push_cast; ring
      have hPlin_lim := tendsto_prod_charFun_deriv hα1 hc hγ (perturbationCharFun1D_zero (ξ 0) P)
        (norm_perturbationCharFun1D_le (ξ 0) P) hφ t f
      have hmain_lim : Tendsto (fun r : ℝ ↦ phase r * P_lin r) atTop
          (𝓝 (Complex.exp (-((c * |t| ^ α * ∫ x : ℝ, |deriv f x| ^ α : ℝ) : ℂ)))) := by
        have hmul := hphase_lim.mul hPlin_lim
        rw [one_mul] at hmul
        exact hmul
      obtain ⟨C_dec, hC_dec_nn, hdec⟩ :=
        lemma_al_big_main_term hξ hc hγ hp hpα hφ (2 * Real.pi * t) f
      have hdec_lim : Tendsto (fun r : ℝ ↦ perturbationCharFun1D (M r) P t - phase r * P_lin r)
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ ?_)
          (by simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hγp)).const_mul C_dec)
        have hr_pos : 0 < r := zero_lt_one.trans_le hr
        have hfactor_M : perturbationCharFun1D (M r) P t =
            Complex.exp (-(2 * Real.pi * Complex.I * ((t * r ^ ((α - 1) / α) *
              (r * ∫ x : ℝ, f x) : ℝ) : ℂ))) *
            ∏ x ∈ truncLattice1D (r ^ γ), ∫ ω, Complex.exp (Complex.I *
              ((2 * Real.pi * t : ℝ) : ℂ) * (f (((x : ℝ) + ξ x ω) / r) : ℂ) *
              ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P := by
          rw [perturbationCharFun1D_def, ← integral_const_mul]
          let F_ind : truncLattice1D (r ^ γ) → ℝ → ℂ := fun x u ↦ Complex.exp (Complex.I *
            ((2 * Real.pi * t : ℝ) : ℂ) * (f (((x.1 : ℝ) + u) / r) : ℂ) *
            ((r ^ ((α - 1) / α) : ℝ) : ℂ))
          have hind_sub : iIndepFun (fun x : truncLattice1D (r ^ γ) ↦ ξ x.1) P :=
            hindep.precomp Subtype.val_injective
          have hprod_int := ProbabilityTheory.iIndepFun.integral_fun_prod_comp (f := F_ind)
            hind_sub (fun x ↦ (hξ x.1).aemeasurable_fst)
            (fun x ↦ (Complex.continuous_exp.comp (by fun_prop : Continuous fun u : ℝ ↦
              Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) * (f (((x.1 : ℝ) + u) / r) : ℂ) *
                ((r ^ ((α - 1) / α) : ℝ) : ℂ))).aestronglyMeasurable)
          rw [← Finset.prod_coe_sort (truncLattice1D (r ^ γ)), ← hprod_int, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only [M, F_ind]
          have hprod_fin : (∏ i : truncLattice1D (r ^ γ),
              Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) *
                (f (((i.1 : ℝ) + ξ i.1 ω) / r) : ℂ) * ((r ^ ((α - 1) / α) : ℝ) : ℂ))) =
              ∏ x ∈ truncLattice1D (r ^ γ),
                Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) *
                  (f (((x : ℝ) + ξ x ω) / r) : ℂ) * ((r ^ ((α - 1) / α) : ℝ) : ℂ)) :=
            Finset.prod_coe_sort (truncLattice1D (r ^ γ)) fun x ↦
              Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) *
                (f (((x : ℝ) + ξ x ω) / r) : ℂ) * ((r ^ ((α - 1) / α) : ℝ) : ℂ))
          rw [hprod_fin, ← Complex.exp_sum, ← Complex.exp_add]
          congr 1
          rw [integral_const_mul]
          simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum]
          have hgoal_sum : (∑ x ∈ truncLattice1D (r ^ γ),
              Complex.I * (((2 : ℝ) : ℂ) * ↑Real.pi * ↑t) * ↑(f (((x : ℝ) + ξ x ω) / r)) *
                ↑(r ^ ((α - 1) / α))) =
              2 * ↑Real.pi * Complex.I * (↑t * ↑(r ^ ((α - 1) / α)) *
                ∑ x ∈ truncLattice1D (r ^ γ), ↑(f (((x : ℝ) + ξ x ω) / r))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by push_cast; ring
          rw [hgoal_sum]; ring
        have hfactor_lin : phase r * P_lin r =
            Complex.exp (-(2 * Real.pi * Complex.I * ((t * r ^ ((α - 1) / α) *
              (r * ∫ x : ℝ, f x) : ℝ) : ℂ))) *
            ∏ x ∈ truncLattice1D (r ^ γ), ∫ ω, Complex.exp (Complex.I *
              ((2 * Real.pi * t : ℝ) : ℂ) * ((f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) *
                (ξ x ω / r) : ℝ) : ℂ) * ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P := by
          have hexp_fac : ∀ x : ℤ,
              Complex.exp (2 * Real.pi * Complex.I * ((t * r ^ ((α - 1) / α) *
                f ((x : ℝ) / r) : ℝ) : ℂ)) *
              perturbationCharFun1D (ξ 0) P (t * deriv f ((x : ℝ) / r) / r ^ (1 / α)) =
              ∫ ω, Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) *
                ((f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (ξ x ω / r) : ℝ) : ℂ) *
                ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P := fun x ↦ by
            have hid_eq :
                perturbationCharFun1D (ξ 0) P (t * deriv f ((x : ℝ) / r) / r ^ (1 / α)) =
                  perturbationCharFun1D (ξ x) P (t * deriv f ((x : ℝ) / r) / r ^ (1 / α)) := by
              rw [perturbationCharFun1D_eq_charFun (hξ 0).aemeasurable_fst,
                perturbationCharFun1D_eq_charFun (hξ x).aemeasurable_fst, (hξ x).map_eq]
            rw [hid_eq, perturbationCharFun1D_def, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            dsimp only; rw [← Complex.exp_add]; congr 1
            have hr_exp : r ^ ((α - 1) / α) / r = (r ^ (1 / α))⁻¹ := by
              rw [← Real.rpow_sub_one hr_pos.ne', ← Real.rpow_neg hr_pos.le]
              congr 1; field_simp [hα_pos.ne']; ring
            have hreal : t * r ^ ((α - 1) / α) * f ((x : ℝ) / r) +
                t * deriv f ((x : ℝ) / r) / r ^ (1 / α) * ξ x ω =
                t * (f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (ξ x ω / r)) *
                  r ^ ((α - 1) / α) := by
              rw [div_eq_mul_inv (t * deriv f _), ← hr_exp]; ring
            calc 2 * Real.pi * Complex.I * ((t * r ^ ((α - 1) / α) * f ((x : ℝ) / r) : ℝ) : ℂ) +
                  2 * Real.pi * Complex.I * (((t * deriv f ((x : ℝ) / r) / r ^ (1 / α) : ℝ) : ℂ) *
                    (ξ x ω : ℂ))
                = 2 * Real.pi * Complex.I * ((t * r ^ ((α - 1) / α) * f ((x : ℝ) / r) +
                    t * deriv f ((x : ℝ) / r) / r ^ (1 / α) * ξ x ω : ℝ) : ℂ) := by
                  push_cast; ring
              _ = Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) * ((f ((x : ℝ) / r) +
                    deriv f ((x : ℝ) / r) * (ξ x ω / r) : ℝ) : ℂ) *
                    ((r ^ ((α - 1) / α) : ℝ) : ℂ) := by rw [hreal]; push_cast; ring
          dsimp [phase, P_lin]
          rw [← Finset.prod_congr rfl fun x _ ↦ hexp_fac x, Finset.prod_mul_distrib,
            ← Complex.exp_sum, ← mul_assoc, ← Complex.exp_add]
          congr 2
          simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum]
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        rw [hfactor_M, hfactor_lin, ← mul_sub, norm_mul,
          show -(2 * Real.pi * Complex.I *
            ((t * r ^ ((α - 1) / α) * (r * ∫ x : ℝ, f x) : ℝ) : ℂ)) =
            ((-(2 * Real.pi * (t * r ^ ((α - 1) / α) * (r * ∫ x : ℝ, f x))) : ℝ) : ℂ) * Complex.I
            by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine (hdec r hr).trans_eq ?_
        rw [← Real.rpow_sub hr_pos]
        congr 2; simp only [one_div]
      have hcomb := hdec_lim.add hmain_lim; rw [zero_add] at hcomb
      exact hcomb.congr fun _ ↦ sub_add_cancel _ _
    exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ (hchar_lim u).congr fun n ↦ rfl
  have hrem_in_meas : TendstoInMeasure P (Y - M) atTop 0 := by
    obtain ⟨C_rem, hC_rem_nn, hrem⟩ := lemma_al_sup_1remainder_term hξ hc hγ hβ hβα hφ f
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have heLp_lim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal
        (C_rem * r ^ (-(γ * (β - 1) - (α - 1) / α)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ C_rem * r ^ (-(γ * (β - 1) - (α - 1) / α))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hγβ)).const_mul C_rem
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heLp_lim
      (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_two.trans hr
    have hrγ : 2 < r ^ γ := (by norm_num : (2 : ℝ) = 2 ^ (1 : ℝ)).trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ).trans
        (Real.rpow_lt_rpow two_pos.le hr hγ_pos))
    have hae_eq : (fun ω ↦ Y r ω - M r ω) =ᵐ[P] R_rem r := by
      filter_upwards [(hY_meas_pos r hr_pos.ne').1] with ω hω
      dsimp only [Y, M, R_rem]; rw [nonStatLinearStat1D_def]
      have hsplit := hω.sum_add_tsum_compl (s := truncLattice1D (r ^ γ))
      have hcompl := tsum_subtype ((truncLattice1D (r ^ γ) : Set ℤ)ᶜ)
        fun x ↦ f (((x : ℝ) + ξ x ω) / r)
      have hcompl' : (∑' x : ↥(truncLattice1D (r ^ γ) : Set ℤ)ᶜ, f (((x : ℝ) + ξ x ω) / r)) =
          ∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0 else f (((x : ℝ) + ξ x ω) / r) :=
        hcompl.trans (tsum_congr fun x ↦ by
          by_cases hx : x ∈ truncLattice1D (r ^ γ) <;> simp [hx])
      rw [hcompl'] at hsplit
      rw [← hsplit]
      ring
    have hR_int : Integrable (R_rem r) P := by
      have hgt : ∀ x : ℤ, Integrable (fun ω ↦ if x ∈ truncLattice1D (r ^ γ) then 0
          else f (((x : ℝ) + ξ x ω) / r)) P := fun x ↦ by
        by_cases hx : x ∈ truncLattice1D (r ^ γ)
        · simp only [hx, ↓reduceIte]; exact integrable_zero _ _ _
        · simp only [hx, ↓reduceIte]
          exact Integrable.of_bound ((f.continuous.comp (by fun_prop : Continuous fun u : ℝ ↦
            ((x : ℝ) + u) / r)).aestronglyMeasurable.comp_aemeasurable (hξ x).aemeasurable_fst)
            (SchwartzMap.seminorm ℝ 0 0 f) (Filter.Eventually.of_forall fun ω ↦ by
              simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f _)
      have hsum_int : Summable (fun x : ℤ ↦ ∫ ω, |if x ∈ truncLattice1D (r ^ γ) then 0
          else f (((x : ℝ) + ξ x ω) / r)| ∂P) := by
        let S₂ := SchwartzMap.seminorm ℝ 2 0 f; let M₀ := SchwartzMap.seminorm ℝ 0 0 f
        have hs2 := summable_tail_one_div_int_abs_rpow (r ^ γ) one_lt_two
        have hsβ := summable_tail_one_div_int_abs_rpow (r ^ γ) hβ
        refine ((hs2.mul_left (S₂ * 2 ^ 2 * r ^ 2)).add
          (hsβ.mul_left (M₀ * 2 ^ β * ∫ ω, |ξ 0 ω| ^ β ∂P))).of_nonneg_of_le
          (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun x ↦ ?_
        by_cases hx : x ∈ truncLattice1D (r ^ γ)
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          have hx0 : x ≠ 0 := fun h0 ↦ hx (by simp [h0, (zero_lt_two.trans hrγ).le])
          have hid_β : IdentDistrib (fun ω ↦ |ξ x ω| ^ β) (fun ω ↦ |ξ 0 ω| ^ β) P P :=
            (hξ x).comp
              (continuous_abs.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hβ).le).measurable
          have hint_x := hid_β.integrable_iff.mpr hint_β
          let c1 : ℝ := (S₂ * 2 ^ 2 * r ^ 2) * (1 / |(x : ℝ)| ^ (2 : ℝ))
          let c2 : ℝ := 1 / |(x : ℝ)| ^ β
          have hint_rhs : Integrable (fun ω ↦ c1 + M₀ * 2 ^ β * |ξ x ω| ^ β * c2) P :=
            (integrable_const c1).add ((hint_x.const_mul (M₀ * 2 ^ β)).mul_const c2)
          refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            hint_rhs (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq ?_
          · simpa [c1, c2, abs_of_pos hr_pos] using abs_schwartz_shifted_div_le f hr_pos.ne' hx0
              (ξ x ω) 2 (zero_lt_one.trans hβ)
          · rw [integral_add (integrable_const c1) ((hint_x.const_mul _).mul_const c2),
              integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul,
              hid_β.integral_eq]
      exact (summable_ae_and_integral_abs_tsum_le hgt hsum_int).2.1.const_mul _
    rw [sub_zero]
    change eLpNorm (fun ω ↦ Y r ω - M r ω) 1 P ≤ _
    rw [eLpNorm_congr_ae hae_eq, eLpNorm_one_eq_lintegral_eNorm hR_int.1,
      ← ofReal_integral_norm_eq_lintegral_eNorm hR_int]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm_eq : (∫ ω, ‖R_rem r ω‖ ∂P) = r ^ ((α - 1) / α) *
        ∫ ω, |∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0
          else f (((x : ℝ) + ξ x ω) / r)| ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [R_rem]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
    rw [hnorm_eq]
    refine (hrem r hr_pos hrγ).trans_eq ?_
    rw [← Real.rpow_sub hr_pos, show (α - 1) / α - γ * (β - 1) =
      -(γ * (β - 1) - (α - 1) / α) by ring]
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y (fun ω' ↦ s * S ω') hM_dist hrem_in_meas
    hY_meas

/-- Euclidean `Fin 1` formulation of `thm_cv_alpha_stable` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem thm_cv_alpha_stable_dim_one {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)}
    (hindep : iIndepFun ξ P) (hξ : ∀ x : Fin 1 → ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {α c : ℝ} (hα : α ∈ Ioc 1 2) (hc : 0 < c)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α (fun _ ↦ c))
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) {S : Ω' → ℝ}
    (hS : HasLaw S (paperStableMeasure α 1) P') :
    TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) *
        (nonStatLinearStat f ξ r ω - r * ∫ x : EuclideanSpace ℝ (Fin 1), f x))
      atTop (fun ω' ↦ (c * ∫ x : ℝ, |deriv (schwartzOneEquiv f) x| ^ α) ^ (1 / α) * S ω')
      (fun _ ↦ P) P' := by
  let ξ₁ : ℤ → Ω → ℝ := fun z ω ↦ ξ (fun _ ↦ z) ω 0
  have hind₁ : iIndepFun ξ₁ P :=
    (hindep.precomp fun z₁ z₂ (h : (fun _ : Fin 1 ↦ z₁) = fun _ ↦ z₂) ↦ congrFun h 0).comp
      (fun _ v ↦ v 0) fun _ ↦ (PiLp.continuous_apply 2 _ 0).measurable
  have hξ₁ : ∀ z : ℤ, IdentDistrib (ξ₁ z) (ξ₁ 0) P P := fun z ↦
    (hξ (fun _ ↦ z)).comp (PiLp.continuous_apply 2 _ 0).measurable
  have hφ₁ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ₁ 0) P) α c := by
    have h0 : (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 := by ext i; rfl
    simpa [ξ₁, h0] using hasCharFun1DAsymptotic_coord_iff_radial.mpr hφ
  have hint_eq : (∫ x : EuclideanSpace ℝ (Fin 1), f x) = ∫ x : ℝ, schwartzOneEquiv f x := by
    have hmp : MeasurePreserving euclideanOneEquiv volume volume :=
      euclideanOneEquiv.measurePreserving
    rw [← hmp.integral_comp euclideanOneEquiv.toHomeomorph.measurableEmbedding
      (fun x : ℝ ↦ schwartzOneEquiv f x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [schwartzOneEquiv_apply, euclideanOneEquiv.symm_apply_apply]
  refine (thm_cv_alpha_stable hind₁ hξ₁ hα hc hφ₁ (schwartzOneEquiv f) hS).congr
    (fun r ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [nonStatLinearStat_dim_one_eq, hint_eq]

end Papers.arxiv_2503_02627
