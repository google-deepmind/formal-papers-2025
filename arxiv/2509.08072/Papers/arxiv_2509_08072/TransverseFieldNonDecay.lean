module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08072.TransverseFieldBumpData
public import Papers.arxiv_2509_08072.TransverseFieldVariational

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Active-Field Non-Decay Counterexample for Proposition 3.10 `(3.15)` (`arXiv:2509.08072v1`)

Explicit Lean 4 counterexample (under standard Lean axioms) refuting the literal unit constant `1`
in Proposition 3.10 eq. `(3.15)` at unit
speed of light `c = 1` and time `t = 1` with an active compactly supported decaying force field
`transverseWaveField η₀`.

## Main declarations

- `transverseField_nondecay_counterexample_of_bounds`: explicit refutation at `c = 1`, `t = 1`
  for arbitrary `η > 0` and `0 < η₀ ≤ 3 / 2`, parameterized by the backward variational compression
  bounds.
- `transverseField_nondecay_counterexample`: unconditional active-field refutation applying
  `exists_transverseField_backward_deriv_bounds`.
- `not_prop310_nondecay_literal_unit_constant`: main counterexample theorem for arbitrarily small
  `0 < η₀ ≤ min η_req (3 / 2)` satisfying `waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2` and
  `IsSmallInitialData 4 η f₀`, proving strict failure in both product operator norm and Euclidean
  `ℝ⁶` gradient norm.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. 1D Backward-Flow Change of Variables and LHS Lower Bound -/

section TransverseLowerBound

private lemma abs_charX_sub_coord_le {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (i : Fin 3) (x p : E3) :
    |(charX 1 (transverseWaveField η₀) 0 1 x p) i - x i| ≤ 1 := by
  have hn := norm_charX_sub_le hη₀ (s := 0) (t := 1) x p
  rw [zero_sub, abs_neg, abs_one] at hn; rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
  exact (PiLp.norm_apply_le (charX 1 (transverseWaveField η₀) 0 1 x p - x) i).trans hn

private lemma abs_charP1_sub_coord_le {η₀ : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (x p : E3) : |(charP 1 (transverseWaveField η₀) 0 1 x p) 1 - p 1| ≤ 1 := by
  have hn := norm_charP_sub_le (α := 3 / 2) (by norm_num)
    (isDecayingForceField_transverseWaveField hη₀_pos.le) 1 (s := 0) (t := 1) le_rfl zero_le_one x p
  have hc := (PiLp.norm_apply_le (charP 1 (transverseWaveField η₀) 0 1 x p - p) 1).trans hn
  rw [Real.norm_eq_abs, PiLp.sub_apply] at hc
  exact hc.trans ((div_le_one (by norm_num)).mpr hη₀_le)

private lemma backward_map_change_of_variables {η₀ κ P bStar q₀ q₂ : ℝ}
    (hη₀_pos : 0 < η₀) (hP16 : 16 ≤ P)
    (hq₀ : |q₀ - P| ≤ P ^ (-(1 / 2 : ℝ))) (hq₂ : |q₂| ≤ P ^ (-(1 / 2 : ℝ)))
    (hbounds : ∀ q₀' q₂' p₁ : ℝ,
      let E := transverseWaveField η₀
      let Y₀ : ℝ := (charX 1 E 0 1 (bStar • e0) (q₀' • e0 + p₁ • e1 + q₂' • e2)) 0
      let g : ℝ → ℝ := fun r ↦ (charP 1 E 0 1 (bStar • e0) (q₀' • e0 + r • e1 + q₂' • e2)) 1
      4 ≤ q₀' → ∃ g' : ℝ, HasDerivAt g g' p₁ ∧ (1 / 2 ≤ g' ∧ g' ≤ 3 / 2) ∧
        (|q₀' - P| ≤ P ^ (-(1 / 2 : ℝ)) → |g p₁| ≤ P ^ (-(1 / 2 : ℝ)) →
          |q₂'| ≤ P ^ (-(1 / 2 : ℝ)) →
          |Y₀| ≤ P ^ (-(11 / 4 : ℝ)) / 2 ∧ g' ≤ 1 - κ * P ^ (-2 : ℝ))) :
    let E := transverseWaveField η₀
    let Y₀ : ℝ → ℝ := fun p₁ ↦ (charX 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 0
    let g : ℝ → ℝ := fun p₁ ↦ (charP 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 1
    (1 + κ * P ^ (-2 : ℝ)) * ((P ^ (-(1 / 2 : ℝ)) / 2) * ∫ u : ℝ, bumpUnit u) ≤
      ∫ p₁ : ℝ, bumpUnit (Y₀ p₁ / P ^ (-(11 / 4 : ℝ))) *
        bumpUnit (2 * g p₁ / P ^ (-(1 / 2 : ℝ))) := by
  intro E Y₀ g
  let L_y := P ^ (-(11 / 4 : ℝ)); let L_q := P ^ (-(1 / 2 : ℝ))
  have hP_pos : 0 < P := by linarith only [hP16]
  have hL_y : 0 < L_y := Real.rpow_pos_of_pos hP_pos _
  have hL_q : 0 < L_q := Real.rpow_pos_of_pos hP_pos _
  have hLq_le : L_q ≤ 1 / 4 := by
    rw [show L_q = P ^ (-(1 / 2 : ℝ)) from rfl, Real.rpow_neg hP_pos.le, ← one_div,
      one_div_le (by positivity) (by norm_num : (0 : ℝ) < 1 / 4), one_div_div]
    calc (4 : ℝ) / 1 = Real.sqrt (4 ^ 2) := by rw [div_one, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt P := Real.sqrt_le_sqrt (by linarith only [hP16])
      _ = P ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow P
  have hq₀_ge4 : 4 ≤ q₀ := by have := (abs_le.mp hq₀).1; linarith only [hP16, hLq_le, this]
  have hE_cb := (isDecayingForceField_transverseWaveField hη₀_pos.le).isCompactBoundedForceField
  have hline_cd : ContDiff ℝ 1 (fun r : ℝ ↦ ((bStar • e0 : E3), q₀ • e0 + r • e1 + q₂ • e2)) :=
    contDiff_const.prodMk
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).add contDiff_const)
  have hg_cd : ContDiff ℝ 1 g := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff.comp
    ((ContinuousLinearMap.snd ℝ E3 E3).contDiff.comp
      ((contDiff_charFlow hE_cb 1 0 1).comp hline_cd))
  have hY_cont : Continuous Y₀ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
    ((ContinuousLinearMap.fst ℝ E3 E3).continuous.comp
      ((contDiff_charFlow hE_cb 1 0 1).continuous.comp hline_cd.continuous))
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (deriv g r) r :=
    fun r ↦ (hg_cd.differentiable one_ne_zero r).hasDerivAt
  have hg_bnd : ∀ r : ℝ, (1 / 2 ≤ deriv g r ∧ deriv g r ≤ 3 / 2) ∧
      (|g r| ≤ L_q → |Y₀ r| ≤ L_y / 2 ∧ deriv g r ≤ 1 - κ * P ^ (-2 : ℝ)) := fun r ↦ by
    obtain ⟨g', hgd, hb1, hb2⟩ := hbounds q₀ q₂ r hq₀_ge4
    rw [← hgd.deriv] at hb1 hb2; exact ⟨hb1, fun hgr ↦ hb2 hq₀ hgr hq₂⟩
  have hmvt : ∀ a b : ℝ, a ≤ b → (1 / 2 : ℝ) * (b - a) ≤ g b - g a := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
        hg_cd.continuous.continuousOn fun x _ ↦ hg_deriv x
      have hlo := (hg_bnd c).1.1; rw [hc, le_div_iff₀ (sub_pos.mpr hlt)] at hlo; linarith
  have hg_smono : StrictMono g :=
    strictMono_of_deriv_pos fun r ↦ lt_of_lt_of_le (by norm_num) (hg_bnd r).1.1
  have hg_top : Tendsto g atTop atTop := tendsto_atTop_atTop.mpr fun B ↦
    ⟨max 0 (2 * (B - g 0)), fun r hr ↦ by
      have hm := hmvt 0 r ((le_max_left _ _).trans hr)
      linarith [le_max_right (0 : ℝ) (2 * (B - g 0))]⟩
  have hg_bot : Tendsto g atBot atBot := tendsto_atBot_atBot.mpr fun B ↦
    ⟨min 0 (2 * (B - g 0)), fun r hr ↦ by
      have hm := hmvt r 0 (hr.trans (min_le_left _ _))
      linarith [min_le_right (0 : ℝ) (2 * (B - g 0))]⟩
  obtain ⟨r₀, hr₀⟩ := (hg_cd.continuous.surjective hg_top hg_bot) 0
  have hc_pos : 0 < 1 - κ * P ^ (-2 : ℝ) := by
    have h0 := (hg_bnd r₀).2 (by rw [hr₀, abs_zero]; exact hL_q.le)
    linarith [(hg_bnd r₀).1.1, h0.2]
  have hg_supp : ∀ r : ℝ, r ∉ Set.Icc (r₀ - 2 * L_q) (r₀ + 2 * L_q) →
      bumpUnit (2 * g r / L_q) = 0 := fun r hr ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
    have hgr_ge : L_q ≤ |g r| := by
      rcases hr with h | h
      · have hm := hmvt r r₀ (by linarith); rw [hr₀] at hm
        exact le_trans (by linarith) (neg_le_abs _)
      · have hm := hmvt r₀ r (by linarith); rw [hr₀] at hm
        exact le_trans (by linarith) (le_abs_self _)
    exact bumpUnit_eq_zero (by rw [abs_div, abs_of_pos hL_q, le_div_iff₀ hL_q, abs_mul,
      abs_of_pos zero_lt_two]; linarith)
  have hint_prod : ∀ {φ : ℝ → ℝ}, Continuous φ →
      Integrable (fun r : ℝ ↦ φ r * bumpUnit (2 * g r / L_q)) volume := fun {φ} hφ ↦
    (hφ.mul (contDiff_bumpUnit.continuous.comp
      ((continuous_const.mul hg_cd.continuous).div_const L_q))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := r₀ - 2 * L_q) (b := r₀ + 2 * L_q)) fun r hr ↦ by_contra fun hm ↦
          hr (by change φ r * bumpUnit (2 * g r / L_q) = 0; rw [hg_supp r hm, mul_zero]))
  let lhsFn : ℝ → ℝ := fun r ↦ bumpUnit (Y₀ r / L_y) * bumpUnit (2 * g r / L_q)
  let midFn : ℝ → ℝ := fun r ↦ |deriv g r| * bumpUnit (2 * g r / L_q)
  have hlhs_int : Integrable lhsFn volume :=
    hint_prod (contDiff_bumpUnit.continuous.comp (hY_cont.div_const L_y))
  have hmid_int : Integrable midFn volume := hint_prod (hg_cd.continuous_deriv le_rfl).abs
  have hpt : ∀ r : ℝ, midFn r ≤ (1 - κ * P ^ (-2 : ℝ)) * lhsFn r := fun r ↦ by
    dsimp only [midFn, lhsFn]
    by_cases hgr : |g r| ≤ L_q
    · have hbox := (hg_bnd r).2 hgr
      have hY_eq : bumpUnit (Y₀ r / L_y) = 1 :=
        bumpUnit_eq_one (by rw [abs_div, abs_of_pos hL_y, div_le_iff₀ hL_y]; linarith [hbox.1])
      rw [hY_eq, one_mul, abs_of_nonneg (by linarith [(hg_bnd r).1.1])]
      exact mul_le_mul_of_nonneg_right hbox.2 (bumpUnit_nonneg _)
    · rw [bumpUnit_eq_zero (by rw [abs_div, abs_of_pos hL_q, le_div_iff₀ hL_q, abs_mul,
        abs_of_pos zero_lt_two]; linarith [not_le.mp hgr]), mul_zero, mul_zero, mul_zero]
  have hcov : ∫ r : ℝ, midFn r = (L_q / 2) * ∫ u : ℝ, bumpUnit u := by
    have h1 := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) (f := g) (f' := deriv g)
      MeasurableSet.univ (fun r _ ↦ (hg_deriv r).hasDerivWithinAt) hg_smono.injective.injOn
      (fun y : ℝ ↦ bumpUnit (2 * y / L_q))
    rw [Set.image_univ, (hg_cd.continuous.surjective hg_top hg_bot).range_eq,
      setIntegral_univ, setIntegral_univ] at h1
    simp only [smul_eq_mul] at h1; rw [← h1]
    have hres := integral_bump_rescaled bumpUnit (div_pos zero_lt_two hL_q) 0; rw [inv_div] at hres
    exact (integral_congr_ae (ae_of_all _ fun y ↦ by simp only [sub_zero]; ring_nf)).trans hres
  have hint_le : (L_q / 2) * ∫ u : ℝ, bumpUnit u ≤ (1 - κ * P ^ (-2 : ℝ)) * ∫ r : ℝ, lhsFn r := by
    rw [← hcov, ← integral_const_mul]; exact integral_mono hmid_int (hlhs_int.const_mul _) hpt
  have hinv_le : 1 + κ * P ^ (-2 : ℝ) ≤ (1 - κ * P ^ (-2 : ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀ hc_pos]; nlinarith [sq_nonneg (κ * P ^ (-2 : ℝ))]
  calc (1 + κ * P ^ (-2 : ℝ)) * ((L_q / 2) * ∫ u : ℝ, bumpUnit u)
      ≤ (1 - κ * P ^ (-2 : ℝ))⁻¹ * ((L_q / 2) * ∫ u : ℝ, bumpUnit u) :=
        mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (by positivity)
          (by linarith only [integral_bumpUnit_ge_one]))
    _ ≤ ∫ r : ℝ, lhsFn r := by
        rw [← div_eq_inv_mul, div_le_iff₀ hc_pos, mul_comm _ (1 - κ * P ^ (-2 : ℝ))]; exact hint_le

private lemma lhs_slice_ftc_le {η₀ η P ε bStar : ℝ} (hη₀_pos : 0 < η₀) (hP16 : 16 ≤ P)
    (hf₀_small : IsSmallInitialData 4 η (transverseBumpData ε P)) (hbStar : |bStar| ≤ 1) :
    let E := transverseWaveField η₀
    let ρ := momentumAverage (perturbedFlowDist 1 E (transverseBumpData ε P) 1)
    2 * ∫ pPerp : ℝ × ℝ, ρ (bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2) ≤
      ∫ x : E3, ‖fderiv ℝ ρ x‖ := by
  intro E ρ
  have hP_pos : 0 < P := by linarith only [hP16]
  have hL_y_le : P ^ (-(11 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  let R_perp := P ^ (4 : ℝ); have hR_perp : 0 < R_perp := Real.rpow_pos_of_pos hP_pos _
  have hE_cb := (isDecayingForceField_transverseWaveField hη₀_pos.le).isCompactBoundedForceField
  have hf₀_cd : ContDiff ℝ 1 (Function.uncurry (transverseBumpData ε P)) :=
    (contDiff_transverseBumpData ε P).of_le (by simp)
  have hρ_cd : ContDiff ℝ 1 ρ :=
    contDiff_momentumAverage_perturbedFlowDist hE_cb 1 hf₀_cd
      (hf₀_small.five_bounds (by norm_num)) 1
  have hρ_zero_x0 : ∀ x : E3, 3 ≤ |x 0| → ρ x = 0 := fun x hx0 ↦ by
    rw [show ρ x = ∫ p : E3, perturbedFlowDist 1 E (transverseBumpData ε P) 1 x p from
      momentumAverage_apply _ x]
    have hpt0 : ∀ p : E3, perturbedFlowDist 1 E (transverseBumpData ε P) 1 x p = 0 := fun p ↦ by
      have hc := abs_charX_sub_coord_le hη₀_pos.le 0 x p
      have hsub := abs_sub_abs_le_abs_sub (x 0) (charX 1 E 0 1 x p 0); rw [abs_sub_comm] at hsub
      have hL_y := Real.rpow_pos_of_pos hP_pos (-(11 / 4 : ℝ))
      have hdiv : 2 ≤ |(charX 1 E 0 1 x p) 0 / P ^ (-(11 / 4 : ℝ))| := by
        rw [abs_div, abs_of_pos hL_y, le_div_iff₀ hL_y]; nlinarith [hx0, hsub, hc, hL_y_le]
      rw [perturbedFlowDist_apply, transverseBumpData_apply, bumpUnit_eq_zero hdiv]; ring
    simp_rw [hpt0, integral_zero]
  have hρ_zero_perp : ∀ i : Fin 3, (i = 1 ∨ i = 2) → ∀ x : E3, 2 * R_perp + 1 ≤ |x i| →
      ρ x = 0 := fun i hi x hxi ↦ by
    rw [show ρ x = ∫ p : E3, perturbedFlowDist 1 E (transverseBumpData ε P) 1 x p from
      momentumAverage_apply _ x]
    have hpt0 : ∀ p : E3, perturbedFlowDist 1 E (transverseBumpData ε P) 1 x p = 0 := fun p ↦ by
      have hc := abs_charX_sub_coord_le hη₀_pos.le i x p
      have hsub := abs_sub_abs_le_abs_sub (x i) (charX 1 E 0 1 x p i); rw [abs_sub_comm] at hsub
      rw [perturbedFlowDist_apply, transverseBumpData_apply]
      rcases hi with rfl | rfl
      · have hdiv : 2 ≤ |(charX 1 E 0 1 x p) 1 / R_perp| := by
          rw [abs_div, abs_of_pos hR_perp, le_div_iff₀ hR_perp]; linarith
        dsimp only [R_perp] at hdiv; rw [bumpUnit_eq_zero hdiv]; ring
      · have hdiv : 2 ≤ |(charX 1 E 0 1 x p) 2 / R_perp| := by
          rw [abs_div, abs_of_pos hR_perp, le_div_iff₀ hR_perp]; linarith
        dsimp only [R_perp] at hdiv; rw [bumpUnit_eq_zero hdiv]; ring
    simp_rw [hpt0, integral_zero]
  have hρ_supp : Function.support ρ ⊆ Metric.closedBall (0 : E3) (3 + 4 * R_perp + 2) := by
    intro x hx; rw [Function.mem_support] at hx
    have hx_not : ¬(3 ≤ |x 0| ∨ 2 * R_perp + 1 ≤ |x 1| ∨ 2 * R_perp + 1 ≤ |x 2|) := by
      rintro (h0 | h1 | h2)
      · exact hx (hρ_zero_x0 x h0)
      · exact hx (hρ_zero_perp 1 (Or.inl rfl) x h1)
      · exact hx (hρ_zero_perp 2 (Or.inr rfl) x h2)
    push Not at hx_not; rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_E3_le_sum_abs x).trans (by linarith [hx_not.1, hx_not.2.1, hx_not.2.2])
  have hρ_tsupp : tsupport ρ ⊆ Metric.closedBall (0 : E3) (3 + 4 * R_perp + 2) :=
    closure_minimal hρ_supp Metric.isClosed_closedBall
  have hfd_int : Integrable (fun x : E3 ↦ ‖fderiv ℝ ρ x‖) volume :=
    ((hρ_cd.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) fun x hx ↦
        by_contra fun hmem ↦ hx (by
          dsimp only; rw [norm_eq_zero]
          exact by_contra fun hne ↦ hmem (hρ_tsupp (support_fderiv_subset ℝ
            (Function.mem_support.mpr hne)))))
  have hslice_le : ∀ pPerp : ℝ × ℝ, 2 * ρ (bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2) ≤
      ∫ r : ℝ, ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖ := fun pPerp ↦ by
    let φ : ℝ → ℝ := fun r ↦ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)
    have hφ_cd : ContDiff ℝ 1 φ :=
      hρ_cd.comp (((contDiff_id.smul contDiff_const).add contDiff_const).add contDiff_const)
    have hφ_deriv : ∀ r : ℝ, HasDerivAt φ
        (fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2) e0) r := fun r ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ t • e0 + pPerp.1 • e1 + pPerp.2 • e2) e0 r :=
        (((hasDerivAt_id r).smul_const e0 |>.add_const (pPerp.1 • e1)).add_const
          (pPerp.2 • e2)).congr_deriv (by rw [one_smul])
      exact ((hρ_cd.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r hline
    have hφ_bdry : ∀ r : ℝ, |r| = 3 → φ r = 0 := fun r hr ↦ hρ_zero_x0 _ (by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_apply, e1_apply, e2_apply,
        mul_one, mul_zero, add_zero, hr]; rfl)
    have hderiv_le : ∀ r : ℝ, |fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2) e0| ≤
        ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖ := fun r ↦ by
      have he0_norm : ‖e0‖ = 1 := by
        rw [PiLp.norm_eq_of_L2]
        simp only [Fin.sum_univ_three, e0_apply, Real.norm_eq_abs, abs_one, abs_zero, one_pow,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one]
      rw [← Real.norm_eq_abs]
      simpa only [he0_norm, mul_one] using
        ContinuousLinearMap.le_opNorm (fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)) e0
    have hr_cont : Continuous (fun r : ℝ ↦ ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖) :=
      ((hρ_cd.continuous_fderiv one_ne_zero).comp
        (((continuous_id.smul continuous_const).add continuous_const).add continuous_const)).norm
    have hr_int : Integrable (fun r : ℝ ↦
        ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖) volume :=
      hr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(3 + 4 * R_perp + 2)) (b := 3 + 4 * R_perp + 2)) fun r hr ↦ by
          by_contra hmem
          have hnorm_gt : 3 + 4 * R_perp + 2 < ‖r • e0 + pPerp.1 • e1 + pPerp.2 • e2‖ := by
            have hle := PiLp.norm_apply_le (r • e0 + pPerp.1 • e1 + pPerp.2 • e2) 0
            rw [Real.norm_eq_abs, show (r • e0 + pPerp.1 • e1 + pPerp.2 • e2) 0 = r by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_apply, e1_apply,
                e2_apply, mul_one, mul_zero, add_zero]] at hle
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
            exact hmem.elim (fun h ↦ by linarith [neg_le_abs r, hle])
              (fun h ↦ by linarith [le_abs_self r, hle])
          have hnot : r • e0 + pPerp.1 • e1 + pPerp.2 • e2 ∉
              Metric.closedBall (0 : E3) (3 + 4 * R_perp + 2) := by
            rw [Metric.mem_closedBall, dist_zero_right]; exact not_le_of_gt hnorm_gt
          exact hr (by
            dsimp only; rw [norm_eq_zero]
            exact by_contra fun hne ↦ hnot (hρ_tsupp (support_fderiv_subset ℝ
              (Function.mem_support.mpr hne)))))
    have hftc_abs : ∀ a b : ℝ, a ≤ b → |φ b - φ a| ≤
        ∫ r in a..b, ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖ := fun a b hab ↦ by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ (hφ_cd.differentiable one_ne_zero r).hasDerivAt)
          ((hφ_cd.continuous_deriv le_rfl).intervalIntegrable (μ := volume) a b),
        ← Real.norm_eq_abs]
      exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
        (intervalIntegral.integral_mono_on hab
          ((hφ_cd.continuous_deriv le_rfl).norm.intervalIntegrable (μ := volume) a b)
          (hr_cont.intervalIntegrable (μ := volume) a b) fun r _ ↦ by
            rw [(hφ_deriv r).deriv, Real.norm_eq_abs]; exact hderiv_le r)
    have hL := (le_abs_self (φ bStar - φ (-3))).trans
      (hftc_abs (-3) bStar (by linarith [(abs_le.mp hbStar).1]))
    have hR := (neg_le_abs (φ 3 - φ bStar)).trans
      (hftc_abs bStar 3 (by linarith [(abs_le.mp hbStar).2]))
    rw [hφ_bdry (-3) (by norm_num), sub_zero] at hL
    rw [hφ_bdry 3 (by norm_num), zero_sub, neg_neg] at hR
    calc 2 * φ bStar ≤
        (∫ r in (-3 : ℝ)..bStar, ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖) +
          ∫ r in bStar..3, ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖ := by linarith
      _ = ∫ r in (-3 : ℝ)..3, ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖ :=
          intervalIntegral.integral_add_adjacent_intervals
            (hr_cont.intervalIntegrable (μ := volume) _ _)
            (hr_cont.intervalIntegrable (μ := volume) _ _)
      _ = ∫ r in Set.Ioc (-3 : ℝ) 3, ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖ :=
          intervalIntegral.integral_of_le (by norm_num)
      _ ≤ ∫ r : ℝ, ‖fderiv ℝ ρ (r • e0 + pPerp.1 • e1 + pPerp.2 • e2)‖ :=
          setIntegral_le_integral hr_int (ae_of_all _ fun _ ↦ norm_nonneg _)
  have hlhs_slice_int : Integrable (fun pPerp : ℝ × ℝ ↦
      2 * ρ (bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2)) volume :=
    ((hρ_cd.continuous.comp ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const))).const_mul 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℝ × ℝ) (3 + 4 * R_perp + 2)) fun pPerp hpPerp ↦ by
          by_contra hmem; rw [Function.mem_support] at hpPerp
          have hnot : bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2 ∉
              Metric.closedBall (0 : E3) (3 + 4 * R_perp + 2) := by
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem ⊢
            have h1 := PiLp.norm_apply_le (bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2) 1
            have h2 := PiLp.norm_apply_le (bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2) 2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_apply, e1_apply, e2_apply,
              mul_zero, mul_one, zero_add, add_zero, Real.norm_eq_abs] at h1 h2
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hmem
            rcases lt_max_iff.mp hmem with h | h <;> linarith
          exact hpPerp (mul_eq_zero_of_right 2 (by_contra fun hne ↦
            hnot (hρ_supp (Function.mem_support.mpr hne)))))
  rw [← integral_const_mul, integral_E3_eq_iterated_symm hfd_int]
  exact integral_mono hlhs_slice_int (integrable_e3_iff.mp hfd_int).integral_prod_right hslice_le

private lemma lhs_perp_factor_eq {η₀ P ε bStar : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (hP_pos : 0 < P) :
    let E := transverseWaveField η₀
    let L_q := P ^ (-(1 / 2 : ℝ)); let R_perp := P ^ (4 : ℝ)
    let M_perp := (R_perp * ∫ u : ℝ, bumpUnit u) ^ 2
    let H : E3 → ℝ := fun p ↦
      bumpUnit ((charX 1 E 0 1 (bStar • e0) p) 0 / P ^ (-(11 / 4 : ℝ))) *
        bumpUnit (2 * (p 0 - P) / L_q) * bumpUnit (2 * (charP 1 E 0 1 (bStar • e0) p) 1 / L_q) *
        bumpUnit (2 * p 2 / L_q)
    ∫ pPerp : ℝ × ℝ, momentumAverage (perturbedFlowDist 1 E (transverseBumpData ε P) 1)
        (bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2) =
      ε * M_perp * ∫ p : E3, H p := by
  intro E L_q R_perp M_perp H
  have hL_q := Real.rpow_pos_of_pos hP_pos (-(1 / 2 : ℝ))
  have hR_perp := Real.rpow_pos_of_pos hP_pos (4 : ℝ)
  have hE_cb := (isDecayingForceField_transverseWaveField hη₀_pos.le).isCompactBoundedForceField
  have hf₀_cd : ContDiff ℝ 1 (Function.uncurry (transverseBumpData ε P)) :=
    (contDiff_transverseBumpData ε P).of_le (by simp)
  let K : (ℝ × ℝ) → E3 → ℝ := fun pPerp p ↦
    perturbedFlowDist 1 E (transverseBumpData ε P) 1 (bStar • e0 + (pPerp.1 • e1 + pPerp.2 • e2)) p
  have hperp_zero0 : ∀ pPerp : ℝ × ℝ, (pPerp.1 • e1 + pPerp.2 • e2) 0 = 0 := fun _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply, e2_apply, mul_zero, add_zero]
  have hK_eq : ∀ pPerp : ℝ × ℝ, ∀ p : E3, K pPerp p = (ε * H p) *
      (bumpUnit (R_perp⁻¹ * (pPerp.1 - (-(charX 1 E 0 1 (bStar • e0) p) 1))) *
        bumpUnit (R_perp⁻¹ * (pPerp.2 - (-(charX 1 E 0 1 (bStar • e0) p) 2)))) := fun pPerp p ↦ by
    have hperp := charFlow_transverse_add_perp hη₀_pos.le 0 1 (bStar • e0)
      (pPerp.1 • e1 + pPerp.2 • e2) p (hperp_zero0 pPerp)
    have hP02 := charP_transverse_coord_eq hη₀_pos.le 0 1 (bStar • e0) p
    dsimp only [K, E] at hperp hP02 ⊢
    rw [perturbedFlowDist_apply, charX_apply, charP_apply, hperp, transverseBumpData_apply,
      hP02.1, hP02.2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply, e2_apply,
      mul_zero, mul_one, add_zero, zero_add]
    rw [show R_perp⁻¹ * (pPerp.1 - -(charX 1 (transverseWaveField η₀) 0 1 (bStar • e0) p 1)) =
        (charX 1 (transverseWaveField η₀) 0 1 (bStar • e0) p 1 + pPerp.1) / R_perp by ring,
      show R_perp⁻¹ * (pPerp.2 - -(charX 1 (transverseWaveField η₀) 0 1 (bStar • e0) p 2)) =
        (charX 1 (transverseWaveField η₀) 0 1 (bStar • e0) p 2 + pPerp.2) / R_perp by ring]
    dsimp only [H, L_q, R_perp, E]; ring
  have hK_cont : Continuous (Function.uncurry K) := hf₀_cd.continuous.comp
    ((contDiff_charFlow hE_cb 1 0 1).continuous.comp ((continuous_const.add
      ((continuous_fst.fst.smul continuous_const).add
        (continuous_fst.snd.smul continuous_const))).prodMk continuous_snd))
  have hK_supp : HasCompactSupport (Function.uncurry K) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : (ℝ × ℝ) × E3) (2 * R_perp + 1 + P + 3 * L_q + 2))
      fun ⟨pPerp, p⟩ hne ↦ by
        rw [Function.mem_support] at hne
        have hne' : transverseBumpData ε P (charFlow 1 E 0 1 (bStar • e0 + (pPerp.1 • e1 +
            pPerp.2 • e2)) p).1
            (charFlow 1 E 0 1 (bStar • e0 + (pPerp.1 • e1 + pPerp.2 • e2)) p).2 ≠ 0 := by
          simpa only [Function.uncurry_apply_pair, K, perturbedFlowDist_apply, charX_apply,
            charP_apply] using hne
        obtain ⟨_, hx1, hx2, hp0, hp1, hp2⟩ := transverseBumpData_support_bounds hP_pos hne'
        have hperp := charFlow_transverse_add_perp hη₀_pos.le 0 1 (bStar • e0)
          (pPerp.1 • e1 + pPerp.2 • e2) p (hperp_zero0 pPerp)
        have hX := congrArg Prod.fst hperp; have hP_eq := congrArg Prod.snd hperp
        have hX1 : |(charX 1 E 0 1 (bStar • e0) p) 1| ≤ 1 := by
          simpa only [PiLp.smul_apply, smul_eq_mul, e0_apply, mul_zero, sub_zero] using
            abs_charX_sub_coord_le hη₀_pos.le 1 (bStar • e0) p
        have hX2 : |(charX 1 E 0 1 (bStar • e0) p) 2| ≤ 1 := by
          simpa only [PiLp.smul_apply, smul_eq_mul, e0_apply, mul_zero, sub_zero] using
            abs_charX_sub_coord_le hη₀_pos.le 2 (bStar • e0) p
        have hpPerp1 : |pPerp.1| ≤ 2 * R_perp + 1 := by
          rw [hX, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
            smul_eq_mul, e1_apply.2.1, e2_apply.2.1, mul_one, mul_zero, add_zero] at hx1
          have := abs_sub_abs_le_abs_sub pPerp.1 (-(charX 1 E 0 1 (bStar • e0) p 1))
          rw [sub_neg_eq_add, abs_neg, add_comm] at this; linarith
        have hpPerp2 : |pPerp.2| ≤ 2 * R_perp + 1 := by
          rw [hX, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
            smul_eq_mul, e1_apply.2.2, e2_apply.2.2, mul_one, mul_zero, zero_add] at hx2
          have := abs_sub_abs_le_abs_sub pPerp.2 (-(charX 1 E 0 1 (bStar • e0) p 2))
          rw [sub_neg_eq_add, abs_neg, add_comm] at this; linarith
        have hP1 := abs_charP1_sub_coord_le hη₀_pos hη₀_le (bStar • e0) p
        have hP02 := charP_transverse_coord_eq hη₀_pos.le 0 1 (bStar • e0) p
        rw [hP_eq] at hp0 hp1 hp2
        have hp0' : |p 0| ≤ P + L_q := by
          change |(charP 1 E 0 1 (bStar • e0) p) 0 - P| < _ at hp0; rw [hP02.1] at hp0
          have := abs_add_le (p 0 - P) P; rw [sub_add_cancel, abs_of_pos hP_pos] at this; linarith
        have hp1' : |p 1| ≤ L_q + 1 := by
          change |(charP 1 E 0 1 (bStar • e0) p) 1| < _ at hp1
          have := abs_sub_abs_le_abs_sub (p 1) (charP 1 E 0 1 (bStar • e0) p 1)
          rw [abs_sub_comm] at hP1; linarith
        have hp2' : |p 2| ≤ L_q := by
          change |(charP 1 E 0 1 (bStar • e0) p) 2| < _ at hp2; rw [hP02.2] at hp2; exact hp2.le
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
        exact max_le (max_le (by simpa only [Real.norm_eq_abs] using hpPerp1.trans (by linarith))
          (by simpa only [Real.norm_eq_abs] using hpPerp2.trans (by linarith)))
          ((norm_E3_le_sum_abs p).trans (by linarith))
  have hswap : ∫ pPerp : ℝ × ℝ, momentumAverage (perturbedFlowDist 1 E (transverseBumpData ε P) 1)
      (bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2) = ∫ p : E3, ∫ pPerp : ℝ × ℝ, K pPerp p := by
    rw [show (fun pPerp : ℝ × ℝ ↦ momentumAverage (perturbedFlowDist 1 E (transverseBumpData ε P) 1)
        (bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2)) = fun pPerp : ℝ × ℝ ↦ ∫ p : E3, K pPerp p from
      funext fun pPerp ↦ by simp only [K, momentumAverage_apply, add_assoc]]
    exact integral_integral_swap_of_hasCompactSupport hK_cont hK_supp
  have hinner : ∀ p : E3, ∫ pPerp : ℝ × ℝ, K pPerp p = ε * M_perp * H p := fun p ↦ by
    rw [show (fun pPerp : ℝ × ℝ ↦ K pPerp p) = fun pPerp : ℝ × ℝ ↦ (ε * H p) *
        (bumpUnit (R_perp⁻¹ * (pPerp.1 - (-(charX 1 E 0 1 (bStar • e0) p) 1))) *
          bumpUnit (R_perp⁻¹ * (pPerp.2 - (-(charX 1 E 0 1 (bStar • e0) p) 2)))) from
        funext fun pPerp ↦ hK_eq pPerp p,
      integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (fun x₁ : ℝ ↦ bumpUnit (R_perp⁻¹ * (x₁ -
        -(charX 1 E 0 1 (bStar • e0) p 1))))
        (fun x₂ : ℝ ↦ bumpUnit (R_perp⁻¹ * (x₂ - -(charX 1 E 0 1 (bStar • e0) p 2)))),
      integral_bump_rescaled bumpUnit (inv_pos.mpr hR_perp) _,
      integral_bump_rescaled bumpUnit (inv_pos.mpr hR_perp) _, inv_inv]
    dsimp only [M_perp]; ring
  rw [hswap]; simp_rw [hinner]; rw [integral_const_mul]

private lemma lhs_H_integral_ge {η₀ κ P bStar : ℝ} (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (hP16 : 16 ≤ P)
    (hbounds : ∀ q₀ q₂ p₁ : ℝ,
      let E := transverseWaveField η₀
      let Y₀ : ℝ := (charX 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 0
      let g : ℝ → ℝ := fun r ↦ (charP 1 E 0 1 (bStar • e0) (q₀ • e0 + r • e1 + q₂ • e2)) 1
      4 ≤ q₀ → ∃ g' : ℝ, HasDerivAt g g' p₁ ∧ (1 / 2 ≤ g' ∧ g' ≤ 3 / 2) ∧
        (|q₀ - P| ≤ P ^ (-(1 / 2 : ℝ)) → |g p₁| ≤ P ^ (-(1 / 2 : ℝ)) →
          |q₂| ≤ P ^ (-(1 / 2 : ℝ)) →
          |Y₀| ≤ P ^ (-(11 / 4 : ℝ)) / 2 ∧ g' ≤ 1 - κ * P ^ (-2 : ℝ))) :
    let E := transverseWaveField η₀; let L_q := P ^ (-(1 / 2 : ℝ))
    let I₀ := ∫ u : ℝ, bumpUnit u; let M_q := ((L_q / 2) * I₀) ^ 3
    let H : E3 → ℝ := fun p ↦
      bumpUnit ((charX 1 E 0 1 (bStar • e0) p) 0 / P ^ (-(11 / 4 : ℝ))) *
        bumpUnit (2 * (p 0 - P) / L_q) * bumpUnit (2 * (charP 1 E 0 1 (bStar • e0) p) 1 / L_q) *
        bumpUnit (2 * p 2 / L_q)
    (1 + κ * P ^ (-2 : ℝ)) * M_q ≤ ∫ p : E3, H p := by
  intro E L_q I₀ M_q H
  have hP_pos : 0 < P := by linarith only [hP16]
  have hL_q : 0 < L_q := Real.rpow_pos_of_pos hP_pos _
  have hE_cb := (isDecayingForceField_transverseWaveField hη₀_pos.le).isCompactBoundedForceField
  have hH_cont : Continuous H := by
    have hflow : Continuous (fun p : E3 ↦ charFlow 1 E 0 1 (bStar • e0) p) :=
      (contDiff_charFlow hE_cb 1 0 1).continuous.comp (continuous_const.prodMk continuous_id)
    have hX0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp
      ((ContinuousLinearMap.fst ℝ E3 E3).continuous.comp hflow)
    have hP1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous.comp
      ((ContinuousLinearMap.snd ℝ E3 E3).continuous.comp hflow)
    have hb := contDiff_bumpUnit.continuous
    exact (((hb.comp (hX0.div_const _)).mul (hb.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp continuous_id |>.sub
        continuous_const)).div_const _))).mul
      (hb.comp ((continuous_const.mul hP1).div_const _))).mul
      (hb.comp ((continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous).div_const _))
  have hH_int : Integrable H volume := hH_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E3) (P + 3 * L_q + 2)) fun p hp ↦ by
        rw [Function.mem_support] at hp
        have h3 := left_ne_zero_of_mul hp; have h2 := left_ne_zero_of_mul h3
        have hP0 := lt_two_of_bumpUnit_ne_zero (right_ne_zero_of_mul h2)
        have hP1 := lt_two_of_bumpUnit_ne_zero (right_ne_zero_of_mul h3)
        have hP2 := lt_two_of_bumpUnit_ne_zero (right_ne_zero_of_mul hp)
        rw [abs_div, abs_of_pos hL_q, div_lt_iff₀ hL_q, abs_mul, abs_of_pos zero_lt_two]
          at hP0 hP1 hP2
        have hP1_d := abs_charP1_sub_coord_le hη₀_pos hη₀_le (bStar • e0) p
        have hp0' : |p 0| ≤ P + L_q := by
          have := abs_add_le (p 0 - P) P; rw [sub_add_cancel, abs_of_pos hP_pos] at this; linarith
        have hp1' : |p 1| ≤ L_q + 1 := by
          have := abs_sub_abs_le_abs_sub (p 1) (charP 1 E 0 1 (bStar • e0) p 1)
          rw [abs_sub_comm] at hP1_d; linarith
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_E3_le_sum_abs p).trans (by linarith))
  have hcomp_q := integrable_e3_iff.mp hH_int
  let c₀ := 1 + κ * P ^ (-2 : ℝ)
  have hinner_p : ∀ q₀ q₂ : ℝ,
      c₀ * ((L_q / 2) * I₀) * bumpUnit (2 * (q₀ - P) / L_q) * bumpUnit (2 * q₂ / L_q) ≤
        ∫ p₁ : ℝ, H (q₀ • e0 + p₁ • e1 + q₂ • e2) := fun q₀ q₂ ↦ by
    have heq_p₁ : (fun p₁ : ℝ ↦ H (q₀ • e0 + p₁ • e1 + q₂ • e2)) = fun p₁ ↦
        (bumpUnit (2 * (q₀ - P) / L_q) * bumpUnit (2 * q₂ / L_q)) *
          (bumpUnit ((charX 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 0 /
              P ^ (-(11 / 4 : ℝ))) *
            bumpUnit (2 * (charP 1 E 0 1 (bStar • e0) (q₀ • e0 + p₁ • e1 + q₂ • e2)) 1 /
              L_q)) := funext fun p₁ ↦ by
      simp only [H, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        e0_apply, e1_apply, e2_apply, mul_one, mul_zero, add_zero, zero_add]; ring
    rw [heq_p₁, integral_const_mul]
    by_cases hbox : |q₀ - P| ≤ L_q ∧ |q₂| ≤ L_q
    · have hcov := backward_map_change_of_variables hη₀_pos hP16 hbox.1 hbox.2 hbounds
      have hmul := mul_le_mul_of_nonneg_left hcov
        (mul_nonneg (bumpUnit_nonneg (2 * (q₀ - P) / L_q)) (bumpUnit_nonneg (2 * q₂ / L_q)))
      exact hmul.trans_eq' (by ring)
    · have hzero : bumpUnit (2 * (q₀ - P) / L_q) * bumpUnit (2 * q₂ / L_q) = 0 := by
        rw [not_and_or, not_le, not_le] at hbox
        rcases hbox with h | h
        · rw [bumpUnit_eq_zero (u := 2 * (q₀ - P) / L_q) (by rw [abs_div, abs_of_pos hL_q,
            le_div_iff₀ hL_q, abs_mul, abs_of_pos zero_lt_two]; linarith), zero_mul]
        · rw [bumpUnit_eq_zero (u := 2 * q₂ / L_q) (by rw [abs_div, abs_of_pos hL_q,
            le_div_iff₀ hL_q, abs_mul, abs_of_pos zero_lt_two]; linarith), mul_zero]
      rw [mul_assoc (c₀ * ((L_q / 2) * I₀)), hzero, mul_zero, zero_mul]
  have hb_int : ∀ s : ℝ, Integrable (fun u : ℝ ↦ bumpUnit (2 * (u - s) / L_q)) volume := fun s ↦ by
    rw [show (fun u : ℝ ↦ bumpUnit (2 * (u - s) / L_q)) =
        fun u : ℝ ↦ bumpUnit ((2 / L_q) * (u - s)) from funext fun _ ↦ by ring_nf]
    exact integrable_bump_rescaled contDiff_bumpUnit.continuous hasCompactSupport_bumpUnit
      (div_ne_zero (by norm_num) hL_q.ne') s
  have hb_eq : ∀ s : ℝ, ∫ u : ℝ, bumpUnit (2 * (u - s) / L_q) = (L_q / 2) * I₀ := fun s ↦ by
    rw [show (fun u : ℝ ↦ bumpUnit (2 * (u - s) / L_q)) =
        fun u : ℝ ↦ bumpUnit ((2 / L_q) * (u - s)) from funext fun _ ↦ by ring_nf,
      integral_bump_rescaled bumpUnit (div_pos zero_lt_two hL_q) s, inv_div]
  have hb_q2_int : Integrable (fun q₂ : ℝ ↦ bumpUnit (2 * q₂ / L_q)) volume := by
    simpa only [sub_zero] using hb_int 0
  have hinner_p2 : ∀ᵐ q₀ ∂volume,
      c₀ * ((L_q / 2) * I₀) ^ 2 * bumpUnit (2 * (q₀ - P) / L_q) ≤
        ∫ q₂ : ℝ, ∫ p₁ : ℝ, H (q₀ • e0 + p₁ • e1 + q₂ • e2) := by
    filter_upwards [hcomp_q.prod_right_ae] with q₀ hq₀_int
    have hm := integral_mono (hb_q2_int.const_mul _)
      (by rw [Measure.volume_eq_prod] at hq₀_int; exact hq₀_int.integral_prod_right)
      (fun q₂ ↦ hinner_p q₀ q₂)
    rw [integral_const_mul, show ∫ q₂ : ℝ, bumpUnit (2 * q₂ / L_q) = (L_q / 2) * I₀ by
      simpa only [sub_zero] using hb_eq 0] at hm
    exact hm.trans_eq' (by ring)
  have hm0 := integral_mono_ae ((hb_int P).const_mul _)
    (integrable_E3_iterated_coord hH_int) hinner_p2
  rw [integral_const_mul, hb_eq P] at hm0; rw [integral_E3_eq_iterated_coord hH_int]
  exact hm0.trans_eq' (by dsimp only [c₀, M_q]; ring)

end TransverseLowerBound

/-! ### 2. Main Counterexample Theorems for Proposition 3.10 `(3.15)` -/

section MainCounterexample

/-- Active-field counterexample to literal unit constant `1` in Proposition 3.10 eq. `(3.15)`
for arbitrary `η > 0` and arbitrary transverse field amplitude `0 < η₀ ≤ 3 / 2` at `c = 1`,
`t = 1`, given the backward variational compression bounds. -/
theorem transverseField_nondecay_counterexample_of_bounds {η η₀ : ℝ} (hη : 0 < η)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 3 / 2)
    (hback : ∃ κ > 0, ∃ P₀ : ℝ, 16 ≤ P₀ ∧ ∀ P ≥ P₀,
      let E := transverseWaveField η₀
      let bStar : ℝ := (charX 1 E 1 0 0 (P • EuclideanSpace.single 0 1)) 0
      let L_q : ℝ := P ^ (-(1 / 2 : ℝ))
      let L_y : ℝ := P ^ (-(11 / 4 : ℝ))
      |bStar| ≤ 1 ∧
      ∀ q₀ q₂ p₁ : ℝ,
        let Y₀ : ℝ := (charX 1 E 0 1 (bStar • EuclideanSpace.single 0 1)
          (q₀ • EuclideanSpace.single 0 1 + p₁ • EuclideanSpace.single 1 1 +
            q₂ • EuclideanSpace.single 2 1)) 0
        let g : ℝ → ℝ := fun r ↦ (charP 1 E 0 1 (bStar • EuclideanSpace.single 0 1)
          (q₀ • EuclideanSpace.single 0 1 + r • EuclideanSpace.single 1 1 +
            q₂ • EuclideanSpace.single 2 1)) 1
        4 ≤ q₀ → ∃ g' : ℝ, HasDerivAt g g' p₁ ∧ (1 / 2 ≤ g' ∧ g' ≤ 3 / 2) ∧
          (|q₀ - P| ≤ L_q → |g p₁| ≤ L_q → |q₂| ≤ L_q →
            |Y₀| ≤ L_y / 2 ∧ g' ≤ 1 - κ * P ^ (-2 : ℝ))) :
    ∃ f₀ : E3 → E3 → ℝ,
      ContDiff ℝ ∞ (Function.uncurry f₀) ∧
      HasCompactSupport (Function.uncurry f₀) ∧
      (∀ x p : E3, 0 ≤ f₀ x p) ∧
      IsSmallInitialData 4 η f₀ ∧
      (∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖) <
        ∫ x : E3, ‖fderiv ℝ (momentumAverage
          (perturbedFlowDist 1 (transverseWaveField η₀) f₀ 1)) x‖ ∧
      (∫ q : E3 × E3, Real.sqrt
        (‖fderiv ℝ (fun x' ↦ f₀ x' q.2) q.1‖ ^ 2 +
          ‖fderiv ℝ (fun p' ↦ f₀ q.1 p') q.2‖ ^ 2)) <
        ∫ x : E3, ‖fderiv ℝ (momentumAverage
          (perturbedFlowDist 1 (transverseWaveField η₀) f₀ 1)) x‖ := by
  obtain ⟨κ, hκ_pos, P₀, hP₀_ge16, hP₀⟩ := hback
  set P : ℝ := max P₀ ((16 / (2 * κ) + 1) ^ 4)
  have hP_ge_P₀ : P₀ ≤ P := le_max_left _ _
  have hP16 : 16 ≤ P := hP₀_ge16.trans hP_ge_P₀
  have hP_pos : 0 < P := by linarith only [hP16]
  obtain ⟨hbStar, hbounds⟩ := hP₀ P hP_ge_P₀
  obtain ⟨ε, hε_pos, hf₀_small⟩ := exists_isSmallInitialData_transverseBumpData hη hP_pos
  let f₀ := transverseBumpData ε P
  let L_q := P ^ (-(1 / 2 : ℝ)); let R_perp := P ^ (4 : ℝ)
  let I₀ := ∫ u : ℝ, bumpUnit u
  let M_perp := (R_perp * I₀) ^ 2; let M_q := ((L_q / 2) * I₀) ^ 3
  have hI₀_pos : 0 < I₀ := lt_of_lt_of_le zero_lt_one integral_bumpUnit_ge_one
  have hM_perp_pos : 0 < M_perp := sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hP_pos _) hI₀_pos)
  have hM_q_pos : 0 < M_q := pow_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hP_pos _)
    zero_lt_two) hI₀_pos) 3
  have hrhs := rhs_integral_norm_fderiv_le hε_pos.le (by linarith only [hP16])
  let bStar : ℝ := (charX 1 (transverseWaveField η₀) 1 0 0 (P • e0)) 0
  have hbStar' : |bStar| ≤ 1 := by simpa only [bStar, e0_def] using hbStar
  have hlhs_ftc := lhs_slice_ftc_le hη₀_pos hP16 hf₀_small hbStar'
  have hlhs_fac := lhs_perp_factor_eq hη₀_pos hη₀_le hP_pos (bStar := bStar) (ε := ε)
  have hlhs_H := lhs_H_integral_ge hη₀_pos hη₀_le hP16 (bStar := bStar) (κ := κ)
    (fun q₀ q₂ p₁ hq ↦ by simpa only [bStar, e0_def, e1_def, e2_def] using hbounds q₀ q₂ p₁ hq)
  have hlhs : 2 * (1 + κ * P ^ (-2 : ℝ)) * ε * M_perp * M_q ≤
      ∫ x : E3, ‖fderiv ℝ (momentumAverage
        (perturbedFlowDist 1 (transverseWaveField η₀) f₀ 1)) x‖ := by
    calc 2 * (1 + κ * P ^ (-2 : ℝ)) * ε * M_perp * M_q
        = 2 * (ε * M_perp * ((1 + κ * P ^ (-2 : ℝ)) * M_q)) := by ring
      _ ≤ 2 * (ε * M_perp * _) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlhs_H (mul_nonneg hε_pos.le hM_perp_pos.le)) zero_le_two
      _ = 2 * ∫ pPerp : ℝ × ℝ, momentumAverage (perturbedFlowDist 1 (transverseWaveField η₀) f₀ 1)
          (bStar • e0 + pPerp.1 • e1 + pPerp.2 • e2) := by rw [hlhs_fac]
      _ ≤ _ := hlhs_ftc
  have hP_quarter : 16 / (2 * κ) < P ^ (1 / 4 : ℝ) := by
    have hpow : (16 / (2 * κ) + 1) ^ 4 ≤ P := le_max_right _ _
    calc 16 / (2 * κ) < 16 / (2 * κ) + 1 := by linarith
      _ = ((16 / (2 * κ) + 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ P ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hgap : 16 * P ^ (-(9 / 4 : ℝ)) < 2 * κ * P ^ (-2 : ℝ) := by
    have h1 : 16 < 2 * κ * P ^ (1 / 4 : ℝ) := by
      have := mul_lt_mul_of_pos_left hP_quarter (mul_pos zero_lt_two hκ_pos)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hsplit : P ^ (1 / 4 : ℝ) * P ^ (-(9 / 4 : ℝ)) = P ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    calc 16 * P ^ (-(9 / 4 : ℝ)) < (2 * κ * P ^ (1 / 4 : ℝ)) * P ^ (-(9 / 4 : ℝ)) :=
          mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hP_pos _)
      _ = 2 * κ * P ^ (-2 : ℝ) := by rw [mul_assoc, hsplit]
  have hstrict : ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ <
      ∫ x : E3, ‖fderiv ℝ (momentumAverage
        (perturbedFlowDist 1 (transverseWaveField η₀) f₀ 1)) x‖ := by
    have hscale_pos : 0 < ε * M_perp * M_q := by positivity
    have hmid : ε * M_perp * M_q * (2 + 16 * P ^ (-(9 / 4 : ℝ))) <
        2 * (1 + κ * P ^ (-2 : ℝ)) * ε * M_perp * M_q := by
      have h1 : 2 + 16 * P ^ (-(9 / 4 : ℝ)) < 2 + 2 * κ * P ^ (-2 : ℝ) := by linarith
      calc ε * M_perp * M_q * (2 + 16 * P ^ (-(9 / 4 : ℝ)))
          < ε * M_perp * M_q * (2 + 2 * κ * P ^ (-2 : ℝ)) := mul_lt_mul_of_pos_left h1 hscale_pos
        _ = 2 * (1 + κ * P ^ (-2 : ℝ)) * ε * M_perp * M_q := by ring
    exact (hrhs.trans_lt hmid).trans_le hlhs
  have hf₀_cd := contDiff_transverseBumpData ε P
  have hR_int : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume := by
    let R : ℝ := 2 * P ^ (-(11 / 4 : ℝ)) + 4 * P ^ (4 : ℝ) + P + 3 * P ^ (-(1 / 2 : ℝ)) + 1
    have hts : tsupport (Function.uncurry f₀) ⊆ Metric.closedBall (0 : E3 × E3) R :=
      closure_minimal (transverseBumpData_support_subset hP_pos) Metric.isClosed_closedBall
    exact ((hf₀_cd.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3 × E3) R)
        fun q hq ↦ by_contra fun hmem ↦ hq (by
          dsimp only; rw [norm_eq_zero]
          exact by_contra fun hne ↦ hmem (hts (support_fderiv_subset ℝ
            (Function.mem_support.mpr hne)))))
  have hx_eq : ∀ q : E3 × E3, fderiv ℝ (fun x' ↦ f₀ x' q.2) q.1 =
      (fderiv ℝ (Function.uncurry f₀) q).comp (ContinuousLinearMap.inl ℝ E3 E3) := fun q ↦ by
    have hfd := ((hf₀_cd.differentiable (by simp) (q.1, q.2)).hasFDerivAt).comp q.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
    dsimp only [f₀]; exact hfd.fderiv
  have hp_eq : ∀ q : E3 × E3, fderiv ℝ (fun p' ↦ f₀ q.1 p') q.2 =
      (fderiv ℝ (Function.uncurry f₀) q).comp (ContinuousLinearMap.inr ℝ E3 E3) := fun q ↦ by
    have hfd := ((hf₀_cd.differentiable (by simp) (q.1, q.2)).hasFDerivAt).comp q.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    dsimp only [f₀]; exact hfd.fderiv
  have hsqrt_le : ∫ q : E3 × E3, Real.sqrt
        (‖fderiv ℝ (fun x' ↦ f₀ x' q.2) q.1‖ ^ 2 +
          ‖fderiv ℝ (fun p' ↦ f₀ q.1 p') q.2‖ ^ 2) ≤
      ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
    have hpt_eq : ∀ q : E3 × E3,
        Real.sqrt (‖fderiv ℝ (fun x' ↦ f₀ x' q.2) q.1‖ ^ 2 +
            ‖fderiv ℝ (fun p' ↦ f₀ q.1 p') q.2‖ ^ 2) ≤
          ‖fderiv ℝ (Function.uncurry f₀) q‖ := fun q ↦ by
      rw [hx_eq q, hp_eq q]; exact sqrt_norm_fderiv_split_le (fderiv ℝ (Function.uncurry f₀) q)
    have h1 : Continuous (fun q : E3 × E3 ↦ fderiv ℝ (fun x' ↦ f₀ x' q.2) q.1) := by
      rw [funext hx_eq]
      exact ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip
        (ContinuousLinearMap.inl ℝ E3 E3)).continuous.comp (hf₀_cd.continuous_fderiv (by simp))
    have h2 : Continuous (fun q : E3 × E3 ↦ fderiv ℝ (fun p' ↦ f₀ q.1 p') q.2) := by
      rw [funext hp_eq]
      exact ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip
        (ContinuousLinearMap.inr ℝ E3 E3)).continuous.comp (hf₀_cd.continuous_fderiv (by simp))
    have hL_int : Integrable (fun q : E3 × E3 ↦ Real.sqrt
        (‖fderiv ℝ (fun x' ↦ f₀ x' q.2) q.1‖ ^ 2 +
          ‖fderiv ℝ (fun p' ↦ f₀ q.1 p') q.2‖ ^ 2)) volume :=
      hR_int.mono' ((h1.norm.pow 2).add (h2.norm.pow 2)).sqrt.aestronglyMeasurable
        (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hpt_eq q)
    exact integral_mono hL_int hR_int hpt_eq
  exact ⟨f₀, hf₀_cd, hasCompactSupport_transverseBumpData ε hP_pos,
    transverseBumpData_nonneg hε_pos.le P, hf₀_small, hstrict, hsqrt_le.trans_lt hstrict⟩

/-- Unconditional active-field counterexample to literal unit constant `1` in Proposition 3.10
eq. `(3.15)` at `c = 1`, `t = 1` for arbitrary `η > 0` and `0 < η₀ ≤ 3 / 2`. -/
theorem transverseField_nondecay_counterexample {η η₀ : ℝ} (hη : 0 < η)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 3 / 2) :
    ∃ f₀ : E3 → E3 → ℝ,
      ContDiff ℝ ∞ (Function.uncurry f₀) ∧
      HasCompactSupport (Function.uncurry f₀) ∧
      (∀ x p : E3, 0 ≤ f₀ x p) ∧
      IsSmallInitialData 4 η f₀ ∧
      (∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖) <
        ∫ x : E3, ‖fderiv ℝ (momentumAverage
          (perturbedFlowDist 1 (transverseWaveField η₀) f₀ 1)) x‖ ∧
      (∫ q : E3 × E3, Real.sqrt
        (‖fderiv ℝ (fun x' ↦ f₀ x' q.2) q.1‖ ^ 2 +
          ‖fderiv ℝ (fun p' ↦ f₀ q.1 p') q.2‖ ^ 2)) <
        ∫ x : E3, ‖fderiv ℝ (momentumAverage
          (perturbedFlowDist 1 (transverseWaveField η₀) f₀ 1)) x‖ :=
  transverseField_nondecay_counterexample_of_bounds hη hη₀_pos hη₀_le
    (exists_transverseField_backward_deriv_bounds hη₀_pos hη₀_le)

/-- Refutation of the literal unit constant `1` in Proposition 3.10 eq. `(3.15)`:
for arbitrary `η > 0` and arbitrary
field-smallness bound `η_req > 0`, there exist an active compactly supported decaying force field
`transverseWaveField η₀` satisfying `0 < η₀ ≤ min η_req (3 / 2)` and
`waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2` and smooth compactly supported nonnegative initial data
`f₀` satisfying `IsSmallInitialData 4 η f₀` for which `(3.15)` with literal constant `1` fails
strictly at `c = 1`, `t = 1` (both in product operator norm and in Euclidean `ℝ⁶` gradient norm). -/
theorem not_prop310_nondecay_literal_unit_constant {η η_req : ℝ} (hη : 0 < η)
    (hη_req : 0 < η_req) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min η_req (3 / 2) ∧ waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 ∧
      IsDecayingForceField (3 / 2) η₀ (transverseWaveField η₀) ∧
      ∃ f₀ : E3 → E3 → ℝ,
        ContDiff ℝ ∞ (Function.uncurry f₀) ∧
        HasCompactSupport (Function.uncurry f₀) ∧
        (∀ x p : E3, 0 ≤ f₀ x p) ∧
        IsSmallInitialData 4 η f₀ ∧
        (∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖) <
          ∫ x : E3, ‖fderiv ℝ (momentumAverage
            (perturbedFlowDist 1 (transverseWaveField η₀) f₀ 1)) x‖ ∧
        (∫ q : E3 × E3, Real.sqrt
          (‖fderiv ℝ (fun x' ↦ f₀ x' q.2) q.1‖ ^ 2 +
            ‖fderiv ℝ (fun p' ↦ f₀ q.1 p') q.2‖ ^ 2)) <
          ∫ x : E3, ‖fderiv ℝ (momentumAverage
            (perturbedFlowDist 1 (transverseWaveField η₀) f₀ 1)) x‖ := by
  have hWC_pos : 0 < waveOpDerivConst (3 / 2) := waveOpDerivConst_pos (by norm_num)
  let η₀ : ℝ := min η_req (min (3 / 2) (1 / (2 * waveOpDerivConst (3 / 2))))
  have hη₀_pos : 0 < η₀ := lt_min hη_req (lt_min (by norm_num) (by positivity))
  have hη₀_cap : η₀ ≤ min η_req (3 / 2) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hη₀_small : waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 := by
    have hle : η₀ ≤ 1 / (2 * waveOpDerivConst (3 / 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc waveOpDerivConst (3 / 2) * η₀
        ≤ waveOpDerivConst (3 / 2) * (1 / (2 * waveOpDerivConst (3 / 2))) :=
          mul_le_mul_of_nonneg_left hle hWC_pos.le
      _ = 1 / 2 := by field_simp [hWC_pos.ne']
  exact ⟨η₀, hη₀_pos, hη₀_cap, hη₀_small, isDecayingForceField_transverseWaveField hη₀_pos.le,
    transverseField_nondecay_counterexample hη hη₀_pos (hη₀_cap.trans (min_le_right _ _))⟩

end MainCounterexample

end Papers.arxiv_2509_08072
