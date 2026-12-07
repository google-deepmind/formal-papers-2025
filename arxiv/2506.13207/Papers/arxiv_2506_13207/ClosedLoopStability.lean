module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13207.LQVerification

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Closed-Loop Moment Bounds and Global Lemma 1

This module proves affine $G$-SDE moment identities, lower bounds, and the global-over-`x`
characterization of Lemma 1 (`\label{eq:A.1}`–`\label{eq:A.4}`) for `arXiv:2506.13207v2` under
standard Lean axioms:

1. **Affine moment identities and lower bounds**:
   `abs_integral_affine_sol_le`, `integral_exp_neg_mul_affine_sol_eq`,
   `integral_sq_ge_on_Ioc_one`, `one_le_exp_neg_mul_integral_sq_of_le_dom`,
   `not_integrable_of_const_le_exp_neg_mul_sq_Ici`, and
   `not_transversality_of_const_le_on_Ici`.
2. **Global Lemma 1 (`lemma1_global_iff`, `lemma1_global_admissible_iff`, `lemma1_of_pos_def`)**:
   Characterization of closed-loop discount dominance `2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ` as
   mutually equivalent to global-in-`x` transversality `(i)`, global-in-`x` discounted `L²`
   state integrability `(ii)`, and global-in-`x` admissibility of `θ*(x)` and `u*(x)`.

## Source correspondence

Formalizes Section V-B (Lemma 1, `document.tex`, lines 763–767) of
`document.tex` (`arXiv:2506.13207v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2506_13207

/-! ### 1. Affine first- and second-moment bounds -/

section AffineMomentBounds

private lemma sigmaFinite_nnvolume_cls : SigmaFinite nnvolume :=
  ⟨⟨⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
    have heq : Set.Iic (n : ℝ≥0) = Set.Icc 0 (n : ℝ≥0) := by ext s; simp
    rw [heq]; exact isCompact_Icc.measure_lt_top,
    by ext s; simp [exists_nat_ge]⟩⟩⟩

private lemma intervalIntegral_exp_mul_sub_nn {μ : ℝ} (hμ : μ ≠ 0) (s : ℝ≥0) :
    ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (μ * ((s : ℝ) - u)) =
      (Real.exp (μ * (s : ℝ)) - 1) / μ := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (s : ℝ),
      HasDerivAt (fun v : ℝ ↦ -(Real.exp (μ * ((s : ℝ) - v)) / μ))
        (Real.exp (μ * ((s : ℝ) - u))) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ μ * ((s : ℝ) - v)) (-μ) u := by
      simpa using ((hasDerivAt_const u (s : ℝ)).sub (hasDerivAt_id u)).const_mul μ
    convert ((h1.exp).div_const μ).neg using 1
    field_simp [hμ]
  have hint :
      IntervalIntegrable (fun u : ℝ ↦ Real.exp (μ * ((s : ℝ) - u))) volume 0 (s : ℝ) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      |>.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring

private lemma setIntegral_Ioc_exp_sub_nn_le (A₁ : ℝ) {μ : ℝ} (hμ : 0 < μ) (hAμ : A₁ ≤ μ)
    (s : ℝ≥0) :
    Real.exp (A₁ * (s : ℝ)) * ∫ u in Set.Ioc 0 s, Real.exp (-A₁ * (u : ℝ)) ∂nnvolume ≤
      Real.exp (μ * (s : ℝ)) / μ := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (s : ℝ) = Set.Ioc 0 s := by
    ext u; simp [Set.mem_Ioc]
  have hcoe : ∫ u in Set.Ioc 0 s, Real.exp (-A₁ * (u : ℝ)) ∂nnvolume =
      ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-A₁ * u) := by
    rw [intervalIntegral.integral_of_le s.coe_nonneg, ← hpre,
      ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
        (fun u : ℝ ↦ Real.exp (-A₁ * u)) (Set.Ioc (0 : ℝ) (s : ℝ)),
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun u (hu : u ∈ Set.Ioc (0 : ℝ) (s : ℝ)) ↦ hu.1.le]
  have hshift : Real.exp (A₁ * (s : ℝ)) * ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-A₁ * u) =
      ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (A₁ * ((s : ℝ) - u)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 2 with u; rw [← Real.exp_add]; congr 1; ring
  have hmono : ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (A₁ * ((s : ℝ) - u)) ≤
      ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (μ * ((s : ℝ) - u)) := by
    refine intervalIntegral.integral_mono_on s.coe_nonneg ?_ ?_ fun u hu ↦ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.intervalIntegrable _ _
    · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.intervalIntegrable _ _
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAμ (sub_nonneg.mpr hu.2))
  rw [hcoe, hshift]
  refine hmono.trans ?_
  rw [intervalIntegral_exp_mul_sub_nn hμ.ne' s]
  exact div_le_div_of_nonneg_right (by linarith) hμ.le

/-- Exponential first-moment bound `|E[X_s]| ≤ exp(μ s) * (|x| + |A₂| / μ)` for any strong $G$-SDE
solution with affine drift `A₁ * y + A₂` whenever `0 < μ` and `A₁ ≤ μ`. -/
theorem abs_integral_affine_sol_le {ϑ : VolatilityProcess} {x A₁ A₂ : ℝ}
    {σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x (fun _ y _ ↦ A₁ * y + A₂) σCtrl X)
    {μ : ℝ} (hμ : 0 < μ) (hAμ : A₁ ≤ μ) (s : ℝ≥0) :
    |∫ ω, X s ω ∂stdWienerInfinitePi| ≤
      Real.exp (μ * (s : ℝ)) * (|x| + |A₂| / μ) := by
  have hid := hX.integral_exp_neg_mul_quad_eq A₁ 0 1 0 s
  dsimp only at hid
  have hlhs : ∫ ω, Real.exp (-A₁ * (s : ℝ)) * ((1 / 2 : ℝ) * 0 * (X s ω) ^ 2 + 1 * X s ω + 0)
      ∂stdWienerInfinitePi =
      Real.exp (-A₁ * (s : ℝ)) * ∫ ω, X s ω ∂stdWienerInfinitePi := by
    have heq : (fun ω ↦ Real.exp (-A₁ * (s : ℝ)) *
        ((1 / 2 : ℝ) * 0 * (X s ω) ^ 2 + 1 * X s ω + 0)) =
        fun ω ↦ Real.exp (-A₁ * (s : ℝ)) * X s ω := by ext ω; ring
    rw [heq, integral_const_mul]
  have hrhs_in (u : ℝ≥0) :
      ∫ ω, (-A₁ * ((1 / 2 : ℝ) * 0 * (X u ω) ^ 2 + 1 * X u ω + 0) +
          (0 * X u ω + 1) * (A₁ * X u ω + A₂) +
          (1 / 2 : ℝ) * 0 * (σCtrl u (X u ω) ω * ϑ u ω) ^ 2) ∂stdWienerInfinitePi = A₂ := by
    have heq : (fun ω ↦ -A₁ * ((1 / 2 : ℝ) * 0 * (X u ω) ^ 2 + 1 * X u ω + 0) +
        (0 * X u ω + 1) * (A₁ * X u ω + A₂) +
        (1 / 2 : ℝ) * 0 * (σCtrl u (X u ω) ω * ϑ u ω) ^ 2) = fun _ ↦ A₂ := by
      ext ω; ring
    rw [heq, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hx0 : (1 / 2 : ℝ) * 0 * x ^ 2 + 1 * x + 0 = x := by ring
  simp_rw [hrhs_in] at hid
  rw [hlhs, hx0, integral_mul_const] at hid
  have hm := congrArg (fun z ↦ Real.exp (A₁ * (s : ℝ)) * z) hid
  have hexp_inv : Real.exp (A₁ * (s : ℝ)) *
      (Real.exp (-A₁ * (s : ℝ)) * ∫ ω, X s ω ∂stdWienerInfinitePi) =
      ∫ ω, X s ω ∂stdWienerInfinitePi := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have hm_eq : ∫ ω, X s ω ∂stdWienerInfinitePi =
      Real.exp (A₁ * (s : ℝ)) * x +
        A₂ * (Real.exp (A₁ * (s : ℝ)) *
          ∫ u in Set.Ioc 0 s, Real.exp (-A₁ * (u : ℝ)) ∂nnvolume) := by
    rw [hexp_inv] at hm
    linarith [hm]
  have hint_nn : 0 ≤ Real.exp (A₁ * (s : ℝ)) *
      ∫ u in Set.Ioc 0 s, Real.exp (-A₁ * (u : ℝ)) ∂nnvolume :=
    mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      (Real.exp_pos _).le)
  have hexp_le : Real.exp (A₁ * (s : ℝ)) ≤ Real.exp (μ * (s : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAμ s.coe_nonneg)
  have hint_le := setIntegral_Ioc_exp_sub_nn_le A₁ hμ hAμ s
  rw [hm_eq]
  calc |Real.exp (A₁ * (s : ℝ)) * x +
        A₂ * (Real.exp (A₁ * (s : ℝ)) *
          ∫ u in Set.Ioc 0 s, Real.exp (-A₁ * (u : ℝ)) ∂nnvolume)|
      ≤ |Real.exp (A₁ * (s : ℝ)) * x| +
        |A₂ * (Real.exp (A₁ * (s : ℝ)) *
          ∫ u in Set.Ioc 0 s, Real.exp (-A₁ * (u : ℝ)) ∂nnvolume)| := abs_add_le _ _
    _ = Real.exp (A₁ * (s : ℝ)) * |x| +
        |A₂| * (Real.exp (A₁ * (s : ℝ)) *
          ∫ u in Set.Ioc 0 s, Real.exp (-A₁ * (u : ℝ)) ∂nnvolume) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hint_nn]
    _ ≤ Real.exp (μ * (s : ℝ)) * |x| + |A₂| * (Real.exp (μ * (s : ℝ)) / μ) :=
        add_le_add (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg x))
          (mul_le_mul_of_nonneg_left hint_le (abs_nonneg A₂))
    _ = Real.exp (μ * (s : ℝ)) * (|x| + |A₂| / μ) := by ring

/-- Exact discounted infinite-horizon first-moment integral `∫ s, exp(-ρ s) E[X_s] =
x / (ρ - A₁) + A₂ / (ρ * (ρ - A₁))` whenever `0 < ρ`, `A₁ < ρ`, and `exp(-ρ s) * X_s(ω)` is
product-integrable. -/
theorem integral_exp_neg_mul_affine_sol_eq {ϑ : VolatilityProcess} {x A₁ A₂ ρ : ℝ}
    (hρ : 0 < ρ) (hA₁ : A₁ < ρ)
    {σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x (fun _ y _ ↦ A₁ * y + A₂) σCtrl X)
    (hX1_prod : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
      Real.exp (-ρ * (p.1 : ℝ)) * X p.1 p.2) (nnvolume.prod stdWienerInfinitePi)) :
    (∫ p : ℝ≥0 × SingleWienerSpace, Real.exp (-ρ * (p.1 : ℝ)) * X p.1 p.2
        ∂(nnvolume.prod stdWienerInfinitePi)) =
      x / (ρ - A₁) + A₂ / (ρ * (ρ - A₁)) := by
  have := sigmaFinite_nnvolume_cls
  let μ : ℝ := max A₁ (ρ / 2)
  have hμ_pos : 0 < μ := lt_of_lt_of_le (half_pos hρ) (le_max_right A₁ (ρ / 2))
  have hAμ : A₁ ≤ μ := le_max_left A₁ (ρ / 2)
  have hμρ : μ < ρ := max_lt hA₁ (half_lt_self hρ)
  have hdiff : 0 < ρ - μ := sub_pos.mpr hμρ
  have hf_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) *
      ∫ ω, X s ω ∂stdWienerInfinitePi) nnvolume := by
    refine hX1_prod.integral_prod_left.congr (.of_forall fun s ↦ ?_)
    dsimp only; exact integral_const_mul _ _
  have he_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ))) nnvolume :=
    integrable_exp_neg_mul_nnvolume hρ
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      Real.exp (-ρ * (n : ℝ)) * ∫ ω, X (n : ℝ≥0) ω ∂stdWienerInfinitePi) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ ↦
        Real.exp (-(ρ - μ) * (n : ℝ)) * (|x| + |A₂| / μ)) atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ ↦ -(ρ - μ) * (n : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hdiff) tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp harg).mul_const (|x| + |A₂| / μ)
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) hzero
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hax : |∫ ω, X (n : ℝ≥0) ω ∂stdWienerInfinitePi| ≤
        Real.exp (μ * (n : ℝ)) * (|x| + |A₂| / μ) := by
      simpa using abs_integral_affine_sol_le hX hμ_pos hAμ (n : ℝ≥0)
    have hexp : Real.exp (-ρ * (n : ℝ)) * Real.exp (μ * (n : ℝ)) =
        Real.exp (-(ρ - μ) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-ρ * (n : ℝ)) * |∫ ω, X (n : ℝ≥0) ω ∂stdWienerInfinitePi|
        ≤ Real.exp (-ρ * (n : ℝ)) *
            (Real.exp (μ * (n : ℝ)) * (|x| + |A₂| / μ)) :=
          mul_le_mul_of_nonneg_left hax (Real.exp_pos _).le
      _ = Real.exp (-(ρ - μ) * (n : ℝ)) * (|x| + |A₂| / μ) := by rw [← mul_assoc, hexp]
  have hlim_I1 : Tendsto (fun n : ℕ ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), Real.exp (-ρ * (s : ℝ)) *
        ∫ ω, X s ω ∂stdWienerInfinitePi ∂nnvolume)
      atTop (𝓝 (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        ∫ ω, X s ω ∂stdWienerInfinitePi ∂nnvolume)) := by
    let g := fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) * ∫ ω, X s ω ∂stdWienerInfinitePi
    have hind (n : ℕ) : ∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), g s ∂nnvolume =
        ∫ s : ℝ≥0, (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0)).indicator g s ∂nnvolume :=
      (integral_indicator measurableSet_Ioc).symm
    refine Filter.Tendsto.congr (fun n ↦ (hind n).symm) ?_
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖g s‖)
      (fun n ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioc) hf_int.norm
      (fun n ↦ .of_forall fun s ↦ norm_indicator_le_norm_self g s) ?_
    have hpos : ∀ᵐ s : ℝ≥0 ∂nnvolume, (0 : ℝ≥0) < s := by
      rw [ae_iff]
      have hsub : {s : ℝ≥0 | ¬ (0 : ℝ≥0) < s} = {0} := by ext s; simp
      rw [hsub, nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
        Set.image_singleton, NNReal.coe_zero, Real.volume_singleton]
    filter_upwards [hpos] with s hs
    have hev : ∀ᶠ n : ℕ in atTop, s ∈ Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) :=
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (s : ℝ))).mono fun n hn ↦
        ⟨hs, NNReal.coe_le_coe.mp (by simpa using hn)⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn g).symm)
  have hlim_e : Tendsto (fun n : ℕ ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), Real.exp (-ρ * (s : ℝ)) ∂nnvolume)
      atTop (𝓝 (1 / ρ)) := by
    rw [← integral_exp_neg_mul_nnvolume hρ]
    let g := fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ))
    have hind (n : ℕ) : ∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), g s ∂nnvolume =
        ∫ s : ℝ≥0, (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0)).indicator g s ∂nnvolume :=
      (integral_indicator measurableSet_Ioc).symm
    refine Filter.Tendsto.congr (fun n ↦ (hind n).symm) ?_
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖g s‖)
      (fun n ↦ he_int.aestronglyMeasurable.indicator measurableSet_Ioc) he_int.norm
      (fun n ↦ .of_forall fun s ↦ norm_indicator_le_norm_self g s) ?_
    have hpos : ∀ᵐ s : ℝ≥0 ∂nnvolume, (0 : ℝ≥0) < s := by
      rw [ae_iff]
      have hsub : {s : ℝ≥0 | ¬ (0 : ℝ≥0) < s} = {0} := by ext s; simp
      rw [hsub, nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
        Set.image_singleton, NNReal.coe_zero, Real.volume_singleton]
    filter_upwards [hpos] with s hs
    have hev : ∀ᶠ n : ℕ in atTop, s ∈ Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) :=
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (s : ℝ))).mono fun n hn ↦
        ⟨hs, NNReal.coe_le_coe.mp (by simpa using hn)⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn g).symm)
  have hid (n : ℕ) :
      Real.exp (-ρ * (n : ℝ)) * ∫ ω, X (n : ℝ≥0) ω ∂stdWienerInfinitePi =
        x + (A₁ - ρ) * (∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), Real.exp (-ρ * (s : ℝ)) *
          ∫ ω, X s ω ∂stdWienerInfinitePi ∂nnvolume) +
          A₂ * ∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), Real.exp (-ρ * (s : ℝ)) ∂nnvolume := by
    have h0 := hX.integral_exp_neg_mul_quad_eq ρ 0 1 0 (n : ℝ≥0)
    dsimp only at h0
    have hlhs : ∫ ω, Real.exp (-ρ * ((n : ℝ≥0) : ℝ)) *
        ((1 / 2 : ℝ) * 0 * (X (n : ℝ≥0) ω) ^ 2 + 1 * X (n : ℝ≥0) ω + 0) ∂stdWienerInfinitePi =
        Real.exp (-ρ * (n : ℝ)) * ∫ ω, X (n : ℝ≥0) ω ∂stdWienerInfinitePi := by
      have heq : (fun ω ↦ Real.exp (-ρ * ((n : ℝ≥0) : ℝ)) *
          ((1 / 2 : ℝ) * 0 * (X (n : ℝ≥0) ω) ^ 2 + 1 * X (n : ℝ≥0) ω + 0)) =
          fun ω ↦ Real.exp (-ρ * (n : ℝ)) * X (n : ℝ≥0) ω := by
        ext ω; simp only [NNReal.coe_natCast]; ring
      rw [heq, integral_const_mul]
    have hrhs_in (s : ℝ≥0) :
        ∫ ω, (-ρ * ((1 / 2 : ℝ) * 0 * (X s ω) ^ 2 + 1 * X s ω + 0) +
          (0 * X s ω + 1) * (A₁ * X s ω + A₂) +
          (1 / 2 : ℝ) * 0 * (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂stdWienerInfinitePi =
          (A₁ - ρ) * (∫ ω, X s ω ∂stdWienerInfinitePi) + A₂ := by
      have hX_int := (hX.memLp s).integrable one_le_two
      have heq : (fun ω ↦ -ρ * ((1 / 2 : ℝ) * 0 * (X s ω) ^ 2 + 1 * X s ω + 0) +
          (0 * X s ω + 1) * (A₁ * X s ω + A₂) +
          (1 / 2 : ℝ) * 0 * (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) =
          fun ω ↦ (A₁ - ρ) * X s ω + A₂ := by ext ω; ring
      rw [heq, integral_add (hX_int.const_mul _) (integrable_const A₂), integral_const_mul,
        integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    simp_rw [hrhs_in] at h0
    have hsplit : ∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0),
        Real.exp (-ρ * (s : ℝ)) * ((A₁ - ρ) * ∫ ω, X s ω ∂stdWienerInfinitePi + A₂)
        ∂nnvolume =
        (A₁ - ρ) * (∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), Real.exp (-ρ * (s : ℝ)) *
          ∫ ω, X s ω ∂stdWienerInfinitePi ∂nnvolume) +
          A₂ * ∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), Real.exp (-ρ * (s : ℝ)) ∂nnvolume := by
      have hi1 : IntegrableOn (fun s : ℝ≥0 ↦ (A₁ - ρ) *
          (Real.exp (-ρ * (s : ℝ)) * ∫ ω, X s ω ∂stdWienerInfinitePi))
          (Set.Ioc 0 (n : ℝ≥0)) nnvolume := (hf_int.const_mul _).integrableOn
      have hi2 : IntegrableOn (fun s : ℝ≥0 ↦ A₂ * Real.exp (-ρ * (s : ℝ)))
          (Set.Ioc 0 (n : ℝ≥0)) nnvolume := (he_int.const_mul _).integrableOn
      have heq : (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) *
          ((A₁ - ρ) * ∫ ω, X s ω ∂stdWienerInfinitePi + A₂)) =
          fun s : ℝ≥0 ↦ (A₁ - ρ) * (Real.exp (-ρ * (s : ℝ)) * ∫ ω, X s ω ∂stdWienerInfinitePi) +
            A₂ * Real.exp (-ρ * (s : ℝ)) := by ext s; ring
      rw [heq, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hx0 : (1 / 2 : ℝ) * 0 * x ^ 2 + 1 * x + 0 = x := by ring
    rw [hlhs, hx0, hsplit] at h0
    linarith [h0]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ x + (A₁ - ρ) *
      (∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), Real.exp (-ρ * (s : ℝ)) *
        ∫ ω, X s ω ∂stdWienerInfinitePi ∂nnvolume) +
      A₂ * ∫ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), Real.exp (-ρ * (s : ℝ)) ∂nnvolume) atTop
      (𝓝 (x + (A₁ - ρ) * (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        ∫ ω, X s ω ∂stdWienerInfinitePi ∂nnvolume) + A₂ * (1 / ρ))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_I1)).add (tendsto_const_nhds.mul hlim_e)
  have heq0 := tendsto_nhds_unique (hlim_lhs.congr' (.of_forall fun n ↦ hid n)) hlim_rhs
  have hprod_eq : (∫ p : ℝ≥0 × SingleWienerSpace, Real.exp (-ρ * (p.1 : ℝ)) * X p.1 p.2
      ∂(nnvolume.prod stdWienerInfinitePi)) =
      ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * ∫ ω, X s ω ∂stdWienerInfinitePi ∂nnvolume := by
    rw [integral_prod _ hX1_prod]
    congr 1 with s; dsimp only; exact integral_const_mul _ _
  rw [hprod_eq]
  have hsub_ne : ρ - A₁ ≠ 0 := (sub_pos.mpr hA₁).ne'
  have hcancel : ∀ y : ℝ, y = (ρ - A₁) * y / (ρ - A₁) := fun y ↦ by field_simp [hsub_ne]
  have hmul : (ρ - A₁) * ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
      ∫ ω, X s ω ∂stdWienerInfinitePi ∂nnvolume = x + A₂ / ρ := by
    have : A₂ * (1 / ρ) = A₂ / ρ := by ring
    linarith [heq0]
  rw [hcancel (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * ∫ ω, X s ω ∂stdWienerInfinitePi ∂nnvolume),
    hmul]
  field_simp [hρ.ne', hsub_ne]

/-- Uniform second-moment lower bound on `s ∈ Set.Ioc 0 1` for any strong $G$-SDE solution with
affine drift `A₁ * y + A₂`, independent of diffusion `σCtrl` and scenario `ϑ`. -/
theorem integral_sq_ge_on_Ioc_one {ϑ : VolatilityProcess} {x A₁ A₂ : ℝ}
    {σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x (fun _ y _ ↦ A₁ * y + A₂) σCtrl X)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 1) :
    Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2 ≤
      ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi := by
  let γ' : ℝ := -(2 * |A₁| + 2)
  have hγ'_neg : γ' < 0 := by dsimp only [γ']; linarith [abs_nonneg A₁]
  have hid := hX.integral_exp_neg_mul_quad_eq γ' 2 0 0 s
  dsimp only at hid
  have hlhs : ∫ ω, Real.exp (-γ' * (s : ℝ)) * ((1 / 2 : ℝ) * 2 * (X s ω) ^ 2 + 0 * X s ω + 0)
      ∂stdWienerInfinitePi =
      Real.exp (-γ' * (s : ℝ)) * ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi := by
    have heq : (fun ω ↦ Real.exp (-γ' * (s : ℝ)) *
        ((1 / 2 : ℝ) * 2 * (X s ω) ^ 2 + 0 * X s ω + 0)) =
        fun ω ↦ Real.exp (-γ' * (s : ℝ)) * (X s ω) ^ 2 := by ext ω; ring
    rw [heq, integral_const_mul]
  have hX_tm := hX.brownianIntegrable.memLp_timeMeasure s
  have hbb := (hX.isMultiItoProcess.brownianIntegrable_diff ()).memLp_timeMeasure s |>.integrable_sq
  have hG_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (-γ' * (u : ℝ)) *
      ∫ ω, (-γ' * ((1 / 2 : ℝ) * 2 * (X u ω) ^ 2 + 0 * X u ω + 0) +
        (2 * X u ω + 0) * (A₁ * X u ω + A₂) +
        (1 / 2 : ℝ) * 2 * (σCtrl u (X u ω) ω * ϑ u ω) ^ 2) ∂stdWienerInfinitePi)
      (timeMeasure s) := by
    let F : ℝ≥0 × SingleWienerSpace → ℝ := fun p ↦ Real.exp (-γ' * (p.1 : ℝ)) *
      ((-γ' + 2 * A₁) * (X p.1 p.2) ^ 2 + (2 * A₂) * X p.1 p.2 +
        (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2)
    have hF_base : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        (-γ' + 2 * A₁) * (X p.1 p.2) ^ 2 + (2 * A₂) * X p.1 p.2 +
          (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2)
        ((timeMeasure s).prod stdWienerInfinitePi) :=
      ((hX_tm.integrable_sq.const_mul (-γ' + 2 * A₁)).add
        ((hX_tm.integrable one_le_two).const_mul (2 * A₂))).add hbb
    have hm : AEStronglyMeasurable (fun p : ℝ≥0 × SingleWienerSpace ↦
        Real.exp (-γ' * (p.1 : ℝ))) ((timeMeasure s).prod stdWienerInfinitePi) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst))).aestronglyMeasurable
    have hbd : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂((timeMeasure s).prod stdWienerInfinitePi),
        ‖Real.exp (-γ' * (p.1 : ℝ))‖ ≤ Real.exp (-γ' * (s : ℝ)) := by
      have htm : ∀ᵐ u ∂(timeMeasure s), u ≤ s := by
        rw [timeMeasure_eq_nnvolume_restrict]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hu.2
      filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually htm] with p hp
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp)
        (neg_nonneg.mpr hγ'_neg.le))
    refine (hF_base.bdd_mul hm hbd).integral_prod_left.congr (.of_forall fun u ↦ ?_)
    dsimp only; rw [integral_const_mul]; congr 1; congr 1 with ω; ring
  have hlow_int : ∫ u in Set.Ioc 0 s, Real.exp (-γ' * (u : ℝ)) * (-A₂ ^ 2) ∂nnvolume ≤
      ∫ u in Set.Ioc 0 s, Real.exp (-γ' * (u : ℝ)) *
        ∫ ω, (-γ' * ((1 / 2 : ℝ) * 2 * (X u ω) ^ 2 + 0 * X u ω + 0) +
          (2 * X u ω + 0) * (A₁ * X u ω + A₂) +
          (1 / 2 : ℝ) * 2 * (σCtrl u (X u ω) ω * ϑ u ω) ^ 2) ∂stdWienerInfinitePi
        ∂nnvolume := by
    have hconst_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (-γ' * (u : ℝ)) * (-A₂ ^ 2))
        (timeMeasure s) := by
      rw [timeMeasure_eq_nnvolume_restrict]
      have hc : Continuous (fun u : ℝ≥0 ↦ Real.exp (-γ' * (u : ℝ)) * (-A₂ ^ 2)) :=
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          continuous_const
      exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← timeMeasure_eq_nnvolume_restrict]
    refine integral_mono_ae hconst_int hG_int ?_
    have hX_tm_sq := hX_tm.integrable_sq.prod_right_ae
    have hX_tm_1 := (hX_tm.integrable one_le_two).prod_right_ae
    have hbb_tm := hbb.prod_right_ae
    filter_upwards [hX_tm_sq, hX_tm_1, hbb_tm] with u hu2 hu1 hub
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [show -A₂ ^ 2 = ∫ _ : SingleWienerSpace, (-A₂ ^ 2) ∂stdWienerInfinitePi by
      simp [Measure.real]]
    refine integral_mono (integrable_const _) ?_ fun ω ↦ ?_
    · have hrew : (fun ω ↦ -γ' * ((1 / 2 : ℝ) * 2 * (X u ω) ^ 2 + 0 * X u ω + 0) +
          (2 * X u ω + 0) * (A₁ * X u ω + A₂) +
          (1 / 2 : ℝ) * 2 * (σCtrl u (X u ω) ω * ϑ u ω) ^ 2) =
          fun ω ↦ (-γ' + 2 * A₁) * (X u ω) ^ 2 + (2 * A₂) * X u ω +
            (σCtrl u (X u ω) ω * ϑ u ω) ^ 2 := by ext ω; ring
      rw [hrew]; exact ((hu2.const_mul _).add (hu1.const_mul _)).add hub
    · have hA1_abs : 0 ≤ |A₁| + A₁ := by linarith [neg_le_abs A₁]
      have hsq : -γ' * ((1 / 2 : ℝ) * 2 * (X u ω) ^ 2 + 0 * X u ω + 0) +
          (2 * X u ω + 0) * (A₁ * X u ω + A₂) +
          (1 / 2 : ℝ) * 2 * (σCtrl u (X u ω) ω * ϑ u ω) ^ 2 - (-A₂ ^ 2) =
          2 * (|A₁| + A₁) * (X u ω) ^ 2 + (X u ω) ^ 2 + (X u ω + A₂) ^ 2 +
            (σCtrl u (X u ω) ω * ϑ u ω) ^ 2 := by
        dsimp only [γ']; ring
      nlinarith [sq_nonneg (X u ω), sq_nonneg (X u ω + A₂),
        sq_nonneg (σCtrl u (X u ω) ω * ϑ u ω)]
  have hx0 : (1 / 2 : ℝ) * 2 * x ^ 2 + 0 * x + 0 = x ^ 2 := by ring
  rw [hlhs, hx0] at hid
  have hIoc_le : ∫ u in Set.Ioc 0 s, Real.exp (-γ' * (u : ℝ)) ∂nnvolume ≤
      Real.exp (-γ') := by
    have hs1 : (s : ℝ) ≤ 1 := hs.2
    have hbd_int : ∫ u in Set.Ioc 0 s, Real.exp (-γ' * (u : ℝ)) ∂nnvolume ≤
        ∫ _ in Set.Ioc 0 s, Real.exp (-γ') ∂nnvolume := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun u hu ↦
        Real.exp_le_exp.mpr (by nlinarith [show (u : ℝ) ≤ 1 from le_trans hu.2 hs1])
      · exact ((Real.continuous_exp.comp (continuous_const.mul
          NNReal.continuous_coe)).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      · exact integrableOn_const (hs := by
          have hsub : Set.Ioc 0 s ⊆ Set.Icc 0 s := Set.Ioc_subset_Icc_self
          exact (isCompact_Icc.measure_lt_top.trans_le' (measure_mono hsub)).ne)
    have hm_le : (nnvolume (Set.Ioc 0 s)).toReal ≤ 1 := by
      rw [← Measure.restrict_apply_univ (Set.Ioc 0 s), ← timeMeasure_eq_nnvolume_restrict,
        timeMeasure_univ, ENNReal.coe_toReal]
      exact hs1
    have hc_eval : ∫ _ in Set.Ioc 0 s, Real.exp (-γ') ∂nnvolume =
        (nnvolume (Set.Ioc 0 s)).toReal * Real.exp (-γ') := by
      rw [setIntegral_const, Measure.real, smul_eq_mul]
    calc ∫ u in Set.Ioc 0 s, Real.exp (-γ' * (u : ℝ)) ∂nnvolume
        ≤ (nnvolume (Set.Ioc 0 s)).toReal * Real.exp (-γ') := hbd_int.trans_eq hc_eval
      _ ≤ 1 * Real.exp (-γ') := mul_le_mul_of_nonneg_right hm_le (Real.exp_pos _).le
      _ = Real.exp (-γ') := one_mul _
  have hrhs_ge : -A₂ ^ 2 * Real.exp (-γ') ≤
      ∫ u in Set.Ioc 0 s, Real.exp (-γ' * (u : ℝ)) * (-A₂ ^ 2) ∂nnvolume := by
    have hsplit : ∫ u in Set.Ioc 0 s, Real.exp (-γ' * (u : ℝ)) * (-A₂ ^ 2) ∂nnvolume =
        (-A₂ ^ 2) * ∫ u in Set.Ioc 0 s, Real.exp (-γ' * (u : ℝ)) ∂nnvolume := by
      simp_rw [mul_comm _ (-A₂ ^ 2)]
      exact integral_const_mul _ _
    rw [hsplit]
    have := mul_le_mul_of_nonpos_left hIoc_le (neg_nonpos.mpr (sq_nonneg A₂))
    linarith
  have hexp_s_le : Real.exp (-γ' * (s : ℝ)) ≤ Real.exp (-γ') := by
    have hs1 : (s : ℝ) ≤ 1 := hs.2
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hint_nn : 0 ≤ ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi := integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb : x ^ 2 - A₂ ^ 2 * Real.exp (-γ') ≤
      Real.exp (-γ') * ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi := by
    have hle1 : x ^ 2 - A₂ ^ 2 * Real.exp (-γ') ≤
        Real.exp (-γ' * (s : ℝ)) * ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi := by
      linarith [hid, hlow_int, hrhs_ge]
    exact hle1.trans (mul_le_mul_of_nonneg_right hexp_s_le hint_nn)
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos γ').le
  have hexp_mul1 : Real.exp γ' * (x ^ 2 - A₂ ^ 2 * Real.exp (-γ')) =
      Real.exp γ' * x ^ 2 - A₂ ^ 2 := by
    have hinv : Real.exp γ' * Real.exp (-γ') = 1 := by rw [← Real.exp_add]; simp
    rw [mul_sub, ← mul_assoc, mul_comm (Real.exp γ') (A₂ ^ 2), mul_assoc, hinv, mul_one]
  have hexp_mul2 : Real.exp γ' * (Real.exp (-γ') * ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi) =
      ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [hexp_mul1, hexp_mul2] at hmul
  exact hmul

/-- Lower-bound witness for `ρ ≤ 2 * A₁ + σHigh ^ 2 * B₁ ^ 2`: there exists `x : ℝ` such that
every strong affine $G$-SDE solution dominated from below in diffusion satisfies `1 ≤ e^{-ρ T}
E[(X_T)^2]` for all `T ≥ 0`. -/
theorem one_le_exp_neg_mul_integral_sq_of_le_dom {ρ σHigh A₁ A₂ B₁ B₂ : ℝ}
    (hρ : 0 < ρ) (hle : ρ ≤ 2 * A₁ + σHigh ^ 2 * B₁ ^ 2) :
    ∃ x : ℝ, ∀ {σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ},
      IsStrongGSDESolution (constVolatility σHigh) x (fun _ y _ ↦ A₁ * y + A₂) σCtrl X →
      (∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        (B₁ * y + B₂) ^ 2 * σHigh ^ 2 ≤ (σCtrl s y ω * σHigh) ^ 2) →
      ∀ T : ℝ≥0, 1 ≤ Real.exp (-ρ * (T : ℝ)) * ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi := by
  let γ := 2 * A₁ + σHigh ^ 2 * B₁ ^ 2
  let μ := max A₁ (ρ / 4)
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) (le_max_right A₁ (ρ / 4))
  have hAμ : A₁ ≤ μ := le_max_left A₁ (ρ / 4)
  have hγμ : ρ / 4 ≤ γ - μ := by
    dsimp only [μ, γ]
    rcases le_total A₁ (ρ / 4) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]
      have hB : 0 ≤ σHigh ^ 2 * B₁ ^ 2 := mul_nonneg (sq_nonneg σHigh) (sq_nonneg B₁)
      linarith
  have hγμ_pos : 0 < γ - μ := lt_of_lt_of_le (by positivity) hγμ
  let δ := 2 * A₂ + 2 * σHigh ^ 2 * B₁ * B₂
  let κ₁ := |δ| / (γ - μ)
  let κ₀ := |δ| * (|A₂| / μ) / (γ - μ)
  refine ⟨κ₁ + κ₀ + 2, fun {σCtrl X} hX hσ T ↦ ?_⟩
  let x := κ₁ + κ₀ + 2
  have hid := hX.integral_exp_neg_mul_quad_eq γ 2 0 0 T
  dsimp only at hid
  have hlhs : ∫ ω, Real.exp (-γ * (T : ℝ)) * ((1 / 2 : ℝ) * 2 * (X T ω) ^ 2 + 0 * X T ω + 0)
      ∂stdWienerInfinitePi = Real.exp (-γ * (T : ℝ)) * ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi := by
    have heq : (fun ω ↦ Real.exp (-γ * (T : ℝ)) *
        ((1 / 2 : ℝ) * 2 * (X T ω) ^ 2 + 0 * X T ω + 0)) =
        fun ω ↦ Real.exp (-γ * (T : ℝ)) * (X T ω) ^ 2 := by ext ω; ring
    rw [heq, integral_const_mul]
  have hx0 : (1 / 2 : ℝ) * 2 * x ^ 2 + 0 * x + 0 = x ^ 2 := by ring
  rw [hlhs, hx0] at hid
  have hX_tm := hX.brownianIntegrable.memLp_timeMeasure T
  have hE_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) *
      (δ * ∫ ω, X s ω ∂stdWienerInfinitePi)) (timeMeasure T) := by
    have hX1 : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ X p.1 p.2)
        ((timeMeasure T).prod stdWienerInfinitePi) := hX_tm.integrable one_le_two
    have hX1_exp : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        (δ * Real.exp (-γ * (p.1 : ℝ))) * X p.1 p.2)
        ((timeMeasure T).prod stdWienerInfinitePi) := by
      have hm : AEStronglyMeasurable (fun p : ℝ≥0 × SingleWienerSpace ↦
          δ * Real.exp (-γ * (p.1 : ℝ))) ((timeMeasure T).prod stdWienerInfinitePi) :=
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))))
          |>.aestronglyMeasurable
      have hbd : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂((timeMeasure T).prod stdWienerInfinitePi),
          ‖δ * Real.exp (-γ * (p.1 : ℝ))‖ ≤ |δ| * Real.exp (|γ| * (T : ℝ)) := by
        have htm : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
        filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually htm] with p hp
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg δ)
        calc -γ * (p.1 : ℝ) ≤ |γ| * (p.1 : ℝ) :=
              mul_le_mul_of_nonneg_right (neg_le_abs γ) p.1.2
          _ ≤ |γ| * (T : ℝ) := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp) (abs_nonneg γ)
      exact hX1.bdd_mul hm hbd
    refine hX1_exp.integral_prod_left.congr (.of_forall fun s ↦ ?_)
    dsimp only; rw [integral_const_mul]; ring
  have hG_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) *
      ∫ ω, (-γ * ((1 / 2 : ℝ) * 2 * (X s ω) ^ 2 + 0 * X s ω + 0) +
        (2 * X s ω + 0) * (A₁ * X s ω + A₂) +
        (1 / 2 : ℝ) * 2 * (σCtrl s (X s ω) ω * constVolatility σHigh s ω) ^ 2)
        ∂stdWienerInfinitePi) (timeMeasure T) := by
    have hsq := hX_tm.integrable_sq
    have hx1 := hX_tm.integrable one_le_two
    have hbb :=
      ((hX.isMultiItoProcess.brownianIntegrable_diff ()).memLp_timeMeasure T).integrable_sq
    let F : ℝ≥0 × SingleWienerSpace → ℝ := fun p ↦ Real.exp (-γ * (p.1 : ℝ)) *
      (-γ * (X p.1 p.2) ^ 2 + (2 * X p.1 p.2) * (A₁ * X p.1 p.2 + A₂) +
        (σCtrl p.1 (X p.1 p.2) p.2 * constVolatility σHigh p.1 p.2) ^ 2)
    have hF_base : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        (-γ + 2 * A₁) * (X p.1 p.2) ^ 2 + (2 * A₂) * X p.1 p.2 +
          (σCtrl p.1 (X p.1 p.2) p.2 * constVolatility σHigh p.1 p.2) ^ 2)
        ((timeMeasure T).prod stdWienerInfinitePi) :=
      ((hsq.const_mul (-γ + 2 * A₁)).add (hx1.const_mul (2 * A₂))).add hbb
    have hF_eq : F = fun p ↦ Real.exp (-γ * (p.1 : ℝ)) *
        ((-γ + 2 * A₁) * (X p.1 p.2) ^ 2 + (2 * A₂) * X p.1 p.2 +
          (σCtrl p.1 (X p.1 p.2) p.2 * constVolatility σHigh p.1 p.2) ^ 2) := by
      ext p; dsimp only [F]; ring
    have hm : AEStronglyMeasurable (fun p : ℝ≥0 × SingleWienerSpace ↦
        Real.exp (-γ * (p.1 : ℝ))) ((timeMeasure T).prod stdWienerInfinitePi) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst))).aestronglyMeasurable
    have hbd : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂((timeMeasure T).prod stdWienerInfinitePi),
        ‖Real.exp (-γ * (p.1 : ℝ))‖ ≤ Real.exp (|γ| * (T : ℝ)) := by
      have htm : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
        rw [timeMeasure_eq_nnvolume_restrict]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
      filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually htm] with p hp
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_right (neg_le_abs γ) p.1.2)
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp) (abs_nonneg γ)))
    have hF_int : Integrable F ((timeMeasure T).prod stdWienerInfinitePi) := by
      rw [hF_eq]; exact hF_base.bdd_mul hm hbd
    refine hF_int.integral_prod_left.congr (.of_forall fun s ↦ ?_)
    dsimp only [F]; rw [integral_const_mul]
    congr 1; congr 1 with ω; ring
  have hmono_int : ∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) *
        (δ * ∫ ω, X s ω ∂stdWienerInfinitePi) ∂nnvolume ≤
      ∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) *
        ∫ ω, (-γ * ((1 / 2 : ℝ) * 2 * (X s ω) ^ 2 + 0 * X s ω + 0) +
          (2 * X s ω + 0) * (A₁ * X s ω + A₂) +
          (1 / 2 : ℝ) * 2 * (σCtrl s (X s ω) ω * constVolatility σHigh s ω) ^ 2)
          ∂stdWienerInfinitePi ∂nnvolume := by
    rw [← timeMeasure_eq_nnvolume_restrict]
    refine integral_mono_ae hE_int hG_int ?_
    have hX_tm_sq := hX_tm.integrable_sq.prod_right_ae
    have hX_tm_1 := (hX_tm.integrable one_le_two).prod_right_ae
    have hbb_m := (hX.isMultiItoProcess.brownianIntegrable_diff ()).memLp_timeMeasure T
    have hbb_tm := hbb_m.integrable_sq.prod_right_ae
    filter_upwards [hX_tm_sq, hX_tm_1, hbb_tm] with s hs2 hs1 hsb
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← integral_const_mul]
    refine integral_mono (hs1.const_mul δ) ?_ fun ω ↦ ?_
    · have hrew : (fun ω ↦ -γ * ((1 / 2 : ℝ) * 2 * (X s ω) ^ 2 + 0 * X s ω + 0) +
          (2 * X s ω + 0) * (A₁ * X s ω + A₂) +
          (1 / 2 : ℝ) * 2 * (σCtrl s (X s ω) ω * constVolatility σHigh s ω) ^ 2) =
          fun ω ↦ (-γ + 2 * A₁) * (X s ω) ^ 2 + (2 * A₂) * X s ω +
            (σCtrl s (X s ω) ω * constVolatility σHigh s ω) ^ 2 := by ext ω; ring
      rw [hrew]; exact ((hs2.const_mul _).add (hs1.const_mul _)).add hsb
    · rw [constVolatility_apply]
      have hσ_pt := hσ s (X s ω) ω
      have hrew : -γ * ((1 / 2 : ℝ) * 2 * (X s ω) ^ 2 + 0 * X s ω + 0) +
          (2 * X s ω + 0) * (A₁ * X s ω + A₂) +
          (1 / 2 : ℝ) * 2 * (σCtrl s (X s ω) ω * σHigh) ^ 2 - δ * X s ω =
          ((σCtrl s (X s ω) ω * σHigh) ^ 2 - (B₁ * X s ω + B₂) ^ 2 * σHigh ^ 2) +
            σHigh ^ 2 * B₂ ^ 2 := by
        dsimp only [γ, δ]; ring
      nlinarith [mul_nonneg (sq_nonneg σHigh) (sq_nonneg B₂)]
  have htail_bd : |∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) *
      (δ * ∫ ω, X s ω ∂stdWienerInfinitePi) ∂nnvolume| ≤ κ₁ * |x| + κ₀ := by
    have hE_nn : Integrable (fun s : ℝ≥0 ↦ (|δ| * (|x| + |A₂| / μ)) *
        Real.exp (-(γ - μ) * (s : ℝ))) nnvolume :=
      (integrable_exp_neg_mul_nnvolume hγμ_pos).const_mul _
    have hE_nn_tm : Integrable (fun s : ℝ≥0 ↦ (|δ| * (|x| + |A₂| / μ)) *
        Real.exp (-(γ - μ) * (s : ℝ))) (timeMeasure T) := by
      rw [timeMeasure_eq_nnvolume_restrict]; exact hE_nn.integrableOn
    calc |∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) *
          (δ * ∫ ω, X s ω ∂stdWienerInfinitePi) ∂nnvolume|
        ≤ ∫ s in Set.Ioc 0 T, |Real.exp (-γ * (s : ℝ)) *
            (δ * ∫ ω, X s ω ∂stdWienerInfinitePi)| ∂nnvolume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioc 0 T, (|δ| * (|x| + |A₂| / μ)) *
            Real.exp (-(γ - μ) * (s : ℝ)) ∂nnvolume := by
          rw [← timeMeasure_eq_nnvolume_restrict]
          refine integral_mono hE_int.abs hE_nn_tm fun s ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          have hax := abs_integral_affine_sol_le hX hμ_pos hAμ s
          have hexp_eq : Real.exp (-γ * (s : ℝ)) * Real.exp (μ * (s : ℝ)) =
              Real.exp (-(γ - μ) * (s : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-γ * (s : ℝ)) * (|δ| * |∫ ω, X s ω ∂stdWienerInfinitePi|)
              ≤ Real.exp (-γ * (s : ℝ)) *
                  (|δ| * (Real.exp (μ * (s : ℝ)) * (|x| + |A₂| / μ))) := by
                gcongr
            _ = (|δ| * (|x| + |A₂| / μ)) * Real.exp (-(γ - μ) * (s : ℝ)) := by
                rw [← hexp_eq]; ring
      _ ≤ ∫ s : ℝ≥0, (|δ| * (|x| + |A₂| / μ)) * Real.exp (-(γ - μ) * (s : ℝ)) ∂nnvolume :=
          setIntegral_le_integral hE_nn (.of_forall fun s ↦
            mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (Real.exp_pos _).le)
      _ = (|δ| * (|x| + |A₂| / μ)) / (γ - μ) := by
          rw [integral_const_mul, integral_exp_neg_mul_nnvolume hγμ_pos]; ring
      _ = κ₁ * |x| + κ₀ := by dsimp only [κ₁, κ₀]; ring
  have h1_le_γ : 1 ≤ Real.exp (-γ * (T : ℝ)) * ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi := by
    have hx_pos : 0 ≤ x := by dsimp only [x, κ₁, κ₀]; positivity
    have hx_abs : |x| = x := abs_of_nonneg hx_pos
    have hlow : -(κ₁ * x + κ₀) ≤ ∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) *
        (δ * ∫ ω, X s ω ∂stdWienerInfinitePi) ∂nnvolume := by
      simpa only [hx_abs] using (abs_le.mp htail_bd).1
    have hquad_ge : x ^ 2 - (κ₁ * x + κ₀) ≥ 1 := by
      have hx2 : x ^ 2 - (κ₁ * x + κ₀) = (κ₁ + κ₀ + 2) * (κ₀ + 2) - κ₀ := by
        dsimp only [x]; ring
      nlinarith [show (0 : ℝ) ≤ κ₁ by dsimp only [κ₁]; positivity,
        show (0 : ℝ) ≤ κ₀ by dsimp only [κ₀]; positivity]
    linarith [hid, hmono_int, hlow, hquad_ge]
  have hexp_mono : Real.exp (-γ * (T : ℝ)) ≤ Real.exp (-ρ * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) T.coe_nonneg)
  have hint_nn : 0 ≤ ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi := integral_nonneg fun _ ↦ sq_nonneg _
  exact h1_le_γ.trans (mul_le_mul_of_nonneg_right hexp_mono hint_nn)

/-- Refutation of discounted `L²` integrability from a uniform positive lower bound `c ≤ e^{-ρ T}
E[(X_T)^2]` on `[T₀, ∞)`. -/
theorem not_integrable_of_const_le_exp_neg_mul_sq_Ici {ρ c : ℝ} (hc : 0 < c) (T₀ : ℕ)
    {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (h1 : ∀ T : ℝ≥0, (T₀ : ℝ≥0) < T →
      c ≤ Real.exp (-ρ * (T : ℝ)) * ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi) :
    ¬ Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        Real.exp (-ρ * (p.1 : ℝ)) * (X p.1 p.2) ^ 2)
      (nnvolume.prod stdWienerInfinitePi) := by
  intro hint
  have := sigmaFinite_nnvolume_cls
  have hint_t : Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) *
      ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi) nnvolume := by
    refine hint.integral_prod_left.congr (.of_forall fun s ↦ ?_)
    dsimp only; rw [integral_const_mul]
  let Ival := ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
    ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi ∂nnvolume
  let K : ℕ := Nat.floor (Ival / c) + 2
  have hge : c * (K : ℝ) ≤ ∫ s in Set.Ioc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0),
      Real.exp (-ρ * (s : ℝ)) * ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi ∂nnvolume := by
    have hconst : ∫ _ in Set.Ioc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0), c ∂nnvolume = c * (K : ℝ) := by
      have him : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0) =
          Set.Ioc (T₀ : ℝ) ((T₀ + K : ℕ) : ℝ) := by
        ext r; constructor
        · rintro ⟨s, hs, rfl⟩; exact ⟨hs.1, hs.2⟩
        · rintro ⟨hr0, hrN⟩
          exact ⟨⟨r, le_trans (Nat.cast_nonneg T₀) hr0.le⟩, ⟨hr0, hrN⟩, rfl⟩
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (T₀ : ℝ) ((T₀ + K : ℕ) : ℝ) =
          Set.Ioc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0) := by
        ext s; constructor <;> rintro ⟨h1, h2⟩ <;>
          exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hcoe : ∫ _ in Set.Ioc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0), c ∂nnvolume =
          ∫ _ in Set.Ioc (T₀ : ℝ) ((T₀ + K : ℕ) : ℝ), c := by
        rw [← hpre, ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
          (fun _ : ℝ ↦ c) (Set.Ioc (T₀ : ℝ) ((T₀ + K : ℕ) : ℝ)), map_coe_nnvolume,
          Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (T₀ : ℝ) ((T₀ + K : ℕ) : ℝ)) ↦
            (Nat.cast_nonneg T₀).trans hr.1.le]
      have hsub : ((T₀ + K : ℕ) : ℝ) - (T₀ : ℝ) = (K : ℝ) := by push_cast; ring
      rw [hcoe, setIntegral_const, smul_eq_mul, mul_comm, Measure.real, Real.volume_Ioc, hsub,
        ENNReal.toReal_ofReal (Nat.cast_nonneg K)]
    calc c * (K : ℝ) = ∫ _ in Set.Ioc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0), c ∂nnvolume := hconst.symm
      _ ≤ ∫ s in Set.Ioc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0), Real.exp (-ρ * (s : ℝ)) *
            ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi ∂nnvolume :=
          setIntegral_mono_on (integrableOn_const (hs := by
            have heq : Set.Ioc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0) ⊆
                Set.Icc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0) := Set.Ioc_subset_Icc_self
            exact (isCompact_Icc.measure_lt_top.trans_le' (measure_mono heq)).ne))
            hint_t.integrableOn measurableSet_Ioc fun s hs ↦ h1 s hs.1
  have hle : ∫ s in Set.Ioc (T₀ : ℝ≥0) ((T₀ + K : ℕ) : ℝ≥0), Real.exp (-ρ * (s : ℝ)) *
        ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi ∂nnvolume ≤ Ival :=
    setIntegral_le_integral hint_t (.of_forall fun s ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))
  have hlt : Ival < c * (K : ℝ) := by
    have hn : Ival / c < ↑(Nat.floor (Ival / c)) + 1 := Nat.lt_floor_add_one _
    have hK_gt : Ival / c < (K : ℝ) := by dsimp only [K]; push_cast; linarith
    exact (div_lt_iff₀' hc).mp hK_gt
  linarith

/-- Refutation of `TransversalityCondition` from a uniform positive lower bound `c ≤ e^{-ρ T}
E[(X_T(constVolatility σHigh))^2]` on `(T₀, ∞)`. -/
theorem not_transversality_of_const_le_on_Ici {σLow σHigh ρ c : ℝ}
    (hσ : σLow ≤ σHigh) (hc : 0 < c) (T₀ : ℝ≥0)
    {X : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (h1 : ∀ T : ℝ≥0, T₀ < T → c ≤ Real.exp (-ρ * (T : ℝ)) *
      ∫ ω, (X (constVolatility σHigh) T ω) ^ 2 ∂stdWienerInfinitePi) :
    ¬ TransversalityCondition σLow σHigh ρ X := by
  intro htrans
  have hϑ₀ : IsAdmissibleVolatility σLow σHigh (constVolatility σHigh) :=
    isAdmissibleVolatility_const ⟨hσ, le_rfl⟩
  obtain ⟨T, hT, hlim⟩ := htrans.exists_seq_tendsto_zero hϑ₀
  have hev : ∀ᶠ n in atTop, T₀ < T n := hT.eventually (eventually_gt_atTop T₀)
  have hgec : c ≤ 0 := ge_of_tendsto hlim (hev.mono fun n hn ↦ h1 (T n) hn)
  linarith

end AffineMomentBounds

/-! ### 2. Global-over-`x` Lemma 1 -/

section GlobalLemma1

/-- Global-over-`x` Lemma 1 equivalence (`document.tex`, lines 763–766): for `0 ≤ σLow ≤ σHigh`,
`0 < ρ`, `0 < K`, `0 < lam`, and `α₂ ≤ 0`, closed-loop discount dominance
`2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ` is equivalent to global transversality `(i)` and global discounted
`L²` integrability `(ii)` for both the exploratory optimal state `X*` and non-exploratory optimal
state `x*`. -/
theorem lemma1_global_iff {σLow σHigh ρ K lam α₂ : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    (hα₂ : α₂ ≤ 0) (A F C D I Q α₁ : ℝ) :
    let X := fun x : ℝ ↦
      exploratoryState A F C D x (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x)
    let xSt := fun x : ℝ ↦
      nonExploratoryState A F C D x (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x)
    let hdom := 2 * closedLoopA1 A F C D I K σHigh α₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ
    let transX := ∀ x : ℝ, TransversalityCondition σLow σHigh ρ (X x)
    let transx := ∀ x : ℝ, TransversalityCondition σLow σHigh ρ (xSt x)
    let intX := ∀ x : ℝ,
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
            Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2)
          (nnvolume.prod stdWienerInfinitePi)) ∧
      IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
        ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X x ϑ s ω) ^ 2 ∂nnvolume)
    let intx := ∀ x : ℝ,
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
            Real.exp (-ρ * (p.1 : ℝ)) * (xSt x ϑ p.1 p.2) ^ 2)
          (nnvolume.prod stdWienerInfinitePi)) ∧
      IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
        ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (xSt x ϑ s ω) ^ 2 ∂nnvolume)
    (hdom ↔ transX) ∧ (hdom ↔ transx) ∧ (hdom ↔ intX) ∧ (hdom ↔ intx) := by
  dsimp only
  let A₁ := closedLoopA1 A F C D I K σHigh α₂
  let A₂ := closedLoopA2 F D Q K σHigh α₂ α₁
  let B₁ := closedLoopB1 F C D I K σHigh α₂
  let B₂ := closedLoopB2 F D Q K σHigh α₂ α₁
  let C₁ := closedLoopC1 lam K D σHigh α₂
  have hC₁_nn : 0 ≤ C₁ := by
    dsimp only [C₁]; rw [closedLoopC1_eq_sq_mul_lqOptimalPolicyVar]
    exact mul_nonneg (sq_nonneg D) (lqOptimalPolicyVar_pos hlam hK D σHigh hα₂).le
  have hX_prop (x : ℝ) (hdom : 2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ) :
      TransversalityCondition σLow σHigh ρ
          (exploratoryState A F C D x
            (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x)) ∧
        (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
          Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
              (exploratoryState A F C D x
                (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x) ϑ p.1 p.2) ^ 2)
            (nnvolume.prod stdWienerInfinitePi)) ∧
        IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          (exploratoryState A F C D x
            (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x) ϑ s ω) ^ 2 ∂nnvolume) := by
    let Xopt := optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x
    let θopt := optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x
    have hXopt_sol (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :=
      isStrongGSDESolution_optimalExploratoryState hϑ A F C D I Q K lam α₂ α₁ x
    have hcoeff (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (y : ℝ)
        (_ : SingleWienerSpace) :
        2 * y * (A₁ * y + A₂) + (Real.sqrt ((B₁ * y + B₂) ^ 2 + max 0 C₁)) ^ 2 * σHigh ^ 2 ≤
          2 * y * (A₁ * y + A₂) + ((B₁ * y + B₂) ^ 2 + C₁) * σHigh ^ 2 := by
      rw [max_eq_right hC₁_nn, Real.sq_sqrt (by positivity)]
    obtain ⟨htr, hint, hsi, -⟩ := affine_sq_dom_integrable h₀ hσ hρ hdom hXopt_sol hcoeff
    have hind (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        exploratoryState A F C D x θopt ϑ ≡ᵐ[stdWienerInfinitePi] Xopt ϑ :=
      exploratoryState_optimal_indist A F C D I Q hK hlam hϑ hα₂ α₁ x
    have hae_prod (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        (fun p : ℝ≥0 × SingleWienerSpace ↦
            Real.exp (-ρ * (p.1 : ℝ)) * (exploratoryState A F C D x θopt ϑ p.1 p.2) ^ 2)
          =ᵐ[nnvolume.prod stdWienerInfinitePi]
          fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2 := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hind ϑ hϑ)]
        with p hp
      rw [hp p.1]
    have hae_int (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
            (exploratoryState A F C D x θopt ϑ s ω) ^ 2 ∂nnvolume)
          =ᵐ[stdWienerInfinitePi]
          fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (Xopt ϑ s ω) ^ 2 ∂nnvolume := by
      filter_upwards [hind ϑ hϑ] with ω hω
      congr 1 with s; rw [hω s]
    have hsi' : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        (exploratoryState A F C D x θopt ϑ s ω) ^ 2 ∂nnvolume) := by
      obtain ⟨h1, ⟨a, ha⟩, ⟨b, hb⟩⟩ := isScenarioIntegrable_iff.mp hsi
      refine isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦ (h1 ϑ hϑ).congr (hae_int ϑ hϑ).symm,
        ⟨a, ?_⟩, ⟨b, ?_⟩⟩
      · rintro _ ⟨ϑ, hϑ, rfl⟩
        simpa only [integral_congr_ae (hae_int ϑ hϑ)] using ha ⟨ϑ, hϑ, rfl⟩
      · rintro _ ⟨ϑ, hϑ, rfl⟩
        simpa only [integral_congr_ae (hae_int ϑ hϑ)] using hb ⟨ϑ, hϑ, rfl⟩
    exact ⟨transversalityCondition_congr_indist hind htr,
      fun ϑ hϑ ↦ (hint ϑ hϑ).congr (hae_prod ϑ hϑ).symm, hsi'⟩
  have hx_prop (x : ℝ) (hdom : 2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ) :
      TransversalityCondition σLow σHigh ρ
          (nonExploratoryState A F C D x
            (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x)) ∧
        (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
          Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
              (nonExploratoryState A F C D x
                (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x) ϑ p.1 p.2) ^ 2)
            (nnvolume.prod stdWienerInfinitePi)) ∧
        IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          (nonExploratoryState A F C D x
            (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x) ϑ s ω) ^ 2 ∂nnvolume) := by
    let xopt := optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x
    let uopt := optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x
    have hxopt_sol (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :=
      isStrongGSDESolution_optimalNonExploratoryState hϑ A F C D I Q K α₂ α₁ x
    have hcoeff (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (y : ℝ)
        (_ : SingleWienerSpace) :
        2 * y * (A₁ * y + A₂) + (B₁ * y + B₂) ^ 2 * σHigh ^ 2 ≤
          2 * y * (A₁ * y + A₂) + ((B₁ * y + B₂) ^ 2 + 0) * σHigh ^ 2 := by rw [add_zero]
    obtain ⟨htr, hint, hsi, -⟩ := affine_sq_dom_integrable h₀ hσ hρ hdom hxopt_sol hcoeff
    have hind (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        nonExploratoryState A F C D x uopt ϑ ≡ᵐ[stdWienerInfinitePi] xopt ϑ :=
      nonExploratoryState_optimal_indist A F C D I Q K hϑ α₂ α₁ x
    have hae_prod (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        (fun p : ℝ≥0 × SingleWienerSpace ↦
            Real.exp (-ρ * (p.1 : ℝ)) * (nonExploratoryState A F C D x uopt ϑ p.1 p.2) ^ 2)
          =ᵐ[nnvolume.prod stdWienerInfinitePi]
          fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) * (xopt ϑ p.1 p.2) ^ 2 := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hind ϑ hϑ)]
        with p hp
      rw [hp p.1]
    have hae_int (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
            (nonExploratoryState A F C D x uopt ϑ s ω) ^ 2 ∂nnvolume)
          =ᵐ[stdWienerInfinitePi]
          fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (xopt ϑ s ω) ^ 2 ∂nnvolume := by
      filter_upwards [hind ϑ hϑ] with ω hω
      congr 1 with s; rw [hω s]
    have hsi' : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        (nonExploratoryState A F C D x uopt ϑ s ω) ^ 2 ∂nnvolume) := by
      obtain ⟨h1, ⟨a, ha⟩, ⟨b, hb⟩⟩ := isScenarioIntegrable_iff.mp hsi
      refine isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦ (h1 ϑ hϑ).congr (hae_int ϑ hϑ).symm,
        ⟨a, ?_⟩, ⟨b, ?_⟩⟩
      · rintro _ ⟨ϑ, hϑ, rfl⟩
        simpa only [integral_congr_ae (hae_int ϑ hϑ)] using ha ⟨ϑ, hϑ, rfl⟩
      · rintro _ ⟨ϑ, hϑ, rfl⟩
        simpa only [integral_congr_ae (hae_int ϑ hϑ)] using hb ⟨ϑ, hϑ, rfl⟩
    exact ⟨transversalityCondition_congr_indist hind htr,
      fun ϑ hϑ ↦ (hint ϑ hϑ).congr (hae_prod ϑ hϑ).symm, hsi'⟩
  have hϑ₀ : IsAdmissibleVolatility σLow σHigh (constVolatility σHigh) :=
    isAdmissibleVolatility_const ⟨hσ, le_rfl⟩
  have hnot_dom_X (hle : ρ ≤ 2 * A₁ + σHigh ^ 2 * B₁ ^ 2) :
      ∃ x : ℝ, ∀ T : ℝ≥0, 1 ≤ Real.exp (-ρ * (T : ℝ)) *
        ∫ ω, (exploratoryState A F C D x
          (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x)
          (constVolatility σHigh) T ω) ^ 2 ∂stdWienerInfinitePi := by
    obtain ⟨x, hx⟩ := one_le_exp_neg_mul_integral_sq_of_le_dom hρ hle
    refine ⟨x, fun T ↦ ?_⟩
    have hsol := isStrongGSDESolution_optimalExploratoryState hϑ₀ A F C D I Q K lam α₂ α₁ x
    have hind := exploratoryState_optimal_indist A F C D I Q hK hlam hϑ₀ hα₂ α₁ x
    have hlow : ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        (B₁ * y + B₂) ^ 2 * σHigh ^ 2 ≤
          (Real.sqrt ((B₁ * y + B₂) ^ 2 + max 0 C₁) * σHigh) ^ 2 := fun s y ω ↦ by
      rw [mul_pow, Real.sq_sqrt (by positivity), max_eq_right hC₁_nn]
      nlinarith [sq_nonneg σHigh]
    have hbd := hx hsol hlow T
    have heq : ∫ ω, (exploratoryState A F C D x
          (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x)
          (constVolatility σHigh) T ω) ^ 2 ∂stdWienerInfinitePi =
        ∫ ω, (optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x
          (constVolatility σHigh) T ω) ^ 2 ∂stdWienerInfinitePi :=
      integral_congr_ae (hind.mono fun ω hω ↦ by dsimp only; rw [hω T])
    rwa [heq]
  have hnot_dom_x (hle : ρ ≤ 2 * A₁ + σHigh ^ 2 * B₁ ^ 2) :
      ∃ x : ℝ, ∀ T : ℝ≥0, 1 ≤ Real.exp (-ρ * (T : ℝ)) *
        ∫ ω, (nonExploratoryState A F C D x
          (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x)
          (constVolatility σHigh) T ω) ^ 2 ∂stdWienerInfinitePi := by
    obtain ⟨x, hx⟩ := one_le_exp_neg_mul_integral_sq_of_le_dom hρ hle
    refine ⟨x, fun T ↦ ?_⟩
    have hsol := isStrongGSDESolution_optimalNonExploratoryState hϑ₀ A F C D I Q K α₂ α₁ x
    have hind := nonExploratoryState_optimal_indist A F C D I Q K hϑ₀ α₂ α₁ x
    have hlow : ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        (B₁ * y + B₂) ^ 2 * σHigh ^ 2 ≤ ((B₁ * y + B₂) * σHigh) ^ 2 := fun _ y _ ↦
      (mul_pow (B₁ * y + B₂) σHigh 2).symm.le
    have hbd := hx hsol hlow T
    have heq : ∫ ω, (nonExploratoryState A F C D x
          (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x)
          (constVolatility σHigh) T ω) ^ 2 ∂stdWienerInfinitePi =
        ∫ ω, (optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x
          (constVolatility σHigh) T ω) ^ 2 ∂stdWienerInfinitePi :=
      integral_congr_ae (hind.mono fun ω hω ↦ by dsimp only; rw [hω T])
    rwa [heq]
  refine ⟨⟨fun h x ↦ (hX_prop x h).1, fun h ↦ by_contra fun hn ↦ ?_⟩,
      ⟨fun h x ↦ (hx_prop x h).1, fun h ↦ by_contra fun hn ↦ ?_⟩,
      ⟨fun h x ↦ (hX_prop x h).2, fun h ↦ by_contra fun hn ↦ ?_⟩,
      ⟨fun h x ↦ (hx_prop x h).2, fun h ↦ by_contra fun hn ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hnot_dom_X (not_lt.mp hn)
    exact not_transversality_of_const_le_on_Ici hσ one_pos 0 (fun T _ ↦ hx T) (h x)
  · obtain ⟨x, hx⟩ := hnot_dom_x (not_lt.mp hn)
    exact not_transversality_of_const_le_on_Ici hσ one_pos 0 (fun T _ ↦ hx T) (h x)
  · obtain ⟨x, hx⟩ := hnot_dom_X (not_lt.mp hn)
    exact not_integrable_of_const_le_exp_neg_mul_sq_Ici one_pos 0 (fun T _ ↦ hx T)
      ((h x).1 (constVolatility σHigh) hϑ₀)
  · obtain ⟨x, hx⟩ := hnot_dom_x (not_lt.mp hn)
    exact not_integrable_of_const_le_exp_neg_mul_sq_Ici one_pos 0 (fun T _ ↦ hx T)
      ((h x).1 (constVolatility σHigh) hϑ₀)

/-- Global-over-`x` admissibility equivalence: closed-loop discount dominance
`2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ` holds iff `θ*(x) ∈ 𝒜(x)` for all `x`, iff `u*(x) ∈ 𝒜^{ne}(x)`
for all `x`. -/
theorem lemma1_global_admissible_iff {σLow σHigh ρ K lam α₂ : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    (hα₂ : α₂ ≤ 0) (A F C D M I P Q α₁ : ℝ) :
    (2 * closedLoopA1 A F C D I K σHigh α₂ +
        σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ ↔
      ∀ x : ℝ, IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x
        (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x)) ∧
    (2 * closedLoopA1 A F C D I K σHigh α₂ +
        σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ ↔
      ∀ x : ℝ, IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x
        (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x)) := by
  have hl := lemma1_global_iff h₀ hσ hρ hK hlam hα₂ A F C D I Q α₁
  refine ⟨⟨fun hdom x ↦ optimalExploratoryControl_admissible h₀ hσ hρ hK hlam hα₂ A F C D M I P
      Q α₁ x hdom, fun hadm ↦ hl.1.mpr fun x ↦ (isAdmissibleExploratoryLQControl_iff.mp
      (hadm x)).2.2.2.1⟩,
    ⟨fun hdom x ↦ optimalNonExploratoryControl_admissible h₀ hσ hρ A F C D M I K P Q α₂ α₁ x
      hdom, fun hadm ↦ hl.2.1.mpr fun x ↦ (isAdmissibleNonExploratoryLQControl_iff.mp
      (hadm x)).2.1⟩⟩

/-- Positive-definite corollary of Lemma 1: when `I ^ 2 / K < M` and `2 * A + C ^ 2 * σHigh ^ 2 <
ρ`, the unique stabilizing concave Riccati triple `(k₂, k₁, k₀)` yields global-in-`x`
transversality `(i)`, discounted `L²` integrability `(ii)`, and admissibility for both `X*` and
`x*`. -/
theorem lemma1_of_pos_def {σLow σHigh ρ K lam : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    {A F C D M I P Q : ℝ} (hMI : I ^ 2 / K < M) (hopen : 2 * A + C ^ 2 * σHigh ^ 2 < ρ) :
    ∃ k₂ k₁ : ℝ, k₂ < 0 ∧
      (∀ x : ℝ, TransversalityCondition σLow σHigh ρ
        (exploratoryState A F C D x
          (optimalExploratoryControl A F C D I Q K σHigh lam k₂ k₁ x))) ∧
      (∀ x : ℝ, TransversalityCondition σLow σHigh ρ
        (nonExploratoryState A F C D x
          (optimalNonExploratoryControl A F C D I Q K σHigh k₂ k₁ x))) ∧
      (∀ x : ℝ, IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x
        (optimalExploratoryControl A F C D I Q K σHigh lam k₂ k₁ x)) ∧
      (∀ x : ℝ, IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x
        (optimalNonExploratoryControl A F C D I Q K σHigh k₂ k₁ x)) := by
  obtain ⟨⟨k₂, k₁, _⟩, ⟨hroot, hdom⟩, -⟩ :=
    existsUnique_stabilizing_riccati_root A F C D M I hK P Q σHigh hρ lam hMI hopen
  have hk₂ : k₂ < 0 := (isExploratoryLQHJBRoot_iff.mp hroot).1
  have hl1 := lemma1_global_iff h₀ hσ hρ hK hlam hk₂.le A F C D I Q k₁
  have hl2 := lemma1_global_admissible_iff h₀ hσ hρ hK hlam hk₂.le A F C D M I P Q k₁
  exact ⟨k₂, k₁, hk₂, hl1.1.mp hdom, hl1.2.1.mp hdom, hl2.1.mp hdom, hl2.2.mp hdom⟩

end GlobalLemma1

end Papers.arxiv_2506_13207

end
end
