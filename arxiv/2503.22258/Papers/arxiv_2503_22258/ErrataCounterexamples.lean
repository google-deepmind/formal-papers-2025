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

public import Papers.arxiv_2503_22258.Witnesses

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Formalization-Note Counterexamples (`arXiv:2503.22258v3`)

Compiling Lean counterexamples on genuine Euclidean carriers corresponding to Entries #1–#4 in
`README.md#formalization-notes`:

* **Note #1 (Theorem 4.5, `main.tex:464–472`)**:
  `erratum1_flat_potential_no_invariant` (`F = G = 0` on `ℝ` without Gibbs integrability) and
  `erratum1_oversized_step_no_invariant` (`F x = ‖x‖ ^ 2 / 2`, `G = 0`, `t = 1`, `τ = 3 > 1`).
* **Note #2 (Theorem 4.15, `main.tex:681, 775, 785`)**:
  `erratum2_quantifier_order_counterexample`, `erratum2_quantifier_order_event_counterexample`
  (`F x = ‖x‖ ^ 2 / 2`, `G = 0`, `t = 1 / 2`, `x₀ = e₀` on `ℝ`, disproving a `τ`-independent `N`
  both in `tvDist` and eventwise), and `erratum2_gaussian_moment_and_log_order`
  (`∫ ‖z‖ ^ 2 dN(0, I_2) = 2 ≠ 1` and `(Real.log ε) ^ 2 * ε ^ 2 → 0`).
* **Note #3 (Remark 4.23, `main.tex:929–932`)**:
  `erratum3_remark422_exact_values` (`d = 1`, `tmax = 1`, evaluating $Z_1$, $K_{\mathrm{max}}$, and
  the TV Lipschitz constant).
* **Note #4 (Proposition 4.26, `main.tex:1132–1178`)**:
  `erratum4_non_differentiable_moreau_and_zero_score` (`G x = (‖x‖ ^ 2 - 1) ^ 2 / 4` on `ℝ`,
  `1`-weakly convex, `ConvexOutsideBall 2 G`, `IsSuperexponential G`, locally Lipschitz `∇G`,
  `t = 2 > 1`: `± p₀ ∈ proxSet G 2 0` and non-differentiability of `moreauEnv G 2` at `0` while
  `gradient (diffusionPotential G 2 T) 0 = 0` for all `T > 0`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Proximal & Characteristic-Function Helpers -/

section Helpers

private lemma proxSet_zero_eq_singleton {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    proxSet (0 : Euc(d) → ℝ) t x = {x} := by
  ext y
  rw [mem_proxSet_iff ht, isMinOn_univ_iff, mem_singleton_iff]
  constructor
  · intro hy
    have h0 := hy x
    simp only [Pi.zero_apply, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero] at h0
    by_contra hne
    have hpos : 0 < ‖x - y‖ ^ 2 / (2 * t) := by
      have : 0 < ‖x - y‖ := norm_sub_pos_iff.2 (Ne.symm hne)
      positivity
    linarith
  · rintro rfl z
    simp only [Pi.zero_apply, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero]
    positivity

private lemma moreauEnv_zero_eq {d : ℕ} {t : ℝ} (x : Euc(d)) :
    moreauEnv (0 : Euc(d) → ℝ) t x = 0 :=
  le_antisymm (moreauEnv_le_self (fun _ ↦ le_rfl) t x) (le_moreauEnv (fun _ ↦ le_rfl) t x)

private lemma charFun_norm_le_of_invariant_map {d : ℕ} {pi₀ : Measure (Euc(d))}
    [IsProbabilityMeasure pi₀] {c : ℝ} {κ : Kernel (Euc(d)) (Euc(d))} [IsMarkovKernel κ]
    (hinv : κ ∘ₘ pi₀ = pi₀)
    (hker : ∀ x : Euc(d), κ x = (stdGaussian (Euc(d))).map (fun z ↦ (-2 : ℝ) • x + c • z))
    (hc_pos : 0 < c) :
    ∀ ξ : Euc(d), ξ ≠ 0 → charFun pi₀ ξ = 0 := by
  have hstep : ∀ ξ : Euc(d),
      charFun pi₀ ξ = charFun pi₀ ((-2 : ℝ) • ξ) *
        charFun (stdGaussian (Euc(d))) (c • ξ) := fun ξ ↦ by
    have hcomp_eq : κ ∘ₘ pi₀ = (κ ∘ₖ Kernel.const Unit pi₀) () := Measure.comp_eq_comp_const_apply
    have hbd : ∀ y : Euc(d), ‖Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I)‖ = 1 := fun y ↦
      Complex.norm_exp_ofReal_mul_I ⟪y, ξ⟫
    have hcont_f : Continuous (fun y : Euc(d) ↦ Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I)) := by
      fun_prop
    have hint : Integrable (fun y : Euc(d) ↦ Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I))
        ((κ ∘ₖ Kernel.const Unit pi₀) ()) :=
      Integrable.of_bound hcont_f.aestronglyMeasurable 1 (.of_forall fun y ↦ (hbd y).le)
    calc charFun pi₀ ξ
          = ∫ y : Euc(d), Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) ∂(κ ∘ₘ pi₀) := by
          rw [hinv, charFun_apply]
      _ = ∫ x : Euc(d), (∫ y : Euc(d), Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) ∂(κ x)) ∂pi₀ := by
          rw [hcomp_eq]; simpa only [Kernel.const_apply] using Kernel.integral_comp hint
      _ = ∫ x : Euc(d),
            Complex.exp ((⟪(-2 : ℝ) • x, ξ⟫ : ℂ) * Complex.I) *
              charFun (stdGaussian (Euc(d))) (c • ξ) ∂pi₀ := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [hker x, integral_map (by fun_prop) (by fun_prop)]
          simp_rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add,
            integral_const_mul]
          congr 1
          rw [charFun_apply]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only
          rw [real_inner_smul_left, real_inner_smul_right]
      _ = (∫ x : Euc(d), Complex.exp ((⟪x, (-2 : ℝ) • ξ⟫ : ℂ) * Complex.I) ∂pi₀) *
            charFun (stdGaussian (Euc(d))) (c • ξ) := by
          rw [integral_mul_const]
          congr 1
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [real_inner_smul_left, real_inner_smul_right]
      _ = charFun pi₀ ((-2 : ℝ) • ξ) * charFun (stdGaussian (Euc(d))) (c • ξ) := by
          rw [← charFun_apply]
  have hS : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hcf_std : ∀ v : Euc(d),
      charFun (stdGaussian (Euc(d))) v = Complex.exp (-((‖v‖ ^ 2 / 2 : ℝ) : ℂ)) := fun v ↦ by
    rw [← multivariateGaussian_zero_one, charFun_multivariateGaussian hS, inner_zero_right]
    have hquad : dotProduct v.ofLp (Matrix.mulVec (1 : Matrix (Fin d) (Fin d) ℝ) v.ofLp) =
        ‖v‖ ^ 2 := by
      rw [Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    change Complex.exp (0 * Complex.I - ((dotProduct v.ofLp _ : ℝ) : ℂ) / 2) = _
    rw [hquad]; congr 1; push_cast; ring
  have hbound : ∀ (n : ℕ) (ξ : Euc(d)),
      ‖charFun pi₀ ξ‖ ≤ (Real.exp (-(c ^ 2 * ‖ξ‖ ^ 2 / 2))) ^ n := by
    intro n
    induction n with
    | zero => intro ξ; simpa using norm_charFun_le_one (μ := pi₀) ξ
    | succ n ih =>
      intro ξ
      rw [hstep ξ, norm_mul, hcf_std (c • ξ), ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      have hc_sq : ‖c • ξ‖ ^ 2 / 2 = c ^ 2 * ‖ξ‖ ^ 2 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le]; ring
      rw [hc_sq, pow_succ (Real.exp _) n]
      have h_next := ih ((-2 : ℝ) • ξ)
      have h4 : c ^ 2 * ‖(-2 : ℝ) • ξ‖ ^ 2 / 2 ≥ c ^ 2 * ‖ξ‖ ^ 2 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
        nlinarith [sq_nonneg c, sq_nonneg ‖ξ‖]
      have hpow_le : (Real.exp (-(c ^ 2 * ‖(-2 : ℝ) • ξ‖ ^ 2 / 2))) ^ n ≤
          (Real.exp (-(c ^ 2 * ‖ξ‖ ^ 2 / 2))) ^ n :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg h4)) n
      exact mul_le_mul (h_next.trans hpow_le) le_rfl (Real.exp_pos _).le (pow_nonneg
        (Real.exp_pos _).le _)
  intro ξ hξ
  have hlt1 : Real.exp (-(c ^ 2 * ‖ξ‖ ^ 2 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    exact neg_lt_zero.2 (by positivity)
  have htend : Tendsto (fun n : ℕ ↦ (Real.exp (-(c ^ 2 * ‖ξ‖ ^ 2 / 2))) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1
  have hzero_norm : ‖charFun pi₀ ξ‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hbound n ξ
  exact norm_eq_zero.1 (le_antisymm hzero_norm (norm_nonneg _))

private lemma standingPotential_half_norm_sq_euc1 :
    StandingPotential (fun x : Euc(1) ↦ ‖x‖ ^ 2 / 2) 0 := by
  refine ⟨fun _ ↦ by positivity, fun _ ↦ le_rfl, ?_⟩
  have hdom := (TauCeti.integrable_exp_neg_mul_norm (E := Euc(1)) volume one_pos).const_mul
    (Real.exp (1 / 2))
  have hmeas : AEStronglyMeasurable
      (fun x : Euc(1) ↦ Real.exp (-(‖x‖ ^ 2 / 2 + (0 : Euc(1) → ℝ) x))) volume := by
    have hcont : Continuous
        (fun x : Euc(1) ↦ Real.exp (-(‖x‖ ^ 2 / 2 + (0 : Euc(1) → ℝ) x))) := by
      change Continuous (fun x : Euc(1) ↦ Real.exp (-(‖x‖ ^ 2 / 2 + 0)))
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.zero_apply, add_zero]
  have h1 : ‖x‖ - 1 / 2 ≤ ‖x‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  calc Real.exp (-(‖x‖ ^ 2 / 2)) ≤ Real.exp (1 / 2 - ‖x‖) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (1 / 2) * Real.exp (-(1 * ‖x‖)) := by rw [← Real.exp_add]; congr 1; ring

private lemma dazDrift_half_norm_sq_zero {t : ℝ} (ht : 0 < t) :
    dazDrift (fun x : Euc(1) ↦ ‖x‖ ^ 2 / 2) 0 t = id := by
  ext x
  have hg : HasGradientAt (fun y : Euc(1) ↦ ‖y‖ ^ 2 / 2) x x := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := Euc(1)) 1 0 x
    rw [one_div, one_smul] at h
    convert h using 1; ext y; ring
  rw [dazDrift_def, hg.gradient,
    proxSel_eq_of_proxSet_eq_singleton (proxSet_zero_eq_singleton ht x),
    sub_self, smul_zero, add_zero, id_eq]

private lemma convexOn_half_norm_sq_univ :
    ConvexOn ℝ Set.univ (fun x : Euc(1) ↦ ‖x‖ ^ 2 / 2) := by
  have h := (convexOn_norm_sq_univ (d := 1)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  convert h using 1
  ext x
  simp [smul_eq_mul]
  ring

end Helpers

/-! ### 2. Note #1: Properness & Step-Size Bounds (Theorem 4.5) -/

section Erratum1

/-- **Note #1a**: Without properness (`∫ exp(-U) < ∞`), `F = G = 0` on `Euc(1)` satisfies
all convexity and `L_F`-Lipschitz hypotheses of Theorem 4.5 (`main.tex:464-472`) for
`t = 1, τ = 1 < 2/(0 + 1)`, yet `∫ exp(-U^1) = ∞` and `dazKernel 0 0 1 1` has no invariant
probability measure. -/
theorem erratum1_flat_potential_no_invariant :
    ¬ Integrable (fun x : Euc(1) ↦ Real.exp (-dazPotential (0 : Euc(1) → ℝ) 0 1 x)) volume ∧
    ¬ ∃ pi₀ : Measure (Euc(1)), IsProbabilityMeasure pi₀ ∧
      (dazKernel (0 : Euc(1) → ℝ) 0 1 1).Invariant pi₀ := by
  have hdaz_eq : dazPotential (0 : Euc(1) → ℝ) 0 1 = 0 := by
    ext x; rw [dazPotential_def, Pi.zero_apply, zero_add, moreauEnv_zero_eq]
  have hdrift_eq : dazDrift (0 : Euc(1) → ℝ) 0 1 = 0 := by
    ext x
    have hg0 : HasGradientAt (0 : Euc(1) → ℝ) 0 x := hasGradientAt_const x (0 : ℝ)
    rw [dazDrift_def, hg0.gradient,
      proxSel_eq_of_proxSet_eq_singleton (proxSet_zero_eq_singleton zero_lt_one x),
      sub_self, smul_zero, add_zero, Pi.zero_apply]
  refine ⟨?_, ?_⟩
  · intro hint
    simp only [hdaz_eq, Pi.zero_apply, neg_zero, Real.exp_zero] at hint
    have hfin : IsFiniteMeasure (volume : Measure (Euc(1))) :=
      ((integrable_const_iff).1 hint).resolve_left one_ne_zero
    have huniv : (volume : Measure (Euc(1))) Set.univ = ∞ := by
      have h1 := (_root_.PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet
      have h2 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
        MeasurableSet.univ.nullMeasurableSet
      simp only [Set.preimage_univ] at h1 h2
      calc (volume : Measure (Euc(1))) Set.univ = (volume : Measure (Fin 1 → ℝ)) Set.univ := h1.symm
        _ = (volume : Measure ℝ) Set.univ := h2
        _ = ∞ := Real.volume_univ
    exact hfin.measure_univ_lt_top.ne huniv
  · rintro ⟨pi₀, hprob, hinv⟩
    let γ := multivariateGaussian (0 : Euc(1)) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    have hS : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    have hker : ∀ x : Euc(1), ulaKernel (0 : Euc(1) → Euc(1)) 1 x = γ.map (fun z ↦ x + z) := by
      intro x
      have hm0 : Measurable (0 : Euc(1) → Euc(1)) := measurable_const
      rw [ulaKernel_apply_of_measurable hm0 zero_le_one]
      have haff := TauCeti.Probability.map_affine_multivariateGaussian (0 : Euc(1)) hS
        (1 : Matrix (Fin 1) (Fin 1) ℝ) x
      simp only [Pi.zero_apply, smul_zero, sub_zero, mul_one]
      simpa [γ, add_comm] using haff.symm
    have hbind : (ulaKernel (0 : Euc(1) → Euc(1)) 1) ∘ₘ pi₀ = pi₀ ∗ γ := by
      ext B hB
      rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
      conv_rhs =>
        rw [← lintegral_indicator_one hB,
          Measure.lintegral_conv (f := B.indicator (1 : Euc(1) → ℝ≥0∞))
            (measurable_const.indicator hB)]
      refine lintegral_congr fun x ↦ ?_
      rw [hker x, ← lintegral_indicator_one hB]
      exact lintegral_map (measurable_const.indicator hB) (measurable_const_add x)
    have hstep : pi₀ = pi₀ ∗ γ := by
      have h1 := (hinv : dazKernel (0 : Euc(1) → ℝ) 0 1 1 ∘ₘ pi₀ = pi₀).symm
      rw [dazKernel_def, hdrift_eq] at h1
      exact h1.trans hbind
    have hcf_zero : ∀ r : ℝ, r ≠ 0 →
        charFun pi₀ (EuclideanSpace.single (0 : Fin 1) r) = 0 := fun r hr ↦ by
      let ξ : Euc(1) := EuclideanSpace.single (0 : Fin 1) r
      have hcf := congrArg (fun m : Measure (Euc(1)) ↦ charFun m ξ) hstep
      have hquad : dotProduct ξ.ofLp
          (Matrix.mulVec ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ξ.ofLp) = 2 * r ^ 2 := by
        simp [ξ, dotProduct, Matrix.mulVec]; ring
      have hγ : charFun γ ξ = Complex.exp (-((r ^ 2 : ℝ) : ℂ)) := by
        rw [charFun_multivariateGaussian hS, inner_zero_right]
        change Complex.exp (0 * Complex.I - ((dotProduct ξ.ofLp _ : ℝ) : ℂ) / 2) = _
        rw [hquad]; congr 1; push_cast; ring
      rw [charFun_conv, hγ] at hcf
      have hne : Complex.exp (-((r ^ 2 : ℝ) : ℂ)) ≠ 1 := by
        intro h1
        have habs := congrArg norm h1
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal, norm_one, Real.exp_eq_one_iff] at habs
        exact hr (by nlinarith)
      have hprod : charFun pi₀ ξ * (1 - Complex.exp (-((r ^ 2 : ℝ) : ℂ))) = 0 := by
        linear_combination hcf
      exact (mul_eq_zero.1 hprod).resolve_right (sub_ne_zero.2 hne.symm)
    have htend_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsingle_cont : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i; exact continuous_id)
    have htend_cf : Tendsto (fun n : ℕ ↦ charFun pi₀ (EuclideanSpace.single (0 : Fin 1)
        (((n : ℝ) + 1)⁻¹))) atTop (𝓝 (charFun pi₀ 0)) := by
      have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by simp
      rw [← h0]
      exact (continuous_charFun.comp hsingle_cont).continuousAt.tendsto.comp htend_r
    have hconst_zero : (fun n : ℕ ↦ charFun pi₀ (EuclideanSpace.single (0 : Fin 1)
        (((n : ℝ) + 1)⁻¹))) = fun _ ↦ (0 : ℂ) := by
      ext n; exact hcf_zero _ (inv_ne_zero (by positivity))
    rw [hconst_zero] at htend_cf
    have hlim : (0 : ℂ) = charFun pi₀ 0 := tendsto_nhds_unique tendsto_const_nhds htend_cf
    rw [charFun_zero, probReal_univ, Complex.ofReal_one] at hlim
    exact zero_ne_one hlim

/-- **Note #1b**: Even when all structural, convexity, smoothness, and properness hypotheses of
Theorem 4.5 (`main.tex:464-472`) hold (`F x = ‖x‖ ^ 2 / 2`, `G = 0`, `L_F = 1`, `t = 1`), an
oversized step size `τ = 3 ≥ 2 / (L_F + t⁻¹) = 1` destroys ergodicity: `dazKernel F 0 1 3` admits
no invariant probability measure. -/
theorem erratum1_oversized_step_no_invariant :
    let F : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    StandingPotential F 0 ∧ ConvexOn ℝ Set.univ F ∧ ConvexOn ℝ Set.univ (0 : Euc(1) → ℝ) ∧
    (∀ x, HasGradientAt F (gradient F x) x) ∧ LipschitzWith 1 (gradient F) ∧
    ¬ ∃ pi₀ : Measure (Euc(1)), IsProbabilityMeasure pi₀ ∧ (dazKernel F 0 1 3).Invariant pi₀ := by
  intro F
  have hgrad : ∀ x : Euc(1), HasGradientAt F x x := fun x ↦ by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := Euc(1)) 1 0 x
    rw [one_div, one_smul] at h
    convert h using 1; ext y; ring
  have hF_lip : LipschitzWith 1 (gradient F) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, (hgrad x).gradient, (hgrad y).gradient, NNReal.coe_one, one_mul]
  refine ⟨standingPotential_half_norm_sq_euc1, convexOn_half_norm_sq_univ,
    convexOn_const 0 convex_univ,
    fun x ↦ by rw [(hgrad x).gradient]; exact hgrad x, hF_lip, ?_⟩
  rintro ⟨pi₀, hprob, hinv⟩
  have hker : ∀ x : Euc(1), dazKernel F 0 1 3 x =
      (stdGaussian (Euc(1))).map (fun z ↦ (-2 : ℝ) • x + √6 • z) := fun x ↦ by
    rw [dazKernel_def, dazDrift_half_norm_sq_zero zero_lt_one,
      ulaKernel_eq_map_stdGaussian measurable_id (by norm_num : (0 : ℝ) ≤ 3) x]
    congr 1; ext z
    rw [id_eq, show x - (3 : ℝ) • x = (-2 : ℝ) • x by module, show (2 : ℝ) * 3 = 6 by norm_num]
  have hcf_zero := charFun_norm_le_of_invariant_map hinv hker (Real.sqrt_pos.2 (by norm_num))
  have htend_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsingle_cont : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i; exact continuous_id)
  have htend_cf : Tendsto (fun n : ℕ ↦ charFun pi₀ (EuclideanSpace.single (0 : Fin 1)
      (((n : ℝ) + 1)⁻¹))) atTop (𝓝 (charFun pi₀ 0)) := by
    have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by simp
    rw [← h0]
    exact (continuous_charFun.comp hsingle_cont).continuousAt.tendsto.comp htend_r
  have hconst_zero : (fun n : ℕ ↦ charFun pi₀ (EuclideanSpace.single (0 : Fin 1)
      (((n : ℝ) + 1)⁻¹))) = fun _ ↦ (0 : ℂ) := by
    ext n
    refine hcf_zero _ ?_
    intro h0
    have hval := congrArg (fun v : Euc(1) ↦ v 0) h0
    simp [EuclideanSpace.single] at hval
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  rw [hconst_zero] at htend_cf
  have hlim : (0 : ℂ) = charFun pi₀ 0 := tendsto_nhds_unique tendsto_const_nhds htend_cf
  rw [charFun_zero, probReal_univ, Complex.ofReal_one] at hlim
  exact zero_ne_one hlim

end Erratum1

/-! ### 3. Note #2: Quantifier Order & Scaling (Theorem 4.15) -/

section Erratum2

private lemma integral_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : Euc(d) ↦ ‖z‖ ^ 2) (stdGaussian (Euc(d))) ∧
      ∫ z : Euc(d), ‖z‖ ^ 2 ∂(stdGaussian (Euc(d))) = (d : ℝ) := by
  let μπ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ)
  have hstd_eq : stdGaussian (Euc(d)) = μπ.map (WithLp.toLp 2 : (Fin d → ℝ) → Euc(d)) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin d)).symm
  have h_sq_int : Integrable (fun s : ℝ ↦ s ^ 2) (gaussianReal (0 : ℝ) 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have h_sq_val : ∫ s : ℝ, s ^ 2 ∂(gaussianReal (0 : ℝ) 1) = 1 := by
    have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa [ProbabilityTheory.integral_id_gaussianReal] using hv
  have h_pi_int : ∀ i : Fin d, Integrable (fun q : Fin d → ℝ ↦ q i ^ 2) μπ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ)) i
    have h_sq_map : Integrable (fun s : ℝ ↦ s ^ 2) (Measure.map (Function.eval i) μπ) := by
      rwa [hmp.map_eq]
    exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).1 h_sq_map
  have h_pi_val : ∀ i : Fin d, ∫ q : Fin d → ℝ, q i ^ 2 ∂μπ = 1 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ)) i
    have hf : Measurable (Function.eval i : (Fin d → ℝ) → ℝ) := measurable_pi_apply i
    have hmap := integral_map (μ := μπ) hf.aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    dsimp only [id, Function.eval] at hmap
    exact hmap.symm.trans h_sq_val
  have hnorm_eq : (fun z : Euc(d) ↦ ‖z‖ ^ 2) ∘ (WithLp.toLp 2 : (Fin d → ℝ) → Euc(d)) =
      fun q : Fin d → ℝ ↦ ∑ i : Fin d, q i ^ 2 := by
    ext q; simp [EuclideanSpace.real_norm_sq_eq]
  have h_sum_int : Integrable (fun q : Fin d → ℝ ↦ ∑ i : Fin d, q i ^ 2) μπ :=
    integrable_finsetSum Finset.univ fun i _ ↦ h_pi_int i
  rw [hstd_eq]
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).2 (hnorm_eq ▸ h_sum_int), ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop)]
  change ∫ q : Fin d → ℝ, ‖WithLp.toLp 2 q‖ ^ 2 ∂μπ = _
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ h_pi_int i]
  simp only [h_pi_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma integrable_and_integral_norm_sub_sq_ulaKernel_id {τ : ℝ} (hτ : 0 ≤ τ)
    (x m : Euc(1)) :
    Integrable (fun y : Euc(1) ↦ ‖y - (1 - τ) • m‖ ^ 2)
        (ulaKernel (id : Euc(1) → Euc(1)) τ x) ∧
      ∫ y : Euc(1), ‖y - (1 - τ) • m‖ ^ 2 ∂(ulaKernel (id : Euc(1) → Euc(1)) τ x) =
        (1 - τ) ^ 2 * ‖x - m‖ ^ 2 + 2 * τ := by
  let w : Euc(1) := (1 - τ) • (x - m)
  let μπ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ)
  have hstd_eq : stdGaussian (Euc(1)) = μπ.map (WithLp.toLp 2 : (Fin 1 → ℝ) → Euc(1)) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin 1)).symm
  have h_id_int : Integrable (fun s : ℝ ↦ s) (gaussianReal (0 : ℝ) 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have h_sq_int : Integrable (fun s : ℝ ↦ s ^ 2) (gaussianReal (0 : ℝ) 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have h_sq_val : ∫ s : ℝ, s ^ 2 ∂(gaussianReal (0 : ℝ) 1) = 1 := by
    have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa [ProbabilityTheory.integral_id_gaussianReal] using hv
  have h_pi_int1 : Integrable (fun q : Fin 1 → ℝ ↦ q 0) μπ := by
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ))
      (0 : Fin 1)
    rw [← hmp.map_eq] at h_id_int
    exact (integrable_map_measure aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).1
      h_id_int
  have h_pi_int2 : Integrable (fun q : Fin 1 → ℝ ↦ q 0 ^ 2) μπ := by
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ))
      (0 : Fin 1)
    have h_sq_map : Integrable (fun s : ℝ ↦ s ^ 2) (Measure.map (Function.eval 0) μπ) := by
      rwa [hmp.map_eq]
    exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).1 h_sq_map
  have hf0 : Measurable (Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ) := measurable_pi_apply 0
  have h_pi_val1 : ∫ q : Fin 1 → ℝ, q 0 ∂μπ = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ))
      (0 : Fin 1)
    have hmap := integral_map (μ := μπ) hf0.aemeasurable aestronglyMeasurable_id
    rw [hmp.map_eq] at hmap
    dsimp only [id, Function.eval] at hmap
    exact hmap.symm.trans ProbabilityTheory.integral_id_gaussianReal
  have h_pi_val2 : ∫ q : Fin 1 → ℝ, q 0 ^ 2 ∂μπ = 1 := by
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ (gaussianReal (0 : ℝ) 1 : Measure ℝ))
      (0 : Fin 1)
    have hmap := integral_map (μ := μπ) hf0.aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    dsimp only [id, Function.eval] at hmap
    exact hmap.symm.trans h_sq_val
  have hT_eq : (fun z : Euc(1) ↦ ‖((x - τ • id x) + √(2 * τ) • z) - (1 - τ) • m‖ ^ 2) =
      fun z ↦ ‖w‖ ^ 2 + 2 * √(2 * τ) * (w 0 * z 0) + 2 * τ * (z 0 ^ 2) := by
    ext z
    have hrew : (x - τ • id x) + √(2 * τ) • z - (1 - τ) • m = w + √(2 * τ) • z := by
      dsimp [w]; module
    have hin : ⟪w, √(2 * τ) • z⟫ = √(2 * τ) * (w 0 * z 0) := by
      rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply]
    have hzn : ‖√(2 * τ) • z‖ ^ 2 = 2 * τ * z 0 ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    rw [hrew, norm_add_sq_real, hin, hzn]
    ring
  have h_quad_int_pi :
      Integrable (fun q : Fin 1 → ℝ ↦
        ‖w‖ ^ 2 + 2 * √(2 * τ) * (w 0 * q 0) + 2 * τ * (q 0 ^ 2)) μπ :=
    ((integrable_const _).add ((h_pi_int1.const_mul (w 0)).const_mul _)).add
      (h_pi_int2.const_mul _)
  have hT_int_std :
      Integrable (fun z : Euc(1) ↦ ‖((x - τ • id x) + √(2 * τ) • z) - (1 - τ) • m‖ ^ 2)
        (stdGaussian (Euc(1))) := by
    rw [hT_eq, hstd_eq]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 h_quad_int_pi
  rw [ulaKernel_eq_map_stdGaussian measurable_id hτ x]
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).2 hT_int_std, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop), hT_eq, hstd_eq,
    integral_map (by fun_prop) (by fun_prop)]
  change ∫ q : Fin 1 → ℝ, (‖w‖ ^ 2 + 2 * √(2 * τ) * (w 0 * q 0) + 2 * τ * (q 0 ^ 2)) ∂μπ = _
  have h01 : Integrable (fun q : Fin 1 → ℝ ↦ ‖w‖ ^ 2 + 2 * √(2 * τ) * (w 0 * q 0)) μπ :=
    (integrable_const _).add ((h_pi_int1.const_mul (w 0)).const_mul _)
  rw [integral_add h01 (h_pi_int2.const_mul _),
    integral_add (integrable_const _) ((h_pi_int1.const_mul (w 0)).const_mul _),
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, h_pi_val1, h_pi_val2]
  have hw_sq : ‖w‖ ^ 2 = (1 - τ) ^ 2 * ‖x - m‖ ^ 2 := by
    dsimp [w]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hw_sq]; ring

private lemma erratum2_quantifier_order_event_witness (τBar : ℝ) (N : ℕ) (hτBar : 0 < τBar) :
    let F : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let x₀ : Euc(1) := EuclideanSpace.single 0 1
    ∃ τ ∈ Ioo (0 : ℝ) τBar, ∃ k : ℕ, N < k ∧ ∃ A : Set (Euc(1)), MeasurableSet A ∧
      (3 / 8 : ℝ) ≤
        |((dazKernel F 0 (1 / 2) τ ^ k : Kernel (Euc(1)) (Euc(1))) ∘ₘ Measure.dirac x₀).real A -
          (gibbsMeasure (dazPotential F 0 (1 / 2))).real A| := by
  intro F x₀
  let k : ℕ := N + 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_pos N)
  let τ : ℝ := min (τBar / 2) (min (1 / 2) (1 / (512 * (k : ℝ))))
  have hτ_pos : 0 < τ := lt_min (half_pos hτBar) (lt_min (by norm_num) (by positivity))
  have hτ_lt : τ < τBar := (min_le_left _ _).trans_lt (half_lt_self hτBar)
  have hτ_half : τ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_small : τ ≤ 1 / (512 * (k : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  have hktau_le : (k : ℝ) * τ ≤ 1 / 512 := by
    have h1 : τ * (512 * (k : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hτ_small
    linarith
  have h_mom : ∀ j : ℕ,
      Integrable (fun y : Euc(1) ↦ ‖y - ((1 - τ) ^ j • x₀)‖ ^ 2)
        ((ulaKernel (id : Euc(1) → Euc(1)) τ ^ j : Kernel (Euc(1)) (Euc(1))) x₀) ∧
      ∫ y : Euc(1), ‖y - ((1 - τ) ^ j • x₀)‖ ^ 2 ∂
        ((ulaKernel (id : Euc(1) → Euc(1)) τ ^ j : Kernel (Euc(1)) (Euc(1))) x₀) ≤
        2 * (j : ℝ) * τ := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, Kernel.one_def, Kernel.id_apply, one_smul, Nat.cast_zero, mul_zero,
        zero_mul]
      refine ⟨integrable_dirac' (by fun_prop) (by simp), ?_⟩
      rw [integral_dirac' _ x₀ (by fun_prop)]
      simp
    | succ j ih =>
      let μj := (ulaKernel (id : Euc(1) → Euc(1)) τ ^ j : Kernel (Euc(1)) (Euc(1))) x₀
      have hprob_μj : IsProbabilityMeasure μj := IsMarkovKernel.isProbabilityMeasure x₀
      have hsucc : (ulaKernel (id : Euc(1) → Euc(1)) τ ^ (j + 1) :
          Kernel (Euc(1)) (Euc(1))) x₀ = ulaKernel (id : Euc(1) → Euc(1)) τ ∘ₘ μj := by
        rw [pow_succ']
        exact Kernel.comp_apply _ _ _
      let m := (1 - τ) ^ j • x₀
      have hm_succ : (1 - τ) ^ (j + 1) • x₀ = (1 - τ) • m := by
        dsimp [m]; rw [pow_succ', mul_smul]
      let f : Euc(1) → ℝ := fun y ↦ ‖y - (1 - τ) • m‖ ^ 2
      have hf_meas : Measurable f := by fun_prop
      have h1step : ∀ x : Euc(1),
          Integrable f (ulaKernel (id : Euc(1) → Euc(1)) τ x) ∧
            ∫ y : Euc(1), f y ∂(ulaKernel (id : Euc(1) → Euc(1)) τ x) ≤
              ‖x - m‖ ^ 2 + 2 * τ := fun x ↦ by
        obtain ⟨hi, heq⟩ := integrable_and_integral_norm_sub_sq_ulaKernel_id hτ_pos.le x m
        refine ⟨hi, heq.le.trans ?_⟩
        have h1t_sq : (1 - τ) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ‖x - m‖]
      have hsm : AEStronglyMeasurable
          (fun x : Euc(1) ↦ ∫ y, ‖f y‖ ∂(ulaKernel (id : Euc(1) → Euc(1)) τ x)) μj :=
        hf_meas.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      have hdom : Integrable (fun x : Euc(1) ↦ ‖x - m‖ ^ 2 + 2 * τ) μj :=
        ih.1.add (integrable_const _)
      have hf_int_succ : Integrable f (ulaKernel (id : Euc(1) → Euc(1)) τ ∘ₘ μj) := by
        rw [Measure.integrable_comp_iff hf_meas.aestronglyMeasurable]
        refine ⟨.of_forall fun x ↦ (h1step x).1, hdom.mono' hsm (.of_forall fun x ↦ ?_)⟩
        have hnorm_eq : (∫ y, ‖f y‖ ∂(ulaKernel (id : Euc(1) → Euc(1)) τ x)) =
            ∫ y, f y ∂(ulaKernel (id : Euc(1) → Euc(1)) τ x) :=
          integral_congr_ae (.of_forall fun y ↦ by dsimp [f]; exact abs_of_nonneg (sq_nonneg _))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by dsimp [f]; positivity), hnorm_eq]
        exact (h1step x).2
      rw [hsucc, hm_succ]
      refine ⟨hf_int_succ, ?_⟩
      have hcomp_eq : ulaKernel (id : Euc(1) → Euc(1)) τ ∘ₘ μj =
          (ulaKernel (id : Euc(1) → Euc(1)) τ ∘ₖ Kernel.const Unit μj) () :=
        Measure.comp_eq_comp_const_apply
      have hint_ker : Integrable f
          ((ulaKernel (id : Euc(1) → Euc(1)) τ ∘ₖ Kernel.const Unit μj) ()) := by
        rwa [← hcomp_eq]
      have h_fubini : ∫ y, f y ∂(ulaKernel (id : Euc(1) → Euc(1)) τ ∘ₘ μj) =
          ∫ x, (∫ y, f y ∂(ulaKernel (id : Euc(1) → Euc(1)) τ x)) ∂μj := by
        rw [hcomp_eq]
        simpa only [Kernel.const_apply] using Kernel.integral_comp hint_ker
      rw [h_fubini]
      have hker_int : Integrable (fun x : Euc(1) ↦
          ∫ y, f y ∂(ulaKernel (id : Euc(1) → Euc(1)) τ x)) μj := by
        refine hdom.mono' (hf_meas.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
          (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by dsimp [f]; positivity)]
        exact (h1step x).2
      have h_mono := integral_mono hker_int hdom fun x ↦ (h1step x).2
      have h_eval : ∫ x, (‖x - m‖ ^ 2 + 2 * τ) ∂μj = (∫ x, ‖x - m‖ ^ 2 ∂μj) + 2 * τ := by
        rw [integral_add ih.1 (integrable_const _), integral_const, smul_eq_mul,
          Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      calc ∫ x, (∫ y, f y ∂(ulaKernel (id : Euc(1) → Euc(1)) τ x)) ∂μj
          ≤ ∫ x, (‖x - m‖ ^ 2 + 2 * τ) ∂μj := h_mono
        _ = (∫ x, ‖x - m‖ ^ 2 ∂μj) + 2 * τ := h_eval
        _ ≤ 2 * (j : ℝ) * τ + 2 * τ := add_le_add ih.2 le_rfl
        _ = 2 * ((j + 1 : ℕ) : ℝ) * τ := by push_cast; ring
  let μk := (ulaKernel (id : Euc(1) → Euc(1)) τ ^ k : Kernel (Euc(1)) (Euc(1))) x₀
  have hprob_μk : IsProbabilityMeasure μk := IsMarkovKernel.isProbabilityMeasure x₀
  have hμk_eq : (dazKernel F 0 (1 / 2) τ ^ k : Kernel (Euc(1)) (Euc(1))) ∘ₘ Measure.dirac x₀ =
      μk := by
    rw [dazKernel_def, dazDrift_half_norm_sq_zero (by norm_num : (0 : ℝ) < 1 / 2)]
    exact Measure.dirac_bind (Kernel.measurable _) x₀
  have hdaz_eq : dazPotential F 0 (1 / 2) = F := by
    ext x; rw [dazPotential_def, moreauEnv_zero_eq, add_zero]
  have hF_cont : Continuous F := (continuous_norm.pow 2).div_const 2
  have hF_int : Integrable (fun x : Euc(1) ↦ Real.exp (-F x)) volume := by
    simpa only [Pi.zero_apply, add_zero] using standingPotential_half_norm_sq_euc1.2.2
  have hprob_pi : IsProbabilityMeasure (gibbsMeasure F) :=
    isProbabilityMeasure_gibbsMeasure hF_cont hF_int
  let A : Set (Euc(1)) := {y : Euc(1) | (1 / 2 : ℝ) ≤ y 0}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable)
  have hbern : 7 / 8 ≤ (1 - τ) ^ k := by
    have h1 := one_add_mul_sub_le_pow (a := 1 - τ) (by linarith) k
    linarith
  let mk : Euc(1) := (1 - τ) ^ k • x₀
  have hmk0 : mk 0 = (1 - τ) ^ k := by
    change ((1 - τ) ^ k • x₀) 0 = _
    simp [x₀, EuclideanSpace.single]
  have hAc_sub : Aᶜ ⊆ {y : Euc(1) | (9 / 64 : ℝ) ≤ ‖y - mk‖ ^ 2} := fun y hy ↦ by
    have hlt : y 0 < 1 / 2 := by simpa [A, mem_compl_iff] using hy
    have hgap : 3 / 8 ≤ ‖y - mk‖ := by
      have hcomp : |(y - mk) 0| ≤ ‖y - mk‖ :=
        (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (y - mk) 0)
      have hcoord : y 0 - mk 0 = (y - mk) 0 := rfl
      have hle : 3 / 8 ≤ |y 0 - mk 0| := by
        rw [abs_of_neg (by linarith), neg_sub]
        linarith
      exact hle.trans (hcoord ▸ hcomp)
    calc (9 / 64 : ℝ) = (3 / 8) ^ 2 := by norm_num
      _ ≤ ‖y - mk‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hgap 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μk)
    (.of_forall fun _ ↦ sq_nonneg _) (h_mom k).1 (9 / 64 : ℝ)
  have hAc_real_le : μk.real Aᶜ ≤ 1 / 8 := by
    have h1 : μk.real Aᶜ ≤ μk.real {y : Euc(1) | (9 / 64 : ℝ) ≤ ‖y - mk‖ ^ 2} :=
      measureReal_mono hAc_sub
    have h2 : (9 / 64 : ℝ) * μk.real {y : Euc(1) | (9 / 64 : ℝ) ≤ ‖y - mk‖ ^ 2} ≤ 1 / 256 :=
      hmarkov.trans ((h_mom k).2.trans (by linarith))
    have h3 : μk.real {y : Euc(1) | (9 / 64 : ℝ) ≤ ‖y - mk‖ ^ 2} ≤ 1 / 8 := by linarith
    exact h1.trans h3
  have hA_ge : 7 / 8 ≤ μk.real A := by
    have hsum := measureReal_add_measureReal_compl (μ := μk) hA_meas
    rw [probReal_univ] at hsum
    linarith
  have hpi_A_le : (gibbsMeasure F).real A ≤ 1 / 2 := by
    let B : Set (Euc(1)) := {y : Euc(1) | y 0 ≤ -(1 / 2)}
    have hB_meas : MeasurableSet B :=
      measurableSet_le ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable) measurable_const
    have hdisj : Disjoint A B := Set.disjoint_left.2 fun y hyA hyB ↦ by
      have : (1 / 2 : ℝ) ≤ y 0 := hyA
      have : y 0 ≤ -(1 / 2) := hyB
      linarith
    have hBA_eq : B = Neg.neg ⁻¹' A := by
      ext y
      simp only [B, A, mem_preimage, mem_ofPred_eq, PiLp.neg_apply]
      constructor <;> intro h <;> linarith
    have h_eq_meas : (gibbsMeasure F) A = (gibbsMeasure F) B := by
      rw [gibbsMeasure_def, ProbabilityTheory.lebesgueDensityMeasure_def]
      set Z : ℝ := ∫ y : Euc(1), Real.exp (-F y)
      let f_dens : Euc(1) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (-F y))
      rw [withDensity_apply _ hA_meas, withDensity_apply _ hB_meas, hBA_eq]
      have hemp := (Homeomorph.neg (Euc(1))).measurableEmbedding
      have hmp := Measure.measurePreserving_neg (volume : Measure (Euc(1)))
      rw [← hmp.setLIntegral_comp_preimage_emb hemp f_dens A]
      simp [f_dens, F, norm_neg]
    have hsum_le : (gibbsMeasure F).real A + (gibbsMeasure F).real B ≤ 1 := by
      rw [← measureReal_union hdisj hB_meas]
      calc (gibbsMeasure F).real (A ∪ B) ≤ (gibbsMeasure F).real Set.univ :=
            measureReal_mono (subset_univ _)
        _ = 1 := probReal_univ
    have heq_real : (gibbsMeasure F).real A = (gibbsMeasure F).real B := by
      simp [Measure.real, h_eq_meas]
    linarith
  refine ⟨τ, ⟨hτ_pos, hτ_lt⟩, k, Nat.lt_succ_self N, A, hA_meas, ?_⟩
  rw [hμk_eq, hdaz_eq]
  exact (by linarith : (3 / 8 : ℝ) ≤ μk.real A - (gibbsMeasure F).real A).trans (le_abs_self _)

/-- **Note #2a (eventwise lower bound)** (Theorem 4.15, `main.tex:681`): strengthens
`erratum2_quantifier_order_counterexample` to exhibit an explicit measurable event `A` with
`3 / 8 ≤ |μ_k(A) - π^{1/2}(A)|`, so the counterexample holds directly under both the $\sup_A$
(`main.tex:246`) and $2 \sup_A$ (`main.tex:908`) total-variation normalizations. -/
theorem erratum2_quantifier_order_event_counterexample :
    let F : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let x₀ : Euc(1) := EuclideanSpace.single 0 1
    ∀ (τBar : ℝ) (N : ℕ), 0 < τBar →
      ∃ τ ∈ Ioo (0 : ℝ) τBar, ∃ k : ℕ, N < k ∧ ∃ A : Set (Euc(1)), MeasurableSet A ∧
        (3 / 8 : ℝ) ≤
          |((dazKernel F 0 (1 / 2) τ ^ k : Kernel (Euc(1)) (Euc(1))) ∘ₘ Measure.dirac x₀).real A -
            (gibbsMeasure (dazPotential F 0 (1 / 2))).real A| :=
  fun τBar N hτBar ↦ erratum2_quantifier_order_event_witness τBar N hτBar

/-- **Note #2a**: In Theorem 4.15 (`main.tex:681`), the iteration threshold `N` must
depend on both `ε` and `τ`. On `Euc(1)` with `F x = ‖x‖ ^ 2 / 2`, `G = 0`, `ρG = 1`, `M = 1`,
`tmax = 1 / 2`, `t = 1 / 2 < 1 / ρG`, and `x₀ = e₀`, no `τ`-independent `N` works for
`ε = 1 / 4`. -/
theorem erratum2_quantifier_order_counterexample :
    let F : Euc(1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let x₀ : Euc(1) := EuclideanSpace.single 0 1
    StandingPotential F 0 ∧ RegularAssumptions F 0 1 1 (1 / 2) ∧ IsSuperexponential F ∧
    ¬ ∃ (τBar : ℝ) (N : ℕ), 0 < τBar ∧ ∀ τ ∈ Ioo (0 : ℝ) τBar, ∀ k : ℕ, N < k →
      tvDist ((dazKernel F 0 (1 / 2) τ ^ k : Kernel (Euc(1)) (Euc(1))) ∘ₘ Measure.dirac x₀)
        (gibbsMeasure (dazPotential F 0 (1 / 2))) < 1 / 4 := by
  intro F x₀
  have hgrad : ∀ x : Euc(1), HasGradientAt F x x := fun x ↦ by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := Euc(1)) 1 0 x
    rw [one_div, one_smul] at h
    convert h using 1; ext y; ring
  have hF_lip : LipschitzWith 1 (gradient F) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, (hgrad x).gradient, (hgrad y).gradient, NNReal.coe_one, one_mul]
  have hF_ass : RegularAssumptions F 0 1 1 (1 / 2) := by
    refine ⟨⟨1, fun x ↦ by rw [(hgrad x).gradient]; exact hgrad x, hF_lip⟩,
      ⟨one_pos, ?_⟩, Or.inl ⟨0, LipschitzWith.const 0⟩,
      ⟨one_pos, ConvexOn.convexOutsideBall convexOn_half_norm_sq_univ 1,
        ConvexOn.convexOutsideBall (convexOn_const 0 convex_univ) 1⟩,
      by norm_num, by norm_num, ?_⟩
    · rw [NonsmoothOptimization.isWeaklyConvex_iff]
      have hid : (fun x : Euc(1) ↦ (0 : Euc(1) → ℝ) x + (1 / 2 : ℝ) * ‖x‖ ^ 2) = F := by
        ext x; simp [F, mul_comm, div_eq_mul_inv]
      exact hid ▸ convexOn_half_norm_sq_univ
    · have hphi0 : ∀ s : ℝ, phiBound (0 : Euc(1) → ℝ) (1 / 2) s = 0 := fun s ↦ by
        rw [phiBound_def]
        refine le_antisymm (Real.sSup_le ?_ le_rfl)
          (Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _)
        rintro r ⟨x, t, q, p, _, _, _, _, hp, rfl⟩
        change p ∈ regSubdiff (fun _ : Euc(1) ↦ (0 : ℝ)) q at hp
        rw [regSubdiff_eq_singleton_of_hasGradientAt (hasGradientAt_const q (0 : ℝ)),
          mem_singleton_iff] at hp
        rw [hp, norm_zero]
      simp_rw [hphi0, zero_pow two_ne_zero, zero_mul]
      exact integrable_zero _ _ _
  have hsF : IsSuperexponential F := by
    refine ⟨0, 1, 1, (isMinOn_univ_iff.2 fun y ↦ ?_), one_pos, one_pos, fun x _ v hv ↦ ?_⟩
    · dsimp [F]; rw [norm_zero]; norm_num; positivity
    · rw [regSubdiff_eq_singleton_of_hasGradientAt (hgrad x), mem_singleton_iff] at hv
      subst hv
      rw [sub_zero, one_mul, real_inner_self_eq_norm_sq]
  refine ⟨standingPotential_half_norm_sq_euc1, hF_ass, hsF, ?_⟩
  rintro ⟨τBar, N, hτBar, h_unif⟩
  obtain ⟨τ, hτ, k, hk, A, hA_meas, h_ev⟩ := erratum2_quantifier_order_event_witness τBar N hτBar
  have hF_cont : Continuous F := (continuous_norm.pow 2).div_const 2
  have hF_int : Integrable (fun x : Euc(1) ↦ Real.exp (-F x)) volume := by
    simpa only [Pi.zero_apply, add_zero] using standingPotential_half_norm_sq_euc1.2.2
  have hdaz_eq : dazPotential F 0 (1 / 2) = F := by
    ext x; rw [dazPotential_def, moreauEnv_zero_eq, add_zero]
  have hprob_pi : IsProbabilityMeasure (gibbsMeasure (dazPotential F 0 (1 / 2))) := by
    rw [hdaz_eq]; exact isProbabilityMeasure_gibbsMeasure hF_cont hF_int
  have hprob_μ : IsProbabilityMeasure
      ((dazKernel F 0 (1 / 2) τ ^ k : Kernel (Euc(1)) (Euc(1))) ∘ₘ Measure.dirac x₀) := by
    rw [Measure.dirac_bind (Kernel.measurable _) x₀]
    exact IsMarkovKernel.isProbabilityMeasure x₀
  have htv_ge : (3 / 8 : ℝ) ≤
      tvDist ((dazKernel F 0 (1 / 2) τ ^ k : Kernel (Euc(1)) (Euc(1))) ∘ₘ Measure.dirac x₀)
        (gibbsMeasure (dazPotential F 0 (1 / 2))) :=
    h_ev.trans (abs_measureReal_sub_le_tvDist hA_meas)
  have hlt_main := h_unif τ hτ k hk
  linarith

/-- **Note #2b & #2c**: In `Euc(2)`, $\mathbb{E}_{Z \sim \mathcal{N}(0, I_2)}\|Z\|^2 = 2 \ne 1$
(`main.tex:775`), and $(\log \varepsilon)^2 \varepsilon^2 \to 0$ as $\varepsilon \to 0^+$
(`main.tex:785`). -/
theorem erratum2_gaussian_moment_and_log_order :
    ∫ z : Euc(2), ‖z‖ ^ 2 ∂(stdGaussian (Euc(2))) = 2 ∧
    Tendsto (fun ε : ℝ ↦ (Real.log ε) ^ 2 * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨by simpa using (integral_norm_sq_stdGaussian 2).2, ?_⟩
  refine squeeze_zero' (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by positivity) ?_
    (show Tendsto (fun ε : ℝ ↦ 4 * ε) (𝓝[>] 0) (𝓝 0) by
      simpa using ((continuous_const_mul (4 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hlog_neg : 0 < -Real.log ε := neg_pos.2 (Real.log_neg hε.1 hε.2)
  let r : ℝ := √(ε⁻¹)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (inv_pos.2 hε.1)
  have hr_sq : r ^ 2 = ε⁻¹ := Real.sq_sqrt (inv_pos.2 hε.1).le
  have hlog_eq : -Real.log ε = 2 * Real.log r := by
    rw [← Real.log_inv, ← hr_sq, Real.log_pow]; norm_num
  have hlog_le : -Real.log ε ≤ 2 * r := by
    linarith [Real.log_le_sub_one_of_pos hr_pos]
  have hsq_le : (Real.log ε) ^ 2 ≤ 4 * ε⁻¹ := by
    calc (Real.log ε) ^ 2 = (-Real.log ε) ^ 2 := by ring
      _ ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hlog_neg.le hlog_le 2
      _ = 4 * r ^ 2 := by ring
      _ = 4 * ε⁻¹ := by rw [hr_sq]
  calc (Real.log ε) ^ 2 * ε ^ 2 ≤ (4 * ε⁻¹) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    _ = 4 * ε := by field_simp [hε.1.ne']

end Erratum2

/-! ### 4. Notes #3 & #4: Remark 4.23 Constants and Proposition 4.26 -/

section Errata3And4

/-- **Note #3** (`main.tex:929-932`, Remark 4.23): At `d = 1` and `tmax = 1` for
`G x = ‖x‖ ^ 2 / 2`, the exact values of $Z_1$, $K_{\mathrm{max}}$, and the TV Lipschitz constant
differ from the formulas stated in Remark 4.23 (both the middle expression `3` and rightmost
expression `5` at `main.tex:931`). -/
theorem erratum3_remark422_exact_values :
    let G : Euc(1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    gibbsNormalizer (moreauEnv G 1) = √(4 * Real.pi) ∧
    gibbsNormalizer (moreauEnv G 1) ≠ (2 * Real.pi * (1 + 1 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ∧
    ∫ x : Euc(1), phiBound G 1 ‖x‖ ^ 2 * Real.exp (-moreauEnv G 1 x) = 2 * √(4 * Real.pi) ∧
    ∫ x : Euc(1), phiBound G 1 ‖x‖ ^ 2 * Real.exp (-moreauEnv G 1 x) ≠
      gibbsNormalizer (moreauEnv G 1) ∧
    ((∫ x : Euc(1), phiBound G 1 ‖x‖ ^ 2 * Real.exp (-moreauEnv G 1 x)) /
        (2 * gibbsNormalizer (moreauEnv G 0))) *
      (1 + gibbsNormalizer (moreauEnv G 1) / gibbsNormalizer (moreauEnv G 0)) = √2 * (1 + √2) ∧
    ((∫ x : Euc(1), phiBound G 1 ‖x‖ ^ 2 * Real.exp (-moreauEnv G 1 x)) /
        (2 * gibbsNormalizer (moreauEnv G 0))) *
      (1 + gibbsNormalizer (moreauEnv G 1) / gibbsNormalizer (moreauEnv G 0)) ≠
      (1 : ℝ) / 2 * (1 + 1 : ℝ) ^ (1 : ℕ) * (1 + (1 + 1 : ℝ) ^ (1 : ℕ)) ∧
    ((∫ x : Euc(1), phiBound G 1 ‖x‖ ^ 2 * Real.exp (-moreauEnv G 1 x)) /
        (2 * gibbsNormalizer (moreauEnv G 0))) *
      (1 + gibbsNormalizer (moreauEnv G 1) / gibbsNormalizer (moreauEnv G 0)) ≠
      (1 : ℝ) / 2 * (1 + 1 : ℝ) ^ (1 : ℕ) + (1 + 1 : ℝ) ^ (2 * 1 : ℕ) := by
  intro G
  have hZ1 : gibbsNormalizer (moreauEnv G 1) = √(4 * Real.pi) := by
    rw [gibbsNormalizer_half_norm_sq zero_le_one, Nat.cast_one, ← Real.sqrt_eq_rpow]
    ring_nf
  have hI1 : ∫ x : Euc(1), phiBound G 1 ‖x‖ ^ 2 * Real.exp (-moreauEnv G 1 x) =
      2 * √(4 * Real.pi) := by
    rw [integral_phiBound_sq_half_norm_sq zero_lt_one, Nat.cast_one, one_mul,
      ← Real.sqrt_eq_rpow]
    ring_nf
  have hL1 : ((∫ x : Euc(1), phiBound G 1 ‖x‖ ^ 2 * Real.exp (-moreauEnv G 1 x)) /
        (2 * gibbsNormalizer (moreauEnv G 0))) *
      (1 + gibbsNormalizer (moreauEnv G 1) / gibbsNormalizer (moreauEnv G 0)) =
      √2 * (1 + √2) := by
    rw [lipschitzConstant_half_norm_sq zero_lt_one, Nat.cast_one]
    have h11 : (1 + (1 : ℝ)) = 2 := by norm_num
    rw [h11]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = √2 := by
      rw [← Real.sqrt_eq_rpow]
    have h3 : (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) = 2 * √2 := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
    rw [h3, h2]
    ring
  have h4pi_pos : 0 < √(4 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hne_Z : √(4 * Real.pi) ≠ (2 * Real.pi * (1 + 1 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    intro heq
    have hsq := congrArg (fun r ↦ r ^ 2) heq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    linarith [Real.pi_pos]
  have hmul : √2 * (1 + √2) = 2 + √2 := by
    rw [mul_add, mul_one, Real.mul_self_sqrt zero_le_two]
    ring
  have hsqrt_gt1 : 1 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hne_L1 : √2 * (1 + √2) ≠
      (1 : ℝ) / 2 * (1 + 1 : ℝ) ^ (1 : ℕ) * (1 + (1 + 1 : ℝ) ^ (1 : ℕ)) := by
    have hrhs : (1 : ℝ) / 2 * (1 + 1 : ℝ) ^ (1 : ℕ) * (1 + (1 + 1 : ℝ) ^ (1 : ℕ)) = 3 := by
      norm_num
    rw [hrhs, hmul]
    linarith
  have hne_L2 : √2 * (1 + √2) ≠
      (1 : ℝ) / 2 * (1 + 1 : ℝ) ^ (1 : ℕ) + (1 + 1 : ℝ) ^ (2 * 1 : ℕ) := by
    have hrhs : (1 : ℝ) / 2 * (1 + 1 : ℝ) ^ (1 : ℕ) + (1 + 1 : ℝ) ^ (2 * 1 : ℕ) = 5 := by
      norm_num
    rw [hrhs, hmul]
    linarith
  refine ⟨hZ1, ?_, hI1, ?_, hL1, ?_, ?_⟩
  · rw [hZ1]; exact hne_Z
  · rw [hI1, hZ1]; linarith
  · rw [hL1]; exact hne_L1
  · rw [hL1]; exact hne_L2

/-- **Note #4** (`main.tex:1132-1178`, Proposition 4.26): When `t ≥ 1 / ρ_G`,
`moreauEnv G t` need not be differentiable everywhere. For `G x = (‖x‖ ^ 2 - 1) ^ 2 / 4` on
`Euc(1)` (`StandingPotential 0 G`, `1`-weakly convex, `ConvexOutsideBall 2 G`,
`IsSuperexponential G`, differentiable with locally Lipschitz gradient) and `t = 2 > 1`, both
`± p₀` lie in `proxSet G 2 0`, `moreauEnv G 2` is non-differentiable at `0`, while
`gradient (diffusionPotential G 2 T) 0 = 0` for all `T > 0`. -/
theorem erratum4_non_differentiable_moreau_and_zero_score :
    let G : Euc(1) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2 / 4
    let p₀ : Euc(1) := EuclideanSpace.single 0 (1 / √2)
    StandingPotential (0 : Euc(1) → ℝ) G ∧ NonsmoothOptimization.IsWeaklyConvex 1 G ∧
    ConvexOutsideBall 2 G ∧ IsSuperexponential G ∧
    (∀ x : Euc(1), HasGradientAt G (gradient G x) x) ∧ LocallyLipschitz (gradient G) ∧
    p₀ ∈ proxSet G 2 0 ∧ -p₀ ∈ proxSet G 2 0 ∧
    (¬ ∃ g : Euc(1), HasGradientAt (moreauEnv G 2) g 0) ∧
    (∀ T : ℝ, 0 < T → gradient (diffusionPotential G 2 T) 0 = 0) := by
  intro G p₀
  have hStand : StandingPotential (0 : Euc(1) → ℝ) G := by
    refine ⟨fun _ ↦ le_rfl, fun x ↦ by dsimp [G]; positivity, ?_⟩
    have hdom := (TauCeti.integrable_exp_neg_mul_norm (E := Euc(1)) volume (by norm_num :
      (0 : ℝ) < 1 / 4)).const_mul (Real.exp (1 / 2))
    have hmeas : AEStronglyMeasurable
        (fun x : Euc(1) ↦ Real.exp (-((0 : Euc(1) → ℝ) x + G x))) volume := by
      have hcont : Continuous
          (fun x : Euc(1) ↦ Real.exp (-((0 : Euc(1) → ℝ) x + G x))) := by
        change Continuous (fun x : Euc(1) ↦ Real.exp (-(0 + (‖x‖ ^ 2 - 1) ^ 2 / 4)))
        fun_prop
      exact hcont.aestronglyMeasurable
    refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.zero_apply, zero_add]
    have hbound : ‖x‖ - 2 ≤ witnessDoubleWellG x := by
      rw [witnessDoubleWellG_def]
      by_cases hx : ‖x‖ ≤ 2
      · linarith [sq_nonneg (‖x‖ ^ 2 - 1)]
      · push Not at hx
        have h1 : ‖x‖ ≤ ‖x‖ ^ 2 - 1 := by nlinarith
        have h2 : 1 ≤ ‖x‖ ^ 2 - 1 := by linarith
        have h3 : ‖x‖ ^ 2 - 1 ≤ (‖x‖ ^ 2 - 1) ^ 2 := by nlinarith
        linarith
    have hG_bd : (1 / 4 : ℝ) * ‖x‖ - 1 / 2 ≤ G x := by
      rw [witnessDoubleWellG_def] at hbound
      dsimp only [G]
      linarith
    calc Real.exp (-G x) ≤ Real.exp (1 / 2 - (1 / 4 : ℝ) * ‖x‖) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (1 / 2) * Real.exp (-((1 / 4 : ℝ) * ‖x‖)) := by
          rw [← Real.exp_add, sub_eq_add_neg]
  have hG_wc : NonsmoothOptimization.IsWeaklyConvex 1 G := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    have h4 := NonsmoothOptimization.isWeaklyConvex_iff.1
      (isWeaklyConvex_witnessDoubleWellG (d := 1))
    have hid : (fun x : Euc(1) ↦ G x + (1 / 2 : ℝ) * ‖x‖ ^ 2) =
        fun x : Euc(1) ↦ (1 / 4 : ℝ) • (witnessDoubleWellG x + (4 / 2 : ℝ) * ‖x‖ ^ 2) := by
      ext x; dsimp only [G]; rw [witnessDoubleWellG_def, smul_eq_mul]; ring
    rw [hid]
    exact h4.smul (by norm_num)
  have hG_conv : ConvexOutsideBall 2 G := by
    intro x y hx hy a b ha hb hab
    have h := convexOutsideBall_witnessDoubleWellG hx hy ha hb hab
    dsimp only [G]
    rw [witnessDoubleWellG_def, witnessDoubleWellG_def, witnessDoubleWellG_def] at h
    linarith
  have hG_hasGrad : ∀ x : Euc(1), HasGradientAt G ((‖x‖ ^ 2 - 1) • x) x := by
    intro x
    have hfd := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_witnessDoubleWellG x)).const_smul
      (1 / 4 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : ((1 / 4 : ℝ) • witnessDoubleWellG (d := 1)) = G := by
      ext y; dsimp [G]; rw [witnessDoubleWellG_def]; ring
    rw [hfun] at hfd
    refine hfd.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  have hG_superexp : IsSuperexponential G := by
    rcases isSuperexponential_witnessDoubleWellG (d := 1) with
      ⟨xStar, ρ, Mρ, hmin, hρ, hMρ, hbound⟩
    refine ⟨xStar, ρ / 4, Mρ, ?_, by positivity, hMρ, fun x hx v hv ↦ ?_⟩
    · refine isMinOn_univ_iff.2 fun y ↦ ?_
      have h := isMinOn_univ_iff.1 hmin y
      dsimp only [G]
      rw [witnessDoubleWellG_def, witnessDoubleWellG_def] at h
      linarith
    · have h4v : (4 : ℝ) • v ∈ regSubdiff (witnessDoubleWellG (d := 1)) x := by
        rw [regSubdiff_eq_singleton_of_hasGradientAt (hG_hasGrad x), mem_singleton_iff] at hv
        rw [regSubdiff_eq_singleton_of_hasGradientAt (hasGradientAt_witnessDoubleWellG x),
          mem_singleton_iff, hv, smul_smul]
      have hb := hbound x hx ((4 : ℝ) • v) h4v
      rw [real_inner_smul_left] at hb
      linarith
  have hG_grad : ∀ x : Euc(1), HasGradientAt G (gradient G x) x := fun x ↦ by
    rw [(hG_hasGrad x).gradient]
    exact hG_hasGrad x
  have hG_locLip : LocallyLipschitz (gradient G) := by
    have hG_grad_eq :
        gradient G = fun x : Euc(1) ↦ (1 / 4 : ℝ) • gradient (witnessDoubleWellG (d := 1)) x := by
      funext x
      rw [(hG_hasGrad x).gradient, (hasGradientAt_witnessDoubleWellG x).gradient, smul_smul]
      have hcoef : (1 / 4 : ℝ) * (4 * (‖x‖ ^ 2 - 1)) = ‖x‖ ^ 2 - 1 := by ring
      rw [hcoef]
    rw [hG_grad_eq]
    intro x
    rcases locallyLipschitz_gradient_witnessDoubleWellG (d := 1) x with ⟨K, s, hs, hK⟩
    refine ⟨(1 / 4 : ℝ≥0) * K, s, hs, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
    have hyz := hK.dist_le_mul y hy z hz
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [dist_eq_norm, dist_eq_norm] at hyz
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    calc (1 / 4 : ℝ) * ‖gradient (witnessDoubleWellG (d := 1)) y -
          gradient (witnessDoubleWellG (d := 1)) z‖
        ≤ (1 / 4 : ℝ) * (↑K * ‖y - z‖) := by gcongr
      _ = (1 / 4 : ℝ) * ↑K * ‖y - z‖ := by ring
  have hp₀_norm : ‖p₀‖ ^ 2 = 1 / 2 := by
    simp [p₀, EuclideanSpace.single, PiLp.norm_single, Real.sq_sqrt zero_le_two]
  have hmin_at : ∀ y : Euc(1),
      G p₀ + ‖0 - p₀‖ ^ 2 / (2 * (2 : ℝ)) ≤ G y + ‖0 - y‖ ^ 2 / (2 * (2 : ℝ)) := by
    intro y
    have hlhs : G p₀ + ‖0 - p₀‖ ^ 2 / (2 * (2 : ℝ)) = 3 / 16 := by
      dsimp [G]; rw [zero_sub, norm_neg, hp₀_norm]; norm_num
    have hrhs : G y + ‖0 - y‖ ^ 2 / (2 * (2 : ℝ)) =
        ((‖y‖ ^ 2 - 1 / 2) ^ 2 + 3 / 4) / 4 := by
      dsimp [G]; rw [zero_sub, norm_neg]; ring
    rw [hlhs, hrhs]
    nlinarith [sq_nonneg (‖y‖ ^ 2 - 1 / 2)]
  have hp_mem : p₀ ∈ proxSet G 2 0 :=
    (mem_proxSet_iff (by norm_num : (0 : ℝ) < 2)).2 (isMinOn_univ_iff.2 hmin_at)
  have hneg_mem : -p₀ ∈ proxSet G 2 0 :=
    (mem_proxSet_iff (by norm_num : (0 : ℝ) < 2)).2
      (isMinOn_univ_iff.2 fun y ↦ by
        simpa [G, zero_sub, norm_neg] using hmin_at y)
  refine ⟨hStand, hG_wc, hG_conv, hG_superexp, hG_grad, hG_locLip, hp_mem, hneg_mem, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have h1 := eq_smul_sub_of_hasGradientAt_moreauEnv (fun _ ↦ by dsimp [G]; positivity)
      (by norm_num : (0 : ℝ) < 2) hg hp_mem
    have h2 := eq_smul_sub_of_hasGradientAt_moreauEnv (fun _ ↦ by dsimp [G]; positivity)
      (by norm_num : (0 : ℝ) < 2) hg hneg_mem
    have hp_eq : p₀ = 0 := by
      have h3 : (2 : ℝ)⁻¹ • (0 - p₀) = (2 : ℝ)⁻¹ • (0 - -p₀) := h1.symm.trans h2
      have h4 : (0 - p₀ : Euc(1)) = 0 - -p₀ := smul_right_injective (Euc(1)) (by norm_num) h3
      have h_opp : p₀ = -p₀ := by
        have h4' : -p₀ = p₀ := by simpa using h4
        exact h4'.symm
      have h5 : (2 : ℝ) • p₀ = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.2 h_opp
      exact (smul_eq_zero.1 h5).resolve_left (by norm_num)
    have hnorm0 : ‖p₀‖ ^ 2 = 0 := by rw [hp_eq, norm_zero, zero_pow two_ne_zero]
    linarith
  · intro T hT
    have hG_cont : Continuous G := by
      change Continuous (fun x : Euc(1) ↦ (‖x‖ ^ 2 - 1) ^ 2 / 4); fun_prop
    have hg := hasGradientAt_diffusionPotential hG_cont (fun _ ↦ by dsimp [G]; positivity)
      (by norm_num : (0 : ℝ) < 2) hT (0 : Euc(1))
    rw [hg.gradient]
    simp only [zero_sub, norm_neg]
    have hodd : ∫ y : Euc(1), Real.exp (-G y / T - ‖y‖ ^ 2 / (2 * T * 2)) • y = 0 := by
      have hneg := integral_neg_eq_self
        (fun y : Euc(1) ↦ Real.exp (-G y / T - ‖y‖ ^ 2 / (2 * T * 2)) • y) volume
      have heq : (fun y : Euc(1) ↦ Real.exp (-G (-y) / T - ‖-y‖ ^ 2 / (2 * T * 2)) • (-y)) =
          fun y : Euc(1) ↦ -(Real.exp (-G y / T - ‖y‖ ^ 2 / (2 * T * 2)) • y) := by
        ext y; simp [G, norm_neg, smul_neg]
      rw [heq, integral_neg] at hneg
      have h2 : (2 : ℝ) • ∫ y : Euc(1), Real.exp (-G y / T - ‖y‖ ^ 2 / (2 * T * 2)) • y = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_neg_eq.2 hneg
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [hodd, smul_zero, neg_zero, smul_zero]

end Errata3And4

end Papers.arxiv_2503_22258
