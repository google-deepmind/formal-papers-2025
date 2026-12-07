module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir M. Perlaza, Gaetan Bisson,
   "Variations on the Expectation due to Changes in the Probability Measure", arXiv:2502.02887
   (v2), https://arxiv.org/abs/2502.02887v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02887.MeasureVariation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Counterexamples for Compiled Source Statement Discrepancies

This module provides compiling Lean 4 counterexamples on genuine Euclidean measure-theoretic
carriers (`EuclideanSpace ℝ (Fin 1)`) for three statement discrepancies identified in the compiled
source `V2-PerlazaBisson-Arxiv.tex` (`arXiv:2502.02887v2`). Each
counterexample satisfies all standing and local assumptions of the paper, and each discrepancy has
a sharp repaired theorem in `Preliminaries.lean` or `MeasureVariation.lean`.

## Main declarations

* `Papers.arxiv_2502_02887.erratum1_lemma2_eq12_counterexample`: refutes Eq. (12) of Lemma 2
  for general finite reference measures $Q$ with $Q(\mathbb{R}^m) \neq 1$ (repaired by
  `Papers.arxiv_2502_02887.lemma2_repaired_dual_identity` and
  `Papers.arxiv_2502_02887.lemma2_prob_dual_identity`).
* `Papers.arxiv_2502_02887.erratum2_eq8_neg_lambda_counterexample`: refutes the Section 2 remark
  (line 240) claiming that $h \ge 0$ and finite $Q$ imply Eq. (8)
  ($\mathsf{K}_{h,Q,x}(-\lambda) < +\infty$) for all $\lambda \in (-\infty, 0)$ (repaired by
  `Papers.arxiv_2502_02887.sufficient_condition_eq8_nonneg_lambda`).
* `Papers.arxiv_2502_02887.erratum3_convex_comb_lambda_counterexample`: refutes the Section 3
  convex-combination formula $Q(A) = \alpha P_1(A) + (1 - \lambda) P_2(A)$ following Corollary 5
  when $\lambda \neq \alpha$ (repaired by `Papers.arxiv_2502_02887.convexCombRef` and
  `Papers.arxiv_2502_02887.theorem4_convex_comb_reference`).

## Source correspondence

* `V2-PerlazaBisson-Arxiv.tex` (`arXiv:2502.02887v2`):
  Section 2 Lemma 2 Eq. (12) (`\label{EqDecember19at14h36in2024Nice}`, lines 270–275),
  Section 2 exponential-integrability remark for Eq. (8) (line 240), and Section 3
  convex-combination reference measure remark following Corollary 5 (lines 453–454).

## Formalization Notes

See `README.md#formalization-notes` for detailed discussion of all three discrepancies and
their sharp repairs.
-/

@[expose] public section

namespace Papers.arxiv_2502_02887

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section ErrataCounterexamples

private noncomputable def embedR1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)

private lemma measurable_embedR1 : Measurable embedR1 :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)).measurable

/-- Counterexample refuting the unweighted dual log-partition identity
$-\frac{1}{\lambda}\mathsf{K}_{h,Q,x}(-\lambda) = \int h(x, y)\,\mathrm{d}Q(y) -
\frac{1}{\lambda} D(Q \Vert P_0)$ for general finite reference measures $Q$ with
$Q(\mathbb{R}^m) \neq 1$: taking $Q = 2\,\mathrm{Leb}|_{[0,1]}$ on $\mathbb{R}^1$, $h(x, y) = 0$,
and $\lambda = 1$, $P_0 = \mathrm{Leb}|_{[0,1]}$ is an $(h, Q, 1)$-Gibbs probability measure, yet
$-\frac{1}{\lambda}\mathsf{K}_{h,Q,x}(-\lambda) = -\log 2$ whereas
$\int h\,\mathrm{d}Q - \frac{1}{\lambda} D(Q \Vert P_0) = -2\log 2$ and
$\int h\,\mathrm{d}Q - \frac{1}{\lambda} \mathrm{klDiv}(Q, P_0).\mathrm{toReal} = 1 - 2\log 2$. -/
theorem erratum1_lemma2_eq12_counterexample :
    ∃ (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Q P₀ : Measure (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1)) (lam : ℝ),
      IsFiniteMeasure Q ∧ lam ≠ 0 ∧ Measurable (Function.uncurry h) ∧
      Integrable (fun y ↦ h x y) Q ∧ Integrable (fun y ↦ h x y) P₀ ∧
      IsGibbsProbMeasure h Q lam x P₀ ∧
      -(1 / lam) * K h Q x (-lam) ≠
        (∫ y, h x y ∂Q) - (1 / lam) * relEntropy Q P₀ ∧
      -(1 / lam) * K h Q x (-lam) ≠
        (∫ y, h x y ∂Q) - (1 / lam) * (InformationTheory.klDiv Q P₀).toReal := by
  let Q₀ : Measure (EuclideanSpace ℝ (Fin 1)) := (volume.restrict (Set.Icc (0 : ℝ) 1)).map embedR1
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) := (2 : ℝ≥0∞) • Q₀
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let lam : ℝ := 1
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) := gibbsProbMeasure h Q lam x
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc 0 1
  have : IsFiniteMeasure Q₀ :=
    Measure.isFiniteMeasure_map (volume.restrict (Set.Icc (0 : ℝ) 1)) embedR1
  have hQ_univ : Q Set.univ = 2 := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_embedR1 MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      mul_one]
  have : IsFiniteMeasure Q := ⟨by rw [hQ_univ]; simp⟩
  have hQ_real : Q.real Set.univ = 2 := by simp [measureReal_def, hQ_univ]
  have : NeZero Q := ⟨fun h0 ↦ by simp [h0] at hQ_univ⟩
  have hint_exp : Integrable (fun y ↦ Real.exp (-lam * h x y)) Q := by
    simp only [h, mul_zero, Real.exp_zero]
    exact integrable_const _
  have hP₀ : IsGibbsProbMeasure h Q lam x P₀ := isGibbsProbMeasure_gibbsProbMeasure hint_exp
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  have hiQ : Integrable (fun y ↦ h x y) Q := integrable_const _
  have hi₀ : Integrable (fun y ↦ h x y) P₀ := integrable_const _
  have hK : K h Q x (-lam) = Real.log 2 := by
    rw [K_def]
    simp [h, integral_const, hQ_real]
  have hrel : relEntropy Q P₀ = 2 * Real.log 2 := by
    have hdual := lemma2_repaired_dual_identity one_ne_zero hP₀ hiQ
    have hint0 : ∫ y, h x y ∂Q = 0 := by simp [h]
    rw [hQ_real, hK, hint0] at hdual
    linarith
  have h1_lt : 1 < 2 * Real.log 2 := by
    have hexp : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
    norm_num at hlog
    exact hlog
  have hlog_lt : Real.log 2 < 1 := by
    have hexp : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    simpa using Real.log_lt_log (by norm_num) hexp
  have hkl : (InformationTheory.klDiv Q P₀).toReal = 2 * Real.log 2 - 1 := by
    have hQP₀ : Q ≪ P₀ := hP₀.ref_absolutelyContinuous
    have hllr_ae : MeasureTheory.llr Q P₀ =ᵐ[Q] fun _ ↦ Real.log 2 := by
      have hneg := neg_llr hQP₀
      have hgibbs : MeasureTheory.llr P₀ Q =ᵐ[Q] fun _ ↦ -Real.log 2 := by
        filter_upwards [hP₀.ae_rnDeriv] with y hy
        change (P₀.rnDeriv Q y).toReal = Real.exp (-lam * h x y - K h Q x (-lam)) at hy
        simp [MeasureTheory.llr, hy, h, lam, hK]
      filter_upwards [hneg, hgibbs] with y hy1 hy2
      have hy1' : -MeasureTheory.llr Q P₀ y = MeasureTheory.llr P₀ Q y := hy1
      linarith
    have hllr_int : Integrable (MeasureTheory.llr Q P₀) Q :=
      (integrable_const _).congr hllr_ae.symm
    rw [InformationTheory.klDiv_of_ac_of_integrable hQP₀ hllr_int]
    have hint_llr : ∫ y, MeasureTheory.llr Q P₀ y ∂Q = 2 * Real.log 2 := by
      rw [← relEntropy_def, hrel]
    rw [hint_llr, probReal_univ, hQ_real]
    have hsub_eq : 2 * Real.log 2 + 1 - 2 = 2 * Real.log 2 - 1 := by ring
    rw [hsub_eq, ENNReal.toReal_ofReal (by linarith)]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint0 : ∫ y, h x y ∂Q = 0 := by simp [h]
  refine ⟨h, Q, P₀, x, lam, inferInstance, one_ne_zero, measurable_const, hiQ, hi₀, hP₀, ?_, ?_⟩
  · rw [hK, hint0, hrel]
    linarith
  · rw [hK, hint0, hkl]
    linarith

/-- Counterexample showing that $h \ge 0$ and finite $Q$ do not ensure exponential integrability
$\int \exp(-\lambda h(x, y))\,\mathrm{d}Q(y) < \infty$ for $\lambda < 0$: taking $Q$ to be the
pushforward of the standard normal distribution $\mathcal{N}(0, 1)$ to $\mathbb{R}^1$,
$h(x, y) = \|y\|^2 \ge 0$, and $\lambda = -1 \in (-\infty, 0)$, $Q$ is a probability measure and
$h$ is measurable and nonnegative, yet $\int \exp(-\lambda h(x, y))\,\mathrm{d}Q(y) = \infty$, so
$y \mapsto \exp(-\lambda h(x, y))$ is not $Q$-integrable and no $(h, Q, -1)$-Gibbs probability
measure exists. -/
theorem erratum2_eq8_neg_lambda_counterexample :
    ∃ (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Q : Measure (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1)) (lam : ℝ),
      IsProbabilityMeasure Q ∧ Measurable (Function.uncurry h) ∧ (∀ u v, 0 ≤ h u v) ∧
      lam < 0 ∧
      (∫⁻ y, ENNReal.ofReal (Real.exp (-lam * h x y)) ∂Q = ⊤) ∧
      ¬ Integrable (fun y ↦ Real.exp (-lam * h x y)) Q ∧
      (∀ P, ¬ IsGibbsProbMeasure h Q lam x P) := by
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) := (gaussianReal 0 1).map embedR1
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ ‖y‖ ^ 2
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let lam : ℝ := -1
  have hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply measurable_embedR1 MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hm_h : Measurable (Function.uncurry h) :=
    ((continuous_norm.pow 2).comp continuous_snd).measurable
  have hnn : ∀ u v, 0 ≤ h u v := fun _ _ ↦ sq_nonneg _
  have hnorm_sq : ∀ t : ℝ, ‖embedR1 t‖ ^ 2 = t ^ 2 := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rfl
  have hlint_top : ∫⁻ y, ENNReal.ofReal (Real.exp (-lam * h x y)) ∂Q = ⊤ := by
    have hm_exp : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (Real.exp (-lam * h x y))) :=
      ((measurable_norm.pow_const 2).const_mul (-lam)).exp.ennreal_ofReal
    rw [lintegral_map hm_exp measurable_embedR1]
    dsimp only [h, lam]
    simp_rw [hnorm_sq, neg_neg, one_mul]
    have hf : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (t ^ 2))) := by fun_prop
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf]
    let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
    have hc_pos : 0 < c := by positivity
    have hle : ∀ t : ℝ,
        ENNReal.ofReal c ≤ gaussianPDF 0 1 t * ENNReal.ofReal (Real.exp (t ^ 2)) := by
      intro t
      rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod : gaussianPDFReal 0 1 t * Real.exp (t ^ 2) = c * Real.exp (t ^ 2 / 2) := by
        rw [gaussianPDFReal]
        simp only [sub_zero, NNReal.coe_one, mul_one, c]
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [hprod]
      exact le_mul_of_one_le_right hc_pos.le (Real.one_le_exp (by positivity))
    have hconst_top : ∫⁻ _ : ℝ, ENNReal.ofReal c ∂volume = ⊤ := by
      rw [lintegral_const, volume_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    exact top_le_iff.mp (hconst_top ▸ lintegral_mono hle)
  have hnot_int : ¬ Integrable (fun y ↦ Real.exp (-lam * h x y)) Q := by
    intro hint
    have hlt : ∫⁻ y, ENNReal.ofReal (Real.exp (-lam * h x y)) ∂Q < ⊤ := by
      have hfin := hint.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ (Real.exp_pos _).le)] at hfin
      exact hfin
    exact hlt.ne hlint_top
  exact ⟨h, Q, x, lam, hQ, hm_h, hnn, by norm_num, hlint_top, hnot_int,
    fun P hP ↦ hnot_int hP.integrable_exp⟩

/-- Counterexample showing that $Q(A) = \alpha P_1(A) + (1 - \lambda) P_2(A)$ fails to define a
dominating probability mixture when $\lambda \neq \alpha$: taking mutually singular point masses
$P_1 = \delta_0$ and $P_2 = \delta_{e_0}$ on $\mathbb{R}^1$, $\alpha = 1/2 \in (0, 1)$, and
$\lambda = 2$, the real set function $\alpha P_1(A) + (1 - \lambda) P_2(A)$ evaluates to $-1 < 0$
on $\{e_0\}$ and its nonnegative clamping reduces to $\frac{1}{2}\delta_0$ (neither a probability
measure nor dominating $P_2$), whereas the repaired mixture `convexCombRef alpha P₁ P₂` is a
probability measure dominating both $P_1$ and $P_2$. -/
theorem erratum3_convex_comb_lambda_counterexample :
    ∃ (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin 1))) (alpha lam : ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      0 < alpha ∧ alpha < 1 ∧ lam ≠ 0 ∧
      ¬ (P₁ ≪ P₂) ∧ ¬ (P₂ ≪ P₁) ∧
      (let Q_printed := ENNReal.ofReal alpha • P₁ + ENNReal.ofReal (1 - lam) • P₂
       ¬ IsProbabilityMeasure Q_printed ∧ ¬ (P₂ ≪ Q_printed)) ∧
      (∃ A : Set (EuclideanSpace ℝ (Fin 1)),
        MeasurableSet A ∧ alpha * P₁.real A + (1 - lam) * P₂.real A < 0) ∧
      (IsProbabilityMeasure (convexCombRef alpha P₁ P₂) ∧
       P₁ ≪ convexCombRef alpha P₁ P₂ ∧
       P₂ ≪ convexCombRef alpha P₁ P₂) := by
  let y₀ : EuclideanSpace ℝ (Fin 1) := 0
  let y₁ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  have hne : y₀ ≠ y₁ := by
    intro hEq
    have h0 : y₀ 0 = y₁ 0 := congrFun (congrArg (⇑(EuclideanSpace.equiv (Fin 1) ℝ)) hEq) 0
    simp [y₀, y₁] at h0
  let P₁ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac y₀
  let P₂ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac y₁
  let alpha : ℝ := 1 / 2
  let lam : ℝ := 2
  have h12 : ¬ (P₁ ≪ P₂) := by
    intro hac
    have h0 : P₂ {y₀} = 0 := by simp [P₂, hne]
    have h1 : P₁ {y₀} = 1 := by simp [P₁]
    exact one_ne_zero (h1.symm.trans (hac h0))
  have h21 : ¬ (P₂ ≪ P₁) := by
    intro hac
    have h0 : P₁ {y₁} = 0 := by simp [P₁, hne.symm]
    have h1 : P₂ {y₁} = 1 := by simp [P₂]
    exact one_ne_zero (h1.symm.trans (hac h0))
  have hprinted :
      ¬ IsProbabilityMeasure (ENNReal.ofReal alpha • P₁ + ENNReal.ofReal (1 - lam) • P₂) ∧
      ¬ (P₂ ≪ ENNReal.ofReal alpha • P₁ + ENNReal.ofReal (1 - lam) • P₂) := by
    have h0_sub : ENNReal.ofReal (1 - lam) = 0 := ENNReal.ofReal_of_nonpos (by norm_num [lam])
    refine ⟨?_, ?_⟩
    · intro hprob
      have huniv := hprob.measure_univ
      rw [add_apply, smul_apply, smul_apply, h0_sub, zero_smul, add_zero,
        measure_univ, smul_eq_mul, mul_one] at huniv
      have hhalf_ne : ENNReal.ofReal alpha ≠ 1 := by
        intro heq
        have := congrArg ENNReal.toReal heq
        rw [ENNReal.toReal_ofReal (by norm_num [alpha]), ENNReal.toReal_one] at this
        norm_num [alpha] at this
      exact hhalf_ne huniv
    · intro hac
      have hQ0 : (ENNReal.ofReal alpha • P₁ + ENNReal.ofReal (1 - lam) • P₂) {y₁} = 0 := by
        rw [add_apply, smul_apply, smul_apply, h0_sub, zero_smul, add_zero]
        simp [P₁, hne.symm]
      have hP2_1 : P₂ {y₁} = 1 := by simp [P₂]
      exact one_ne_zero (hP2_1.symm.trans (hac hQ0))
  have hsigned : ∃ A : Set (EuclideanSpace ℝ (Fin 1)),
      MeasurableSet A ∧ alpha * P₁.real A + (1 - lam) * P₂.real A < 0 := by
    refine ⟨{y₁}, measurableSet_singleton y₁, ?_⟩
    have hp1 : P₁.real {y₁} = 0 := by simp [P₁, measureReal_def, hne.symm]
    have hp2 : P₂.real {y₁} = 1 := by simp [P₂, measureReal_def]
    rw [hp1, hp2]
    norm_num [alpha, lam]
  have hrep : IsProbabilityMeasure (convexCombRef alpha P₁ P₂) ∧
      P₁ ≪ convexCombRef alpha P₁ P₂ ∧ P₂ ≪ convexCombRef alpha P₁ P₂ :=
    ⟨isProbabilityMeasure_convexCombRef (by norm_num [alpha]) (by norm_num [alpha]) P₁ P₂,
      absolutelyContinuous_convexCombRef_left (by norm_num [alpha]) P₁ P₂,
      absolutelyContinuous_convexCombRef_right (by norm_num [alpha]) P₁ P₂⟩
  exact ⟨P₁, P₂, alpha, lam, inferInstance, inferInstance, by norm_num [alpha],
    by norm_num [alpha], by norm_num [lam], h12, h21, hprinted, hsigned, hrep⟩

end ErrataCounterexamples

end Papers.arxiv_2502_02887
