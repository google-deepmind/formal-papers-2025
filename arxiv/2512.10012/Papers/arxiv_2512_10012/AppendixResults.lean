module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.TwoSmooth
public import PaperLib.Probability.Concentration.InverseLegendre
public import TauCeti.Probability.Quantile.Map
public import TauCeti.Probability.Martingale.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Bernoulli
import PaperLib.Probability.Moments.RioInequality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Paper Definitions and Appendix Results (arXiv:2512.10012v2)

1-to-1 formalization in `Papers.arxiv_2512_10012` of the smoothness and inverse Legendre
transform definitions, quantile functionals (`Q_X`, `Q^1_X`, `Q^∞_X`), and Appendix A and
Appendix B results from Mollenhauer–Fiedler (2025), *"Fuk–Nagaev inequality in smooth Banach
spaces: Optimum bounds for distributions of heavy-tailed martingales"* (`arXiv:2512.10012v2`).
All results rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_10012.IsTwoSmooth`, `hilbert_isTwoSmooth`, `lp_isTwoSmooth_of_two_le`,
  `lp_bochner_isTwoSmooth_of_two_le`, `lp_bochner_isTwoSmooth_mul_of_two_le`
* `Papers.arxiv_2512_10012.inverseLegendreTransform`
* `Papers.arxiv_2512_10012.quantileFun`, `integratedQuantileFun`, `entropicQuantileFun`
* `Papers.arxiv_2512_10012.integratedQuantileFun_eq_avg_integral`
* `Papers.arxiv_2512_10012.submartingale_quantile_max_le_integratedQuantile`
* `Papers.arxiv_2512_10012.integratedQuantile_eq_variational`
* `Papers.arxiv_2512_10012.quantile_le_integratedQuantile`,
  `integratedQuantile_le_entropicQuantile`
* `Papers.arxiv_2512_10012.quantile_mono_ae`, `integratedQuantile_mono_ae`,
  `entropicQuantile_mono_ae`
* `Papers.arxiv_2512_10012.integratedQuantile_add_le`, `entropicQuantile_add_le`
* `Papers.arxiv_2512_10012.measureReal_gt_entropicQuantile_le`
* `Papers.arxiv_2512_10012.log_le_div_exp_mul_rpow`, `sInf_bercu_eq`

## Source correspondence

* `main.tex`:
  - Definition 2.1 (lines 208–237): `(2, D)`-smoothness, Hilbert spaces, and `L^p` spaces.
  - Section 4 (lines 686–719): quantile function `Q_X`, integrated quantile function `Q^1_X`,
    and entropic quantile function `Q^∞_X`.
  - Definition 4.3 (lines 1001–1015): inverse Legendre transform.
  - Appendix A (lines 1473–1577): Lemma A.1 (`lem:submartingale_inequality`), Lemma A.2
    (`lem:variational_formulation`), Lemma A.3 (`lem:quantile_bounds`), Lemma A.4
    (`lem:quantile_monotonicity`), Lemma A.5 (`lem:subadditivity`), and Remark A.6
    (`rem:quantile_chernoff_bound`).
  - Appendix B (lines 1580–1636): Lemma B.1 (`lem:log_poly_inequality`) and Lemma B.2
    (`lem:bercuEtAl15_(2.17)`).
-/

public section

namespace Papers.arxiv_2512_10012

open Filter MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### `(2, D)`-smoothness -/

/-- `(2, D)`-smoothness of a normed space: `‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 +
2 * D * ‖y‖ ^ 2` for all `x, y`. -/
abbrev IsTwoSmooth := NormedSpace.IsTwoSmoothWith

/-- Every real Hilbert space (more generally, any real inner product space) is `(2, 1)`-smooth. -/
theorem hilbert_isTwoSmooth (H : Type*) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsTwoSmooth H 1 :=
  InnerProductSpace.toIsTwoSmoothWith

/-- For `2 ≤ p < ∞`, the real Lebesgue space `L^p(μ)` is `(2, p - 1)`-smooth. -/
theorem lp_isTwoSmooth_of_two_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) :
    IsTwoSmooth (Lp ℝ p μ) (p.toReal - 1) :=
  MeasureTheory.Lp.isTwoSmoothWith_of_two_le μ hp2 hp_top

private lemma scalar_two_smooth_rpow_le_aux {q : ℝ} (hq : 2 ≤ q) (a b : ℝ) :
    (|a + b| ^ q + |a - b| ^ q) / 2 ≤ (a ^ 2 + (q - 1) * b ^ 2) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  let fairBool : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let _ : IsProbabilityMeasure fairBool :=
    inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false _))
  let X : Bool → ℝ := fun _ ↦ a
  let Y : Bool → ℝ := fun t ↦ if t then b else -b
  have hX_lp : MemLp X (ENNReal.ofReal q) fairBool := memLp_const a
  have hY_lp : MemLp Y (ENNReal.ofReal q) fairBool :=
    MemLp.of_bound (measurable_of_finite Y).aestronglyMeasurable |b|
      (ae_of_all fairBool fun t ↦ by cases t <;> simp [Y])
  have hY_int : ∫ t, Y t ∂fairBool = 0 := by
    rw [integral_bernoulliMeasure]; simp [Y]; norm_num
  have hY0 : fairBool[Y | (⊥ : MeasurableSpace Bool)] =ᵐ[fairBool] 0 := by
    rw [condExp_bot, hY_int]; exact EventuallyEq.rfl
  have hrio := rpow_integral_abs_add_rpow_le_of_condExp_zero
    (P := fairBool) (m := ⊥) bot_le hq hX_lp hY_lp stronglyMeasurable_const hY0
  have hint_add : ∫ t, |X t + Y t| ^ q ∂fairBool = (|a + b| ^ q + |a - b| ^ q) / 2 := by
    rw [integral_bernoulliMeasure]
    simp only [X, Y, ↓reduceIte, Bool.false_eq_true, ← sub_eq_add_neg]
    norm_num; ring
  have hint_X : (∫ t, |X t| ^ q ∂fairBool) ^ (2 / q) = a ^ 2 := by
    rw [integral_bernoulliMeasure]
    simp only [X]
    norm_num
    rw [show (1 / 2 : ℝ) * |a| ^ q + (1 / 2 : ℝ) * |a| ^ q = |a| ^ q by ring,
      ← Real.rpow_mul (abs_nonneg a), mul_div_cancel₀ _ hq0.ne', Real.rpow_two, sq_abs]
  have hint_Y : (∫ t, |Y t| ^ q ∂fairBool) ^ (2 / q) = b ^ 2 := by
    rw [integral_bernoulliMeasure]
    simp only [Y, ↓reduceIte, Bool.false_eq_true, abs_neg]
    norm_num
    rw [show (1 / 2 : ℝ) * |b| ^ q + (1 / 2 : ℝ) * |b| ^ q = |b| ^ q by ring,
      ← Real.rpow_mul (abs_nonneg b), mul_div_cancel₀ _ hq0.ne', Real.rpow_two, sq_abs]
  rw [hint_add, hint_X, hint_Y] at hrio
  have hpow :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hrio (by positivity : 0 ≤ q / 2)
  rw [← Real.rpow_mul (by positivity), show (2 / q) * (q / 2) = 1 by field_simp [hq0.ne'],
    Real.rpow_one] at hpow
  exact hpow

private lemma bochner_two_smooth_rpow_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D q : ℝ} [IsTwoSmoothWith Y D] (hq : 2 ≤ q) (x y : Y) :
    (‖x + y‖ ^ q + ‖x - y‖ ^ q) / 2 ≤ (‖x‖ ^ 2 + (D + q - 2) * ‖y‖ ^ 2) ^ (q / 2) := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const Y D
  let a : ℝ := (‖x + y‖ + ‖x - y‖) / 2
  let b : ℝ := (‖x + y‖ - ‖x - y‖) / 2
  have hab1 : |a + b| = ‖x + y‖ := by
    dsimp [a, b]; rw [show (‖x + y‖ + ‖x - y‖) / 2 + (‖x + y‖ - ‖x - y‖) / 2 = ‖x + y‖ by ring]
    exact abs_of_nonneg (norm_nonneg _)
  have hab2 : |a - b| = ‖x - y‖ := by
    dsimp [a, b]; rw [show (‖x + y‖ + ‖x - y‖) / 2 - (‖x + y‖ - ‖x - y‖) / 2 = ‖x - y‖ by ring]
    exact abs_of_nonneg (norm_nonneg _)
  have hsc := scalar_two_smooth_rpow_le_aux hq a b
  rw [hab1, hab2] at hsc
  have h2s := IsTwoSmoothWith.norm_sq_add_norm_sq_le (D := D) x y
  have ha2_b2 : a ^ 2 + b ^ 2 ≤ ‖x‖ ^ 2 + D * ‖y‖ ^ 2 := by
    have hid : a ^ 2 + b ^ 2 = (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by dsimp [a, b]; ring
    linarith
  have hb_le : |b| ≤ ‖y‖ := by
    have htri : |‖x + y‖ - ‖x - y‖| ≤ ‖(x + y) - (x - y)‖ := abs_norm_sub_norm_le _ _
    have h2y : ‖(x + y) - (x - y)‖ = 2 * ‖y‖ := by
      rw [show (x + y) - (x - y) = (2 : ℝ) • y by module,
        norm_smul, Real.norm_of_nonneg zero_le_two]
    have hdiv : |b| = |‖x + y‖ - ‖x - y‖| / 2 := by
      dsimp [b]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  have hb2_le : b ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) hb_le 2
  have hbase : a ^ 2 + (q - 1) * b ^ 2 ≤ ‖x‖ ^ 2 + (D + q - 2) * ‖y‖ ^ 2 := by
    have h1 : a ^ 2 + (q - 1) * b ^ 2 = (a ^ 2 + b ^ 2) + (q - 2) * b ^ 2 := by ring
    have h2 : (q - 2) * b ^ 2 ≤ (q - 2) * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hb2_le (by linarith)
    linarith
  have hq1_nn : 0 ≤ q - 1 := by linarith
  exact hsc.trans (Real.rpow_le_rpow (by positivity) hbase (by positivity))

/-- For `2 ≤ p < ∞` and a `(2, D)`-smooth Banach space `Y`, the Bochner–Lebesgue space
`Lp Y p μ` is `(2, D + p - 2)`-smooth. -/
theorem lp_bochner_isTwoSmooth_of_two_le {Ω Y : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : ℝ} [IsTwoSmoothWith Y D]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) :
    IsTwoSmooth (Lp Y p μ) (D + p.toReal - 2) := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const Y D
  have hq : 2 ≤ p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono hp_top hp2
  have hq0 : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := (zero_lt_two.trans_le hp2).ne'
  refine ⟨by linarith, fun f g ↦ ?_⟩
  let q : ℝ := p.toReal
  let K : ℝ := D + q - 2
  have hK_nn : 0 ≤ K := by dsimp [K]; linarith
  let r : ℝ≥0∞ := ENNReal.ofReal (q / 2)
  have hr1 : 1 ≤ r := ENNReal.one_le_ofReal.mpr (by linarith)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_top : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr_toReal : r.toReal = q / 2 := ENNReal.toReal_ofReal (by linarith)
  let A : Ω → ℝ := fun ω ↦ ‖f ω‖ ^ 2
  let B : Ω → ℝ := fun ω ↦ K * ‖g ω‖ ^ 2
  have hA_meas : AEStronglyMeasurable A μ := (Lp.aestronglyMeasurable f).norm.pow 2
  have hB_meas : AEStronglyMeasurable B μ :=
    ((Lp.aestronglyMeasurable g).norm.pow 2).const_mul K
  have hA_int_eq : ∀ ω : Ω, ‖A ω‖ ^ r.toReal = ‖f ω‖ ^ q := fun ω ↦ by
    rw [hr_toReal, Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖f ω‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hB_int_eq : ∀ ω : Ω, ‖B ω‖ ^ r.toReal = K ^ (q / 2) * ‖g ω‖ ^ q := fun ω ↦ by
    rw [hr_toReal, Real.norm_of_nonneg (mul_nonneg hK_nn (sq_nonneg _)),
      Real.mul_rpow hK_nn (sq_nonneg _), ← Real.rpow_natCast ‖g ω‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2; push_cast; ring
  have hf_int := (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  have hg_int := (Lp.memLp g).integrable_norm_rpow hp0 hp_top
  have hA_mem : MemLp A r μ := (integrable_norm_rpow_iff hA_meas hr0 hr_top).mp
    (hf_int.congr (ae_of_all μ fun ω ↦ (hA_int_eq ω).symm))
  have hB_mem : MemLp B r μ := (integrable_norm_rpow_iff hB_meas hr0 hr_top).mp
    ((hg_int.const_mul (K ^ (q / 2))).congr (ae_of_all μ fun ω ↦ (hB_int_eq ω).symm))
  have hA_norm : lpNorm A r μ = ‖f‖ ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top hA_meas, hr_toReal]
    simp_rw [show ∀ ω, ‖A ω‖ ^ (q / 2) = ‖f ω‖ ^ q from fun ω ↦ by
      simpa [hr_toReal] using hA_int_eq ω]
    rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f, ← Real.rpow_mul (norm_nonneg f),
      show q * (q / 2)⁻¹ = (2 : ℝ) by rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hq0.ne'],
      Real.rpow_two]
  have hB_norm : lpNorm B r μ = K * ‖g‖ ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top hB_meas, hr_toReal]
    simp_rw [show ∀ ω, ‖B ω‖ ^ (q / 2) = K ^ (q / 2) * ‖g ω‖ ^ q from fun ω ↦ by
      simpa [hr_toReal] using hB_int_eq ω]
    rw [integral_const_mul, Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top g,
      Real.mul_rpow (Real.rpow_nonneg hK_nn _) (Real.rpow_nonneg (norm_nonneg g) _),
      ← Real.rpow_mul hK_nn, ← Real.rpow_mul (norm_nonneg g),
      show (q / 2) * (q / 2)⁻¹ = 1 by
        rw [inv_div, div_mul_div_cancel₀ two_ne_zero, div_self hq0.ne'],
      Real.rpow_one,
      show q * (q / 2)⁻¹ = (2 : ℝ) by rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hq0.ne'],
      Real.rpow_two]
  have hAB_norm : lpNorm (A + B) r μ ≤ ‖f‖ ^ 2 + K * ‖g‖ ^ 2 :=
    (lpNorm_add_le hA_mem hr1).trans_eq (by rw [hA_norm, hB_norm])
  have hAB_mem : MemLp (A + B) r μ := hA_mem.add hB_mem
  have hAB_int : Integrable (fun ω ↦ (A ω + B ω) ^ (q / 2)) μ := by
    have h := hAB_mem.integrable_norm_rpow hr0 hr_top
    refine h.congr (ae_of_all μ fun ω ↦ ?_)
    have hnn : 0 ≤ A ω + B ω := add_nonneg (sq_nonneg _) (mul_nonneg hK_nn (sq_nonneg _))
    simp [Pi.add_apply, hr_toReal, Real.norm_of_nonneg hnn]
  have hadd_int := (Lp.memLp (f + g)).integrable_norm_rpow hp0 hp_top
  have hsub_int := (Lp.memLp (f - g)).integrable_norm_rpow hp0 hp_top
  have hae_pt : ∀ᵐ ω ∂μ,
      (‖(f + g) ω‖ ^ q + ‖(f - g) ω‖ ^ q) / 2 ≤ (A ω + B ω) ^ (q / 2) := by
    filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with ω hadd hsub
    rw [hadd, hsub]
    simpa only [Pi.add_apply, Pi.sub_apply, A, B, K] using
      bochner_two_smooth_rpow_le (D := D) hq (f ω) (g ω)
  have hint_le :
      (‖f + g‖ ^ q + ‖f - g‖ ^ q) / 2 ≤ ∫ ω, (A ω + B ω) ^ (q / 2) ∂μ := by
    have h1 : (‖f + g‖ ^ q + ‖f - g‖ ^ q) / 2 =
        ∫ ω, (‖(f + g) ω‖ ^ q + ‖(f - g) ω‖ ^ q) / 2 ∂μ := by
      rw [integral_div, integral_add hadd_int hsub_int,
        Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f + g),
        Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f - g)]
    rw [h1]
    exact integral_mono_ae ((hadd_int.add hsub_int).div_const 2) hAB_int hae_pt
  have hrpow_le : ((‖f + g‖ ^ q + ‖f - g‖ ^ q) / 2) ^ (2 / q) ≤ lpNorm (A + B) r μ := by
    have hpow := Real.rpow_le_rpow (by positivity) hint_le (by positivity : 0 ≤ 2 / q)
    refine hpow.trans_eq ?_
    rw [lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top hAB_mem.aestronglyMeasurable, hr_toReal]
    congr 1
    · refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      have hnn : 0 ≤ A ω + B ω := add_nonneg (sq_nonneg _) (mul_nonneg hK_nn (sq_nonneg _))
      simp [Pi.add_apply, Real.norm_of_nonneg hnn]
    · field_simp [hq0.ne']
  have hconc := (Real.concaveOn_rpow (by positivity : 0 ≤ 2 / q)
    (div_le_one_of_le₀ hq hq0.le)).2
    (Set.mem_Ici.mpr (Real.rpow_nonneg (norm_nonneg (f + g)) q))
    (Set.mem_Ici.mpr (Real.rpow_nonneg (norm_nonneg (f - g)) q))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hsq1 : (‖f + g‖ ^ q) ^ (2 / q) = ‖f + g‖ ^ 2 := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  have hsq2 : (‖f - g‖ ^ q) ^ (2 / q) = ‖f - g‖ ^ 2 := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  rw [hsq1, hsq2, show (1 / 2 : ℝ) * ‖f + g‖ ^ q + (1 / 2 : ℝ) * ‖f - g‖ ^ q =
    (‖f + g‖ ^ q + ‖f - g‖ ^ q) / 2 by ring] at hconc
  have havg := hconc.trans (hrpow_le.trans hAB_norm)
  dsimp only [K, q] at havg
  linarith

/-- For `2 ≤ p < ∞` and a `(2, D)`-smooth Banach space `Y`, the Bochner–Lebesgue space
`Lp Y p μ` is also `(2, D * (p - 1))`-smooth (weaker multiplicative form, since
`D + p - 2 ≤ D * (p - 1)` for `1 ≤ D`, `2 ≤ p`). -/
theorem lp_bochner_isTwoSmooth_mul_of_two_le {Ω Y : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : ℝ} [IsTwoSmoothWith Y D]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) :
    IsTwoSmooth (Lp Y p μ) (D * (p.toReal - 1)) := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const Y D
  have hq : 2 ≤ p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono hp_top hp2
  have _ : IsTwoSmooth (Lp Y p μ) (D + p.toReal - 2) :=
    lp_bochner_isTwoSmooth_of_two_le (Y := Y) μ hp2 hp_top
  exact IsTwoSmoothWith.mono (D := D + p.toReal - 2) (by nlinarith)

/-! ### Inverse Legendre transform -/

/-- The inverse Legendre transform `inf_{t > 0} t⁻¹ * (ψ t + x)` of a function `ψ : ℝ → ℝ`. -/
noncomputable abbrev inverseLegendreTransform := ProbabilityTheory.invLegendre

/-! ### Quantile functions and Appendix A -/

section Quantiles

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Upper-tail quantile function `Q_X(u) = inf {t ∈ ℝ | P(X > t) < u}`, defined via the canonical
upper quantile of the law `P.map X` at level `1 - u`. -/
noncomputable def quantileFun (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) : ℝ :=
  (P.map X).upperQuantile (1 - u)

/-- Definitional equality for `quantileFun`. -/
theorem quantileFun_def (P : Measure Ω) (u : ℝ) :
    quantileFun P u = fun X ↦ (P.map X).upperQuantile (1 - u) := by rfl

/-- Pointwise evaluation of `quantileFun`. -/
@[simp, grind =] theorem quantileFun_apply (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) :
    quantileFun P u X = (P.map X).upperQuantile (1 - u) := by rfl

/-- Integrated quantile function (conditional value-at-risk) `Q^1_X(u)` at tail level `u`. -/
noncomputable def integratedQuantileFun (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) : ℝ :=
  u⁻¹ * ∫ s in Set.Ioo (1 - u) 1, (P.map X).quantile s

/-- Definitional equality for `integratedQuantileFun`. -/
theorem integratedQuantileFun_def (P : Measure Ω) (u : ℝ) :
    integratedQuantileFun P u = fun X ↦ u⁻¹ * ∫ s in Set.Ioo (1 - u) 1, (P.map X).quantile s := by
  rfl

/-- Pointwise evaluation of `integratedQuantileFun`. -/
@[simp, grind =] theorem integratedQuantileFun_apply (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) :
    integratedQuantileFun P u X = u⁻¹ * ∫ s in Set.Ioo (1 - u) 1, (P.map X).quantile s := by rfl

/-- Entropic quantile function `Q^∞_X(u) = inf_{t > 0} t⁻¹ log (E[exp(t X)] / u)` in `EReal`,
sending non-integrable exponential rates to `⊤`. -/
noncomputable def entropicQuantileFun (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) : EReal :=
  ⨅ t : {t : ℝ // 0 < t},
    @ite _ (Integrable (fun ω ↦ Real.exp (t.1 * X ω)) P) (Classical.propDecidable _)
      ((t.1⁻¹ * Real.log ((∫ ω, Real.exp (t.1 * X ω) ∂P) / u) : ℝ) : EReal) ⊤

/-- Definitional equality for `entropicQuantileFun`. -/
theorem entropicQuantileFun_def (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) :
    entropicQuantileFun P u X =
      ⨅ t : {t : ℝ // 0 < t},
        @ite _ (Integrable (fun ω ↦ Real.exp (t.1 * X ω)) P) (Classical.propDecidable _)
          ((t.1⁻¹ * Real.log ((∫ ω, Real.exp (t.1 * X ω) ∂P) / u) : ℝ) : EReal) ⊤ := by rfl

/-! #### Private quantile and Rockafellar–Uryasev helpers -/

private lemma integral_exp_pos {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ} {X : Ω → ℝ}
    (hexp : Integrable (fun ω ↦ Real.exp (t * X ω)) P) : 0 < ∫ ω, Real.exp (t * X ω) ∂P := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hexp,
    show Function.support (fun ω ↦ Real.exp (t * X ω)) = Set.univ by
      ext ω; simp [(Real.exp_pos _).ne'], measure_univ]
  exact zero_lt_one

private lemma le_quantileFun_iff {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) {t : ℝ} :
    t ≤ quantileFun P u X ↔ u ≤ P.real {ω | t ≤ X ω} := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [quantileFun_apply, Measure.le_upperQuantile_iff (P.map X) (sub_pos.mpr hu.2)
    (by linarith [hu.1]), map_measureReal_apply_of_aemeasurable hX measurableSet_Iio,
    show {ω | t ≤ X ω} = (X ⁻¹' Iio t)ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub₀ (hX.nullMeasurable measurableSet_Iio)]
  constructor <;> intro h <;> linarith

private lemma measureReal_gt_quantileFun_le {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    P.real {ω | quantileFun P u X < X ω} ≤ u := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hcdf := Measure.le_cdf_upperQuantile (P.map X) (by linarith [hu.1] : 1 - u < 1)
  rw [Measure.cdf_map P X hX _, ← quantileFun_apply] at hcdf
  rw [show {ω | quantileFun P u X < X ω} = (X ⁻¹' Iic (quantileFun P u X))ᶜ by
    ext ω; simp [not_le], probReal_compl_eq_one_sub₀ (hX.nullMeasurable measurableSet_Iic)]
  linarith

private lemma antitoneOn_quantileFun (P : Measure Ω) (X : Ω → ℝ) :
    AntitoneOn (fun u ↦ quantileFun P u X) (Set.Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  dsimp only; rw [quantileFun_apply, quantileFun_apply]
  exact Measure.monotoneOn_upperQuantile (P.map X)
    ⟨sub_pos.mpr hu₂.2, by linarith [hu₂.1]⟩ ⟨sub_pos.mpr hu₁.2, by linarith [hu₁.1]⟩
    (sub_le_sub_left hle 1)

private lemma quantileFun_zero (P : Measure Ω) [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : quantileFun P u 0 = 0 := by
  have h0 : AEMeasurable (0 : Ω → ℝ) P := aemeasurable_const
  have : IsProbabilityMeasure (P.map (0 : Ω → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff h0).mpr ‹_›
  refine le_antisymm ?_ ((le_quantileFun_iff hu h0).mpr ?_)
  · have hcompl : ({ω : Ω | (0 : ℝ) < (0 : Ω → ℝ) ω} : Set Ω) = ((0 : Ω → ℝ) ⁻¹' Iic 0)ᶜ := by
      ext ω; simp
    have hlt : P.real {ω : Ω | (0 : ℝ) < (0 : Ω → ℝ) ω} < u := by
      rw [show ({ω : Ω | (0 : ℝ) < (0 : Ω → ℝ) ω} : Set Ω) = ∅ by ext; simp, measureReal_empty]
      exact hu.1
    rw [hcompl, probReal_compl_eq_one_sub₀ (h0.nullMeasurable measurableSet_Iic),
      ← Measure.cdf_map P (0 : Ω → ℝ) h0 0] at hlt
    exact Measure.upperQuantile_le_of_lt_cdf (P.map (0 : Ω → ℝ)) (sub_pos.mpr hu.2) (by linarith)
  · rw [show ({ω : Ω | (0 : ℝ) ≤ (0 : Ω → ℝ) ω} : Set Ω) = Set.univ by ext; simp, probReal_univ]
    exact hu.2.le

private lemma upperQuantile_ae_eq_quantile_Ioo (μ : Measure ℝ) :
    μ.upperQuantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] μ.quantile := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(Measure.monotoneOn_quantile μ).countable_not_continuousWithinAt.ae_notMem
    volume] with t hct ht
  have hcont : ContinuousWithinAt μ.quantile (Ioo (0 : ℝ) 1) t := by
    by_contra h; exact hct ⟨ht, h⟩
  exact Measure.upperQuantile_eq_quantile_of_continuousWithinAt μ
    (hcont.continuousAt (isOpen_Ioo.mem_nhds ht)).continuousWithinAt

private lemma measurePreserving_sub_one_Ioo (u : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ 1 - s) (volume.restrict (Ioo (0 : ℝ) u))
      (volume.restrict (Ioo (1 - u) 1)) := by
  have hpre : (fun s : ℝ ↦ 1 - s) ⁻¹' Ioo (1 - u) 1 = Ioo (0 : ℝ) u := by
    ext s; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa only [hpre] using
    ((volume : Measure ℝ).measurePreserving_sub_left (1 : ℝ)).restrict_preimage
      (measurableSet_Ioo : MeasurableSet (Ioo (1 - u) 1))

private lemma integrableOn_upperQuantile_Ioo_sub_one {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    IntegrableOn (P.map X).upperQuantile (Ioo (1 - u) 1) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hq_int : IntegrableOn (P.map X).quantile (Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff (P.map X)).mpr
      ((integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX)
  exact (hq_int.congr_fun_ae (upperQuantile_ae_eq_quantile_Ioo (P.map X)).symm).mono_set
    (Ioo_subset_Ioo (sub_pos.mpr hu.2).le le_rfl)

private lemma integrableOn_quantileFun_Ioo {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    IntegrableOn (fun s ↦ quantileFun P s X) (Ioo 0 u) := by
  have h := (measurePreserving_sub_one_Ioo u).integrable_comp_of_integrable
    (integrableOn_upperQuantile_Ioo_sub_one hu hX)
  simp only [IntegrableOn, quantileFun_apply]
  exact h

private lemma integral_quantile_sub_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    ∫ s in Ioo β 1, (μ.quantile s - t) = (∫ s in Ioo β 1, μ.quantile s) - (1 - β) * t := by
  have hq_β := ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
    (Ioo_subset_Ioo hβ.1.le le_rfl)
  rw [integral_sub hq_β (integrableOn_const (by simp)), setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hβ.2).le, smul_eq_mul]

private lemma integral_max_eq_setIntegral_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) : ∫ x, max (x - t) 0 ∂μ = ∫ s in Ioo 0 1, max (μ.quantile s - t) 0 := by
  conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
  exact integral_map (Measure.measurable_quantile μ).aemeasurable
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable

private lemma integratedQuantileFun_le_ru {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) (t : ℝ) :
    integratedQuantileFun P u X ≤ t + (∫ ω, max (X ω - t) 0 ∂P) / u := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hμ : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hβ : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  have hq_β := ((Measure.integrableOn_quantile_iff (P.map X)).mpr hμ).mono_set
    (Ioo_subset_Ioo hβ.1.le le_rfl)
  have hmax_int : IntegrableOn (fun s ↦ max ((P.map X).quantile s - t) 0) (Ioo 0 1) :=
    (Measure.measurePreserving_quantile (P.map X)).integrable_comp_of_integrable
      ((hμ.sub (integrable_const t)).sup (integrable_zero ℝ ℝ (P.map X)))
  have hsub_le : ∫ s in Ioo (1 - u) 1, ((P.map X).quantile s - t) ≤
      ∫ s in Ioo 0 1, max ((P.map X).quantile s - t) 0 :=
    (setIntegral_mono_on (hq_β.sub (integrableOn_const (by simp)))
      (hmax_int.mono_set (Ioo_subset_Ioo hβ.1.le le_rfl)) measurableSet_Ioo
      fun _ _ ↦ le_max_left _ _).trans
      (setIntegral_mono_set hmax_int (ae_of_all _ fun _ ↦ le_max_right _ _)
        (ae_of_all _ (Ioo_subset_Ioo hβ.1.le le_rfl)))
  have hmap_int : ∫ ω, max (X ω - t) 0 ∂P = ∫ x, max (x - t) 0 ∂(P.map X) :=
    (integral_map hX.aemeasurable
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable).symm
  rw [integratedQuantileFun_apply, hmap_int, integral_max_eq_setIntegral_quantile, div_eq_inv_mul]
  have hsub_eq := integral_quantile_sub_const hμ hβ t
  rw [sub_sub_cancel] at hsub_eq
  have hmul := mul_le_mul_of_nonneg_left (hsub_eq ▸ hsub_le) (inv_nonneg.mpr hu.1.le)
  rw [mul_sub, inv_mul_cancel_left₀ hu.1.ne'] at hmul; linarith

private lemma ru_at_quantile_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    (P.map X).quantile (1 - u) + (∫ ω, max (X ω - (P.map X).quantile (1 - u)) 0 ∂P) / u =
      integratedQuantileFun P u X := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hμ : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hβ : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  set t := (P.map X).quantile (1 - u)
  have h_sdiff : ∫ s in Ioo 0 1, max ((P.map X).quantile s - t) 0 =
      ∫ s in Ioo (1 - u) 1, max ((P.map X).quantile s - t) 0 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo hβ.1.le le_rfl) fun s hs ↦
        max_eq_right (sub_nonpos.mpr (Measure.monotoneOn_quantile (P.map X) hs.1 hβ
          (not_lt.mp fun hlt ↦ hs.2 ⟨hlt, hs.1.2⟩)))
  have h_congr : ∫ s in Ioo (1 - u) 1, max ((P.map X).quantile s - t) 0 =
      ∫ s in Ioo (1 - u) 1, ((P.map X).quantile s - t) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ max_eq_left (sub_nonneg.mpr
      (Measure.monotoneOn_quantile (P.map X) hβ ⟨hβ.1.trans hs.1, hs.2⟩ hs.1.le))
  have hmap_int : ∫ ω, max (X ω - t) 0 ∂P = ∫ x, max (x - t) 0 ∂(P.map X) :=
    (integral_map hX.aemeasurable
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable).symm
  have hsub_eq := integral_quantile_sub_const hμ hβ t
  rw [sub_sub_cancel] at hsub_eq
  rw [integratedQuantileFun_apply, hmap_int, integral_max_eq_setIntegral_quantile, h_sdiff,
    h_congr, hsub_eq, div_eq_inv_mul, mul_sub, inv_mul_cancel_left₀ hu.1.ne', add_sub_cancel]

private lemma entropicQuantileFun_le_of_integrable {P : Measure Ω} {u : ℝ} {X : Ω → ℝ} {t : ℝ}
    (ht : 0 < t) (hexp : Integrable (fun ω ↦ Real.exp (t * X ω)) P) :
    entropicQuantileFun P u X ≤
      ((t⁻¹ * Real.log ((∫ ω, Real.exp (t * X ω) ∂P) / u) : ℝ) : EReal) := by
  rw [entropicQuantileFun_def]
  exact (iInf_le _ ⟨t, ht⟩).trans_eq (by simp only [hexp, ↓reduceIte])

private lemma quantileFun_le_entropicQuantileFun {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    (quantileFun P u X : EReal) ≤ entropicQuantileFun P u X := by
  rw [entropicQuantileFun_def]
  refine le_iInf fun t ↦ ?_
  by_cases hexp : Integrable (fun ω ↦ Real.exp (t.1 * X ω)) P
  · simp only [hexp, ↓reduceIte, EReal.coe_le_coe_iff]
    set q := quantileFun P u X; set Xm := hX.mk X
    have hX_ae : X =ᵐ[P] Xm := hX.ae_eq_mk
    have hexp_m : Integrable (fun ω ↦ Real.exp (t.1 * Xm ω)) P :=
      hexp.congr (hX_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
    let A : Set Ω := {ω | q ≤ Xm ω}
    have hA_ae : {ω | q ≤ X ω} =ᵐ[P] A :=
      hX_ae.mono fun ω hω ↦ by simp only [mem_ofPred_eq, A, hω]
    have huA : u ≤ P.real A := by
      rw [← measureReal_congr hA_ae]; exact (le_quantileFun_iff hu hX).mp le_rfl
    have hmarkov : Real.exp (t.1 * q) * u ≤ ∫ ω, Real.exp (t.1 * X ω) ∂P :=
      calc Real.exp (t.1 * q) * u
          ≤ Real.exp (t.1 * q) * P.real A := mul_le_mul_of_nonneg_left huA (Real.exp_pos _).le
        _ = ∫ _ in A, Real.exp (t.1 * q) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in A, Real.exp (t.1 * Xm ω) ∂P :=
            setIntegral_mono_on (integrableOn_const (by simp)) hexp_m.integrableOn
              (hX.measurable_mk measurableSet_Ici)
              fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω t.2.le)
        _ ≤ ∫ ω, Real.exp (t.1 * Xm ω) ∂P :=
            setIntegral_le_integral hexp_m (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        _ = ∫ ω, Real.exp (t.1 * X ω) ∂P :=
            integral_congr_ae (hX_ae.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
    have hlog := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hu.1).mpr hmarkov)
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr t.2.le)
    rwa [inv_mul_cancel_left₀ t.2.ne'] at hmul
  · simp only [hexp, ↓reduceIte]; exact le_top

private lemma ereal_le_of_forall_pos_le_add {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((b + ε : ℝ) : EReal)) : a ≤ (b : EReal) := by
  cases a using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le.mpr (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε)

/-! #### Main quantile and Appendix A theorems -/

/-- Integral representation of the integrated quantile function:
`Q^1_X(u) = u⁻¹ * ∫ s in (0, u), Q_X(s) ds` for `u ∈ (0, 1)` and integrable `X`. -/
theorem integratedQuantileFun_eq_avg_integral {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    integratedQuantileFun P u X = u⁻¹ * ∫ s in Set.Ioo (0 : ℝ) u, quantileFun P s X := by
  rw [integratedQuantileFun_apply]; congr 1
  have hae : (P.map X).quantile =ᵐ[volume.restrict (Ioo (1 - u) 1)] (P.map X).upperQuantile :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (sub_pos.mpr hu.2).le le_rfl)
      (upperQuantile_ae_eq_quantile_Ioo (P.map X)).symm
  have hmp := measurePreserving_sub_one_Ioo u
  have hm_pos : Measurable fun x : ℝ ↦ ENNReal.ofReal ((P.map X).upperQuantile x) :=
    ENNReal.measurable_ofReal.comp (Measure.measurable_upperQuantile _)
  have hm_neg : Measurable fun x : ℝ ↦ ENNReal.ofReal (-((P.map X).upperQuantile x)) :=
    ENNReal.measurable_ofReal.comp (Measure.measurable_upperQuantile _).neg
  rw [integral_congr_ae hae,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrableOn_upperQuantile_Ioo_sub_one hu hX),
    ← hmp.lintegral_comp hm_pos, ← hmp.lintegral_comp hm_neg]
  simp_rw [← quantileFun_apply]
  rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableOn_quantileFun_Ioo hu hX)]

/-- Rockafellar–Uryasev variational representation of the integrated quantile function:
for `u ∈ (0, 1)` and integrable `X`, `Q^1_X(u) = inf_{t ∈ ℝ} (t + E[(X - t)_+] / u)`. -/
theorem integratedQuantile_eq_variational {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    integratedQuantileFun P u X =
      sInf (Set.range fun t : ℝ ↦ t + (∫ ω, max (X ω - t) 0 ∂P) / u) := by
  have hmem : integratedQuantileFun P u X ∈
      Set.range fun t : ℝ ↦ t + (∫ ω, max (X ω - t) 0 ∂P) / u :=
    ⟨(P.map X).quantile (1 - u), ru_at_quantile_eq hu hX⟩
  have hlb : ∀ y ∈ Set.range fun t : ℝ ↦ t + (∫ ω, max (X ω - t) 0 ∂P) / u,
      integratedQuantileFun P u X ≤ y := by
        rintro _ ⟨t, rfl⟩; exact integratedQuantileFun_le_ru hu hX t
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

/-- Lower bound comparing the tail quantile and the integrated quantile: `Q_X(u) ≤ Q^1_X(u)`. -/
theorem quantile_le_integratedQuantile {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    quantileFun P u X ≤ integratedQuantileFun P u X := by
  have hmono : ∫ _ in Ioo 0 u, quantileFun P u X ≤ ∫ s in Ioo 0 u, quantileFun P s X :=
    setIntegral_mono_on (integrableOn_const (by simp)) (integrableOn_quantileFun_Ioo hu hX)
      measurableSet_Ioo fun s hs ↦ antitoneOn_quantileFun P X ⟨hs.1, hs.2.trans hu.2⟩ hu hs.2.le
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hu.1.le, smul_eq_mul] at hmono
  rw [integratedQuantileFun_eq_avg_integral hu hX]
  calc quantileFun P u X = u⁻¹ * (u * quantileFun P u X) := by
        rw [← mul_assoc, inv_mul_cancel₀ hu.1.ne', one_mul]
    _ ≤ u⁻¹ * ∫ s in Ioo 0 u, quantileFun P s X :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hu.1.le)

/-- Upper bound comparing the integrated quantile and the entropic quantile:
`Q^1_X(u) ≤ Q^∞_X(u)` in `EReal`. -/
theorem integratedQuantile_le_entropicQuantile {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    (integratedQuantileFun P u X : EReal) ≤ entropicQuantileFun P u X := by
  rw [entropicQuantileFun_def]
  refine le_iInf fun t ↦ ?_
  by_cases hexp : Integrable (fun ω ↦ Real.exp (t.1 * X ω)) P
  · simp only [hexp, ↓reduceIte, EReal.coe_le_coe_iff]
    set Z := ∫ ω, Real.exp (t.1 * X ω) ∂P
    have hZ_pos : 0 < Z := integral_exp_pos hexp
    set c : ℝ := t.1⁻¹ * Real.log (Z / u) - t.1⁻¹
    have hru := integratedQuantileFun_le_ru hu hX c
    have hpt : ∀ ω, max (X ω - c) 0 ≤ t.1⁻¹ * (u / Z * Real.exp (t.1 * X ω)) := fun ω ↦ by
      have hmax_exp : max (t.1 * X ω - Real.log (Z / u) + 1) 0 ≤
          Real.exp (t.1 * X ω - Real.log (Z / u)) :=
        max_le (by linarith [Real.add_one_le_exp (t.1 * X ω - Real.log (Z / u))])
          (Real.exp_pos _).le
      have hfactor : max (X ω - c) 0 = t.1⁻¹ * max (t.1 * X ω - Real.log (Z / u) + 1) 0 := by
        rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr t.2.le), mul_zero]
        congr 1; dsimp only [c]; field_simp [t.2.ne']; ring
      have hexp_eq : Real.exp (t.1 * X ω - Real.log (Z / u)) = u / Z * Real.exp (t.1 * X ω) := by
        rw [Real.exp_sub, Real.exp_log (div_pos hZ_pos hu.1), div_eq_mul_inv, inv_div, mul_comm]
      rw [hfactor, ← hexp_eq]
      exact mul_le_mul_of_nonneg_left hmax_exp (inv_nonneg.mpr t.2.le)
    have hint_le : ∫ ω, max (X ω - c) 0 ∂P ≤ t.1⁻¹ * u := by
      refine (integral_mono ((hX.sub (integrable_const c)).sup (integrable_zero Ω ℝ P))
        ((hexp.const_mul (u / Z)).const_mul t.1⁻¹) hpt).trans_eq ?_
      rw [integral_const_mul, integral_const_mul]
      change t.1⁻¹ * (u / Z * Z) = t.1⁻¹ * u
      rw [div_mul_cancel₀ _ hZ_pos.ne']
    have hdiv : (∫ ω, max (X ω - c) 0 ∂P) / u ≤ t.1⁻¹ := (div_le_iff₀ hu.1).mpr hint_le
    linarith
  · simp only [hexp, ↓reduceIte]; exact le_top

/-- Almost-sure monotonicity of the tail quantile function: `X ≤ᵐ[P] Y` implies
`Q_X(u) ≤ Q_Y(u)` for `u ∈ (0, 1)`. -/
theorem quantile_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ≤ᵐ[P] Y) : quantileFun P u X ≤ quantileFun P u Y := by
  have hux : u ≤ P.real {ω | quantileFun P u X ≤ X ω} := (le_quantileFun_iff hu hX).mp le_rfl
  have huy : P.real {ω | quantileFun P u X ≤ X ω} ≤ P.real {ω | quantileFun P u X ≤ Y ω} :=
    ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono_ae (hXY.mono fun _ hω hle ↦ hle.trans hω))
  exact (le_quantileFun_iff hu hY).mpr (hux.trans huy)

/-- Almost-sure monotonicity of the integrated quantile function: `X ≤ᵐ[P] Y` implies
`Q^1_X(u) ≤ Q^1_Y(u)` for `u ∈ (0, 1)` and integrable `X, Y`. -/
theorem integratedQuantile_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : X ≤ᵐ[P] Y) : integratedQuantileFun P u X ≤ integratedQuantileFun P u Y := by
  set t := (P.map Y).quantile (1 - u)
  have hmono : ∫ ω, max (X ω - t) 0 ∂P ≤ ∫ ω, max (Y ω - t) 0 ∂P :=
    integral_mono_ae ((hX.sub (integrable_const t)).sup (integrable_zero Ω ℝ P))
      ((hY.sub (integrable_const t)).sup (integrable_zero Ω ℝ P))
      (hXY.mono fun _ hω ↦ max_le_max_right 0 (sub_le_sub_right hω t))
  exact (integratedQuantileFun_le_ru hu hX t).trans
    ((add_le_add_right (div_le_div_of_nonneg_right hmono hu.1.le) t).trans_eq
      (ru_at_quantile_eq hu hY))

/-- Almost-sure monotonicity of the entropic quantile function: `X ≤ᵐ[P] Y` implies
`Q^∞_X(u) ≤ Q^∞_Y(u)` for `u > 0`. -/
theorem entropicQuantile_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ} (hu : 0 < u)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hXY : X ≤ᵐ[P] Y) :
    entropicQuantileFun P u X ≤ entropicQuantileFun P u Y := by
  rw [entropicQuantileFun_def, entropicQuantileFun_def]
  refine iInf_mono fun t ↦ ?_
  by_cases hexpY : Integrable (fun ω ↦ Real.exp (t.1 * Y ω)) P
  · have hXY_exp : ∀ᵐ ω ∂P, Real.exp (t.1 * X ω) ≤ Real.exp (t.1 * Y ω) :=
      hXY.mono fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω t.2.le)
    have hexpX : Integrable (fun ω ↦ Real.exp (t.1 * X ω)) P :=
      hexpY.mono' ((hX.const_mul t.1).exp.aestronglyMeasurable)
        (hXY_exp.mono fun _ hω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)
    simp only [hexpX, hexpY, ↓reduceIte, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (integral_exp_pos hexpX) hu)
      (div_le_div_of_nonneg_right (integral_mono_ae hexpX hexpY hXY_exp) hu.le))
      (inv_nonneg.mpr t.2.le)
  · simp only [hexpY, ↓reduceIte]; exact le_top

/-- Subadditivity of the integrated quantile function:
`Q^1_{X + Y}(u) ≤ Q^1_X(u) + Q^1_Y(u)` for `u ∈ (0, 1)` and integrable `X, Y`. -/
theorem integratedQuantile_add_le {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    integratedQuantileFun P u (X + Y) ≤
      integratedQuantileFun P u X + integratedQuantileFun P u Y := by
  set tX := (P.map X).quantile (1 - u); set tY := (P.map Y).quantile (1 - u)
  have hpt : ∀ ω, max ((X + Y) ω - (tX + tY)) 0 ≤ max (X ω - tX) 0 + max (Y ω - tY) 0 := fun ω ↦
    max_le ((by ring : X ω + Y ω - (tX + tY) = (X ω - tX) + (Y ω - tY)).trans_le
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hIX : Integrable (fun ω ↦ max (X ω - tX) 0) P :=
    (hX.sub (integrable_const tX)).sup (integrable_zero Ω ℝ P)
  have hIY : Integrable (fun ω ↦ max (Y ω - tY) 0) P :=
    (hY.sub (integrable_const tY)).sup (integrable_zero Ω ℝ P)
  have hint : ∫ ω, max ((X + Y) ω - (tX + tY)) 0 ∂P ≤
      (∫ ω, max (X ω - tX) 0 ∂P) + ∫ ω, max (Y ω - tY) 0 ∂P := by
    rw [← integral_add hIX hIY]
    exact integral_mono (((hX.add hY).sub (integrable_const (tX + tY))).sup
      (integrable_zero Ω ℝ P)) (hIX.add hIY) hpt
  exact (integratedQuantileFun_le_ru hu (hX.add hY) (tX + tY)).trans
    ((add_le_add_right (div_le_div_of_nonneg_right hint hu.1.le) _).trans_eq
      (by rw [← ru_at_quantile_eq hu hX, ← ru_at_quantile_eq hu hY]; ring))

/-- Subadditivity of the entropic quantile function:
`Q^∞_{X + Y}(u) ≤ Q^∞_X(u) + Q^∞_Y(u)` for `u ∈ (0, 1)`. -/
theorem entropicQuantile_add_le {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    entropicQuantileFun P u (X + Y) ≤
      entropicQuantileFun P u X + entropicQuantileFun P u Y := by
  have hX_nbot : entropicQuantileFun P u X ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans_le (quantileFun_le_entropicQuantileFun hu hX))
  have hY_nbot : entropicQuantileFun P u Y ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans_le (quantileFun_le_entropicQuantileFun hu hY))
  by_cases hX_top : entropicQuantileFun P u X = ⊤
  · rw [hX_top, EReal.top_add_of_ne_bot hY_nbot]; exact le_top
  by_cases hY_top : entropicQuantileFun P u Y = ⊤
  · rw [hY_top, EReal.add_top_of_ne_bot hX_nbot]; exact le_top
  set x₀ := (entropicQuantileFun P u X).toReal; set y₀ := (entropicQuantileFun P u Y).toReal
  have hX_coe : (x₀ : EReal) = entropicQuantileFun P u X := EReal.coe_toReal hX_top hX_nbot
  have hY_coe : (y₀ : EReal) = entropicQuantileFun P u Y := EReal.coe_toReal hY_top hY_nbot
  rw [← hX_coe, ← hY_coe, ← EReal.coe_add]
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hX_lt : entropicQuantileFun P u X < ((x₀ + ε / 2 : ℝ) : EReal) := by
    rw [← hX_coe, EReal.coe_lt_coe_iff]; linarith
  have hY_lt : entropicQuantileFun P u Y < ((y₀ + ε / 2 : ℝ) : EReal) := by
    rw [← hY_coe, EReal.coe_lt_coe_iff]; linarith
  rw [entropicQuantileFun_def] at hX_lt hY_lt
  obtain ⟨t₁, ht₁_lt⟩ := iInf_lt_iff.mp hX_lt
  obtain ⟨t₂, ht₂_lt⟩ := iInf_lt_iff.mp hY_lt
  have hexpX : Integrable (fun ω ↦ Real.exp (t₁.1 * X ω)) P := by
    by_contra h; simp only [h, ↓reduceIte] at ht₁_lt; exact not_top_lt ht₁_lt
  have hexpY : Integrable (fun ω ↦ Real.exp (t₂.1 * Y ω)) P := by
    by_contra h; simp only [h, ↓reduceIte] at ht₂_lt; exact not_top_lt ht₂_lt
  simp only [hexpX, ↓reduceIte, EReal.coe_lt_coe_iff] at ht₁_lt
  simp only [hexpY, ↓reduceIte, EReal.coe_lt_coe_iff] at ht₂_lt
  set t := t₁.1 * t₂.1 / (t₁.1 + t₂.1); have hsum_pos : 0 < t₁.1 + t₂.1 := add_pos t₁.2 t₂.2
  have ht_pos : 0 < t := div_pos (mul_pos t₁.2 t₂.2) hsum_pos
  set p := (t₁.1 + t₂.1) / t₂.1; set q := (t₁.1 + t₂.1) / t₁.1
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div t₂.2).mpr (by linarith [t₁.2]),
      by simp only [p, q]; field_simp [t₁.2.ne', t₂.2.ne']; ring⟩
  let F : Ω → ℝ := fun ω ↦ Real.exp (t * X ω); let G : Ω → ℝ := fun ω ↦ Real.exp (t * Y ω)
  have hFp_eq : ∀ ω, F ω ^ p = Real.exp (t₁.1 * X ω) := fun ω ↦ by
    simp only [F, p, t, ← Real.exp_mul]; congr 1; field_simp [t₂.2.ne', hsum_pos.ne']
  have hGq_eq : ∀ ω, G ω ^ q = Real.exp (t₂.1 * Y ω) := fun ω ↦ by
    simp only [G, q, t, ← Real.exp_mul]; congr 1; field_simp [t₁.2.ne', hsum_pos.ne']
  have hF_lp : MemLp F (ENNReal.ofReal p) P := by
    rw [← integrable_norm_rpow_iff ((hX.const_mul t).exp.aestronglyMeasurable)
      (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.pos.le]
    have hnorm_eq : (fun ω ↦ ‖F ω‖ ^ p) = fun ω ↦ Real.exp (t₁.1 * X ω) :=
      funext fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le, hFp_eq]
    rw [hnorm_eq]; exact hexpX
  have hG_lp : MemLp G (ENNReal.ofReal q) P := by
    rw [← integrable_norm_rpow_iff ((hY.const_mul t).exp.aestronglyMeasurable)
      (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.symm.pos.le]
    have hnorm_eq : (fun ω ↦ ‖G ω‖ ^ q) = fun ω ↦ Real.exp (t₂.1 * Y ω) :=
      funext fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le, hGq_eq]
    rw [hnorm_eq]; exact hexpY
  have hFG_eq : (fun ω ↦ F ω * G ω) = fun ω ↦ Real.exp (t * (X + Y) ω) :=
    funext fun ω ↦ by simp only [F, G, Pi.add_apply, ← Real.exp_add, mul_add]
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hF_lp hG_lp
  have hexpXY : Integrable (fun ω ↦ Real.exp (t * (X + Y) ω)) P := by
    refine ((hexpX.const_mul p⁻¹).add (hexpY.const_mul q⁻¹)).mono'
      (((hX.add hY).const_mul t).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hpq.pos.le)
      (inv_nonneg.mpr hpq.symm.pos.le) (Real.exp_pos (t₁.1 * X ω)).le
      (Real.exp_pos (t₂.1 * Y ω)).le hpq.inv_add_inv_eq_one
    have h1 : Real.exp (t₁.1 * X ω) ^ p⁻¹ = F ω := by
      simp only [F, p, t, ← Real.exp_mul]; congr 1; field_simp [t₂.2.ne', hsum_pos.ne']
    have h2 : Real.exp (t₂.1 * Y ω) ^ q⁻¹ = G ω := by
      simp only [G, q, t, ← Real.exp_mul]; congr 1; field_simp [t₁.2.ne', hsum_pos.ne']
    rwa [h1, h2, congrFun hFG_eq ω] at hgm
  change ∫ ω, F ω * G ω ∂P ≤ (∫ ω, F ω ^ p ∂P) ^ (1 / p) * (∫ ω, G ω ^ q ∂P) ^ (1 / q) at hholder
  rw [hFG_eq, funext hFp_eq, funext hGq_eq] at hholder
  have hZX_pos := integral_exp_pos hexpX; have hZY_pos := integral_exp_pos hexpY
  have hu_split : u = u ^ (1 / p) * u ^ (1 / q) := by
    rw [← Real.rpow_add hu.1, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hdiv : (∫ ω, Real.exp (t * (X + Y) ω) ∂P) / u ≤
      ((∫ ω, Real.exp (t₁.1 * X ω) ∂P) / u) ^ (1 / p) *
        ((∫ ω, Real.exp (t₂.1 * Y ω) ∂P) / u) ^ (1 / q) := by
    rw [Real.div_rpow hZX_pos.le hu.1.le, Real.div_rpow hZY_pos.le hu.1.le, div_mul_div_comm,
      ← hu_split]
    exact div_le_div_of_nonneg_right hholder hu.1.le
  have hlog := Real.log_le_log (div_pos (integral_exp_pos hexpXY) hu.1) hdiv
  rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hZX_pos hu.1) _).ne'
      (Real.rpow_pos_of_pos (div_pos hZY_pos hu.1) _).ne',
    Real.log_rpow (div_pos hZX_pos hu.1), Real.log_rpow (div_pos hZY_pos hu.1)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht_pos.le)
  have hinv_p : t⁻¹ * (1 / p) = t₁.1⁻¹ := by
    dsimp only [t, p]; field_simp [t₁.2.ne', t₂.2.ne', hsum_pos.ne']
  have hinv_q : t⁻¹ * (1 / q) = t₂.1⁻¹ := by
    dsimp only [t, q]; field_simp [t₁.2.ne', t₂.2.ne', hsum_pos.ne']
  rw [mul_add, ← mul_assoc, hinv_p, ← mul_assoc, hinv_q] at hmul
  refine (entropicQuantileFun_le_of_integrable ht_pos hexpXY).trans ?_
  rw [EReal.coe_le_coe_iff]; linarith

/-- Chernoff-type tail bound for the entropic quantile function:
`P(X > Q^∞_X(u)) ≤ u` for all `u ∈ (0, 1]`. -/
theorem measureReal_gt_entropicQuantile_le {P : Measure Ω} [IsProbabilityMeasure P] {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    P.real {ω | entropicQuantileFun P u X < (X ω : EReal)} ≤ u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · exact measureReal_le_one
  · have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu1⟩
    have hsub : {ω | entropicQuantileFun P u X < (X ω : EReal)} ⊆
        {ω | quantileFun P u X < X ω} := fun ω hω ↦
      EReal.coe_lt_coe_iff.mp ((quantileFun_le_entropicQuantileFun hu_ioo hX).trans_lt hω)
    exact (measureReal_mono hsub).trans (measureReal_gt_quantileFun_le hu_ioo hX)

end Quantiles

section SubmartingaleQuantiles

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurable_partialSups_of_submartingale {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ P) (n : ℕ) : Measurable (partialSups S n) := by
  induction n with
  | zero => rw [partialSups_zero]; exact (hS.stronglyAdapted 0).measurable.mono (ℱ.le 0) le_rfl
  | succ k ih =>
    rw [← Order.succ_eq_add_one, partialSups_succ]
    exact ih.max ((hS.stronglyAdapted (k + 1)).measurable.mono (ℱ.le (k + 1)) le_rfl)

private lemma submartingale_quantile_partialSups_le_integratedQuantile {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Submartingale S ℱ P) (hS0 : 0 ≤ S) (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    quantileFun P u (partialSups S n) ≤ integratedQuantileFun P u (S n) := by
  set Mstar : Ω → ℝ := partialSups S n
  have hM_meas : Measurable Mstar := measurable_partialSups_of_submartingale hS n
  set q : ℝ := quantileFun P u Mstar
  have hq_nn : 0 ≤ q := by
    rw [← quantileFun_zero P hu]
    exact quantile_mono_ae hu aemeasurable_const hM_meas.aemeasurable
      (ae_of_all _ fun ω ↦ (hS0 0 ω).trans (le_partialSups_of_le (fun k ω' ↦ S k ω')
        (Nat.zero_le n) ω))
  let A : Set Ω := {ω | q ≤ Mstar ω}
  have huA : u ≤ P.real A := (le_quantileFun_iff hu hM_meas.aemeasurable).mp le_rfl
  have hA_pos : 0 < P.real A := hu.1.trans_le huA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hM_meas
  let q_nn : ℝ≥0 := ⟨q, hq_nn⟩
  have hdoob_enn : (q_nn : ℝ≥0∞) * P A ≤ ENNReal.ofReal (∫ ω in A, S n ω ∂P) := by
    rw [show A = {ω | ∃ i ∈ Finset.Iic n, q ≤ S i ω} from by
      ext ω; simp only [A, Mstar, mem_ofPred_eq, partialSups_apply, Finset.sup'_apply,
        Finset.le_sup'_iff]]
    exact hS.mul_measure_exists_mem_le_le_setIntegral hS0 q_nn
      (F := Finset.Iic n) (T := n) fun i hi ↦ Finset.mem_Iic.mp hi
  have hdoob : q * P.real A ≤ ∫ ω in A, S n ω ∂P := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob_enn
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
      ENNReal.toReal_ofReal (setIntegral_nonneg hAm fun ω _ ↦ hS0 n ω)] at htoReal
  have hSn_int : Integrable (S n) P := hS.integrable n
  set t : ℝ := (P.map (S n)).quantile (1 - u)
  have hmax_int : Integrable (fun ω ↦ max (S n ω - t) 0) P :=
    (hSn_int.sub (integrable_const t)).sup (integrable_zero Ω ℝ P)
  have hset_le : ∫ ω in A, S n ω ∂P ≤ t * P.real A + ∫ ω, max (S n ω - t) 0 ∂P := by
    have h1 : ∫ ω in A, S n ω ∂P ≤ ∫ ω in A, (t + max (S n ω - t) 0) ∂P :=
      setIntegral_mono_on hSn_int.integrableOn ((integrable_const t).add hmax_int).integrableOn
        hAm fun ω _ ↦ by linarith [le_max_left (S n ω - t) 0]
    have h2 : ∫ ω in A, (t + max (S n ω - t) 0) ∂P =
        t * P.real A + ∫ ω in A, max (S n ω - t) 0 ∂P := by
      rw [integral_add (integrableOn_const (by simp)) hmax_int.integrableOn, setIntegral_const,
        smul_eq_mul, mul_comm]
    have h3 : ∫ ω in A, max (S n ω - t) 0 ∂P ≤ ∫ ω, max (S n ω - t) 0 ∂P :=
      setIntegral_le_integral hmax_int (ae_of_all _ fun _ ↦ le_max_right _ _)
    linarith
  have hdiv : q ≤ t + (P.real A)⁻¹ * ∫ ω, max (S n ω - t) 0 ∂P := by
    have hmul := mul_le_mul_of_nonneg_left (hdoob.trans hset_le) (inv_nonneg.mpr hA_pos.le)
    have hinv_lhs : (P.real A)⁻¹ * (q * P.real A) = q := by field_simp [hA_pos.ne']
    have hinv_rhs : (P.real A)⁻¹ * (t * P.real A + ∫ ω, max (S n ω - t) 0 ∂P) =
        t + (P.real A)⁻¹ * ∫ ω, max (S n ω - t) 0 ∂P := by
      rw [mul_add, ← mul_assoc, mul_comm (P.real A)⁻¹ t, mul_assoc, inv_mul_cancel₀ hA_pos.ne',
        mul_one]
    rwa [hinv_lhs, hinv_rhs] at hmul
  calc q ≤ t + (P.real A)⁻¹ * ∫ ω, max (S n ω - t) 0 ∂P := hdiv
    _ ≤ t + u⁻¹ * ∫ ω, max (S n ω - t) 0 ∂P := add_le_add_right
        (mul_le_mul_of_nonneg_right (inv_anti₀ hu.1 huA)
          (integral_nonneg fun _ ↦ le_max_right _ _)) t
    _ = t + (∫ ω, max (S n ω - t) 0 ∂P) / u := by rw [div_eq_inv_mul]
    _ = integratedQuantileFun P u (S n) := ru_at_quantile_eq hu hSn_int

/-- Submartingale quantile maximal inequality: for any nonnegative discrete-time submartingale `S`
on a probability space and `u ∈ (0, 1)`, the tail quantile of `max_{1 ≤ i ≤ n} S i` (defaulting to
`0` at `n = 0`) is bounded above by the integrated quantile `Q^1_{S_n}(u)`. -/
theorem submartingale_quantile_max_le_integratedQuantile {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ P) (hS0 : 0 ≤ S) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    quantileFun P u (fun ω ↦ if h : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ S i ω) else 0) ≤
      integratedQuantileFun P u (S n) := by
  by_cases hn : 1 ≤ n
  · rw [show (fun ω ↦ if h : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ S i ω) else 0) =
        fun ω ↦ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ S i ω) from
      funext fun _ ↦ by simp only [hn, ↓reduceDIte]]
    have hM_meas : Measurable (fun ω ↦
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ S i ω)) := by
      simpa only [← Finset.sup'_apply] using
        Finset.measurable_sup' _ fun i _ ↦ (hS.stronglyAdapted i).measurable.mono (ℱ.le i) le_rfl
    have hle : (fun ω ↦ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ S i ω)) ≤ᵐ[P]
        partialSups S n := ae_of_all _ fun ω ↦ Finset.sup'_le _ _ fun i hi ↦
      le_partialSups_of_le (fun k ω' ↦ S k ω') (Finset.mem_Icc.mp hi).2 ω
    exact (quantile_mono_ae hu hM_meas.aemeasurable
      (measurable_partialSups_of_submartingale hS n).aemeasurable hle).trans
      (submartingale_quantile_partialSups_le_integratedQuantile hS hS0 n hu)
  · rw [show (fun ω ↦ if h : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ S i ω) else 0) = 0 from
      funext fun _ ↦ by simp only [hn, ↓reduceDIte, Pi.zero_apply], quantileFun_zero P hu]
    have h0 : Integrable (0 : Ω → ℝ) P := integrable_zero Ω ℝ P
    have hq0 : integratedQuantileFun P u (0 : Ω → ℝ) = 0 := by
      have h1 := quantile_le_integratedQuantile hu h0
      rw [quantileFun_zero P hu] at h1
      have h2 := integratedQuantileFun_le_ru hu h0 0
      simp only [Pi.zero_apply, sub_zero, max_self, integral_zero, zero_div, add_zero] at h2
      exact le_antisymm h2 h1
    rw [← hq0]
    exact integratedQuantile_mono_ae hu h0 (hS.integrable n) (ae_of_all _ fun ω ↦ hS0 n ω)

end SubmartingaleQuantiles

/-! ### Technical inequalities (Appendix B) -/

/-- Logarithmic-power upper bound: for all `x > 0` and `q > 0`, `log x ≤ (q / e) * x ^ (1 / q)`. -/
theorem log_le_div_exp_mul_rpow {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    Real.log x ≤ (q / Real.exp 1) * x ^ (1 / q) :=
  Real.log_le_div_exp_mul_rpow hx hq

/-- Closed-form infimum identity of Bercu–Delyon–Rio:
for `c > 0`, `x > 0`, and `v ≥ 0`,
`inf_{0 < t < c⁻¹} (v * t / (2 * (1 - c * t)) + x / t) = c * x + √(2 * x * v)`. -/
theorem sInf_bercu_eq {c x v : ℝ} (hc : 0 < c) (hx : 0 < x) (hv : 0 ≤ v) :
    sInf ((fun t : ℝ ↦ v * t / (2 * (1 - c * t)) + x / t) '' Set.Ioo 0 c⁻¹) =
      c * x + √(2 * x * v) :=
  ProbabilityTheory.sInf_bercu_eq hc hx hv

end Papers.arxiv_2512_10012
