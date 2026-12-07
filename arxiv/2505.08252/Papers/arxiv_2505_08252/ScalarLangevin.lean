module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuf Fayziev, Shakhnoza Jumaeva, "On the
   Cauchy problem for the Langevin-type fractional equation", arXiv:2505.08252v1,
   https://arxiv.org/abs/2505.08252v1, DOI: https://doi.org/10.29229/uzmj.2025-2-10. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Papers.arxiv_2505_08252.MittagLefflerEstimates
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

/-!
# Scalar Fractional Langevin Cauchy Problem

Formalizes the scalar fractional Langevin Cauchy problem (Lemma 2.5, Eq. (2.1)):
$$D_t^\beta(D_t^\alpha y(t)) + \lambda D_t^\beta y(t) = f(t), \quad 0 < t \le T, \qquad
  y(+0) = \varphi, \quad D_t^\alpha y(+0) = \psi,$$
for $0 < \alpha < 1$, $0 < \beta < 1$, $\lambda \in \mathbb{R}$, $\varphi, \psi \in \mathbb{C}$,
and $f \in C([0, T]; \mathbb{C})$, with explicit solution
$$y(t) = \varphi E_{\alpha, 1}(-\lambda t^\alpha) + (\psi + \lambda \varphi) t^\alpha
  E_{\alpha, \alpha + 1}(-\lambda t^\alpha) + \int_0^t (t - \eta)^{\alpha + \beta - 1}
  E_{\alpha, \alpha + \beta}(-\lambda(t - \eta)^\alpha) f(\eta)\,\mathrm{d}\eta.$$

## Main declarations

* `Papers.arxiv_2505_08252.Complex.mittagLefflerOne_neg_add_mul`: exact identity
  $E_{\alpha, 1}(-z) + z E_{\alpha, \alpha + 1}(-z) = 1$.
* `Papers.arxiv_2505_08252.Complex.scalarLangevinSol`,
  `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_def`,
  `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_eq_add_prabhakarIntegral`,
  `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_eq_const_add`: explicit scalar Langevin
  solution and its Prabhakar-integral and reduced forms.
* `Papers.arxiv_2505_08252.Complex.continuousOn_scalarLangevinSol`,
  `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_zero`,
  `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_integral_eq`,
  `Papers.arxiv_2505_08252.Complex.eq_scalarLangevinSol_of_integral_eq`:
  continuity, initial value, Volterra integral equation, and uniqueness.
* `Papers.arxiv_2505_08252.Complex.IsRegularizedScalarLangevinSol`,
  `Papers.arxiv_2505_08252.Complex.scalarLangevinBetaDeriv`,
  `Papers.arxiv_2505_08252.Complex.scalarLangevinSol_isRegularizedScalarLangevinSol`,
  `Papers.arxiv_2505_08252.Complex.eq_scalarLangevinSol_of_isRegularizedScalarLangevinSol`:
  existence and uniqueness of regularized Caputo solutions for all continuous
  $f \in C([0, T]; \mathbb{C})$, with separated continuous $\beta$-derivatives on $(0, T]$.
* `Papers.arxiv_2505_08252.Complex.IsStrictScalarLangevinSol`,
  `Papers.arxiv_2505_08252.Complex.IsStrictScalarLangevinSol.toRegularized`,
  `Papers.arxiv_2505_08252.Complex.eq_scalarLangevinSol_of_isStrictScalarLangevinSol`: literal
  Bochner Caputo solution predicate, embedding into regularized solutions, and unconditional
  uniqueness (strict existence theorems for $C^1$ and homogeneous forcing live in
  `ScalarLangevinStrict.lean`).

## Source correspondence

* `main.tex`: Section 2, Lemma 2.5 and Eq. (2.1).
-/

public section

namespace Papers.arxiv_2505_08252

noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped _root_.Real

namespace Complex
open _root_.Complex

/-! ### Helper Identities and Complex AC Integration -/

/-- Fundamental parameter-shift identity $E_{\alpha, 1}(-z) + z E_{\alpha, \alpha + 1}(-z) = 1$
for $\mathrm{Re}(\alpha) > 0$ and $z \in \mathbb{C}$. -/
theorem mittagLefflerOne_neg_add_mul {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    mittagLefflerOne α (-z) + z * mittagLeffler α (α + 1) (-z) = 1 := by
  have h := mul_mittagLeffler_add_left hα 1 (-z)
  rw [Gamma_one, inv_one, neg_mul] at h
  rw [mittagLefflerOne_def]; linear_combination -h

lemma scalarHomog_eq_const {α : ℝ} (hα : 0 < α) (lam : ℝ) (φ : ℂ) (t : ℝ) :
    φ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
      ((lam : ℂ) * φ) * ((t ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) = φ := by
  have h1 := mittagLefflerOne_neg_add_mul (α := (α : ℂ)) (by simpa using hα)
    ((lam * t ^ α : ℝ) : ℂ)
  rw [mittagLefflerOne_def, show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; rfl] at h1
  calc φ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
        ((lam : ℂ) * φ) * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))
      = φ * (mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
          ((lam * t ^ α : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) := by
        push_cast; ring
    _ = φ * 1 := by rw [h1]
    _ = φ := mul_one φ

lemma prabhakarKernel_one_ofReal_eq {α μ lam s : ℝ} :
    ((Real.prabhakarKernel α μ (-lam) 1 s : ℝ) : ℂ) =
      ((s ^ (μ - 1) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * s ^ α : ℝ) : ℂ)) := by
  rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, Complex.ofReal_mul,
    Complex.ofReal_mittagLeffler, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_mul,
    neg_mul]

private lemma complex_ae_differentiableAt_and_ftc_of_ac {c : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : AbsolutelyContinuousOnInterval c a b) :
    (∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ c t) ∧
      IntervalIntegrable (deriv c) volume a b ∧
      (∀ t ∈ Icc a b, ∫ s in a..t, deriv c s = c t - c a) := by
  have hre : AbsolutelyContinuousOnInterval (fun t ↦ (c t).re) a b :=
    reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hc
  have him : AbsolutelyContinuousOnInterval (fun t ↦ (c t).im) a b :=
    imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hc
  have hsum_fn : (fun s ↦ ((c s).re : ℂ) + ((c s).im : ℂ) * I) = c := by
    ext s; exact re_add_im (c s)
  have hderiv_eq : ∀ᵐ t, t ∈ uIcc a b → deriv c t =
      ((deriv (fun s ↦ (c s).re) t : ℝ) : ℂ) +
        ((deriv (fun s ↦ (c s).im) t : ℝ) : ℂ) * I := by
    filter_upwards [hre.ae_differentiableAt, him.ae_differentiableAt] with t htr hti ht
    have h1 : HasDerivAt (fun s ↦ ((c s).re : ℂ)) ((deriv (fun s ↦ (c s).re) t : ℝ) : ℂ) t := by
      convert (ofRealCLM.hasFDerivAt.comp_hasDerivAt t (htr ht).hasDerivAt); all_goals simp
    have h2 : HasDerivAt (fun s ↦ ((c s).im : ℂ) * I)
        (((deriv (fun s ↦ (c s).im) t : ℝ) : ℂ) * I) t := by
      convert ((ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hti ht).hasDerivAt).mul_const I); all_goals simp
    have htot := h1.add h2
    change HasDerivAt (fun s ↦ ((c s).re : ℂ) + ((c s).im : ℂ) * I) _ t at htot
    rw [hsum_fn] at htot; exact htot.deriv
  have hint_re : IntervalIntegrable (fun t ↦ ((deriv (fun s ↦ (c s).re) t : ℝ) : ℂ)) volume a b :=
    ⟨ofRealCLM.integrable_comp hre.intervalIntegrable_deriv.1,
      ofRealCLM.integrable_comp hre.intervalIntegrable_deriv.2⟩
  have hint_im :
      IntervalIntegrable (fun t ↦ ((deriv (fun s ↦ (c s).im) t : ℝ) : ℂ) * I) volume a b :=
    ⟨(ofRealCLM.integrable_comp him.intervalIntegrable_deriv.1).mul_const I,
      (ofRealCLM.integrable_comp him.intervalIntegrable_deriv.2).mul_const I⟩
  refine ⟨by filter_upwards [hre.ae_differentiableAt, him.ae_differentiableAt] with t htr hti ht
             rw [← hsum_fn]; exact (ofRealCLM.differentiableAt.comp t (htr ht)).add
               ((ofRealCLM.differentiableAt.comp t (hti ht)).mul_const I),
    (hint_re.add hint_im).congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact hderiv_eq.mono fun t ht hm ↦ (ht (uIoc_subset_uIcc hm)).symm), fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hre_c : ∫ x in a..t, ((deriv (fun s ↦ (c s).re) x : ℝ) : ℂ) =
      ((∫ x in a..t, deriv (fun s ↦ (c s).re) x : ℝ) : ℂ) := by
    convert ofRealCLM.intervalIntegral_comp_comm
      (hre.intervalIntegrable_deriv.mono_set hsub); all_goals simp
  have him_c : ∫ x in a..t, ((deriv (fun s ↦ (c s).im) x : ℝ) : ℂ) =
      ((∫ x in a..t, deriv (fun s ↦ (c s).im) x : ℝ) : ℂ) := by
    convert ofRealCLM.intervalIntegral_comp_comm
      (him.intervalIntegrable_deriv.mono_set hsub); all_goals simp
  rw [intervalIntegral.integral_congr_ae
      (hderiv_eq.mono fun _ hs hm ↦ hs (hsub (uIoc_subset_uIcc hm))),
    intervalIntegral.integral_add (hint_re.mono_set hsub) (hint_im.mono_set hsub),
    intervalIntegral.integral_mul_const, hre_c, him_c,
    (hre.mono hsub).integral_deriv_eq_sub, (him.mono hsub).integral_deriv_eq_sub]
  apply Complex.ext <;> simp

lemma intervalIntegral_eq_sub_of_continuousOn_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F q : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hF_cont : ContinuousOn F (Icc 0 T)) (hq_int : IntervalIntegrable q volume 0 T)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt F (q t) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, q s = F t - F 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT, uIcc_of_le ht_pos.le]; exact Icc_subset_Icc_right ht.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos
    (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩) (hq_int.mono_set hsub) ?_ ?_
  · exact (hF_cont.continuousWithinAt ⟨le_rfl, hT⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
        ⟨Iio t, isOpen_Iio, ht_pos, fun _ hx ↦ ⟨hx.2.le, hx.1.le.trans ht.2⟩⟩))
  · exact (hF_cont.continuousWithinAt ht).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
        ⟨Ioi 0, isOpen_Ioi, ht_pos, fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans ht.2⟩⟩))

lemma riemannLiouvilleIntegral_one_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {t : ℝ} (ht : 0 ≤ t) :
    riemannLiouvilleIntegral 1 0 g t = ∫ s in (0 : ℝ)..t, g s := by
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]

theorem hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (riemannLiouvilleIntegral 1 0 g) (g t) t := by
  let gext : ℝ → E := fun s ↦ g (max 0 (min T s))
  have hgext : Continuous gext := hg.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le (ht.1.trans ht.2).le (min_le_left _ _)⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (hgext.intervalIntegrable 0 t)
    hgext.aestronglyMeasurable.stronglyMeasurableAtFilter hgext.continuousAt
  rw [show gext t = g t by simp [gext, min_eq_right ht.2.le, max_eq_right ht.1.le]] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [riemannLiouvilleIntegral_one_eq_intervalIntegral hs.1.le]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hs.1.le] at hu
  have huT : u ≤ T := le_trans hu.2 hs.2.le
  dsimp only [gext]
  rw [min_eq_right huT, max_eq_right hu.1]

private lemma riemannLiouvilleIntegral_one_add_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α T : ℝ} (hα : 0 < α) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannLiouvilleIntegral (1 + α) 0 g t =
      riemannLiouvilleIntegral 1 0 (riemannLiouvilleIntegral α 0 g) t :=
  (riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hα hg ht).symm

private lemma setIntegral_Ioo_indicator_lt_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t s : ℝ} (hs : s ∈ Ioo 0 t) (F : ℝ × ℝ → E) :
    (∫ u in Ioo 0 t, ({p : ℝ × ℝ | p.2 < p.1}.indicator F) (s, u)) =
      ∫ u in Ioo 0 s, F (s, u) := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1; ext u
  by_cases hu : u ∈ Ioo 0 t <;> by_cases hus : u < s
  · rw [indicator_of_mem hu, indicator_of_mem (show (s, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from hus),
      indicator_of_mem (show u ∈ Ioo 0 s from ⟨hu.1, hus⟩)]
  · rw [indicator_of_mem hu,
      indicator_of_notMem (show (s, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from hus),
      indicator_of_notMem (show u ∉ Ioo 0 s from fun h ↦ hus h.2)]
  · rw [indicator_of_notMem hu,
      indicator_of_notMem (show u ∉ Ioo 0 s from fun h ↦ hu ⟨h.1, h.2.trans hs.2⟩)]
  · rw [indicator_of_notMem hu,
      indicator_of_notMem (show u ∉ Ioo 0 s from fun h ↦ hus h.2)]

private lemma setIntegral_Ioo_indicator_lt_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t u : ℝ} (hu : u ∈ Ioo 0 t) (F : ℝ × ℝ → E) :
    (∫ s in Ioo 0 t, ({p : ℝ × ℝ | p.2 < p.1}.indicator F) (s, u)) =
      ∫ s in Ioo u t, F (s, u) := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1; ext s
  by_cases hs : s ∈ Ioo 0 t <;> by_cases hus : u < s
  · rw [indicator_of_mem hs, indicator_of_mem (show (s, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from hus),
      indicator_of_mem (show s ∈ Ioo u t from ⟨hus, hs.2⟩)]
  · rw [indicator_of_mem hs,
      indicator_of_notMem (show (s, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from hus),
      indicator_of_notMem (show s ∉ Ioo u t from fun h ↦ hus h.1)]
  · rw [indicator_of_notMem hs,
      indicator_of_notMem (show s ∉ Ioo u t from fun h ↦ hs ⟨hu.1.trans h.1, h.2⟩)]
  · rw [indicator_of_notMem hs,
      indicator_of_notMem (show s ∉ Ioo u t from fun h ↦ hus h.1)]

private lemma integrable_triangle_kernel_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ t : ℝ} (hσ : 0 < σ) (g : ℝ → E)
    (hg_int : IntegrableOn g (Ioo 0 t)) :
    Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
      ((p.1 - p.2) ^ (σ - 1) / Real.Gamma σ) • g p.2)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G : ℝ × ℝ → E := fun p ↦ ((p.1 - p.2) ^ (σ - 1) / Real.Gamma σ) • g p.2
  have hmeas : AEStronglyMeasurable (S.indicator G)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
    (((((measurable_fst.sub measurable_snd).pow_const _).div_const _).aestronglyMeasurable).smul
      hg_int.1.comp_snd).indicator hS
  rw [integrable_prod_iff' hmeas]
  have hslice_u : ∀ u ∈ Ioo 0 t, IntegrableOn (fun s ↦ G (s, u)) (Ioo u t) := fun u hu ↦ by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (s - u) ^ (σ - 1)) volume u t := by
      simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - u)
        (r := σ - 1) (by linarith)).comp_sub_right u)
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).1 h1).div_const
      (Real.Gamma σ)).smul_const (g u)
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
      exact hslice_u u hu)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hus : u < s
    · simp [S, G, hus, hs.2]
    · simp [S, hus]
  · have hdom : IntegrableOn (fun u ↦ (t ^ σ / Real.Gamma (σ + 1)) * ‖g u‖) (Ioo 0 t) :=
      hg_int.norm.const_mul _
    refine hdom.mono' hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hsub_u : (∫ s in Ioo 0 t, ‖S.indicator G (s, u)‖) = ∫ s in Ioo u t, ‖G (s, u)‖ := by
      simpa only [norm_indicator_eq_indicator_norm] using
        setIntegral_Ioo_indicator_lt_left hu (fun p ↦ ‖G p‖)
    rw [hsub_u]
    have hcomp : ∫ s in Ioo u t, ‖G (s, u)‖ =
        ((t - u) ^ σ / Real.Gamma (σ + 1)) * ‖g u‖ := by
      simp_rw [G, norm_smul, Real.norm_eq_abs, integral_mul_const]
      congr 1
      have hpos : ∫ s in Ioo u t, |(s - u) ^ (σ - 1) / Real.Gamma σ| =
          ∫ s in Ioo u t, (s - u) ^ (σ - 1) / Real.Gamma σ :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.1).le _) hG.le)
      rw [hpos, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
          (fun r : ℝ ↦ r ^ (σ - 1)) u, sub_self, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, Real.Gamma_add_one hσ.ne']
      field_simp [hσ.ne', hG.ne']
    rw [hcomp]
    have hG1 : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
    gcongr
    · linarith [hu.2]
    · linarith [hu.1]

private lemma integrable_triangle_kernel_left_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ t : ℝ} (hσ : 0 < σ) (_ht : 0 < t) {g : ℝ → E}
    (hg_int : IntegrableOn g (Ioo 0 t)) :
    Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
      ((t - p.1) ^ (σ - 1) / Real.Gamma σ) • g p.2)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
  have hG1 : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G : ℝ × ℝ → E := fun p ↦ ((t - p.1) ^ (σ - 1) / Real.Gamma σ) • g p.2
  have hmeas : AEStronglyMeasurable (S.indicator G)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
    (((((measurable_const.sub measurable_fst).pow_const _).div_const _).aestronglyMeasurable).smul
      hg_int.1.comp_snd).indicator hS
  rw [integrable_prod_iff' hmeas]
  have hslice_u : ∀ u ∈ Ioo 0 t, IntegrableOn (fun s ↦ G (s, u)) (Ioo u t) := fun u hu ↦ by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (σ - 1)) volume u t := by
      simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - u)
        (r := σ - 1) (by linarith)).comp_sub_left t).symm
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).1 h1).div_const
      (Real.Gamma σ)).smul_const (g u)
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
      exact hslice_u u hu)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hus : u < s
    · simp [S, G, hus, hs.2]
    · simp [S, hus]
  · have hdom : IntegrableOn (fun u ↦ (t ^ σ / Real.Gamma (σ + 1)) * ‖g u‖) (Ioo 0 t) :=
      hg_int.norm.const_mul _
    refine hdom.mono' hmeas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hsub_u : (∫ s in Ioo 0 t, ‖S.indicator G (s, u)‖) = ∫ s in Ioo u t, ‖G (s, u)‖ := by
      simpa only [norm_indicator_eq_indicator_norm] using
        setIntegral_Ioo_indicator_lt_left hu (fun p ↦ ‖G p‖)
    rw [hsub_u]
    have hcomp : ∫ s in Ioo u t, ‖G (s, u)‖ =
        ((t - u) ^ σ / Real.Gamma (σ + 1)) * ‖g u‖ := by
      simp_rw [G, norm_smul, Real.norm_eq_abs, integral_mul_const]
      congr 1
      have hpos : ∫ s in Ioo u t, |(t - s) ^ (σ - 1) / Real.Gamma σ| =
          ∫ s in Ioo u t, (t - s) ^ (σ - 1) / Real.Gamma σ :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)
      rw [hpos, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
          (fun r : ℝ ↦ r ^ (σ - 1)) t, sub_self, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, Real.Gamma_add_one hσ.ne']
      field_simp [hσ.ne', hG.ne']
    rw [hcomp]
    gcongr
    · linarith [hu.2]
    · linarith [hu.1]

private lemma integrableOn_riemannLiouvilleIntegral_of_intervalIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ T : ℝ} (hσ : 0 < σ)
    (hT : 0 ≤ T) {g : ℝ → E} (hg : IntervalIntegrable g volume 0 T) :
    IntegrableOn (riemannLiouvilleIntegral σ 0 g) (Ioo 0 T) := by
  rcases hT.eq_or_lt with rfl | _
  · simp
  have hg_int : IntegrableOn g (Ioo 0 T) := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1 hg
  have hprod := (integrable_triangle_kernel_Ioo hσ g hg_int).integral_prod_left
  refine hprod.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [riemannLiouvilleIntegral_def]
  exact setIntegral_Ioo_indicator_lt_right hs
    (fun p ↦ ((p.1 - p.2) ^ (σ - 1) / Real.Gamma σ) • g p.2)

private lemma riemannLiouvilleIntegral_of_deriv_eq_of_ac {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T) {h : ℝ → E}
    (hh_int : IntervalIntegrable (deriv h) volume 0 T)
    (hh_ftc : ∀ s ∈ Icc 0 T, ∫ u in (0 : ℝ)..s, deriv h u = h s - h 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannLiouvilleIntegral σ 0 (fun s ↦ h s - h 0) t =
      ∫ s in (0 : ℝ)..t, riemannLiouvilleIntegral σ 0 (deriv h) s := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
  have hdu_int : IntegrableOn (deriv h) (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1 hh_int).mono_set
      (Ioo_subset_Ioo_right ht.2)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let G₁ : ℝ × ℝ → E := fun p ↦ ((t - p.1) ^ (σ - 1) / Real.Gamma σ) • deriv h p.2
  let G₂ : ℝ × ℝ → E := fun p ↦ ((p.1 - p.2) ^ (σ - 1) / Real.Gamma σ) • deriv h p.2
  have hprod₁ := integrable_triangle_kernel_left_Ioo hσ ht_pos hdu_int
  have hprod₂ := integrable_triangle_kernel_Ioo hσ (deriv h) hdu_int
  have hlhs : riemannLiouvilleIntegral σ 0 (fun s ↦ h s - h 0) t =
      ∫ s in Ioo 0 t, ∫ u in Ioo 0 t, S.indicator G₁ (s, u) := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← hh_ftc s (Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht.2 hs)),
      intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo, ← integral_smul,
      setIntegral_Ioo_indicator_lt_right hs G₁]
  have hrhs : (∫ s in (0 : ℝ)..t, riemannLiouvilleIntegral σ 0 (deriv h) s) =
      ∫ s in Ioo 0 t, ∫ u in Ioo 0 t, S.indicator G₂ (s, u) := by
    rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [riemannLiouvilleIntegral_def, setIntegral_Ioo_indicator_lt_right hs G₂]
  have heq₁ : (∫ u in Ioo 0 t, ∫ s in Ioo 0 t, S.indicator G₁ (s, u)) =
      ∫ u in Ioo 0 t, ((t - u) ^ σ / Real.Gamma (σ + 1)) • deriv h u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [setIntegral_Ioo_indicator_lt_left hu G₁]; dsimp only [G₁]
    rw [integral_smul_const]; congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
        (fun r : ℝ ↦ r ^ (σ - 1)) t, sub_self, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, Real.Gamma_add_one hσ.ne']
    field_simp [hσ.ne', hG.ne']
  have heq₂ : (∫ u in Ioo 0 t, ∫ s in Ioo 0 t, S.indicator G₂ (s, u)) =
      ∫ u in Ioo 0 t, ((t - u) ^ σ / Real.Gamma (σ + 1)) • deriv h u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [setIntegral_Ioo_indicator_lt_left hu G₂]; dsimp only [G₂]
    rw [integral_smul_const]; congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
        (fun r : ℝ ↦ r ^ (σ - 1)) u, sub_self, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, Real.Gamma_add_one hσ.ne']
    field_simp [hσ.ne', hG.ne']
  rw [hlhs, hrhs]
  have hfub₁ : (∫ s in Ioo 0 t, ∫ u in Ioo 0 t, S.indicator G₁ (s, u)) =
      ∫ u in Ioo 0 t, ∫ s in Ioo 0 t, S.indicator G₁ (s, u) := integral_integral_swap hprod₁
  have hfub₂ : (∫ s in Ioo 0 t, ∫ u in Ioo 0 t, S.indicator G₂ (s, u)) =
      ∫ u in Ioo 0 t, ∫ s in Ioo 0 t, S.indicator G₂ (s, u) := integral_integral_swap hprod₂
  rw [hfub₁, hfub₂, heq₁, heq₂]

/-! ### Explicit Scalar Langevin Solution (Lemma 2.5) -/

/-- Explicit solution formula for the scalar fractional Langevin Cauchy problem (Lemma 2.5):
$$y(t) = \varphi E_{\alpha, 1}(-\lambda t^\alpha) + (\psi + \lambda \varphi) t^\alpha
  E_{\alpha, \alpha + 1}(-\lambda t^\alpha) + \int_0^t (t - \eta)^{\alpha + \beta - 1}
  E_{\alpha, \alpha + \beta}(-\lambda (t - \eta)^\alpha) f(\eta)\,\mathrm{d}\eta.$$ -/
@[expose] def scalarLangevinSol (α β lam : ℝ) (φ ψ : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  φ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
    (ψ + (lam : ℂ) * φ) * ((t ^ α : ℝ) : ℂ) *
      mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
    ∫ η in (0 : ℝ)..t, ((t - η) ^ (α + β - 1) : ℝ) •
      (mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * (t - η) ^ α : ℝ) : ℂ)) * f η)

/-- Definitional unfolding of `Complex.scalarLangevinSol`. -/
lemma scalarLangevinSol_def (α β lam : ℝ) (φ ψ : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    scalarLangevinSol α β lam φ ψ f t =
      φ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
        (ψ + (lam : ℂ) * φ) * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
        ∫ η in (0 : ℝ)..t, ((t - η) ^ (α + β - 1) : ℝ) •
          (mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * (t - η) ^ α : ℝ) : ℂ)) * f η) :=
  rfl

/-- Equivalence between the integral term in `scalarLangevinSol` and `prabhakarIntegral`. -/
theorem scalarLangevinSol_eq_add_prabhakarIntegral {α β lam : ℝ} (φ ψ : ℂ) (f : ℝ → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    scalarLangevinSol α β lam φ ψ f t =
      φ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
        (ψ + (lam : ℂ) * φ) * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α (α + β) (-lam) 1 0 f t := by
  rw [scalarLangevinSol_def, prabhakarIntegral_eq_intervalIntegral ht]
  congr 1; refine intervalIntegral.integral_congr fun η _ ↦ ?_
  simp_rw [Complex.real_smul, prabhakarKernel_one_ofReal_eq]
  push_cast; ring

/-- Reduced representation `y(t) = φ + ψ t^α E_{α, α + 1}(-λ t^α) + E_{α, α + β, -λ, 0+}^1 f(t)`.
-/
theorem scalarLangevinSol_eq_const_add {α β lam : ℝ} (hα : 0 < α) (φ ψ : ℂ) (f : ℝ → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    scalarLangevinSol α β lam φ ψ f t =
      φ + ψ * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α (α + β) (-lam) 1 0 f t := by
  rw [scalarLangevinSol_eq_add_prabhakarIntegral φ ψ f ht]
  have h1 := scalarHomog_eq_const hα lam φ t
  linear_combination h1

/-- Evaluation at $t = 0$: `scalarLangevinSol α β lam φ ψ f 0 = φ`. -/
@[simp] theorem scalarLangevinSol_zero {α : ℝ} (hα : α ≠ 0) (β lam : ℝ) (φ ψ : ℂ) (f : ℝ → ℂ) :
    scalarLangevinSol α β lam φ ψ f 0 = φ := by
  simp [scalarLangevinSol_def, Real.zero_rpow hα]

/-- Continuity of `scalarLangevinSol α β lam φ ψ f` on $[0, T]$ for $f \in C([0, T]; \mathbb{C})$.
-/
theorem continuousOn_scalarLangevinSol {α β lam T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T)
    (φ ψ : ℂ) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (scalarLangevinSol α β lam φ ψ f) (Icc 0 T) := by
  have hcongr : EqOn (scalarLangevinSol α β lam φ ψ f)
      (fun t ↦ φ + ψ * ((t ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α (α + β) (-lam) 1 0 f t) (Icc 0 T) :=
    fun t ht ↦ scalarLangevinSol_eq_const_add hα φ ψ f ht.1
  refine ContinuousOn.congr ?_ hcongr
  have hpow : Continuous (fun t : ℝ ↦ (t ^ α : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  have hml : Continuous (fun t : ℝ ↦
      mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) :=
    (differentiable_mittagLeffler (by simpa using hα) _).continuous.comp
      ((ofRealCLM.continuous.comp (continuous_const.mul hpow)).neg)
  have hhom : Continuous (fun t : ℝ ↦ φ + ψ * ((t ^ α : ℝ) : ℂ) *
      mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) :=
    continuous_const.add ((continuous_const.mul (ofRealCLM.continuous.comp hpow)).mul hml)
  exact hhom.continuousOn.add (continuousOn_prabhakarIntegral hα (add_pos hα hβ) hT hf)

/-- Integral equation satisfied by `scalarLangevinSol`:
$y(t) = \varphi + \frac{\psi + \lambda \varphi}{\Gamma(\alpha + 1)} t^\alpha -
\lambda (I_{0^+}^\alpha y)(t) + (I_{0^+}^{\alpha + \beta} f)(t)$. -/
theorem scalarLangevinSol_integral_eq {α β lam T : ℝ} (hα : 0 < α) (hβ : 0 < β) (φ ψ : ℂ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    scalarLangevinSol α β lam φ ψ f t =
      φ + ((ψ + (lam : ℂ) * φ) * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ)) -
        (lam : ℂ) * riemannLiouvilleIntegral α 0 (scalarLangevinSol α β lam φ ψ f) t +
        riemannLiouvilleIntegral (α + β) 0 f t := by
  let y := scalarLangevinSol α β lam φ ψ f
  have hy_eq : EqOn y (fun s ↦ φ +
      Real.prabhakarKernel α (α + 1) (-lam) 1 s • ψ +
      prabhakarIntegral α (α + β) (-lam) 1 0 f s) (Icc 0 T) := fun s hs ↦ by
    dsimp only [y]
    rw [scalarLangevinSol_eq_const_add hα φ ψ f hs.1]
    congr 2
    rw [Complex.real_smul, prabhakarKernel_one_ofReal_eq, show α + 1 - 1 = α by ring]
    push_cast; ring
  have hI_congr : riemannLiouvilleIntegral α 0 y t =
      riemannLiouvilleIntegral α 0 (fun s ↦ φ +
        Real.prabhakarKernel α (α + 1) (-lam) 1 s • ψ +
        prabhakarIntegral α (α + β) (-lam) 1 0 f s) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ hy_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [scalarLangevinSol_zero hα.ne', Real.zero_rpow hα.ne']
  have hI1 : RiemannLiouvilleIntegrable α 0 (fun _ : ℝ ↦ φ) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const
  have hI2 : RiemannLiouvilleIntegrable α 0 (fun s ↦ Real.prabhakarKernel α (α + 1) (-lam) 1 s • ψ)
      t :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      (((Real.continuousOn_prabhakarKernel_Ici hα (by linarith) (-lam) 1).mono
        fun _ (hs : _ ∈ Icc 0 t) ↦ hs.1).smul continuousOn_const)
  have hI3 : RiemannLiouvilleIntegrable α 0 (prabhakarIntegral α (α + β) (-lam) 1 0 f) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα
      (continuousOn_prabhakarIntegral hα (add_pos hα hβ) ht.1 (hf.mono (Icc_subset_Icc_right ht.2)))
  have hsplit : riemannLiouvilleIntegral α 0 y t =
      riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ φ) t +
        riemannLiouvilleIntegral α 0 (fun s ↦ Real.prabhakarKernel α (α + 1) (-lam) 1 s • ψ) t +
        riemannLiouvilleIntegral α 0 (prabhakarIntegral α (α + β) (-lam) 1 0 f) t := by
    rw [hI_congr]
    change riemannLiouvilleIntegral α 0
      (((fun _ ↦ φ) + fun s ↦ Real.prabhakarKernel α (α + 1) (-lam) 1 s • ψ) +
        prabhakarIntegral α (α + β) (-lam) 1 0 f) t = _
    rw [riemannLiouvilleIntegral_add (hI1.add hI2) hI3, riemannLiouvilleIntegral_add hI1 hI2]
  have hterm1 : riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ φ) t =
      ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) * φ := by
    rw [riemannLiouvilleIntegral_const hα ht_pos.le φ, sub_zero, Complex.real_smul]
  have hterm2 : riemannLiouvilleIntegral α 0
      (fun s ↦ Real.prabhakarKernel α (α + 1) (-lam) 1 s • ψ) t =
      ((Real.prabhakarKernel α (2 * α + 1) (-lam) 1 t : ℝ) : ℂ) * ψ := by
    have hpr : riemannLiouvilleIntegral α 0
        (fun s ↦ Real.prabhakarKernel α (α + 1) (-lam) 1 s • ψ) t =
        (prabhakarIntegral α α (-lam) 0 0
          (fun s ↦ Real.prabhakarKernel α (α + 1) (-lam) 1 (s - 0)) t) • ψ := by
      rw [prabhakarIntegral_zero_gamma, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
        ← integral_smul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [sub_zero, smul_assoc]
    rw [hpr, prabhakarIntegral_prabhakarKernel_sub hα hα (by linarith) ht_pos, sub_zero,
      zero_add, show α + (α + 1) = 2 * α + 1 by ring, Complex.real_smul]
  have hterm3 : riemannLiouvilleIntegral α 0 (prabhakarIntegral α (α + β) (-lam) 1 0 f) t =
      prabhakarIntegral α (2 * α + β) (-lam) 1 0 f t := by
    rw [← prabhakarIntegral_zero_gamma α α (-lam) 0,
      prabhakarIntegral_prabhakarIntegral hα hα (add_pos hα hβ) hf ht, zero_add,
      show α + (α + β) = 2 * α + β by ring]
  have hsum_ker : ((lam : ℂ) * ((Real.prabhakarKernel α (2 * α + 1) (-lam) 1 t : ℝ) : ℂ) +
      ((Real.prabhakarKernel α (α + 1) (-lam) 1 t : ℝ) : ℂ)) =
      ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) := by
    rw [prabhakarKernel_one_ofReal_eq, prabhakarKernel_one_ofReal_eq]
    have hshift := mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα)
      ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))
    rw [show (α : ℂ) + ((α + 1 : ℝ) : ℂ) = ((2 * α + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal (α + 1), neg_mul] at hshift
    have hpow2 : ((t ^ (2 * α + 1 - 1) : ℝ) : ℂ) =
        ((t ^ α : ℝ) : ℂ) * ((t ^ (α + 1 - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, show 2 * α + 1 - 1 = α + (α + 1 - 1) by ring,
        Real.rpow_add ht_pos]
    rw [hpow2, show (α + 1 - 1 : ℝ) = α by ring]
    have hcalc : (lam : ℂ) * (((t ^ α : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((2 * α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) +
        ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) =
        ((t ^ α : ℝ) : ℂ) * (mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
          ((lam * t ^ α : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((2 * α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) := by
      push_cast; ring
    rw [hcalc]
    have hlin : mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
        ((lam * t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((2 * α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) =
        ((Real.Gamma (α + 1) : ℝ) : ℂ)⁻¹ := by
      linear_combination -hshift
    rw [hlin]; push_cast; ring
  have hsum_int : (lam : ℂ) * prabhakarIntegral α (2 * α + β) (-lam) 1 0 f t +
      prabhakarIntegral α (α + β) (-lam) 1 0 f t =
      riemannLiouvilleIntegral (α + β) 0 f t := by
    rw [← prabhakarIntegral_zero_gamma α (α + β) (-lam) 0 f t,
      prabhakarIntegral_def, prabhakarIntegral_def, prabhakarIntegral_def,
      show (lam : ℂ) * ∫ u in Ioo 0 t, Real.prabhakarKernel α (2 * α + β) (-lam) 1 (t - u) • f u =
        ∫ u in Ioo 0 t, (lam : ℂ) * (Real.prabhakarKernel α (2 * α + β) (-lam) 1 (t - u) • f u)
        from (integral_const_mul _ _).symm,
      ← integral_add
        ((integrableOn_prabhakarKernel_smul_of_continuousOn hα (by positivity)
          (hf.mono (Icc_subset_Icc_right ht.2))).const_mul (lam : ℂ))
        (integrableOn_prabhakarKernel_smul_of_continuousOn hα (add_pos hα hβ)
          (hf.mono (Icc_subset_Icc_right ht.2)))]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul,
      prabhakarKernel_one_ofReal_eq, prabhakarKernel_one_ofReal_eq,
      Real.prabhakarKernel_zero_gamma]
    have hshift := mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα)
      ((α + β : ℝ) : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ))
    rw [show (α : ℂ) + ((α + β : ℝ) : ℂ) = ((2 * α + β : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal (α + β), neg_mul] at hshift
    have hpow2 : (((t - s) ^ (2 * α + β - 1) : ℝ) : ℂ) =
        (((t - s) ^ α : ℝ) : ℂ) * (((t - s) ^ (α + β - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, show 2 * α + β - 1 = α + (α + β - 1) by ring,
        Real.rpow_add hts]
    rw [hpow2]
    have hlin : mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) +
        ((lam * (t - s) ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((2 * α + β : ℝ) : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) =
        ((Real.Gamma (α + β) : ℝ) : ℂ)⁻¹ := by
      linear_combination -hshift
    calc (lam : ℂ) * ((((t - s) ^ α : ℝ) : ℂ) * (((t - s) ^ (α + β - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((2 * α + β : ℝ) : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) * f s) +
          (((t - s) ^ (α + β - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) * f s
        = (((t - s) ^ (α + β - 1) : ℝ) : ℂ) *
            (mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) +
              ((lam * (t - s) ^ α : ℝ) : ℂ) *
                mittagLeffler (α : ℂ) ((2 * α + β : ℝ) : ℂ)
                  (-((lam * (t - s) ^ α : ℝ) : ℂ))) * f s := by push_cast; ring
      _ = (((t - s) ^ (α + β - 1) / Real.Gamma (α + β) : ℝ) : ℂ) * f s := by
          rw [hlin]; push_cast; ring
  rw [hsplit, hterm1, hterm2, hterm3]
  have hy_r := hy_eq ht
  dsimp only [y] at hy_r ⊢
  rw [hy_r, Complex.real_smul]
  have h1 := congrArg (· * ψ) hsum_ker
  push_cast at h1 ⊢
  linear_combination h1 + hsum_int

/-- Uniqueness for the Volterra integral equation $z(t) = -\lambda (I_{0^+}^\alpha z)(t)$ on
$[0, T]$ for continuous $z \in C([0, T]; \mathbb{C})$. -/
theorem eq_zero_of_eq_neg_mul_riemannLiouvilleIntegral {α lam T : ℝ} (hα : 0 < α)
    {z : ℝ → ℂ} (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_eq : ∀ t ∈ Icc 0 T, z t = -(lam : ℂ) * riemannLiouvilleIntegral α 0 z t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : z t = 0 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hiter : ∀ n : ℕ, ∀ s ∈ Icc 0 T,
      z s = (-(lam : ℂ)) ^ (n + 1) * riemannLiouvilleIntegral (((n + 1 : ℕ) : ℝ) * α) 0 z s := by
    intro n
    induction n with
    | zero => intro s hs; simpa using hz_eq s hs
    | succ n ih =>
      intro s hs
      have hcongr : riemannLiouvilleIntegral α 0 z s =
          riemannLiouvilleIntegral α 0 (fun r ↦ (-(lam : ℂ)) ^ (n + 1) *
            riemannLiouvilleIntegral (((n + 1 : ℕ) : ℝ) * α) 0 z r) s :=
        riemannLiouvilleIntegral_congr fun r hr ↦ ih r ⟨hr.1.le, hr.2.le.trans hs.2⟩
      have hpull : riemannLiouvilleIntegral α 0 (fun r ↦ (-(lam : ℂ)) ^ (n + 1) *
            riemannLiouvilleIntegral (((n + 1 : ℕ) : ℝ) * α) 0 z r) s =
          (-(lam : ℂ)) ^ (n + 1) *
            riemannLiouvilleIntegral α 0
              (riemannLiouvilleIntegral (((n + 1 : ℕ) : ℝ) * α) 0 z) s := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [Complex.real_smul, Complex.real_smul]; ring
      have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral hα
        (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * α) hz_cont hs
      rw [hz_eq s hs, hcongr, hpull, hsemi, show α + ((n + 1 : ℕ) : ℝ) * α =
        (((n + 2 : ℕ) : ℝ) * α) by push_cast; ring, pow_succ']; ring
  have hbound : ∀ n : ℕ, ‖z t‖ ≤
      |M| * (|lam| * T ^ α) ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1) := by
    intro n
    have hns : ‖riemannLiouvilleIntegral (((n + 1 : ℕ) : ℝ) * α) 0 z t‖ ≤
        |M| * t ^ (((n + 1 : ℕ) : ℝ) * α) / Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1) := by
      have hrl := norm_riemannLiouvilleIntegral_le (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * α)
        ht.1 (fun s hs ↦ (hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans (le_abs_self M))
      simpa only [sub_zero] using hrl
    have htp : t ^ (((n + 1 : ℕ) : ℝ) * α) ≤ T ^ (((n + 1 : ℕ) : ℝ) * α) :=
      Real.rpow_le_rpow ht.1 ht.2 (by positivity)
    have hTpow : T ^ (((n + 1 : ℕ) : ℝ) * α) = (T ^ α) ^ (n + 1) := by
      rw [← Real.rpow_natCast (T ^ α), ← Real.rpow_mul hT, mul_comm]
    rw [hiter n t ht, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hG : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
    calc |lam| ^ (n + 1) * ‖riemannLiouvilleIntegral (((n + 1 : ℕ) : ℝ) * α) 0 z t‖
        ≤ |lam| ^ (n + 1) * (|M| * T ^ (((n + 1 : ℕ) : ℝ) * α) /
            Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1)) := by
          gcongr
          exact hns.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htp (abs_nonneg _)) hG.le)
      _ = _ := by rw [hTpow, mul_pow]; ring
  have hsum := Complex.summable_norm_mittagLeffler_term (α := (α : ℂ)) (by simpa using hα) 1
    ((|lam| * T ^ α : ℝ) : ℂ)
  have htend : Tendsto (fun n : ℕ ↦ |M| * (|lam| * T ^ α) ^ (n + 1) /
      Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1)) atTop (𝓝 0) := by
    have hlim := ((tendsto_add_atTop_iff_nat 1).2 hsum.tendsto_atTop_zero).const_mul |M|
    rw [mul_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    have hG_eq : Complex.Gamma ((((n + 1 : ℕ) : ℝ) * α + 1 : ℝ) : ℂ) =
        (Real.Gamma (((n + 1 : ℕ) : ℝ) * α + 1) : ℂ) := Complex.Gamma_ofReal _
    rw [← Complex.ofReal_pow, show (α : ℂ) * ((n + 1 : ℕ) : ℂ) + 1 =
        ((((n + 1 : ℕ) : ℝ) * α + 1 : ℝ) : ℂ) by push_cast; ring,
      hG_eq, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (pow_nonneg (by positivity) _)
        (Real.Gamma_pos_of_pos (by positivity)).le), mul_div_assoc']
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound)
    (norm_nonneg _))

/-- Uniqueness for the scalar Volterra integral equation on $[0, T]$. -/
theorem eq_scalarLangevinSol_of_integral_eq {α β lam T : ℝ} (hα : 0 < α) (hβ : 0 < β) (φ ψ : ℂ)
    {f y : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_eq : ∀ t ∈ Icc 0 T, y t =
      φ + ((ψ + (lam : ℂ) * φ) * ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ)) -
        (lam : ℂ) * riemannLiouvilleIntegral α 0 y t + riemannLiouvilleIntegral (α + β) 0 f t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t = scalarLangevinSol α β lam φ ψ f t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let z := y - scalarLangevinSol α β lam φ ψ f
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    hy_cont.sub (continuousOn_scalarLangevinSol hα hβ hT φ ψ hf)
  have hz_eq : ∀ s ∈ Icc 0 T, z s = -(lam : ℂ) * riemannLiouvilleIntegral α 0 z s := by
    intro s hs
    have hy1 := hy_eq s hs
    have hy2 := scalarLangevinSol_integral_eq (lam := lam) hα hβ φ ψ hf hs
    have hrl_sub : riemannLiouvilleIntegral α 0 z s =
        riemannLiouvilleIntegral α 0 y s -
          riemannLiouvilleIntegral α 0 (scalarLangevinSol α β lam φ ψ f) s :=
      riemannLiouvilleIntegral_sub
        (ContinuousOn.riemannLiouvilleIntegrable hα (hy_cont.mono (Icc_subset_Icc_right hs.2)))
        (ContinuousOn.riemannLiouvilleIntegrable hα
          ((continuousOn_scalarLangevinSol hα hβ hT φ ψ hf).mono (Icc_subset_Icc_right hs.2)))
    dsimp only [z, Pi.sub_apply]
    rw [hrl_sub]; linear_combination hy1 - hy2
  exact sub_eq_zero.mp (eq_zero_of_eq_neg_mul_riemannLiouvilleIntegral hα hz_cont hz_eq ht)

/-! ### Regularized and Literal Caputo Scalar Solutions (Lemma 2.5, Eq. (2.1)) -/

/-- **Regularized scalar Caputo Langevin solution predicate** (Eq. (2.1)): `y ∈ C([0, T]; ℂ)`
has `y 0 = φ` and admits a continuous regularized $\alpha$-derivative `g ∈ C([0, T]; ℂ)` with
`g 0 = ψ` and continuous regularized $\beta$-derivatives `dg, dy ∈ C((0, T]; ℂ)` such that
$\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1 - \alpha}(y - \varphi)(t) = g(t)$,
$\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1 - \beta}(g - \psi)(t) = dg(t)$, and
$\frac{\mathrm{d}}{\mathrm{d}t} I_{0^+}^{1 - \beta}(y - \varphi)(t) = dy(t)$ on $(0, T)$,
with $dg(t) + \lambda\,dy(t) = f(t)$ on $(0, T]$. -/
@[expose] def IsRegularizedScalarLangevinSol (α β lam T : ℝ) (φ ψ : ℂ) (f y : ℝ → ℂ) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ y 0 = φ ∧
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 T) ∧ g 0 = ψ ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ y s - φ)) (g t) t) ∧
      ∃ dg dy : ℝ → ℂ, ContinuousOn dg (Ioc 0 T) ∧ ContinuousOn dy (Ioc 0 T) ∧
        (∀ t ∈ Ioo 0 T,
          HasDerivAt (riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ g r - ψ)) (dg t) t) ∧
        (∀ t ∈ Ioo 0 T,
          HasDerivAt (riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ y r - φ)) (dy t) t) ∧
        (∀ t ∈ Ioc 0 T, dg t + (lam : ℂ) * dy t = f t)

/-- **Strict literal Bochner Caputo scalar Langevin solution predicate** (Eq. (2.1)):
`y ∈ AC([0, T]; ℂ)` with `y 0 = φ`, `g := fun t ↦ if t = 0 then ψ else caputoDeriv α 0 y t`
in `AC([0, T]; ℂ)`, `caputoDeriv β 0 g, caputoDeriv β 0 y ∈ C((0, T]; ℂ)`, and
`caputoDeriv β 0 g t + lam * caputoDeriv β 0 y t = f t` on `(0, T]`. -/
@[expose] def IsStrictScalarLangevinSol (α β lam T : ℝ) (φ ψ : ℂ) (f y : ℝ → ℂ) : Prop :=
  let g : ℝ → ℂ := fun t ↦ if t = 0 then ψ else caputoDeriv α 0 y t
  AbsolutelyContinuousOnInterval y 0 T ∧ y 0 = φ ∧
    (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t) ∧
    AbsolutelyContinuousOnInterval g 0 T ∧
    (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0 (deriv g) t) ∧
    (∀ t ∈ Ioc 0 T, RiemannLiouvilleIntegrable (1 - β) 0 (deriv y) t) ∧
    ContinuousOn (caputoDeriv β 0 g) (Ioc 0 T) ∧
    ContinuousOn (caputoDeriv β 0 y) (Ioc 0 T) ∧
    (∀ t ∈ Ioc 0 T, caputoDeriv β 0 g t + (lam : ℂ) * caputoDeriv β 0 y t = f t)

theorem hasDerivAt_riemannLiouvilleIntegral_of_ac_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {β T : ℝ}
    (hβ : β ∈ Ioo 0 1) (hT : 0 < T) {h : ℝ → E}
    (hh_int : IntervalIntegrable (deriv h) volume 0 T)
    (hh_ftc : ∀ s ∈ Icc 0 T, ∫ u in (0 : ℝ)..s, deriv h u = h s - h 0)
    (hcap_cont : ContinuousOn (caputoDeriv β 0 h) (Ioc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ h r - h 0))
      (caputoDeriv β 0 h t) t := by
  let δ : ℝ := t / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [ht.1]
  have hδ_lt : δ < t := by dsimp only [δ]; linarith [ht.1]
  have hcap_int : IntervalIntegrable (caputoDeriv β 0 h) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    have hcongr : EqOn (caputoDeriv β 0 h) (riemannLiouvilleIntegral (1 - β) 0 (deriv h))
        (Ioo 0 T) := fun s _ ↦ caputoDeriv_def β 0 h s
    exact (integrableOn_riemannLiouvilleIntegral_of_intervalIntegrable (sub_pos.mpr hβ.2)
      hT.le hh_int).congr_fun hcongr.symm measurableSet_Ioo
  have hδ_int : IntervalIntegrable (caputoDeriv β 0 h) volume δ T := by
    refine hcap_int.mono_set ?_
    rw [uIcc_of_le hT.le, uIcc_of_le (hδ_lt.le.trans ht.2.le)]
    exact Icc_subset_Icc_left hδ_pos.le
  have hd_δ : HasDerivAt (fun s ↦ ∫ r in δ..s, caputoDeriv β 0 h r) (caputoDeriv β 0 h t) t := by
    have hcont_Icc : ContinuousOn (caputoDeriv β 0 h) (Icc δ T) :=
      hcap_cont.mono (fun r hr ↦ ⟨lt_of_lt_of_le hδ_pos hr.1, hr.2⟩)
    have ht_nhds : Icc δ T ∈ 𝓝 t := Icc_mem_nhds hδ_lt ht.2
    have hδt_int : IntervalIntegrable (caputoDeriv β 0 h) volume δ t := by
      refine hδ_int.mono_set ?_
      rw [uIcc_of_le hδ_lt.le, uIcc_of_le (hδ_lt.le.trans ht.2.le)]
      exact Icc_subset_Icc_right ht.2.le
    exact intervalIntegral.integral_hasDerivAt_right hδt_int
      ((hcap_cont.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hcont_Icc.continuousAt ht_nhds)
  have hd_const : HasDerivAt (fun s ↦ (∫ r in (0 : ℝ)..δ, caputoDeriv β 0 h r) +
      ∫ r in δ..s, caputoDeriv β 0 h r) (caputoDeriv β 0 h t) t := by
    simpa using hd_δ.const_add (∫ r in (0 : ℝ)..δ, caputoDeriv β 0 h r)
  refine hd_const.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hδ_lt ht.2] with s hs
  have hs_Icc : s ∈ Icc 0 T := ⟨(hδ_pos.trans hs.1).le, hs.2.le⟩
  have hrl := riemannLiouvilleIntegral_of_deriv_eq_of_ac (sub_pos.mpr hβ.2) hT.le hh_int hh_ftc
    hs_Icc
  rw [hrl]
  have hcongr : ∫ r in (0 : ℝ)..s, riemannLiouvilleIntegral (1 - β) 0 (deriv h) r =
      ∫ r in (0 : ℝ)..s, caputoDeriv β 0 h r :=
    intervalIntegral.integral_congr fun r _ ↦ (caputoDeriv_def β 0 h r).symm
  rw [hcongr]
  have h0δ : IntervalIntegrable (caputoDeriv β 0 h) volume 0 δ := by
    refine hcap_int.mono_set ?_
    rw [uIcc_of_le hT.le, uIcc_of_le hδ_pos.le]
    exact Icc_subset_Icc_right (hδ_lt.le.trans ht.2.le)
  have hδs : IntervalIntegrable (caputoDeriv β 0 h) volume δ s := by
    refine hδ_int.mono_set ?_
    rw [uIcc_of_le (hδ_lt.le.trans ht.2.le), uIcc_of_le hs.1.le]
    exact Icc_subset_Icc_right hs.2.le
  exact (intervalIntegral.integral_add_adjacent_intervals h0δ hδs).symm

/-- Every strict literal Caputo scalar solution is a regularized Caputo scalar solution. -/
theorem IsStrictScalarLangevinSol.toRegularized {α β lam T : ℝ} (hα : α ∈ Ioo 0 1)
    (hβ : β ∈ Ioo 0 1) (hT : 0 < T) {φ ψ : ℂ} {f y : ℝ → ℂ}
    (_hf : ContinuousOn f (Icc 0 T)) (hy : IsStrictScalarLangevinSol α β lam T φ ψ f y) :
    IsRegularizedScalarLangevinSol α β lam T φ ψ f y := by
  let g : ℝ → ℂ := fun t ↦ if t = 0 then ψ else caputoDeriv α 0 y t
  obtain ⟨hy_ac, hy0, _, hg_ac, _, _, hdg_cont, hdy_cont, heq⟩ := hy
  change AbsolutelyContinuousOnInterval g 0 T at hg_ac
  change ContinuousOn (caputoDeriv β 0 g) (Ioc 0 T) at hdg_cont
  change ContinuousOn (caputoDeriv β 0 y) (Ioc 0 T) at hdy_cont
  change ∀ t ∈ Ioc 0 T, caputoDeriv β 0 g t + (lam : ℂ) * caputoDeriv β 0 y t = f t at heq
  have hy_ftc := complex_ae_differentiableAt_and_ftc_of_ac hT.le hy_ac
  have hg_ftc := complex_ae_differentiableAt_and_ftc_of_ac hT.le hg_ac
  have hg_cont : ContinuousOn g (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hg_ac.continuousOn
  have hy_cont : ContinuousOn y (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hy_ac.continuousOn
  have hg0 : g 0 = ψ := by simp [g]
  refine ⟨hy_cont, hy0, g, hg_cont, hg0, ?_, caputoDeriv β 0 g, caputoDeriv β 0 y,
    hdg_cont, hdy_cont, ?_, ?_, heq⟩
  · intro t ht
    have hev : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ y s - φ) =ᶠ[𝓝 t]
        riemannLiouvilleIntegral 1 0 g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hrl := riemannLiouvilleIntegral_of_deriv_eq_of_ac (sub_pos.mpr hα.2) hT.le hy_ftc.2.1
        hy_ftc.2.2 (Ioo_subset_Icc_self hs)
      rw [hy0] at hrl
      rw [hrl, riemannLiouvilleIntegral_one_eq_intervalIntegral hs.1.le]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le hs.1.le] at hu
      rw [← caputoDeriv_def]
      simp [g, hu.1.ne']
    exact (hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn hg_cont ht).congr_of_eventuallyEq
      hev
  · intro t ht
    simpa only [hg0] using hasDerivAt_riemannLiouvilleIntegral_of_ac_continuousOn hβ hT hg_ftc.2.1
      hg_ftc.2.2 hdg_cont ht
  · intro t ht
    simpa only [hy0] using hasDerivAt_riemannLiouvilleIntegral_of_ac_continuousOn hβ hT hy_ftc.2.1
      hy_ftc.2.2 hdy_cont ht

/-- **Explicit regularized Caputo $\alpha$-derivative** of `scalarLangevinSol`:
$g(t) = \psi E_{\alpha, 1}(-\lambda t^\alpha) + \int_0^t (t - \eta)^{\beta - 1}
E_{\alpha, \beta}(-\lambda(t - \eta)^\alpha) f(\eta)\,\mathrm{d}\eta$. -/
@[expose] def scalarLangevinAlphaDeriv (α β lam : ℝ) (ψ : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ψ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
    prabhakarIntegral α β (-lam) 1 0 f t

theorem scalarLangevinAlphaDeriv_def (α β lam : ℝ) (ψ : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    scalarLangevinAlphaDeriv α β lam ψ f t =
      ψ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α β (-lam) 1 0 f t :=
  rfl

/-- Volterra integral relation `scalarLangevinSol α β lam φ ψ f t - φ =
riemannLiouvilleIntegral α 0 (scalarLangevinAlphaDeriv α β lam ψ f) t`. -/
theorem scalarLangevinSol_sub_eq_riemannLiouvilleIntegral {α β lam T : ℝ} (hα : α ∈ Ioo 0 1)
    (hβ : β ∈ Ioo 0 1) (hT : 0 < T) (φ ψ : ℂ) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    scalarLangevinSol α β lam φ ψ f t - φ =
      riemannLiouvilleIntegral α 0 (scalarLangevinAlphaDeriv α β lam ψ f) t := by
  let y := scalarLangevinSol α β lam φ ψ f
  let g := scalarLangevinAlphaDeriv α β lam ψ f
  have hpow : Continuous (fun s : ℝ ↦ (s ^ α : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.1.le
  have hml1 : Continuous (fun s : ℝ ↦
      mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ))) :=
    (differentiable_mittagLeffler (by simpa using hα.1) _).continuous.comp
      ((ofRealCLM.continuous.comp (continuous_const.mul hpow)).neg)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [scalarLangevinSol_zero hα.1.ne']
  have hI1 : RiemannLiouvilleIntegrable α 0
      (fun s ↦ ψ * mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ))) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα.1 (continuous_const.mul hml1).continuousOn
  have hI2 : RiemannLiouvilleIntegrable α 0 (prabhakarIntegral α β (-lam) 1 0 f) t :=
    ContinuousOn.riemannLiouvilleIntegrable hα.1
      ((continuousOn_prabhakarIntegral hα.1 hβ.1 hT.le hf).mono (Icc_subset_Icc_right ht.2))
  have h1 : riemannLiouvilleIntegral α 0
      (fun s ↦ ψ * mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ))) t =
      ψ * ((t ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) := by
    have hcongr : riemannLiouvilleIntegral α 0
        (fun s ↦ ψ * mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ))) t =
        ψ * riemannLiouvilleIntegral α 0
          (fun s ↦ ((s ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((1 : ℝ) : ℂ) (-((lam : ℂ) * ((s ^ α : ℝ) : ℂ)))) t := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul, sub_self, Real.rpow_zero, Complex.ofReal_one,
        one_mul, Complex.ofReal_mul]; push_cast; ring
    have hrl :=
      MeasureTheory.riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler hα.1 zero_lt_one hα.1
        (-(lam : ℂ)) ht_pos
    rw [show 1 + α - 1 = α by ring, show (1 + α : ℝ) = α + 1 by ring] at hrl
    push_cast at hcongr hrl ⊢
    simp only [neg_mul] at hrl
    rw [hcongr, hrl, mul_assoc]
  have h2 : riemannLiouvilleIntegral α 0 (prabhakarIntegral α β (-lam) 1 0 f) t =
      prabhakarIntegral α (α + β) (-lam) 1 0 f t := by
    rw [← prabhakarIntegral_zero_gamma α α (-lam) 0,
      prabhakarIntegral_prabhakarIntegral hα.1 hα.1 hβ.1 hf ht, zero_add]
  rw [show scalarLangevinAlphaDeriv α β lam ψ f = _ from
    funext (scalarLangevinAlphaDeriv_def α β lam ψ f)]
  rw [scalarLangevinSol_eq_const_add hα.1 φ ψ f ht.1, show riemannLiouvilleIntegral α 0
      (fun s ↦ ψ * mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α β (-lam) 1 0 f s) t =
      riemannLiouvilleIntegral α 0
        (fun s ↦ ψ * mittagLeffler (α : ℂ) 1 (-((lam * s ^ α : ℝ) : ℂ))) t +
      riemannLiouvilleIntegral α 0 (prabhakarIntegral α β (-lam) 1 0 f) t from
      riemannLiouvilleIntegral_add hI1 hI2, h1, h2]
  ring

/-- Volterra integral relation `scalarLangevinAlphaDeriv α β lam ψ f t - ψ +
lam * (scalarLangevinSol α β lam φ ψ f t - φ) = riemannLiouvilleIntegral β 0 f t`. -/
theorem scalarLangevinAlphaDeriv_sub_add_mul_sol_sub {α β lam T : ℝ} (hα : α ∈ Ioo 0 1)
    (hβ : β ∈ Ioo 0 1) (φ ψ : ℂ) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    scalarLangevinAlphaDeriv α β lam ψ f t - ψ +
      (lam : ℂ) * (scalarLangevinSol α β lam φ ψ f t - φ) =
      riemannLiouvilleIntegral β 0 f t := by
  let y := scalarLangevinSol α β lam φ ψ f
  let g := scalarLangevinAlphaDeriv α β lam ψ f
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [scalarLangevinAlphaDeriv, scalarLangevinSol_zero hα.1.ne',
      Real.zero_rpow hα.1.ne']
  have hhom : ψ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
      (lam : ℂ) * (ψ * ((t ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) = ψ := by
    have h1 := scalarHomog_eq_const hα.1 lam ψ t
    linear_combination h1
  have hint : prabhakarIntegral α β (-lam) 1 0 f t +
      (lam : ℂ) * prabhakarIntegral α (α + β) (-lam) 1 0 f t =
      riemannLiouvilleIntegral β 0 f t := by
    rw [← prabhakarIntegral_zero_gamma α β (-lam) 0 f t,
      prabhakarIntegral_def, prabhakarIntegral_def, prabhakarIntegral_def,
      show (lam : ℂ) * ∫ u in Ioo 0 t, Real.prabhakarKernel α (α + β) (-lam) 1 (t - u) • f u =
        ∫ u in Ioo 0 t, (lam : ℂ) * (Real.prabhakarKernel α (α + β) (-lam) 1 (t - u) • f u)
        from (integral_const_mul _ _).symm,
      ← integral_add
        (integrableOn_prabhakarKernel_smul_of_continuousOn hα.1 hβ.1
          (hf.mono (Icc_subset_Icc_right ht.2)))
        ((integrableOn_prabhakarKernel_smul_of_continuousOn hα.1 (add_pos hα.1 hβ.1)
          (hf.mono (Icc_subset_Icc_right ht.2))).const_mul (lam : ℂ))]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul,
      prabhakarKernel_one_ofReal_eq, prabhakarKernel_one_ofReal_eq,
      Real.prabhakarKernel_zero_gamma]
    have hshift := mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα.1)
      (β : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ))
    rw [show (α : ℂ) + (β : ℂ) = ((α + β : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal β, neg_mul] at hshift
    have hpow2 : (((t - s) ^ (α + β - 1) : ℝ) : ℂ) =
        (((t - s) ^ α : ℝ) : ℂ) * (((t - s) ^ (β - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, show α + β - 1 = α + (β - 1) by ring, Real.rpow_add hts]
    rw [hpow2]
    have hlin : mittagLeffler (α : ℂ) (β : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) +
        ((lam * (t - s) ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) =
        ((Real.Gamma β : ℝ) : ℂ)⁻¹ := by
      linear_combination -hshift
    calc (((t - s) ^ (β - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) (β : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) * f s +
          (lam : ℂ) * ((((t - s) ^ α : ℝ) : ℂ) * (((t - s) ^ (β - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) * f s)
        = (((t - s) ^ (β - 1) : ℝ) : ℂ) *
            (mittagLeffler (α : ℂ) (β : ℂ) (-((lam * (t - s) ^ α : ℝ) : ℂ)) +
              ((lam * (t - s) ^ α : ℝ) : ℂ) *
                mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
                  (-((lam * (t - s) ^ α : ℝ) : ℂ))) * f s := by push_cast; ring
      _ = (((t - s) ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * f s := by
          rw [hlin]; push_cast; ring
  dsimp only [y, g, scalarLangevinAlphaDeriv]
  rw [scalarLangevinSol_eq_const_add hα.1 φ ψ f ht.1]
  have hcalc : ψ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α β (-lam) 1 0 f t - ψ +
        (lam : ℂ) * (φ + ψ * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
          prabhakarIntegral α (α + β) (-lam) 1 0 f t - φ) =
      (ψ * mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ)) +
        (lam : ℂ) * (ψ * ((t ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) - ψ) +
      (prabhakarIntegral α β (-lam) 1 0 f t +
        (lam : ℂ) * prabhakarIntegral α (α + β) (-lam) 1 0 f t) := by ring
  rw [hcalc, hhom, sub_self, zero_add, hint]

/-- **Explicit regularized Caputo $\beta$-derivative** of `scalarLangevinSol`:
$dy(t) = \psi t^{\alpha - \beta} E_{\alpha, \alpha + 1 - \beta}(-\lambda t^\alpha) +
\int_0^t (t - \eta)^{\alpha - 1} E_{\alpha, \alpha}(-\lambda(t - \eta)^\alpha)
f(\eta)\,\mathrm{d}\eta$. -/
@[expose] def scalarLangevinBetaDeriv (α β lam : ℝ) (ψ : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ψ * ((t ^ (α - β) : ℝ) : ℂ) *
    mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
    prabhakarIntegral α α (-lam) 1 0 f t

theorem scalarLangevinBetaDeriv_def (α β lam : ℝ) (ψ : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    scalarLangevinBetaDeriv α β lam ψ f t =
      ψ * ((t ^ (α - β) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ)) +
        prabhakarIntegral α α (-lam) 1 0 f t :=
  rfl

/-- `scalarLangevinBetaDeriv` is continuous on `(0, T]` for continuous forcing `f`. -/
theorem continuousOn_scalarLangevinBetaDeriv {α β lam T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (ψ : ℂ) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (scalarLangevinBetaDeriv α β lam ψ f) (Ioc 0 T) := by
  have hpow_α : Continuous (fun t : ℝ ↦ (t ^ α : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.le
  have hml : Continuous (fun t : ℝ ↦
      mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) :=
    (differentiable_mittagLeffler (by simpa using hα) _).continuous.comp
      ((ofRealCLM.continuous.comp (continuous_const.mul hpow_α)).neg)
  have hpow_αβ : ContinuousOn (fun t : ℝ ↦ ((t ^ (α - β) : ℝ) : ℂ)) (Ioc 0 T) :=
    ofRealCLM.continuous.comp_continuousOn
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl ht.1.ne')
  exact ((continuousOn_const.mul hpow_αβ).mul hml.continuousOn).add
    ((continuousOn_prabhakarIntegral hα hα hT hf).mono Ioc_subset_Icc_self)

/-- Derivative of $I_{0^+}^{1 - \beta}(y - \varphi)$ at `t ∈ (0, T)` equals
`scalarLangevinBetaDeriv α β lam ψ f t`. -/
theorem hasDerivAt_riemannLiouvilleIntegral_scalarLangevinSol {α β lam T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T) (φ ψ : ℂ) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ scalarLangevinSol α β lam φ ψ f r - φ))
      (scalarLangevinBetaDeriv α β lam ψ f t) t := by
  let Fhom : ℝ → ℂ := fun s ↦ ψ * ((s ^ (α + 1 - β) : ℝ) : ℂ) *
    mittagLeffler (α : ℂ) ((α + 2 - β : ℝ) : ℂ) (-((lam * s ^ α : ℝ) : ℂ))
  have hFhom_deriv : HasDerivAt Fhom
      (ψ * ((t ^ (α - β) : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 - β : ℝ) : ℂ) (-((lam * t ^ α : ℝ) : ℂ))) t := by
    have hd := (hasDerivAt_ofReal_rpow_mul_mittagLeffler hα.1 (α + 2 - β) (-(lam : ℂ))
      ht.1).const_mul ψ
    have hev : (fun s : ℝ ↦ ψ * (((s ^ (α + 2 - β - 1) : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 2 - β : ℝ) : ℂ) (-(lam : ℂ) * ((s ^ α : ℝ) : ℂ)))) =ᶠ[𝓝 t]
        Fhom := by
      filter_upwards [Ioi_mem_nhds ht.1] with s _
      simp only [Fhom, show α + 2 - β - 1 = α + 1 - β by ring, Complex.ofReal_mul, neg_mul]
      ring
    convert hd.congr_of_eventuallyEq hev.symm using 1
    simp only [show α + 2 - β - 2 = α - β by ring, show α + 2 - β - 1 = α + 1 - β by ring,
      Complex.ofReal_mul, neg_mul]
    ring
  have hFint_deriv : HasDerivAt
      (riemannLiouvilleIntegral 1 0 (prabhakarIntegral α α (-lam) 1 0 f))
      (prabhakarIntegral α α (-lam) 1 0 f t) t :=
    hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn
      (continuousOn_prabhakarIntegral hα.1 hα.1 hT.le hf) ht
  have hev : riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ scalarLangevinSol α β lam φ ψ f r - φ)
      =ᶠ[𝓝 t] fun s ↦ Fhom s +
        riemannLiouvilleIntegral 1 0 (prabhakarIntegral α α (-lam) 1 0 f) s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hpow : Continuous (fun r : ℝ ↦ (r ^ α : ℝ)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hα.1.le
    have hpow' : Continuous (fun r : ℝ ↦ (r ^ α : ℝ) * 1) := hpow.mul continuous_const
    have hml : Continuous (fun r : ℝ ↦
        mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * r ^ α : ℝ) : ℂ))) :=
      (differentiable_mittagLeffler (by simpa using hα.1) _).continuous.comp
        ((ofRealCLM.continuous.comp (continuous_const.mul hpow)).neg)
    have h1_cont : ContinuousOn (fun r : ℝ ↦ ψ * ((r ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * r ^ α : ℝ) : ℂ))) (Icc 0 s) :=
      ((continuousOn_const.mul (ofRealCLM.continuous.comp hpow).continuousOn).mul
        hml.continuousOn).mono (subset_univ _)
    have h2_cont : ContinuousOn (prabhakarIntegral α (α + β) (-lam) 1 0 f) (Icc 0 s) :=
      (continuousOn_prabhakarIntegral hα.1 (add_pos hα.1 hβ.1) hT.le hf).mono
        (Icc_subset_Icc_right hs.2.le)
    have hI1 : RiemannLiouvilleIntegrable (1 - β) 0 (fun r : ℝ ↦ ψ * ((r ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * r ^ α : ℝ) : ℂ))) s :=
      h1_cont.riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
    have hI2 : RiemannLiouvilleIntegrable (1 - β) 0
        (prabhakarIntegral α (α + β) (-lam) 1 0 f) s :=
      h2_cont.riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
    have hterm1 : riemannLiouvilleIntegral (1 - β) 0 (fun r : ℝ ↦ ψ * ((r ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * r ^ α : ℝ) : ℂ))) s = Fhom s := by
      have hcongr : riemannLiouvilleIntegral (1 - β) 0 (fun r : ℝ ↦ ψ * ((r ^ α : ℝ) : ℂ) *
          mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * r ^ α : ℝ) : ℂ))) s =
          ψ * riemannLiouvilleIntegral (1 - β) 0 (fun r : ℝ ↦ ((r ^ ((α + 1) - 1) : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-(lam : ℂ) * ((r ^ α : ℝ) : ℂ))) s := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [Complex.real_smul, Complex.real_smul, add_sub_cancel_right, Complex.ofReal_mul]
        simp only [neg_mul]; ring
      have hrl := MeasureTheory.riemannLiouvilleIntegral_ofReal_rpow_mul_mittagLeffler
        (sub_pos.mpr hβ.2) (β := α + 1) (by linarith [hα.1]) hα.1 (-(lam : ℂ)) hs.1
      rw [show α + 1 + (1 - β) - 1 = α + 1 - β by ring,
        show α + 1 + (1 - β) = α + 2 - β by ring, neg_mul] at hrl
      rw [hcongr, hrl]
      dsimp only [Fhom]; simp only [Complex.ofReal_mul]; ring
    have hterm2 : riemannLiouvilleIntegral (1 - β) 0
        (prabhakarIntegral α (α + β) (-lam) 1 0 f) s =
        riemannLiouvilleIntegral 1 0 (prabhakarIntegral α α (-lam) 1 0 f) s := by
      have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      rw [← prabhakarIntegral_zero_gamma α (1 - β) (-lam) 0,
        prabhakarIntegral_prabhakarIntegral hα.1 (sub_pos.mpr hβ.2) (add_pos hα.1 hβ.1) hf hsT,
        ← prabhakarIntegral_zero_gamma α 1 (-lam) 0,
        prabhakarIntegral_prabhakarIntegral hα.1 one_pos hα.1 hf hsT,
        show 1 - β + (α + β) = 1 + α by ring]
    trans riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ (ψ * ((r ^ α : ℝ) : ℂ) *
        mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * r ^ α : ℝ) : ℂ))) +
        prabhakarIntegral α (α + β) (-lam) 1 0 f r) s
    · exact riemannLiouvilleIntegral_congr fun r hr ↦ by
        rw [scalarLangevinSol_eq_const_add hα.1 φ ψ f hr.1.le]; ring
    · change riemannLiouvilleIntegral (1 - β) 0
          ((fun r ↦ ψ * ((r ^ α : ℝ) : ℂ) *
            mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) (-((lam * r ^ α : ℝ) : ℂ))) +
            prabhakarIntegral α (α + β) (-lam) 1 0 f) s = _
      rw [riemannLiouvilleIntegral_add hI1 hI2, hterm1, hterm2]
  exact (hFhom_deriv.add hFint_deriv).congr_of_eventuallyEq hev

/-- **Existence for the regularized scalar Langevin Cauchy problem** (Lemma 2.5):
for $0 < \alpha, \beta < 1$, $T > 0$, $\lambda \in \mathbb{R}$, $\varphi, \psi \in \mathbb{C}$, and
$f \in C([0, T]; \mathbb{C})$, `scalarLangevinSol α β lam φ ψ f` solves Eq. (2.1) in the
regularized Caputo sense `IsRegularizedScalarLangevinSol`. -/
theorem scalarLangevinSol_isRegularizedScalarLangevinSol {α β lam T : ℝ} (hα : α ∈ Ioo 0 1)
    (hβ : β ∈ Ioo 0 1) (hT : 0 < T) (φ ψ : ℂ) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) :
    IsRegularizedScalarLangevinSol α β lam T φ ψ f (scalarLangevinSol α β lam φ ψ f) := by
  let y := scalarLangevinSol α β lam φ ψ f
  let g := scalarLangevinAlphaDeriv α β lam ψ f
  let dy := scalarLangevinBetaDeriv α β lam ψ f
  let dg : ℝ → ℂ := fun t ↦ f t - (lam : ℂ) * dy t
  have hpow : Continuous (fun t : ℝ ↦ (t ^ α : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hα.1.le
  have hml1 : Continuous (fun t : ℝ ↦
      mittagLeffler (α : ℂ) 1 (-((lam * t ^ α : ℝ) : ℂ))) :=
    (differentiable_mittagLeffler (by simpa using hα.1) _).continuous.comp
      ((ofRealCLM.continuous.comp (continuous_const.mul hpow)).neg)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (continuous_const.mul hml1).continuousOn.add
      (continuousOn_prabhakarIntegral hα.1 hβ.1 hT.le hf)
  have hg_zero : g 0 = ψ := by simp [g, scalarLangevinAlphaDeriv, Real.zero_rpow hα.1.ne']
  have hdy_cont : ContinuousOn dy (Ioc 0 T) :=
    continuousOn_scalarLangevinBetaDeriv hα.1 hT.le ψ hf
  have hdg_cont : ContinuousOn dg (Ioc 0 T) :=
    (hf.mono Ioc_subset_Icc_self).sub (continuousOn_const.mul hdy_cont)
  have hy_sub_eq : ∀ t ∈ Icc 0 T, y t - φ = riemannLiouvilleIntegral α 0 g t := fun t ht ↦
    scalarLangevinSol_sub_eq_riemannLiouvilleIntegral hα hβ hT φ ψ hf ht
  have hsum_eq : ∀ t ∈ Icc 0 T,
      g t - ψ + (lam : ℂ) * (y t - φ) = riemannLiouvilleIntegral β 0 f t := fun t ht ↦
    scalarLangevinAlphaDeriv_sub_add_mul_sol_sub hα hβ φ ψ hf ht
  have hdy_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ y r - φ)) (dy t) t := fun t ht ↦
    hasDerivAt_riemannLiouvilleIntegral_scalarLangevinSol hα hβ hT φ ψ hf ht
  refine ⟨continuousOn_scalarLangevinSol hα.1 hβ.1 hT.le φ ψ hf,
    scalarLangevinSol_zero hα.1.ne' β lam φ ψ f, g, hg_cont, hg_zero, ?_,
    dg, dy, hdg_cont, hdy_cont, ?_, hdy_deriv, fun t _ ↦ sub_add_cancel _ _⟩
  · intro t ht
    have hev : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ y s - φ) =ᶠ[𝓝 t]
        riemannLiouvilleIntegral 1 0 g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [riemannLiouvilleIntegral_congr fun r hr ↦
          hy_sub_eq r ⟨hr.1.le, hr.2.le.trans hs.2.le⟩,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hα.2) hα.1 hg_cont
          (Ioo_subset_Icc_self hs),
        sub_add_cancel]
    exact (hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn hg_cont ht).congr_of_eventuallyEq
      hev
  · intro t ht
    have hev : (fun s ↦ riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ g r - ψ) s +
          (lam : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ y r - φ) s) =ᶠ[𝓝 t]
        riemannLiouvilleIntegral 1 0 f := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have h1 : RiemannLiouvilleIntegrable (1 - β) 0 (fun r ↦ g r - ψ) s :=
        ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
          ((hg_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hs.2.le))
      have h2 : RiemannLiouvilleIntegrable (1 - β) 0 (fun r ↦ (lam : ℂ) * (y r - φ)) s :=
        ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
          ((continuousOn_const.mul ((continuousOn_scalarLangevinSol hα.1 hβ.1 hT.le φ ψ hf).sub
            continuousOn_const)).mono (Icc_subset_Icc_right hs.2.le))
      have hpull : (lam : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ y r - φ) s =
          riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ (lam : ℂ) * (y r - φ)) s := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [Complex.real_smul, Complex.real_smul]; ring
      rw [hpull, ← riemannLiouvilleIntegral_add h1 h2,
        show (fun r ↦ g r - ψ) + (fun r ↦ (lam : ℂ) * (y r - φ)) =
          fun r ↦ g r - ψ + (lam : ℂ) * (y r - φ) from rfl,
        riemannLiouvilleIntegral_congr fun r hr ↦ hsum_eq r ⟨hr.1.le, hr.2.le.trans hs.2.le⟩,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hβ.2) hβ.1 hf
          (Ioo_subset_Icc_self hs),
        sub_add_cancel]
    have hdsum := (hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn hf
      ht).congr_of_eventuallyEq hev
    exact (hdsum.sub ((hdy_deriv t ht).const_mul (lam : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [dg, Pi.sub_apply]; ring)

/-- **Uniqueness for regularized scalar Langevin solutions from summed equation**
(Lemma 2.5): any `y ∈ C([0, T]; ℂ)` satisfying the summed regularized equation with
`g ∈ C([0, T]; ℂ)` equals `scalarLangevinSol` on `[0, T]`. -/
theorem eq_scalarLangevinSol_of_regularized_sum {α β lam T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T) {φ ψ : ℂ} {f y : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = φ)
    {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Icc 0 T))
    (hdα : ∀ t ∈ Ioo 0 T,
      HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ y s - φ)) (g t) t)
    (hdβ : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ g r - ψ) s +
        (lam : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ y r - φ) s) (f t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t = scalarLangevinSol α β lam φ ψ f t := by
  have hy_sub_cont : ContinuousOn (fun s ↦ y s - φ) (Icc 0 T) := hy_cont.sub continuousOn_const
  have hF1_cont : ContinuousOn (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ y s - φ)) (Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα.2) hT.le hy_sub_cont
  have hF2_cont : ContinuousOn (fun s ↦ riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ g r - ψ) s +
      (lam : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ y r - φ) s) (Icc 0 T) :=
    (continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hβ.2) hT.le
      (hg_cont.sub continuousOn_const)).add (continuousOn_const.mul
        (continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hβ.2) hT.le hy_sub_cont))
  have hI1_eq : ∀ s ∈ Icc 0 T,
      riemannLiouvilleIntegral (1 - α) 0 (fun r ↦ y r - φ) s =
        riemannLiouvilleIntegral 1 0 g s := fun s hs ↦ by
    have hftc := intervalIntegral_eq_sub_of_continuousOn_deriv hT.le hF1_cont
      (hg_cont.intervalIntegrable_of_Icc hT.le) hdα hs
    rw [riemannLiouvilleIntegral_same, sub_zero] at hftc
    rw [riemannLiouvilleIntegral_one_eq_intervalIntegral hs.1, hftc]
  have hI2_eq : ∀ s ∈ Icc 0 T,
      riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ g r - ψ) s +
          (lam : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun r ↦ y r - φ) s =
        riemannLiouvilleIntegral 1 0 f s := fun s hs ↦ by
    have hftc := intervalIntegral_eq_sub_of_continuousOn_deriv hT.le hF2_cont
      (hf.intervalIntegrable_of_Icc hT.le) hdβ hs
    rw [riemannLiouvilleIntegral_same, riemannLiouvilleIntegral_same, mul_zero, add_zero,
      sub_zero] at hftc
    rw [riemannLiouvilleIntegral_one_eq_intervalIntegral hs.1, hftc]
  have hy_sub_g : ∀ s ∈ Icc 0 T, y s - φ = riemannLiouvilleIntegral α 0 g s := by
    have h1_int_eq : ∀ s ∈ Icc 0 T,
        riemannLiouvilleIntegral 1 0 (fun r ↦ y r - φ) s =
          riemannLiouvilleIntegral 1 0 (riemannLiouvilleIntegral α 0 g) s := fun s hs ↦ by
      have hcongr : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0
            (fun r ↦ y r - φ)) s =
          riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral 1 0 g) s :=
        riemannLiouvilleIntegral_congr fun r hr ↦ hI1_eq r ⟨hr.1.le, hr.2.le.trans hs.2⟩
      have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral hα.1 (sub_pos.mpr hα.2)
        hy_sub_cont hs
      rw [add_sub_cancel] at hsemi
      rw [hsemi] at hcongr
      rw [hcongr, riemannLiouvilleIntegral_riemannLiouvilleIntegral hα.1 one_pos hg_cont hs,
        add_comm α 1, riemannLiouvilleIntegral_one_add_left hα.1 hg_cont hs]
    have hIαg_cont : ContinuousOn (riemannLiouvilleIntegral α 0 g) (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral hα.1 hT.le hg_cont
    have h_Ioo : EqOn (fun r ↦ y r - φ) (riemannLiouvilleIntegral α 0 g) (Ioo 0 T) := by
      intro s hs
      have hL := hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn hy_sub_cont hs
      have hR := hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn hIαg_cont hs
      have hev : riemannLiouvilleIntegral 1 0 (fun r ↦ y r - φ) =ᶠ[𝓝 s]
          riemannLiouvilleIntegral 1 0 (riemannLiouvilleIntegral α 0 g) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact h1_int_eq r (Ioo_subset_Icc_self hr)
      exact (hL.congr_of_eventuallyEq hev.symm).unique hR
    exact h_Ioo.of_subset_closure hy_sub_cont hIαg_cont
      Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])
  have hg_sub_f : ∀ s ∈ Icc 0 T,
      g s - ψ + (lam : ℂ) * (y s - φ) = riemannLiouvilleIntegral β 0 f s := by
    let lhs : ℝ → ℂ := fun r ↦ g r - ψ + (lam : ℂ) * (y r - φ)
    have hlhs_cont : ContinuousOn lhs (Icc 0 T) :=
      (hg_cont.sub continuousOn_const).add (continuousOn_const.mul hy_sub_cont)
    have h1_int_eq : ∀ s ∈ Icc 0 T,
        riemannLiouvilleIntegral 1 0 lhs s =
          riemannLiouvilleIntegral 1 0 (riemannLiouvilleIntegral β 0 f) s := fun s hs ↦ by
      have hcongr : riemannLiouvilleIntegral β 0 (fun r ↦
            riemannLiouvilleIntegral (1 - β) 0 (fun u ↦ g u - ψ) r +
              (lam : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun u ↦ y u - φ) r) s =
          riemannLiouvilleIntegral β 0 (riemannLiouvilleIntegral 1 0 f) s :=
        riemannLiouvilleIntegral_congr fun r hr ↦ hI2_eq r ⟨hr.1.le, hr.2.le.trans hs.2⟩
      have hLHS_congr : ∀ r ∈ Icc 0 s, riemannLiouvilleIntegral (1 - β) 0 lhs r =
          riemannLiouvilleIntegral (1 - β) 0 (fun u ↦ g u - ψ) r +
            (lam : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun u ↦ y u - φ) r := by
        intro r hr
        have h1 : RiemannLiouvilleIntegrable (1 - β) 0 (fun u ↦ g u - ψ) r :=
          ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
            ((hg_cont.sub continuousOn_const).mono (Icc_subset_Icc_right (hr.2.trans hs.2)))
        have h2 : RiemannLiouvilleIntegrable (1 - β) 0 (fun u ↦ (lam : ℂ) * (y u - φ)) r :=
          ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hβ.2)
            ((continuousOn_const.mul hy_sub_cont).mono (Icc_subset_Icc_right (hr.2.trans hs.2)))
        have hpull : (lam : ℂ) * riemannLiouvilleIntegral (1 - β) 0 (fun u ↦ y u - φ) r =
            riemannLiouvilleIntegral (1 - β) 0 (fun u ↦ (lam : ℂ) * (y u - φ)) r := by
          rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          rw [Complex.real_smul, Complex.real_smul]; ring
        rw [hpull, ← riemannLiouvilleIntegral_add h1 h2]; rfl
      have hcongr' : riemannLiouvilleIntegral β 0 (riemannLiouvilleIntegral (1 - β) 0 lhs) s =
          riemannLiouvilleIntegral β 0 (riemannLiouvilleIntegral 1 0 f) s := by
        rw [riemannLiouvilleIntegral_congr fun r hr ↦ hLHS_congr r ⟨hr.1.le, hr.2.le⟩]
        exact hcongr
      rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral hβ.1 (sub_pos.mpr hβ.2) hlhs_cont hs,
        add_sub_cancel] at hcongr'
      rw [hcongr', riemannLiouvilleIntegral_riemannLiouvilleIntegral hβ.1 one_pos hf hs,
        add_comm β 1, riemannLiouvilleIntegral_one_add_left hβ.1 hf hs]
    have hIβf_cont : ContinuousOn (riemannLiouvilleIntegral β 0 f) (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral hβ.1 hT.le hf
    have h_Ioo : EqOn lhs (riemannLiouvilleIntegral β 0 f) (Ioo 0 T) := by
      intro s hs
      have hL := hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn hlhs_cont hs
      have hR := hasDerivAt_riemannLiouvilleIntegral_one_of_continuousOn hIβf_cont hs
      have hev : riemannLiouvilleIntegral 1 0 lhs =ᶠ[𝓝 s]
          riemannLiouvilleIntegral 1 0 (riemannLiouvilleIntegral β 0 f) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact h1_int_eq r (Ioo_subset_Icc_self hr)
      exact (hL.congr_of_eventuallyEq hev.symm).unique hR
    exact h_Ioo.of_subset_closure hlhs_cont hIβf_cont Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne])
  have hy_int_eq : ∀ s ∈ Icc 0 T, y s =
      φ + ((ψ + (lam : ℂ) * φ) * ((s ^ α / Real.Gamma (α + 1) : ℝ) : ℂ)) -
        (lam : ℂ) * riemannLiouvilleIntegral α 0 y s + riemannLiouvilleIntegral (α + β) 0 f s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [hy0, Real.zero_rpow hα.1.ne']
    have hcongr : riemannLiouvilleIntegral α 0 g s =
        riemannLiouvilleIntegral α 0
          (fun r ↦ (ψ + (lam : ℂ) * φ) + (-(lam : ℂ) * y r + riemannLiouvilleIntegral β 0 f r))
          s := riemannLiouvilleIntegral_congr fun r hr ↦ by
      have h := hg_sub_f r ⟨hr.1.le, hr.2.le.trans hs.2⟩
      linear_combination h
    have hI1 : RiemannLiouvilleIntegrable α 0 (fun _ : ℝ ↦ ψ + (lam : ℂ) * φ) s :=
      ContinuousOn.riemannLiouvilleIntegrable hα.1 continuousOn_const
    have hI2 : RiemannLiouvilleIntegrable α 0 (fun r ↦ -(lam : ℂ) * y r) s :=
      ContinuousOn.riemannLiouvilleIntegrable hα.1
        ((continuousOn_const.mul hy_cont).mono (Icc_subset_Icc_right hs.2))
    have hI3 : RiemannLiouvilleIntegrable α 0 (riemannLiouvilleIntegral β 0 f) s :=
      ContinuousOn.riemannLiouvilleIntegrable hα.1
        ((continuousOn_riemannLiouvilleIntegral hβ.1 hT.le hf).mono (Icc_subset_Icc_right hs.2))
    have hpull : riemannLiouvilleIntegral α 0 (fun r ↦ -(lam : ℂ) * y r) s =
        -(lam : ℂ) * riemannLiouvilleIntegral α 0 y s := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul]; ring
    have hcomb := (hy_sub_g s hs).trans hcongr
    rw [show (fun r ↦ (ψ + (lam : ℂ) * φ) + (-(lam : ℂ) * y r + riemannLiouvilleIntegral β 0 f r)) =
          (fun _ : ℝ ↦ ψ + (lam : ℂ) * φ) +
            ((fun r ↦ -(lam : ℂ) * y r) + riemannLiouvilleIntegral β 0 f) from rfl,
      riemannLiouvilleIntegral_add hI1 (hI2.add hI3), riemannLiouvilleIntegral_add hI2 hI3, hpull,
      riemannLiouvilleIntegral_const hα.1 hs_pos.le (ψ + (lam : ℂ) * φ), sub_zero,
      Complex.real_smul, riemannLiouvilleIntegral_riemannLiouvilleIntegral hα.1 hβ.1 hf hs]
      at hcomb
    linear_combination hcomb
  exact eq_scalarLangevinSol_of_integral_eq hα.1 hβ.1 φ ψ hf hy_cont hy_int_eq ht

/-- **Uniqueness for regularized scalar Langevin solutions** (Lemma 2.5):
any `IsRegularizedScalarLangevinSol` equals `scalarLangevinSol` on `[0, T]`. -/
theorem eq_scalarLangevinSol_of_isRegularizedScalarLangevinSol {α β lam T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T) {φ ψ : ℂ} {f y : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) (hy : IsRegularizedScalarLangevinSol α β lam T φ ψ f y)
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t = scalarLangevinSol α β lam φ ψ f t := by
  obtain ⟨hy_cont, hy0, g, hg_cont, _, hdα, dg, dy, _, _, hdg, hdy, heq⟩ := hy
  refine eq_scalarLangevinSol_of_regularized_sum hα hβ hT hf hy_cont hy0 hg_cont hdα
    (fun s hs ↦ ?_) ht
  have hsum := (hdg s hs).add ((hdy s hs).const_mul (lam : ℂ))
  rwa [heq s ⟨hs.1, hs.2.le⟩] at hsum

/-- **Uniqueness for strict literal Caputo scalar Langevin solutions** (Lemma 2.5):
any `IsStrictScalarLangevinSol` equals `scalarLangevinSol` on `[0, T]`. -/
theorem eq_scalarLangevinSol_of_isStrictScalarLangevinSol {α β lam T : ℝ}
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (hT : 0 < T) {φ ψ : ℂ} {f y : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) (hy : IsStrictScalarLangevinSol α β lam T φ ψ f y)
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t = scalarLangevinSol α β lam φ ψ f t :=
  eq_scalarLangevinSol_of_isRegularizedScalarLangevinSol hα hβ hT hf
    (hy.toRegularized hα hβ hT hf) ht

end Complex

end

end Papers.arxiv_2505_08252
