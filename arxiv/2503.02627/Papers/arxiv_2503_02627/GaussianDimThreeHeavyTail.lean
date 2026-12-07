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

public import Papers.arxiv_2503_02627.VarianceAsymptotics

import PaperLib.Probability.Moments.MultivariateCumulant.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Gaussian Limits in Dimensions $d \ge 3$ and Heavy-Tailed Perturbations in Dimension $2$

Formalization of Sections 3.1 (lines 284–340) and 3.2.2 (lines 489–536) of Gabriel
Mastrilli, *Asymptotic fluctuations of smooth linear statistics of independently perturbed
lattices*, `arXiv:2503.02627v1`. Main declarations:
`diagCumulant_add_const`, `diagCumulant_sub_const`, `lower_bound_weighted_charFun_integral`,
`lemma_var_d3`, `thm_tcl_var_unbouded`, `lemma_var_wtr_tail`, `thm_tcl_var_unbounded_2_ss`, and
`not_thm_tcl_var_unbounded_2_ss_of_zero` (see `Papers/arxiv_2503_02627/README.md`).
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Shift Invariance of Diagonal Cumulants for $m \ge 2$ -/

private noncomputable def finpartitionSubsetEquiv {m : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin m))) :
    Finset (Fin m) ≃ ((I : Q.parts) → I.1.powerset) where
  toFun T I := ⟨I.1 ∩ T, Finset.mem_powerset.mpr Finset.inter_subset_left⟩
  invFun A := Finset.univ.biUnion fun I : Q.parts ↦ (A I).1
  left_inv T := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and,
      Subtype.exists]
    refine ⟨fun ⟨_, _, _, hxT⟩ ↦ hxT, fun hxT ↦ ?_⟩
    obtain ⟨I, hI, hxI⟩ := Q.exists_mem (Finset.mem_univ x); exact ⟨I, hI, hxI, hxT⟩
  right_inv A := by
    funext I₀; apply Subtype.ext; ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists]
    refine ⟨fun ⟨hxI₀, I, hI, hxA⟩ ↦ ?_, fun hxA₀ ↦
      ⟨(Finset.mem_powerset.mp (A I₀).2) hxA₀, I₀.1, I₀.2, hxA₀⟩⟩
    have heq := Q.eq_of_mem_parts hI I₀.2 ((Finset.mem_powerset.mp (A ⟨I, hI⟩).2) hxA) hxI₀
    subst heq; exact hxA

/-- Diagonal cumulants of order $m \ge 2$ are invariant under adding a constant shift when all
moments up to order $m$ are finite. -/
theorem diagCumulant_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hint : ∀ k ≤ m, Integrable (fun ω ↦ X ω ^ k) P) (c : ℝ) :
    diagCumulant m (fun ω ↦ X ω + c) P = diagCumulant m X P := by
  classical
  let f : Finset (Fin m) → Fin m → Ω → ℝ := fun T i ω ↦ if i ∈ T then X ω else c
  have hmoment_eq : ∀ (T I : Finset (Fin m)), jointMomentSetFun (f T) P I =
      c ^ (I \ (I ∩ T)).card * ∫ ω, X ω ^ (I ∩ T).card ∂P := fun T I ↦ by
    rw [jointMomentSetFun_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only [f]
    rw [← Finset.prod_filter_mul_prod_filter_not I (· ∈ T),
      show I.filter (· ∈ T) = I ∩ T by ext i; simp,
      show I.filter (fun i ↦ ¬ i ∈ T) = I \ (I ∩ T) by ext i; simp,
      Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_inter.mp hi).2,
      Finset.prod_congr rfl fun i hi ↦ ite_eq_right fun h ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1, h⟩),
      Finset.prod_const, Finset.prod_const, mul_comm]
  have hint_prod : ∀ Q : Finpartition (Finset.univ : Finset (Fin m)),
      (∏ I ∈ Q.parts, ∫ ω, ∏ _i ∈ I, (X ω + c) ∂P) =
        ∑ T : Finset (Fin m), ∏ I ∈ Q.parts, jointMomentSetFun (f T) P I := fun Q ↦ by
    have hI : ∀ I ∈ Q.parts, (∫ ω, ∏ _i ∈ I, (X ω + c) ∂P) =
        ∑ A : I.powerset, c ^ (I \ A.1).card * ∫ ω, X ω ^ A.1.card ∂P := fun I _ ↦ by
      simp_rw [Finset.prod_add, Finset.prod_const, mul_comm (X _ ^ _)]
      rw [integral_finsetSum I.powerset fun A _ ↦
        (hint A.card ((Finset.card_le_univ A).trans_eq (Fintype.card_fin m))).const_mul _,
        ← Finset.sum_coe_sort I.powerset]
      exact Finset.sum_congr rfl fun A _ ↦ integral_const_mul _ _
    rw [Finset.prod_congr rfl hI, ← Finset.prod_coe_sort Q.parts, Fintype.prod_sum]
    refine (Fintype.sum_bijective (finpartitionSubsetEquiv Q)
      (finpartitionSubsetEquiv Q).bijective _ _ fun T ↦ ?_).symm
    rw [← Finset.prod_coe_sort Q.parts (fun I ↦ jointMomentSetFun (f T) P I)]
    exact Finset.prod_congr rfl fun I _ ↦ hmoment_eq T I.1
  rw [diagCumulant_def, jointCumulant_eq_sum_finpartition]
  simp_rw [hint_prod, Finset.mul_sum]; rw [Finset.sum_comm]
  have hvanish : ∀ T : Finset (Fin m), T ≠ Finset.univ →
      setCumulant Finset.univ (jointMomentSetFun (f T) P) = 0 := fun T hT ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, i₀ ∉ T := by
      by_contra! h; exact hT (Finset.eq_univ_iff_forall.mpr h)
    have hN : (Finset.univ \ ({i₀} : Finset (Fin m))).Nonempty :=
      ⟨⟨if i₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩⟩
    refine setCumulant_eq_zero_of_mul_disjoint disjoint_sdiff_self_right
      (Finset.singleton_nonempty i₀) hN (Finset.union_sdiff_of_subset (Finset.subset_univ _))
      fun I hI J hJ ↦ ?_
    rcases Finset.subset_singleton_iff.mp hI with rfl | rfl
    · rw [Finset.empty_union, jointMomentSetFun_empty, probReal_univ, one_mul]
    · have hi₀J : i₀ ∉ J := fun h ↦
        Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self i₀) (hJ h)
      have hfi₀ : ∀ ω, f T i₀ ω = c := fun ω ↦ ite_eq_right fun h ↦ absurd h hi₀
      rw [jointMomentSetFun_singleton, jointMomentSetFun_def, jointMomentSetFun_def]
      simp_rw [Finset.singleton_union, Finset.prod_insert hi₀J, hfi₀, integral_const_mul,
        integral_const, probReal_univ, one_smul]
  rw [Finset.sum_congr rfl fun T _ ↦
      (setCumulant_eq_sum_finpartition Finset.univ (jointMomentSetFun (f T) P)).symm,
    Finset.sum_eq_single Finset.univ (fun T _ hT ↦ hvanish T hT)
      (fun h ↦ absurd (Finset.mem_univ _) h), diagCumulant_def, jointCumulant_def]
  exact setCumulant_congr fun I _ _ ↦ jointMomentSetFun_congr fun i _ ω ↦ by simp [f]

/-- Diagonal cumulants of order $m \ge 2$ are invariant under subtracting a constant shift when
all moments up to order $m$ are finite. -/
theorem diagCumulant_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hint : ∀ k ≤ m, Integrable (fun ω ↦ X ω ^ k) P) (c : ℝ) :
    diagCumulant m (fun ω ↦ X ω - c) P = diagCumulant m X P := by
  simpa only [sub_eq_add_neg] using diagCumulant_add_const hm hint (-c)

/-! ### 2. Variance Lower Bound and Central Limit Theorem in Dimension $d \ge 3$ -/

private theorem sin_sq_div_tendsto_sq (a : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ 2 * Real.sin (a / r) ^ 2) atTop (𝓝 (a ^ 2)) := by
  by_cases ha : a = 0
  · simp [ha]
  · have hslope : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
      rw [Real.cos_zero] at h; exact h.congr fun _ ↦ by simp [div_eq_inv_mul]
    have hq := (tendsto_const_nhds (x := a)).mul (hslope.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop tendsto_id,
        (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ div_ne_zero ha hr.ne'⟩))
    rw [mul_one] at hq
    refine (hq.pow 2).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]; field_simp [hr.ne', ha]

private theorem continuous_norm_fourierPaperReal {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous (fun k : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f k‖) := by
  rw [show (fun k : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f k‖) =
      fun k ↦ ‖SchwartzMap.fourierTransformCLM ℂ (toComplexSchwartz f) k‖ from funext fun k ↦ by
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, norm_fourierPaperReal,
      show (toComplexSchwartz f : EuclideanSpace ℝ (Fin d) → ℂ) = fun z ↦ (f z : ℂ) from
        funext (toComplexSchwartz_apply f)]]
  exact (SchwartzMap.fourierTransformCLM ℂ (toComplexSchwartz f)).continuous.norm

private theorem integral_norm_sq_fourierPaperReal_pos {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0) :
    0 < ∫ k : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f k‖ ^ 2 := by
  rw [integral_norm_sq_fourierPaperReal]; rcases hf with ⟨x₀, hx₀⟩
  have hint_f2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ f x ^ 2) volume :=
    (f.integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 f)).mono'
      (f.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        have hle : |f x| ≤ SchwartzMap.seminorm ℝ 0 0 f := by
          simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 0 0 f x
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq, mul_comm]
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint_f2]
  exact (f.continuous.pow 2).isOpen_support.measure_pos volume ⟨x₀, pow_ne_zero 2 hx₀⟩

private theorem prod_copy_rel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P) :
    ∀ t, 1 - ‖perturbationCharFun X P t‖ ^ 2 =
      2 * ∫ p : Ω × Ω, Real.sin (Real.pi * ⟪t, hX.mk X p.1 - hX.mk X p.2⟫) ^ 2 ∂(P.prod P) := by
  let X' := hX.mk X; let μ := P.prod P; have hX' := hX.measurable_mk
  have hId₁ : IdentDistrib (fun p : Ω × Ω ↦ X' p.1) X' μ P :=
    ⟨(hX'.comp measurable_fst).aemeasurable, hX'.aemeasurable, by
      change μ.map (X' ∘ Prod.fst) = P.map X'
      rw [← Measure.map_map hX' measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hId₂ : IdentDistrib (fun p : Ω × Ω ↦ X' p.2) X' μ P :=
    ⟨(hX'.comp measurable_snd).aemeasurable, hX'.aemeasurable, by
      change μ.map (X' ∘ Prod.snd) = P.map X'
      rw [← Measure.map_map hX' measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]⟩
  intro t
  rw [perturbationCharFun_eq_charFun hX, Measure.map_congr hX.ae_eq_mk,
    ← perturbationCharFun_eq_charFun hX'.aemeasurable,
    congrFun (perturbationCharFun_congr_identDistrib hId₁.symm) t]
  exact one_sub_norm_sq_perturbationCharFun (IdentDistrib.refl hId₁.aemeasurable_fst)
    (hId₂.trans hId₁.symm) (indepFun_prod hX' hX') t

/-- Positive lower bound on $r^2 \int_{\mathbb{R}^d} w(x) (1 - |\varphi(x/r)|^2)\,\mathrm{d}x$
for any integrable nonnegative weight $w$ that is strictly positive on a ball and any non-constant
random vector $X$. -/
theorem lower_bound_weighted_charFun_integral {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w volume)
    (hw_pos : ∃ x₁ : EuclideanSpace ℝ (Fin d), ∃ ρ > 0, ∀ x ∈ Metric.ball x₁ ρ, 0 < w x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hX_nonconst : ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, X ω = c) :
    ∃ c > 0, ∃ r₀ > 0, ∀ r > r₀,
      c ≤ r ^ 2 * ∫ x, w x * (1 - ‖perturbationCharFun X P (r⁻¹ • x)‖ ^ 2) := by
  by_contra hnot; push Not at hnot
  let X' := hX.mk X; have hX'_meas := hX.measurable_mk
  let w' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (hw_int.aemeasurable.mk w x) 0
  have hw'_meas : Measurable w' := hw_int.aemeasurable.measurable_mk.max measurable_const
  have hw'_nonneg : ∀ x, 0 ≤ w' x := fun _ ↦ le_max_right _ _
  have hw_ae : w =ᵐ[volume] w' := hw_int.aemeasurable.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [w']; rw [← hx, max_eq_left (hw_nonneg x)]
  have hw'_int := hw_int.congr hw_ae
  let μ : Measure (Ω × Ω) := P.prod P
  let X₁ : Ω × Ω → EuclideanSpace ℝ (Fin d) := fun p ↦ X' p.1
  let X₂ : Ω × Ω → EuclideanSpace ℝ (Fin d) := fun p ↦ X' p.2
  have hX₁_meas : Measurable X₁ := hX'_meas.comp measurable_fst
  have hX₂_meas : Measurable X₂ := hX'_meas.comp measurable_snd
  let sinTerm : ℝ → EuclideanSpace ℝ (Fin d) → Ω × Ω → ℝ := fun r x p ↦
    r ^ 2 * Real.sin (Real.pi * ⟪x, X₁ p - X₂ p⟫ / r) ^ 2
  have hsin_meas : ∀ r x, Measurable (sinTerm r x) := fun r x ↦
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
      r ^ 2 * Real.sin (Real.pi * ⟪x, v⟫ / r) ^ 2).measurable.comp (hX₁_meas.sub hX₂_meas)
  have hcoupl : ∀ (r : ℝ) (_ : 0 < r) (x : EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal (w' x * (r ^ 2 * (1 - ‖perturbationCharFun X P (r⁻¹ • x)‖ ^ 2))) =
        ∫⁻ p : Ω × Ω, ENNReal.ofReal (2 * w' x) * ENNReal.ofReal (sinTerm r x p) ∂μ := by
    intro r _ x; rw [prod_copy_rel hX (r⁻¹ • x)]
    have hint_sin : Integrable (sinTerm r x) μ := Integrable.of_bound
      (hsin_meas r x).aestronglyMeasurable (r ^ 2) (Eventually.of_forall fun p ↦
        (Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg _))).trans_le
          (mul_le_of_le_one_right (sq_nonneg r) (Real.sin_sq_le_one _)))
    have heq_real : w' x * (r ^ 2 * (2 * ∫ p : Ω × Ω,
        Real.sin (Real.pi * ⟪r⁻¹ • x, X₁ p - X₂ p⟫) ^ 2 ∂μ)) =
        2 * w' x * ∫ p : Ω × Ω, sinTerm r x p ∂μ := by
      simp only [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only [sinTerm]; rw [inner_smul_left, RCLike.conj_to_real]; ring)
    rw [heq_real, ENNReal.ofReal_mul (mul_nonneg zero_le_two (hw'_nonneg x)),
      ofReal_integral_eq_lintegral_ofReal hint_sin
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg r) (sq_nonneg _))]
    exact (lintegral_const_mul _ (hsin_meas r x).ennreal_ofReal).symm
  choose r hr_gt hr_lt using fun n : ℕ ↦
    hnot (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity) (max (n : ℝ) 1) (by positivity)
  have hr_pos : ∀ n : ℕ, 0 < r n :=
    fun n ↦ (zero_lt_one.trans_le (le_max_right (n : ℝ) 1)).trans (hr_gt n)
  have hr_lim : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun n ↦ (le_max_left (n : ℝ) 1).trans (hr_gt n).le) tendsto_natCast_atTop_atTop
  let φ := perturbationCharFun X P
  have hφ_cont : Continuous φ := by
    rw [show φ = fun t ↦ charFun (P.map X) ((2 * Real.pi) • t) from
      funext (perturbationCharFun_eq_charFun hX)]
    exact continuous_charFun.comp (continuous_const_smul (2 * Real.pi))
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (w' x * ((r n) ^ 2 * (1 - ‖φ ((r n)⁻¹ • x)‖ ^ 2)))
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ (hw'_meas.mul (measurable_const.mul
    (measurable_const.sub ((hφ_cont.comp (continuous_const_smul (r n)⁻¹)).norm.pow
      2).measurable))).ennreal_ofReal
  have hI_tendsto : Tendsto (fun n : ℕ ↦ ∫⁻ x, F n x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
    have h1_nn : ∀ x, 0 ≤ 1 - ‖φ ((r n)⁻¹ • x)‖ ^ 2 :=
      fun x ↦ sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_perturbationCharFun_le X P _))
    have hint_n : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        w' x * ((r n) ^ 2 * (1 - ‖φ ((r n)⁻¹ • x)‖ ^ 2))) volume :=
      (hw'_int.mul_const ((r n) ^ 2)).mono' (hw'_meas.aestronglyMeasurable.mul
        (continuous_const.mul (continuous_const.sub ((hφ_cont.comp
          (continuous_const_smul (r n)⁻¹)).norm.pow 2))).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hw'_nonneg x) (mul_nonneg (sq_nonneg _) (h1_nn x)))]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _)
            (by linarith [sq_nonneg ‖φ ((r n)⁻¹ • x)‖])) (hw'_nonneg x))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun x ↦
      mul_nonneg (hw'_nonneg x) (mul_nonneg (sq_nonneg _) (h1_nn x)))]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hr_lt n).le)
    rw [← integral_const_mul]
    exact integral_congr_ae (hw_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ∫⁻ p : Ω × Ω, ENNReal.ofReal ((Real.pi * ⟪x, X₁ p - X₂ p⟫) ^ 2) ∂μ
  have hpi_meas : ∀ z : EuclideanSpace ℝ (Fin d),
      Measurable (fun p : Ω × Ω ↦ ENNReal.ofReal ((Real.pi * ⟪z, X₁ p - X₂ p⟫) ^ 2)) := fun z ↦
    ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
      (Real.pi * ⟪z, v⟫) ^ 2).measurable.comp (hX₁_meas.sub hX₂_meas)).ennreal_ofReal
  have hg_le : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (2 * w' x) * g x ≤ liminf (fun n ↦ F n x) atTop := fun x ↦ by
    have hG_meas : ∀ n : ℕ, Measurable (fun p ↦ ENNReal.ofReal (2 * w' x) *
        ENNReal.ofReal (sinTerm (r n) x p)) := fun n ↦
      measurable_const.mul (hsin_meas (r n) x).ennreal_ofReal
    have hG_pt : ∀ p : Ω × Ω, liminf (fun n ↦ ENNReal.ofReal (2 * w' x) *
        ENNReal.ofReal (sinTerm (r n) x p)) atTop =
        ENNReal.ofReal (2 * w' x) * ENNReal.ofReal ((Real.pi * ⟪x, X₁ p - X₂ p⟫) ^ 2) := fun p ↦
      Tendsto.liminf_eq (ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp
        ((sin_sq_div_tendsto_sq (Real.pi * ⟪x, X₁ p - X₂ p⟫)).comp hr_lim))
          (Or.inr ENNReal.ofReal_ne_top))
    have hfatou_p := MeasureTheory.lintegral_liminf_le (μ := μ) hG_meas (u := atTop)
    simp_rw [hG_pt] at hfatou_p; rw [lintegral_const_mul _ (hpi_meas x)] at hfatou_p
    exact hfatou_p.trans_eq
      (congrArg (liminf · atTop) (funext fun n ↦ (hcoupl (r n) (hr_pos n) x).symm))
  have hprod_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Ω × Ω) ↦
      ENNReal.ofReal ((Real.pi * ⟪q.1, X₁ q.2 - X₂ q.2⟫) ^ 2)) :=
    ((by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (Real.pi * ⟪q.1, q.2⟫) ^ 2).measurable.comp
        (measurable_fst.prodMk ((hX₁_meas.sub hX₂_meas).comp measurable_snd))).ennreal_ofReal
  have h_fatou_x : ∫⁻ x, ENNReal.ofReal (2 * w' x) * g x = 0 := le_antisymm (((lintegral_mono
    (μ := volume) hg_le).trans (MeasureTheory.lintegral_liminf_le (μ := volume) hF_meas
      (u := atTop))).trans_eq hI_tendsto.liminf_eq) bot_le
  rcases hw_pos with ⟨x₁, ρ, hρ_pos, hx₁_pos⟩
  have h_ball_ae : ∀ᵐ x ∂volume, x ∈ Metric.ball x₁ ρ → g x = 0 := by
    have hg_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (2 * w' x) * g x) :=
      (measurable_const.mul hw'_meas).ennreal_ofReal.mul
        (Measurable.lintegral_prod_right' hprod_meas)
    filter_upwards [(lintegral_eq_zero_iff hg_meas).mp h_fatou_x, hw_ae] with x hx_eq hwx hx_ball
    rw [← hwx] at hx_eq
    exact (mul_eq_zero.mp hx_eq).resolve_left
      (ENNReal.ofReal_pos.mpr (mul_pos zero_lt_two (hx₁_pos x hx_ball))).ne'
  have h_ball_all : ∀ x ∈ Metric.ball x₁ ρ, g x = 0 := fun x hx_ball ↦ by
    have hy_ex : ∀ k : ℕ, ∃ y ∈ Metric.ball x (((k : ℝ) + 1)⁻¹) ∩ Metric.ball x₁ ρ, g y = 0 :=
        fun k ↦ by
      by_contra hnone; push Not at hnone
      have hU_pos : 0 < volume (Metric.ball x (((k : ℝ) + 1)⁻¹) ∩ Metric.ball x₁ ρ) :=
        (Metric.isOpen_ball.inter Metric.isOpen_ball).measure_pos volume
          ⟨x, Metric.mem_ball_self (by positivity), hx_ball⟩
      have hU_sub : Metric.ball x (((k : ℝ) + 1)⁻¹) ∩ Metric.ball x₁ ρ ⊆
          {y | ¬ (y ∈ Metric.ball x₁ ρ → g y = 0)} := fun y hy h ↦ hnone y hy (h hy.2)
      exact hU_pos.ne' (measure_mono_null hU_sub (ae_iff.mp h_ball_ae))
    choose y hy_mem hy_g using hy_ex
    have hy_tendsto : Tendsto y atTop (𝓝 x) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun k hk ↦ (Metric.mem_ball.mp (hy_mem k).1).trans_le ?_⟩
      have hle : ((K : ℝ) + 1) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      exact (inv_anti₀ (by positivity) hle).trans (by simpa [one_div] using hK.le)
    have hfatou_y :=
      MeasureTheory.lintegral_liminf_le (μ := μ) (fun k ↦ hpi_meas (y k)) (u := atTop)
    have hK_pt : ∀ p : Ω × Ω, liminf (fun k ↦ ENNReal.ofReal ((Real.pi * ⟪y k, X₁ p - X₂ p⟫) ^ 2))
        atTop = ENNReal.ofReal ((Real.pi * ⟪x, X₁ p - X₂ p⟫) ^ 2) := fun p ↦ Tendsto.liminf_eq
      ((ENNReal.continuous_ofReal.tendsto _).comp (((hy_tendsto.inner tendsto_const_nhds).const_mul
        Real.pi).pow 2))
    simp_rw [hK_pt] at hfatou_y; change g x ≤ liminf (fun k ↦ g (y k)) atTop at hfatou_y
    simp_rw [hy_g, liminf_const] at hfatou_y; exact le_antisymm hfatou_y bot_le
  have h_ae_orth : ∀ z ∈ Metric.ball x₁ ρ, ∀ᵐ p ∂μ, ⟪z, X₁ p - X₂ p⟫ = 0 := fun z hz ↦ by
    filter_upwards [(lintegral_eq_zero_iff (hpi_meas z)).mp (h_ball_all z hz)] with p hp
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hp)
      (sq_nonneg _)))).resolve_left Real.pi_ne_zero
  have h_basis_ae : ∀ i : Fin d, ∀ᵐ p ∂μ,
      ⟪x₁ + (ρ / 2) • EuclideanSpace.single i (1 : ℝ), X₁ p - X₂ p⟫ = 0 := fun i ↦ h_ae_orth _ (by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1
      by simp, Real.norm_of_nonneg (half_pos hρ_pos).le, mul_one]; exact half_lt_self hρ_pos)
  have h_ae_eq : ∀ᵐ p ∂μ, X₁ p = X₂ p := by
    filter_upwards [h_ae_orth x₁ (Metric.mem_ball_self hρ_pos), ae_all_iff.mpr h_basis_ae] with
      p hp1 hp_all
    rw [← sub_eq_zero]; apply PiLp.ext; intro i; have hi := hp_all i
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hp1, zero_add,
      EuclideanSpace.inner_single_left, map_one, one_mul, mul_eq_zero] at hi
    simpa using hi.resolve_left (half_pos hρ_pos).ne'
  obtain ⟨ω₁, hω₁⟩ := (Measure.ae_ae_of_ae_prod h_ae_eq).exists
  exact hX_nonconst ⟨X' ω₁, (hX.ae_eq_mk.mp (hω₁.mono fun _ h2 h1 ↦ h1.trans h2.symm))⟩

/-- Variance lower bound in dimension $d \ge 1$: if $f \in \mathcal{S}
(\mathbb{R}^d)$ is non-null, $(\xi_x)_{x \in \mathbb{Z}^d}$ are i.i.d. and not a.s. constant,
and $h : (0, \infty) \to (0, \infty)$ satisfies $\lim_{r \to \infty} h(r) = 0$, then
$\mathrm{Var}[T_r^0] \ge C r^{d - 2} h(r)$ for all sufficiently large $r$. -/
theorem lemma_var_d3 {d : ℕ} (hd : 1 ≤ d) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hf : ∃ x₀, f x₀ ≠ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_nonconst : ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ξ 0 ω = c)
    {h : ℝ → ℝ} (hh_pos : ∀ r > 0, 0 < h r) (hh_lim : Tendsto h atTop (𝓝 0)) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r > r₀,
      C * r ^ ((d : ℝ) - 2) * h r ≤ variance (nonStatLinearStat f ξ r) P := by
  have hF_int_pos := integral_norm_sq_fourierPaperReal_pos f hf
  obtain ⟨x₁, hx₁_pos⟩ : ∃ x₁ : EuclideanSpace ℝ (Fin d), 0 < ‖fourierPaperReal f x₁‖ := by
    by_contra! hzero; simp_rw [fun k ↦ show ‖fourierPaperReal f k‖ ^ 2 = 0 by
      rw [le_antisymm (hzero k) (norm_nonneg _), zero_pow two_ne_zero], integral_zero] at hF_int_pos
    exact lt_irrefl 0 hF_int_pos
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp (continuous_norm_fourierPaperReal
    f).continuousAt (‖fourierPaperReal f x₁‖ / 2) (half_pos hx₁_pos)
  obtain ⟨c, hc_pos, r₁, _, h_lb⟩ := lower_bound_weighted_charFun_integral (fun _ ↦ sq_nonneg _)
    (integrable_norm_sq_fourierPaperReal f) ⟨x₁, ρ, hρ_pos, fun x hx ↦ pow_pos (by
      have hd_lt := hρ hx; rw [Real.dist_eq] at hd_lt; linarith [(abs_lt.mp hd_lt).1]) 2⟩
    (hξ_id 0).aemeasurable_snd hξ_nonconst
  obtain ⟨C_var, hC_var0, hC_var⟩ :=
    cor_expec_var_variance f hξ_indep hξ_id (by norm_num : (0 : ℝ) < 3)
  obtain ⟨R_h, hR_h⟩ := Metric.tendsto_atTop.mp hh_lim 1 zero_lt_one
  let r_tail : ℝ := ((C_var + 1) * (2 / c)) ^ (1 / 2 : ℝ)
  refine ⟨c / 2, half_pos hc_pos, max (max r₁ 1) (max R_h r_tail),
    lt_of_lt_of_le (zero_lt_one.trans_le (le_max_right r₁ 1)) (le_max_left _ _), fun r hr ↦ ?_⟩
  have hr1 : 1 < r := lt_of_le_of_lt ((le_max_right r₁ 1).trans (le_max_left _ _)) hr
  have hr_pos := zero_lt_one.trans hr1; have hvar_lb := (abs_sub_le_iff.mp (hC_var hr_pos)).2
  have h_main : c * r ^ ((d : ℝ) - 2) ≤ r ^ d * ∫ x, ‖fourierPaperReal f x‖ ^ 2 *
      (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left (h_lb r (lt_of_le_of_lt ((le_max_left r₁ 1).trans
      (le_max_left _ _)) hr)) (Real.rpow_nonneg hr_pos.le ((d : ℝ) - 2))
    rw [← mul_assoc, show r ^ ((d : ℝ) - 2) * r ^ (2 : ℕ) = (r ^ d : ℝ) by
      rw [← Real.rpow_natCast r d, ← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]
      congr 1; ring] at h1
    rwa [mul_comm (r ^ ((d : ℝ) - 2)) c] at h1
  have h_err : C_var * r ^ (-(3 : ℝ)) ≤ (c / 2) * r ^ ((d : ℝ) - 2) := by
    have hsq : (C_var + 1) * (2 / c) ≤ r ^ 2 := by
      have h1 := Real.rpow_le_rpow (by positivity) (((le_max_right R_h r_tail).trans
        (le_max_right _ _)).trans hr.le) (by norm_num : (0 : ℝ) ≤ 2)
      dsimp only [r_tail] at h1
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel two_ne_zero, Real.rpow_one,
        Real.rpow_two] at h1
    have h_inv_le : C_var * r ^ (-(2 : ℝ)) ≤ c / 2 := by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_two, mul_inv_le_iff₀ (sq_pos_of_pos hr_pos)]
      have h_mul := mul_le_mul_of_nonneg_right hsq (half_pos hc_pos).le
      have h_id : (C_var + 1) * (2 / c) * (c / 2) = C_var + 1 := by field_simp [hc_pos.ne']
      linarith [h_id]
    have h_exp : r ^ (-(3 : ℝ)) ≤ r ^ ((d : ℝ) - 2) * r ^ (-(2 : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [← Real.rpow_add hr_pos]; exact Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
    calc C_var * r ^ (-(3 : ℝ)) ≤ (C_var * r ^ (-(2 : ℝ))) * r ^ ((d : ℝ) - 2) := by
          rw [mul_comm (C_var * _)]
          exact (mul_le_mul_of_nonneg_left h_exp hC_var0).trans_eq (by ring)
      _ ≤ (c / 2) * r ^ ((d : ℝ) - 2) :=
          mul_le_mul_of_nonneg_right h_inv_le (Real.rpow_nonneg hr_pos.le _)
  have h_h1 : h r ≤ 1 := by
    have hdist := hR_h r (((le_max_left R_h r_tail).trans (le_max_right _ _)).trans hr.le)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos r hr_pos)] at hdist; exact hdist.le
  exact (mul_le_mul_of_nonneg_left h_h1 (mul_nonneg (half_pos hc_pos).le
    (Real.rpow_nonneg hr_pos.le _))).trans (by linarith)

private theorem aemeasurable_nonStatLinearStat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) (r : ℝ) :
    AEMeasurable (nonStatLinearStat f ξ r) P := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [show nonStatLinearStat f ξ r =
        nonStatLinearStat (dilateSchwartz f (by norm_num : (-1 : ℝ) ≠ 0)) ξ (-r) by
      ext ω; simp only [nonStatLinearStat_def]; refine tsum_congr fun x ↦ ?_
      simp only [dilateSchwartz_apply, smul_smul]
      rw [show (-1 : ℝ)⁻¹ * (-r)⁻¹ = r⁻¹ by rw [inv_neg, inv_one, inv_neg, neg_mul_neg, one_mul]]]
    simpa only [pow_one] using
      (integrable_pow_nonStatLinearStat _ hξ_indep hξ_id (neg_pos.mpr hr) 1).aemeasurable
  · rw [show nonStatLinearStat f ξ 0 = fun _ ↦ ∑' _ : Fin d → ℤ, f 0 by
      ext ω; simp [nonStatLinearStat_def]]
    exact measurable_const.aemeasurable
  · simpa only [pow_one] using (integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 1).aemeasurable

private theorem integrable_pow_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hint : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P) (a c : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ (a * (X ω - c)) ^ k) P := by
  rw [show (fun ω ↦ (a * (X ω - c)) ^ k) = fun ω ↦ a ^ k * ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-c) ^ (k - j) * X ω ^ j from funext fun ω ↦ by
    rw [mul_pow, sub_eq_add_neg, add_pow]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact (integrable_finsetSum _ fun j _ ↦ (hint j).const_mul _).const_mul _

private theorem tendstoInDistribution_nonStat_of_var_rpow_ge {d : ℕ} {ι Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} (hr_lim : Tendsto r l atTop)
    {c_v γ : ℝ} (hc_v : 0 < c_v) (hγ : 0 < γ)
    (hvar_lb : ∀ᶠ i in l, c_v * (r i) ^ γ ≤ variance (nonStatLinearStat f ξ (r i)) P) :
    TendstoInDistribution
      (fun i ω ↦ (variance (nonStatLinearStat f ξ (r i)) P) ^ (-(1 / 2 : ℝ)) *
        (nonStatLinearStat f ξ (r i) ω - (r i) ^ d * ∫ x, f x))
      l Z (fun _ ↦ P) P' := by
  let V : ι → ℝ := fun i ↦ variance (nonStatLinearStat f ξ (r i)) P
  let s : ι → ℝ := fun i ↦ (V i) ^ (-(1 / 2 : ℝ))
  let M : ι → ℝ := fun i ↦ (r i) ^ d * ∫ x, f x
  let Y : ι → Ω → ℝ := fun i ω ↦ s i * (nonStatLinearStat f ξ (r i) ω - M i)
  have hr_ge1 : ∀ᶠ i in l, 1 ≤ r i := hr_lim (eventually_ge_atTop (1 : ℝ))
  have hV_ge : ∀ᶠ i in l, c_v ≤ V i := hr_ge1.mp (hvar_lb.mono fun i hvi hri ↦
    (le_mul_of_one_le_right hc_v.le (Real.one_le_rpow hri hγ.le)).trans hvi)
  have hX_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦
    ((aemeasurable_nonStatLinearStat f hξ_indep hξ_id (r i)).sub_const _).const_mul _
  have hX_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ Y i ω ^ k) P := fun k ↦ hr_ge1.mono
    fun i hri ↦ integrable_pow_affine
      (integrable_pow_nonStatLinearStat f hξ_indep hξ_id (zero_lt_one.trans_le hri)) _ _ k
  rcases cor_expec_var_mean f hξ_indep hξ_id zero_lt_one with ⟨C₁, _, hC₁⟩
  have hmean : Tendsto (fun i ↦ ∫ ω, Y i ω ∂P) l (𝓝 0) := by
    have hzero : Tendsto (fun i ↦ c_v ^ (-(1 / 2 : ℝ)) * C₁ * (r i) ^ (-1 : ℝ)) l (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp hr_lim).const_mul _
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [hr_ge1, hV_ge] with i hri hVi
    have hrp := zero_lt_one.trans_le hri
    have hs_le : ‖s i‖ ≤ c_v ^ (-(1 / 2 : ℝ)) :=
      (Real.norm_of_nonneg (Real.rpow_nonneg (variance_nonneg _ _) _)).trans_le
        (Real.rpow_le_rpow_of_nonpos hc_v hVi (by norm_num))
    have hint1 : Integrable (nonStatLinearStat f ξ (r i)) P := by
      simpa only [pow_one] using integrable_pow_nonStatLinearStat f hξ_indep hξ_id hrp 1
    rw [show (∫ ω, Y i ω ∂P) = s i * (∫ ω, nonStatLinearStat f ξ (r i) ω ∂P - M i) by
      dsimp only [Y]; rw [integral_const_mul, integral_sub hint1 (integrable_const _),
        integral_const, probReal_univ, one_smul], norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul hs_le (hC₁ hrp) (abs_nonneg _)
      (Real.rpow_nonneg hc_v.le _)).trans_eq (by ring)
  have hvar : Tendsto (fun i ↦ ∫ ω, Y i ω ^ 2 ∂P) l (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have hev : ∀ᶠ i in l, ∫ ω, Y i ω ^ 2 ∂P = 1 + (∫ ω, Y i ω ∂P) ^ 2 := by
      filter_upwards [hr_ge1, hV_ge] with i hri hVi
      have hrp := zero_lt_one.trans_le hri; have hVp := hc_v.trans_le hVi
      have hc2 : diagCumulant 2 (Y i) P = 1 := by
        dsimp only [Y]; rw [PaperLib.ProbabilityTheory.diagCumulant_const_mul,
          diagCumulant_sub_const le_rfl (fun k _ ↦
            integrable_pow_nonStatLinearStat f hξ_indep hξ_id hrp k),
          diagCumulant_two_nonStatLinearStat f hξ_indep hξ_id hrp]
        change (V i ^ (-(1 / 2 : ℝ))) ^ 2 * V i = 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hVp.le]; norm_num
        rw [Real.rpow_neg_one, inv_mul_cancel₀ hVp.ne']
      linarith [diagCumulant_two (Y i) P]
    exact (by simpa using tendsto_const_nhds.add (hmean.pow 2) :
      Tendsto (fun i ↦ 1 + (∫ ω, Y i ω ∂P) ^ 2) l (𝓝 ((1 : ℝ≥0) : ℝ))).congr'
        (hev.mono fun _ h ↦ h.symm)
  refine tendstoInDistribution_gaussianReal_of_eventually_cumulants 1 hX_meas hZ hX_int hmean hvar
    ⟨Nat.floor (2 * (d : ℝ) / γ) + 3, fun m hm ↦ ?_⟩
  have hexp_neg : (0 : ℝ) < (m : ℝ) * γ / 2 - (d : ℝ) := by
    have hm_ge : (Nat.floor (2 * (d : ℝ) / γ) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (by omega : Nat.floor (2 * (d : ℝ) / γ) + 1 ≤ m)
    linarith [(div_lt_iff₀ hγ).mp ((Nat.lt_floor_add_one (2 * (d : ℝ) / γ)).trans_le hm_ge)]
  rcases abs_diagCumulant_nonStatLinearStat_le (by omega : 1 ≤ m) f hξ_indep hξ_id with
    ⟨c_m, _, hc_m⟩
  have hzero_m : Tendsto (fun i ↦
      (c_v ^ (-(1 / 2 : ℝ))) ^ m * c_m * (r i) ^ (-((m : ℝ) * γ / 2 - (d : ℝ)))) l (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp_neg).comp hr_lim).const_mul _
  refine squeeze_zero_norm' ?_ hzero_m
  filter_upwards [hr_ge1, hvar_lb] with i hri hvi
  have hrp := zero_lt_one.trans_le hri
  have hs_nn : 0 ≤ s i := Real.rpow_nonneg (variance_nonneg _ _) _
  have hs_le : s i ≤ c_v ^ (-(1 / 2 : ℝ)) * (r i) ^ (-(γ / 2)) :=
    (Real.rpow_le_rpow_of_nonpos (mul_pos hc_v (Real.rpow_pos_of_pos hrp γ)) hvi
      (by norm_num)).trans_eq (by rw [Real.mul_rpow hc_v.le (Real.rpow_nonneg hrp.le γ),
        ← Real.rpow_mul hrp.le, show γ * -(1 / 2 : ℝ) = -(γ / 2) by ring])
  have hs_pow : s i ^ m ≤ (c_v ^ (-(1 / 2 : ℝ))) ^ m * (r i) ^ (-((m : ℝ) * γ / 2)) :=
    (pow_le_pow_left₀ hs_nn hs_le m).trans_eq (by
      rw [mul_pow, ← Real.rpow_natCast ((r i) ^ _), ← Real.rpow_mul hrp.le]; congr 2; ring)
  have hdiag : diagCumulant m (Y i) P =
      s i ^ m * diagCumulant m (nonStatLinearStat f ξ (r i)) P := by
    dsimp only [Y]
    rw [PaperLib.ProbabilityTheory.diagCumulant_const_mul, diagCumulant_sub_const (by omega)
      (fun k _ ↦ integrable_pow_nonStatLinearStat f hξ_indep hξ_id hrp k)]
  rw [hdiag, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs_nn m)]
  refine (mul_le_mul hs_pow (hc_m hri) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show (c_v ^ (-(1 / 2 : ℝ))) ^ m * (r i) ^ (-((m : ℝ) * γ / 2)) * (c_m * (r i) ^ d) =
      (c_v ^ (-(1 / 2 : ℝ))) ^ m * c_m * ((r i) ^ (-((m : ℝ) * γ / 2)) * (r i) ^ d) by ring,
    ← Real.rpow_natCast (r i) d, ← Real.rpow_add hrp]
  congr 2; ring

/-- Central limit theorem in dimension $d \ge 3$: for any
non-null $f \in \mathcal{S}(\mathbb{R}^d)$ and i.i.d. non-constant perturbations
$(\xi_x)_{x \in \mathbb{Z}^d}$, $\mathrm{Var}[T_r^0]^{-1/2}(T_r^0 - r^d \int f)$ converges in
distribution to $\mathcal{N}(0, 1)$ as $r \to \infty$. -/
theorem thm_tcl_var_unbouded {d : ℕ} (hd : 3 ≤ d)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_nonconst : ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ξ 0 ω = c)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun r ω ↦ (variance (nonStatLinearStat f ξ r) P) ^ (-(1 / 2 : ℝ)) *
        (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x))
      atTop Z (fun _ ↦ P) P' := by
  obtain ⟨C, hC_pos, r₀, _, h_lb⟩ := lemma_var_d3 (by omega : 1 ≤ d) f hf hξ_indep hξ_id
    hξ_nonconst (fun r hr ↦ Real.rpow_pos_of_pos hr _)
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendstoInDistribution_nonStat_of_var_rpow_ge f hξ_indep hξ_id hZ tendsto_id hC_pos
    (by norm_num : (0 : ℝ) < 1 / 2) ?_
  filter_upwards [eventually_gt_atTop (max r₀ 1)] with r hr
  have hr1 : 1 ≤ r := ((le_max_right r₀ 1).trans_lt hr).le
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 : r ^ (1 / 2 : ℝ) ≤ r ^ ((d : ℝ) - 2) * r ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hr1)]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  exact (mul_le_mul_of_nonneg_left h2 hC_pos.le).trans
    (by linarith [h_lb r ((le_max_left r₀ 1).trans_lt hr)])

/-! ### 3. Heavy-Tailed Perturbations in Dimension $d = 2$ -/

/-- Tail lower bound for $\mathrm{Var}[T_r^0]$ in dimension $d = 2$:
for non-null $f \in \mathcal{S}(\mathbb{R}^2)$ and i.i.d. perturbations $(\xi_x)$, there exist
$C > 0$, $\eta > 0$, $C' \ge 0$, and $r_0 > 0$ such that
$\mathrm{Var}[T_r^0] \ge C r^2 \mathbb{P}[\|\xi_0\| \ge \eta r] - C' r^{-1}$ for all $r \ge r_0$. -/
theorem lemma_var_wtr_tail (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) :
    ∃ C > 0, ∃ η > 0, ∃ C' ≥ 0, ∃ r₀ > 0, ∀ r ≥ r₀,
      C * r ^ 2 * P.real {ω | η * r ≤ ‖ξ 0 ω‖} - C' * r ^ (-1 : ℝ) ≤
        variance (nonStatLinearStat f ξ r) P := by
  obtain ⟨C', hC'0, hC'⟩ := cor_expec_var_variance f hξ_indep hξ_id one_pos
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖fourierPaperReal f x‖ ^ 2
  have hw_nonneg : ∀ x, 0 ≤ w x := fun _ ↦ sq_nonneg _
  have hw_int := integrable_norm_sq_fourierPaperReal f
  have hw_cont := continuous_norm_fourierPaperReal f
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ∫ x, w x * Real.cos (2 * Real.pi * ⟪x, u⟫)
  have hF0 : F 0 = ∫ x, w x := by simp [F]
  have hF0_pos : 0 < F 0 := hF0 ▸ integral_norm_sq_fourierPaperReal_pos f hf
  have hF_lim : Tendsto F (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    have hrl := (Complex.continuous_re.tendsto 0).comp
      (tendsto_integral_exp_inner_smul_cocompact (fun x : EuclideanSpace ℝ (Fin 2) ↦ (w x : ℂ)))
    rw [← Metric.cobounded_eq_cocompact] at hrl; refine hrl.congr fun u ↦ ?_
    have hint_c : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ 𝐞 (-⟪x, u⟫) • (w x : ℂ)) :=
      (Real.fourierIntegral_convergent_iff u).2 (Complex.ofRealCLM.integrable_comp hw_int)
    dsimp only [Function.comp_apply]
    rw [← RCLike.re_eq_complex_re, ← RCLike.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ hint_c]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_apply, RCLike.reCLM_apply, RCLike.re_eq_complex_re]
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm _ (w x : ℂ),
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_neg, Real.cos_neg])
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    (Metric.tendsto_nhds.mp hF_lim (F 0 / 2) (half_pos hF0_pos))
  let η : ℝ := 2 * max R 1; have hη_pos : 0 < η := by positivity
  have hF_gap : ∀ v : EuclideanSpace ℝ (Fin 2), η / 2 ≤ ‖v‖ → F 0 / 2 ≤ F 0 - F v := fun v hv ↦ by
    have hd : |F v| < F 0 / 2 := by
      simpa [Real.dist_eq, sub_zero] using hR ((le_max_left R 1).trans (by linarith))
    linarith [(abs_lt.mp hd).2]
  have hX_aemeas := (hξ_id 0).aemeasurable_snd
  let X' := hX_aemeas.mk (ξ 0); have hX'_meas := hX_aemeas.measurable_mk
  let μ : Measure (Ω × Ω) := P.prod P
  let X₁ : Ω × Ω → EuclideanSpace ℝ (Fin 2) := fun p ↦ X' p.1
  let X₂ : Ω × Ω → EuclideanSpace ℝ (Fin 2) := fun p ↦ X' p.2
  have hX₁_meas : Measurable X₁ := hX'_meas.comp measurable_fst
  have hX₂_meas : Measurable X₂ := hX'_meas.comp measurable_snd
  let B : ℕ → Set Ω := fun n ↦ {ω | ‖X' ω‖ < η * ((n : ℝ) + 1) / 2}
  have hB_mono : Monotone B := fun m n hmn ω hω ↦ (hω : ‖X' ω‖ < _).trans_le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.add_le_add_right hmn 1) hη_pos.le) zero_le_two)
  have hB_union : (⋃ n : ℕ, B n) = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖X' ω‖ / η)
    have hn' := (div_lt_iff₀ hη_pos).mp (hn.trans (lt_add_one (n : ℝ)))
    exact Set.mem_iUnion.mpr ⟨n, by change ‖X' ω‖ < η * ((n : ℝ) + 1) / 2; linarith⟩
  have hB_tend : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := P) hB_mono; rw [hB_union, measure_univ] at ht
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB_tend (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨F 0 / 4, by positivity, η, hη_pos, C', hC'0, max ((N : ℝ) + 1) 1, by positivity,
    fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr_N : (N : ℝ) + 1 ≤ r := (le_max_left _ _).trans hr
  let K : EuclideanSpace ℝ (Fin 2) → Ω × Ω → ℝ := fun x p ↦
    w x * (1 - Real.cos (2 * Real.pi * ⟪r⁻¹ • x, X₁ p - X₂ p⟫))
  have hK_meas : Measurable (Function.uncurry K) := by
    have hinner_eq : (fun q : EuclideanSpace ℝ (Fin 2) × (Ω × Ω) ↦ ⟪r⁻¹ • q.1, X₁ q.2 - X₂ q.2⟫) =
        fun q ↦ ∑ i : Fin 2, (X₁ q.2 i - X₂ q.2 i) * (r⁻¹ * q.1 i) := by
      ext q; rw [PiLp.inner_apply]; simp [mul_comm]
    have hinner_m : Measurable
        (fun q : EuclideanSpace ℝ (Fin 2) × (Ω × Ω) ↦ ⟪r⁻¹ • q.1, X₁ q.2 - X₂ q.2⟫) := by
      rw [hinner_eq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) :=
        (PiLp.continuous_apply 2 _ i).measurable
      exact ((hcoord.comp (hX₁_meas.comp measurable_snd)).sub
        (hcoord.comp (hX₂_meas.comp measurable_snd))).mul
        (measurable_const.mul (hcoord.comp measurable_fst))
    exact ((hw_cont.pow 2).measurable.comp measurable_fst).mul (measurable_const.sub
      (Real.continuous_cos.measurable.comp (measurable_const.mul hinner_m)))
  have hK_int : Integrable (Function.uncurry K) (volume.prod μ) :=
    ((hw_int.const_mul 2).mul_prod (integrable_const (1 : ℝ))).mono' hK_meas.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg q.1), mul_one, mul_comm 2 (w q.1)]
        have hcos := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * ⟪r⁻¹ • q.1, X₁ q.2 - X₂ q.2⟫))
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (hw_nonneg q.1))
  have hK_eq_F : ∀ p : Ω × Ω, ∫ x, K x p = F 0 - F (r⁻¹ • (X₁ p - X₂ p)) := fun p ↦ by
    have hcos_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        w x * Real.cos (2 * Real.pi * ⟪x, r⁻¹ • (X₁ p - X₂ p)⟫)) volume :=
      hw_int.mono' ((hw_cont.pow 2).mul (by fun_prop : Continuous fun x ↦
        Real.cos (2 * Real.pi * ⟪x, r⁻¹ • (X₁ p - X₂ p)⟫))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg x)]
          exact mul_le_of_le_one_right (hw_nonneg x) (Real.abs_cos_le_one _))
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ K x p) = fun x ↦
        w x - w x * Real.cos (2 * Real.pi * ⟪x, r⁻¹ • (X₁ p - X₂ p)⟫) from funext fun x ↦ by
      dsimp only [K]; rw [inner_smul_left, RCLike.conj_to_real, ← inner_smul_right]; ring,
      integral_sub hw_int hcos_int, hF0]
  have h_coup_eq : (∫ x, w x * (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2)) =
      ∫ p : Ω × Ω, (F 0 - F (r⁻¹ • (X₁ p - X₂ p))) ∂μ := by
    have hlhs : (∫ x, w x * (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2)) =
        ∫ x, ∫ p : Ω × Ω, K x p ∂μ := integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [prod_copy_rel hX_aemeas (r⁻¹ • x)]; simp only [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); dsimp only [K]
      have hcos2 := Real.cos_two_mul' (Real.pi * ⟪r⁻¹ • x, X₁ p - X₂ p⟫)
      have hsq := Real.sin_sq_add_cos_sq (Real.pi * ⟪r⁻¹ • x, X₁ p - X₂ p⟫)
      rw [← mul_assoc] at hcos2; congr 1; linarith)
    rw [hlhs, integral_integral_swap hK_int]; exact integral_congr_ae (Eventually.of_forall hK_eq_F)
  have hF_diff_int : Integrable (fun p : Ω × Ω ↦ F 0 - F (r⁻¹ • (X₁ p - X₂ p))) μ :=
    hK_int.integral_prod_right.congr (Eventually.of_forall hK_eq_F)
  let S : Set (Ω × Ω) := {p | η * r / 2 ≤ ‖X₁ p - X₂ p‖}
  have h_set_lb : (F 0 / 2) * μ.real S ≤ ∫ p : Ω × Ω, (F 0 - F (r⁻¹ • (X₁ p - X₂ p))) ∂μ := by
    have hmono : ∫ p in S, (F 0 / 2) ∂μ ≤ ∫ p in S, (F 0 - F (r⁻¹ • (X₁ p - X₂ p))) ∂μ := by
      refine setIntegral_mono_on integrableOn_const hF_diff_int.integrableOn
        (measurableSet_le measurable_const (hX₁_meas.sub hX₂_meas).norm) fun p hp ↦ hF_gap _ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      change η * r / 2 ≤ ‖X₁ p - X₂ p‖ at hp; exact (le_inv_mul_iff₀ hr_pos).mpr (by linarith)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono.trans (setIntegral_le_integral hF_diff_int (Eventually.of_forall fun p ↦ by
      dsimp only; rw [← hK_eq_F p]
      exact integral_nonneg fun x ↦ mul_nonneg (hw_nonneg x) (sub_nonneg.mpr (Real.cos_le_one _))))
  let A : Set Ω := {ω | η * r ≤ ‖X' ω‖}
  have hsub : A ×ˢ B N ⊆ S := by
    rintro ⟨ω₁, ω₂⟩ ⟨h1, h2⟩
    change η * r ≤ ‖X' ω₁‖ at h1; change ‖X' ω₂‖ < η * ((N : ℝ) + 1) / 2 at h2
    have hN_le := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_N hη_pos.le) zero_le_two
    have h1' : ‖X' ω₁‖ ≤ ‖X' ω₁ - X' ω₂‖ + ‖X' ω₂‖ := by
      simpa using norm_add_le (X' ω₁ - X' ω₂) (X' ω₂)
    change η * r / 2 ≤ ‖X' ω₁ - X' ω₂‖; linarith
  have hprod_lb : P.real {ω | η * r ≤ ‖ξ 0 ω‖} * (1 / 2) ≤ μ.real S := by
    have hae : A =ᵐ[P] {ω | η * r ≤ ‖ξ 0 ω‖} := hX_aemeas.ae_eq_mk.symm.mono fun ω hω ↦ by
      change (η * r ≤ ‖X' ω‖) ↔ (η * r ≤ ‖ξ 0 ω‖); rw [show X' ω = ξ 0 ω from hω]
    calc P.real {ω | η * r ≤ ‖ξ 0 ω‖} * (1 / 2) ≤ P.real A * P.real (B N) := by
          rw [measureReal_def, measure_congr hae.symm, ← measureReal_def]
          exact mul_le_mul_of_nonneg_left (le_of_lt (hN N le_rfl)) measureReal_nonneg
      _ = μ.real (A ×ˢ B N) := by
          simp only [μ, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
      _ ≤ μ.real S := measureReal_mono hsub
  have hvar := (abs_sub_le_iff.mp (hC' hr_pos)).2; rw [h_coup_eq] at hvar
  refine sub_le_iff_le_add.mpr ?_
  calc (F 0 / 4) * r ^ 2 * P.real {ω | η * r ≤ ‖ξ 0 ω‖}
      = r ^ 2 * ((F 0 / 2) * (P.real {ω | η * r ≤ ‖ξ 0 ω‖} * (1 / 2))) := by ring
    _ ≤ r ^ 2 * ((F 0 / 2) * μ.real S) := by gcongr
    _ ≤ r ^ 2 * ∫ p : Ω × Ω, (F 0 - F (r⁻¹ • (X₁ p - X₂ p))) ∂μ := by gcongr
    _ ≤ variance (nonStatLinearStat f ξ r) P + C' * r ^ (-1 : ℝ) := by linarith

/-- Subsequence central limit theorem in dimension $d = 2$ for heavy-tailed perturbations: if $f
\in \mathcal{S}(\mathbb{R}^2)$ is non-null,
$(\xi_x)_{x \in \mathbb{Z}^2}$ are i.i.d. with $\mathbb{E}[\|\xi_0\|^\nu] = \infty$ for some
$\nu \in (0, 2)$, then there exists a diverging positive sequence $(r_n)$ such that
$\mathrm{Var}[T_{r_n}^0]^{-1/2}(T_{r_n}^0 - r_n^2 \int f)$ converges in distribution to
$\mathcal{N}(0, 1)$. -/
theorem thm_tcl_var_unbounded_2_ss (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    (hf : ∃ x₀, f x₀ ≠ 0) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {ν : ℝ} (hν : ν ∈ Ioo 0 2) (h_inf : ¬ Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ ν) P)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      TendstoInDistribution
        (fun n ω ↦ (variance (nonStatLinearStat f ξ (r n)) P) ^ (-(1 / 2 : ℝ)) *
          (nonStatLinearStat f ξ (r n) ω - (r n) ^ 2 * ∫ x, f x))
        atTop Z (fun _ ↦ P) P' := by
  let γ : ℝ := (2 - ν) / 2; have hγ_pos : 0 < γ := by dsimp only [γ]; linarith [hν.2]
  have h_ex : ∀ R₀ : ℝ, 0 < R₀ → ∃ r > R₀, r ^ γ ≤ variance (nonStatLinearStat f ξ r) P := by
    by_contra! h_not; obtain ⟨R₀, _, h_not⟩ := h_not
    obtain ⟨C, hC_pos, η, hη_pos, C', hC'0, r₀, _, h_tail⟩ :=
      lemma_var_wtr_tail f hf hξ_indep hξ_id
    let R₁ : ℝ := max (max R₀ r₀) 1 + 1
    have hR₁_1 : 1 < R₁ := by dsimp only [R₁]; linarith [le_max_right (max R₀ r₀) 1]
    have hR₁_R₀ : R₀ < R₁ := by
      dsimp only [R₁]; linarith [le_max_left R₀ r₀, le_max_left (max R₀ r₀) 1]
    have hR₁_r₀ : r₀ ≤ R₁ := by
      dsimp only [R₁]; linarith [le_max_right R₀ r₀, le_max_left (max R₀ r₀) 1]
    let M_c : ℝ := ((1 + C') / C) * η ^ (2 - γ); have hM_nn : 0 ≤ M_c := by positivity
    have h_tail_le : ∀ t : ℝ, η * R₁ ≤ t →
        P {ω | t ≤ ‖ξ 0 ω‖} ≤ ENNReal.ofReal (M_c * t ^ (γ - 2)) := fun t ht ↦ by
      let r : ℝ := t / η
      have hr_R₁ : R₁ ≤ r := (le_div_iff₀ hη_pos).mpr (by linarith)
      have hr1 : 1 ≤ r := hR₁_1.le.trans hr_R₁; have hr_pos := zero_lt_one.trans_le hr1
      have h_neg1 : r ^ (-1 : ℝ) ≤ r ^ γ := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      have hvar_lt := h_not r (hR₁_R₀.trans_le hr_R₁)
      have htail_r := h_tail r (hR₁_r₀.trans hr_R₁)
      rw [show η * r = t from mul_div_cancel₀ t hη_pos.ne'] at htail_r
      have h_ineq : P.real {ω | t ≤ ‖ξ 0 ω‖} * (C * r ^ 2) ≤ (1 + C') * r ^ γ := by
        have hC'γ := mul_le_mul_of_nonneg_left h_neg1 hC'0
        linarith [mul_comm (C * r ^ 2) (P.real {ω | t ≤ ‖ξ 0 ω‖})]
      have ht_pos : 0 < t := (mul_pos hη_pos (zero_lt_one.trans hR₁_1)).trans_le ht
      have h_real_le : P.real {ω | t ≤ ‖ξ 0 ω‖} ≤ M_c * t ^ (γ - 2) := by
        refine ((le_div_iff₀ (mul_pos hC_pos (sq_pos_of_pos hr_pos))).mpr h_ineq).trans_eq ?_
        rw [show (1 + C') * r ^ γ / (C * r ^ 2) = ((1 + C') / C) * (r ^ γ / r ^ 2) by ring,
          show r ^ γ / r ^ 2 = r ^ (γ - 2) by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr_pos]; norm_num,
          show (t / η) ^ (γ - 2) = t ^ (γ - 2) * η ^ (2 - γ) by
            rw [Real.div_rpow ht_pos.le hη_pos.le, div_eq_mul_inv, ← Real.rpow_neg hη_pos.le,
              neg_sub]]
        dsimp only [M_c]; ring
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; exact ENNReal.ofReal_le_ofReal h_real_le
    have h_layer := lintegral_rpow_eq_lintegral_meas_le_mul P
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hξ_id 0).aemeasurable_snd.norm hν.1
    let g_tail : ℝ → ℝ≥0∞ := fun t ↦ P {ω | t ≤ ‖ξ 0 ω‖} * ENNReal.ofReal (t ^ (ν - 1))
    have hI_part1 : (∫⁻ t in Ioc 0 (η * R₁), g_tail t) < ⊤ := by
      have hint1 := intervalIntegral.intervalIntegrable_rpow' (by linarith [hν.1] : -1 < ν - 1)
        (a := 0) (b := η * R₁)
      have hle : (∫⁻ t in Ioc 0 (η * R₁), g_tail t) ≤
          ∫⁻ t in Ioc 0 (η * R₁), ENNReal.ofReal (t ^ (ν - 1)) :=
        setLIntegral_mono' measurableSet_Ioc fun t _ ↦ by
          simpa only [one_mul] using mul_le_mul' (prob_le_one : P _ ≤ 1) le_rfl
      rw [← ofReal_integral_eq_lintegral_ofReal hint1.1 (ae_restrict_of_forall_mem
        measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _)] at hle
      exact hle.trans_lt ENNReal.ofReal_lt_top
    have hI_part2 : (∫⁻ t in Ioi (η * R₁), g_tail t) < ⊤ := by
      have hint_w : IntegrableOn (fun t : ℝ ↦ M_c * t ^ (-(1 + γ))) (Ioi (η * R₁)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + γ) < -1)
          (mul_pos hη_pos (zero_lt_one.trans hR₁_1))).const_mul M_c
      have hg_le : ∀ t ∈ Ioi (η * R₁), g_tail t ≤ ENNReal.ofReal (M_c * t ^ (-(1 + γ))) :=
          fun t ht ↦ by
        have ht_pos : 0 < t := (mul_pos hη_pos (zero_lt_one.trans hR₁_1)).trans ht
        have hpow : t ^ (γ - 2) * t ^ (ν - 1) = t ^ (-(1 + γ)) := by
          rw [← Real.rpow_add ht_pos]; congr 1; dsimp only [γ]; ring
        refine (mul_le_mul_of_nonneg_right (h_tail_le t ht.le) bot_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hM_nn (Real.rpow_nonneg ht_pos.le _)), mul_assoc, hpow]
      have heq_w := (ofReal_integral_eq_lintegral_ofReal hint_w (ae_restrict_of_forall_mem
        measurableSet_Ioi fun t ht ↦ mul_nonneg hM_nn (Real.rpow_nonneg
          ((mul_pos hη_pos (zero_lt_one.trans hR₁_1)).trans ht).le _))).symm
      exact ((setLIntegral_mono' measurableSet_Ioi hg_le).trans_eq heq_w).trans_lt
        ENNReal.ofReal_lt_top
    have h_tot_lt : (∫⁻ ω, ENNReal.ofReal (‖ξ 0 ω‖ ^ ν) ∂P) < ⊤ := by
      rw [h_layer, ← Ioc_union_Ioi_eq_Ioi (mul_pos hη_pos (zero_lt_one.trans hR₁_1)).le,
        Measure.restrict_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, lintegral_add_measure]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hI_part1, hI_part2⟩)
    exact h_inf ((lintegral_ofReal_ne_top_iff_integrable
      ((hξ_id 0).aemeasurable_snd.norm.pow_const ν).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp h_tot_lt.ne)
  choose r hr_gt hr_var using fun n : ℕ ↦ h_ex (max (n : ℝ) 1) (by positivity)
  have hr_lim : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun n ↦ (le_max_left (n : ℝ) 1).trans (hr_gt n).le) tendsto_natCast_atTop_atTop
  exact ⟨r, fun n ↦ (by positivity : (0 : ℝ) < max (n : ℝ) 1).trans (hr_gt n), hr_lim,
    tendstoInDistribution_nonStat_of_var_rpow_ge f hξ_indep hξ_id hZ hr_lim one_pos hγ_pos
      (Eventually.of_forall fun n ↦ by simpa only [one_mul] using hr_var n)⟩

/-- Counterexample showing that the heavy-tailed $d = 2$ subsequence CLT fails when $f = 0$: for
i.i.d. perturbations
$\xi_x = (S_x, 0)$ with $S_x \sim \mathrm{Cauchy}(0, 1)$, $\mathbb{E}[\|\xi_0\|^1] = \infty$,
yet $T_{r_n}^0 \equiv 0$ cannot converge in distribution to $\mathcal{N}(0, 1)$. See
`Papers/arxiv_2503_02627/README.md` (`## Formalization Notes`). -/
theorem not_thm_tcl_var_unbounded_2_ss_of_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)),
      iIndepFun ξ P ∧ (∀ x, IdentDistrib (ξ x) (ξ 0) P P) ∧
      ((1 : ℝ) ∈ Ioo 0 2) ∧ (¬ Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ (1 : ℝ)) P) ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → ℝ}, HasLaw Z (gaussianReal 0 1) P' →
        ¬ ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
          TendstoInDistribution
            (fun n ω ↦
              (variance (nonStatLinearStat (0 : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) ξ (r n)) P) ^
                  (-(1 / 2 : ℝ)) *
                (nonStatLinearStat (0 : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) ξ (r n) ω -
                  (r n) ^ 2 * ∫ x, (0 : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) x))
            atTop Z (fun _ ↦ P) P' := by
  let Ω := (Fin 2 → ℤ) → ℝ; let μ₀ := cauchyMeasure 0 1
  let P : Measure Ω := Measure.infinitePi (fun _ : Fin 2 → ℤ ↦ μ₀)
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hemb_meas : Measurable emb := (continuous_id.smul continuous_const).measurable
  let ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2) := fun x ω ↦ emb (ω x)
  have hmap : ∀ y : Fin 2 → ℤ, P.map (fun ω : Ω ↦ emb (ω y)) = μ₀.map emb := fun y ↦ by
    rw [← Function.comp_def emb (fun ω : Ω ↦ ω y),
      ← Measure.map_map hemb_meas (measurable_pi_apply y), Measure.infinitePi_map_eval]
  have hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P := fun x ↦
    ⟨(hemb_meas.comp (measurable_pi_apply x)).aemeasurable,
      (hemb_meas.comp (measurable_pi_apply 0)).aemeasurable, (hmap x).trans (hmap 0).symm⟩
  have h_not_int : ¬ Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ (1 : ℝ)) P := fun hint ↦ by
    rw [show (fun ω : Ω ↦ ‖ξ 0 ω‖ ^ (1 : ℝ)) = fun ω : Ω ↦ |ω 0| from funext fun ω ↦ by
      dsimp only [ξ, emb]
      rw [Real.rpow_one, norm_smul, show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp,
        mul_one, Real.norm_eq_abs]] at hint
    have h_abs : Integrable (fun x : ℝ ↦ |x|) μ₀ := by
      rw [← Measure.infinitePi_map_eval (fun _ : Fin 2 → ℤ ↦ μ₀) 0]
      exact (integrable_map_measure continuous_abs.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mpr hint
    exact TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero
      (h_abs.mono' measurable_id.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs]))
  refine ⟨Ω, inferInstance, P, inferInstance, ξ, iIndepFun_infinitePi fun _ ↦ hemb_meas,
    hξ_id, by norm_num, h_not_int, fun hZ ⟨r, _, _, htid⟩ ↦ ?_⟩
  have htid0 : TendstoInDistribution (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ)) atTop (fun _ : Ω ↦ (0 : ℝ))
      (fun _ ↦ P) P := tendstoInDistribution_of_ae_tendsto (fun _ ↦ aemeasurable_const)
    aemeasurable_const (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
  rw [show (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ)) = fun n ω ↦
      (variance (nonStatLinearStat (0 : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) ξ (r n)) P) ^
          (-(1 / 2 : ℝ)) *
        (nonStatLinearStat (0 : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) ξ (r n) ω -
          (r n) ^ 2 * ∫ x, (0 : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) x) from
      funext fun n ↦ funext fun ω ↦ by simp [nonStatLinearStat_def]] at htid0
  have heq_law := tendstoInDistribution_unique _ htid htid0
  rw [hZ.map_eq, Measure.map_const, measure_univ, one_smul] at heq_law
  have hsing := congrArg (fun ν : Measure ℝ ↦ ν {0}) heq_law
  have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero; measure_singleton 0
  rw [h0, Measure.dirac_apply' 0 (measurableSet_singleton 0), Set.indicator_of_mem rfl,
    Pi.one_apply] at hsing
  exact zero_ne_one hsing

end Papers.arxiv_2503_02627
