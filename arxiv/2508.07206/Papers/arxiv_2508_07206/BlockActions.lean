/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, Egor D. Shermatov,
   "Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz-Riley, and
   Chebyshev filters", arXiv:2508.07206 (v2), https://arxiv.org/abs/2508.07206, DOI:
   https://doi.org/10.1016/j.fraope.2026.100508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07206.ElementaryBlocks
public import Papers.arxiv_2508_07206.SpectralOperators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues

/-!
# Spectral Block Matrix Actions and Integral-Block Rewriting (`arXiv:2508.07206v2`)

Spectral transform action laws for the proportional block $A$, integral block $P^{-1}$,
derivative block $P$, and pure time-shift block $S(\tau)$, together with the algebraic rewriting
of rational spectral transfer operators from $P$ to $P^{-1}$, from Sections 3 and 5 of
Konstantin A. Rybakov and Egor D. Shermatov, *Applying the Spectral Method for Modeling Linear
Filters: Butterworth, Linkwitz--Riley, and Chebyshev Filters* (`arXiv:2508.07206v2`), proved under
standard Lean axioms.

## Main results

* `hasSum_propBlockEntry_mul_spectralTransform`: spectral proportional action
  $A G = \mathbb{S}[a \cdot g]$.
* `hasSum_intBlockEntry_mul_spectralTransform`: spectral integral action
  $(P^{-1} G)_i = \mathbb{S}[t \mapsto \int_0^t g(\tau)\,d\tau]_i$.
* `hasSum_diffBlockEntry_mul_spectralTransform`,
  `hasSum_diffBlockEntry_mul_spectralTransform_of_zero`: spectral differentiation law
  $(P F)_i = \mathbb{S}[f']_i + q(i, 0) f(0)$ and its zero-initial-condition specialization.
* `spectralTransform_shift_finiteSum`, `hasSum_shiftBlockNaturalEntry_mul_coeff`: spectral
  time-shift action $S(\tau) C = \mathbb{S}[t \mapsto c^*(t + \tau)]$ for finite truncations and
  absolutely convergent cosine expansions.
* `spectralRationalOp_eq_integralForm`: rewriting $W = D(P)^{-1} N(P)$ in terms of the integral
  block $P^{-1}$ (Section 3, line 215).

## Source correspondence

* `Article_arXiv_v2.tex`, Section 3 (`\label{secSpectral}`,
  lines 195--216 and 244--248) and Section 5 (`\label{secNumerical}`, line 588).
-/

public section

namespace Papers.arxiv_2508_07206

open MeasureTheory Polynomial Set Filter Topology
open scoped Real

private lemma hasDerivAt_mul_pi_div (c T t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * Real.pi * x / T) (c * Real.pi / T) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (c * Real.pi / T) * x) (c * Real.pi / T) t := by
    simpa using (hasDerivAt_id t).const_mul (c * Real.pi / T)
  convert h1 using 1
  ext x; ring

private lemma memLp_of_continuous_interval (T : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (intervalMeasure T) := by
  have : IsFiniteMeasure (intervalMeasure T) := by
    rw [intervalMeasure_def]
    exact isFiniteMeasure_restrict.mpr (by simp)
  by_cases hT : 0 ≤ T
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    rw [intervalMeasure_eq_Ioc, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht ↦ hC t (Ioc_subset_Icc_self ht)
  · have hmt : intervalMeasure T = 0 := by
      rw [intervalMeasure_eq_Ioc, Ioc_eq_empty_of_le (not_le.mp hT).le,
        Measure.restrict_empty]
    rw [hmt]
    exact MeasureTheory.memLp_measure_zero

private lemma integral_intervalMeasure_eq {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) :
    ∫ a : ℝ, g a ∂intervalMeasure T = ∫ t in (0 : ℝ)..T, g t := by
  rw [intervalMeasure_eq_Ioc, intervalIntegral.integral_of_le hT]

private lemma continuous_cosineBasisDeriv (T : ℝ) (i : ℕ) :
    Continuous (cosineBasisDeriv T i) := by
  by_cases hi : i = 0
  · subst hi
    have hfun : cosineBasisDeriv T 0 = fun _ : ℝ ↦ 0 := by ext t; exact cosineBasisDeriv_zero T t
    rw [hfun]; exact continuous_const
  · have hfun : cosineBasisDeriv T i =
        fun t : ℝ ↦ -Real.sqrt (2 / T) * ((i : ℝ) * Real.pi / T) *
          Real.sin ((i : ℝ) * Real.pi * t / T) := by
      ext t; exact cosineBasisDeriv_of_ne_zero hi t
    rw [hfun]; exact continuous_const.mul (Real.continuous_sin.comp (by fun_prop))

private lemma continuous_tail_primitive (T : ℝ) (i : ℕ) :
    Continuous (fun t ↦ ∫ τ in t..T, cosineBasisFun T i τ) := by
  have hprim : Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, cosineBasisFun T i τ) := by
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    have hd : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, cosineBasisFun T i τ)
        (cosineBasisFun T i t₀) t₀ :=
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_cosineBasisFun T i).intervalIntegrable 0 t₀)
        ((continuous_cosineBasisFun T i).stronglyMeasurableAtFilter volume (𝓝 t₀))
        (continuous_cosineBasisFun T i).continuousAt
    exact hd.continuousAt
  have hfun : (fun t ↦ ∫ τ in t..T, cosineBasisFun T i τ) =
      fun t ↦ (∫ τ in (0 : ℝ)..T, cosineBasisFun T i τ) -
        (∫ τ in (0 : ℝ)..t, cosineBasisFun T i τ) := by
    ext t
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cosineBasisFun T i).intervalIntegrable 0 t)
      ((continuous_cosineBasisFun T i).intervalIntegrable t T)]
    ring
  rw [hfun]
  exact continuous_const.sub hprim

private lemma tail_primitive_coeff (T : ℝ) (i k : ℕ) :
    spectralTransform T (fun t ↦ ∫ τ in t..T, cosineBasisFun T i τ) k = intBlockEntry T i k := by
  let w : ℝ → ℝ := fun t ↦ ∫ τ in t..T, cosineBasisFun T i τ
  rw [intBlockEntry_apply, spectralTransform_apply]
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (-cosineBasisFun T i t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_left
      ((continuous_cosineBasisFun T i).intervalIntegrable t T)
      ((continuous_cosineBasisFun T i).stronglyMeasurableAtFilter volume (𝓝 t))
      (continuous_cosineBasisFun T i).continuousAt
  let u_k : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, cosineBasisFun T k τ
  have huk_deriv : ∀ t : ℝ, HasDerivAt u_k (cosineBasisFun T k t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_cosineBasisFun T k).intervalIntegrable 0 t)
      ((continuous_cosineBasisFun T k).stronglyMeasurableAtFilter volume (𝓝 t))
      (continuous_cosineBasisFun T k).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ hw_deriv t) (fun t _ ↦ huk_deriv t)
    ((continuous_cosineBasisFun T i).neg.intervalIntegrable 0 T)
    ((continuous_cosineBasisFun T k).intervalIntegrable 0 T)
  have hwT : w T = 0 := by simp [w]
  have huk0 : u_k 0 = 0 := by simp [u_k]
  have hcomm : ∫ x in (0 : ℝ)..T, w x * cosineBasisFun T k x =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T k t * w t :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hwT, huk0, zero_mul, mul_zero, sub_self, hcomm] at hibp
  simp only [neg_mul, intervalIntegral.integral_neg] at hibp
  linarith

/-! ### Spectral actions of $A$, $P^{-1}$, $P$, and $S$ -/

/-- Spectral matrix action $A G = \mathbb{S}[a \cdot g]$ for the proportional block $A$ with
measurable bounded gain $a$ on $(0, T]$ (Section 3, line 199). -/
theorem hasSum_propBlockEntry_mul_spectralTransform {T : ℝ} (hT : 0 < T) {a : ℝ → ℝ}
    (ha_meas : AEStronglyMeasurable a (intervalMeasure T))
    (ha_bdd : ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, |a t| ≤ C)
    (g : L2Signal T) (i : ℕ) :
    HasSum (fun j : ℕ ↦ propBlockEntry T a i j * spectralTransform T (⇑g) j)
      (spectralTransform T (fun t ↦ a t * g t) i) := by
  rcases ha_bdd with ⟨C, hC⟩
  have hfin : IsFiniteMeasure (intervalMeasure T) := by
    rw [intervalMeasure_def]
    exact isFiniteMeasure_restrict.mpr (by simp)
  let h_fn : ℝ → ℝ := fun t ↦ a t * cosineBasisFun T i t
  have hh_memLp : MemLp h_fn 2 (intervalMeasure T) := by
    refine MemLp.of_bound
      (ha_meas.mul (continuous_cosineBasisFun T i).aestronglyMeasurable)
      (max C 0 * Real.sqrt (2 / T)) ?_
    rw [intervalMeasure_eq_Ioc, ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hC t ht).trans (le_max_left C 0)) (cosineBasisFun_abs_le hT i t)
      (abs_nonneg _) (le_max_right C 0)
  let h_lp : L2Signal T := hh_memLp.toLp h_fn
  have hh_coe : ⇑h_lp =ᵐ[intervalMeasure T] h_fn := MemLp.coeFn_toLp hh_memLp
  have hparseval := hasSum_spectralTransform_mul hT h_lp g
  have hh_coeff : ∀ j : ℕ, spectralTransform T (⇑h_lp) j = propBlockEntry T a i j := by
    intro j
    rw [spectralTransform_apply, propBlockEntry_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [hh_coe] with t ht
    rw [ht]; dsimp only [h_fn]; ring
  have hrhs : ∫ t in (0 : ℝ)..T, h_lp t * g t = spectralTransform T (fun t ↦ a t * g t) i := by
    rw [spectralTransform_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [hh_coe] with t ht
    rw [ht]; dsimp only [h_fn]; ring
  simp_rw [hh_coeff] at hparseval
  rwa [hrhs] at hparseval

/-- Spectral matrix action $(P^{-1} G)_i = \mathbb{S}\bigl[t \mapsto \int_0^t g(\tau)\,d\tau
\bigr]_i$ for the integral block $P^{-1}$ on `L2Signal T` (Section 3, line 204). -/
theorem hasSum_intBlockEntry_mul_spectralTransform {T : ℝ} (hT : 0 < T)
    (g : L2Signal T) (i : ℕ) :
    HasSum (fun j : ℕ ↦ intBlockEntry T i j * spectralTransform T (⇑g) j)
      (spectralTransform T (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) i) := by
  have hfin : IsFiniteMeasure (intervalMeasure T) := by
    rw [intervalMeasure_def]
    exact isFiniteMeasure_restrict.mpr (by simp)
  let w : ℝ → ℝ := fun τ ↦ ∫ t in τ..T, cosineBasisFun T i t
  let w_lp : L2Signal T := (memLp_of_continuous_interval T (continuous_tail_primitive T i)).toLp w
  have hw_coe : ⇑w_lp =ᵐ[intervalMeasure T] w := MemLp.coeFn_toLp _
  have hparseval := hasSum_spectralTransform_mul hT w_lp g
  have hw_coeff : ∀ j : ℕ, spectralTransform T (⇑w_lp) j = intBlockEntry T i j := by
    intro j
    rw [← tail_primitive_coeff T i j, spectralTransform_apply, spectralTransform_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [hw_coe] with τ hτ
    rw [hτ]
  have hrhs : ∫ τ in (0 : ℝ)..T, w_lp τ * g τ =
      spectralTransform T (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) i := by
    have hcongr : ∫ τ in (0 : ℝ)..T, w_lp τ * g τ = ∫ τ in (0 : ℝ)..T, w τ * g τ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hw_coe] with τ hτ
      rw [hτ]
    rw [hcongr, spectralTransform_apply]
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    let F : ℝ × ℝ → ℝ := S.indicator (fun p ↦ cosineBasisFun T i p.1 * g p.2)
    have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
    have hF_meas : AEStronglyMeasurable F ((intervalMeasure T).prod (intervalMeasure T)) :=
      (((continuous_cosineBasisFun T i).comp continuous_fst).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable g).comp_snd (μ := intervalMeasure T))).indicator hS
    have hF_int : Integrable F ((intervalMeasure T).prod (intervalMeasure T)) := by
      refine (((Lp.memLp g).integrable one_le_two).comp_snd (intervalMeasure T)).norm.const_mul
        (Real.sqrt (2 / T)) |>.mono' hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ S
      · rw [Real.norm_eq_abs]; dsimp only [F]
        rw [Set.indicator_of_mem hp, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (cosineBasisFun_abs_le hT i p.1) (abs_nonneg _)
      · rw [Real.norm_eq_abs]; dsimp only [F]
        rw [Set.indicator_of_notMem hp, abs_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hmem : ∀ᵐ τ ∂intervalMeasure T, τ ∈ Ioc 0 T := by
      rw [intervalMeasure_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioc
    have hleft : ∫ τ in (0 : ℝ)..T, w τ * g τ =
        ∫ p : ℝ × ℝ, F p ∂((intervalMeasure T).prod (intervalMeasure T)) := by
      rw [integral_prod_symm _ hF_int, ← integral_intervalMeasure_eq hT.le]
      refine integral_congr_ae ?_
      filter_upwards [hmem] with τ hτ
      have hind : (fun t ↦ F (t, τ)) = Set.indicator (Ioi τ)
          (fun t ↦ cosineBasisFun T i t * g τ) := by
        ext t; by_cases ht : τ < t <;> simp [F, S, ht]
      rw [congrArg (fun μ ↦ ∫ t : ℝ, F (t, τ) ∂μ) (intervalMeasure_eq_Ioc T), hind,
        MeasureTheory.integral_indicator (measurableSet_Ioi (a := τ)),
        Measure.restrict_restrict (measurableSet_Ioi (a := τ)),
        show Ioi τ ∩ Ioc 0 T = Ioc τ T by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hτ.1.trans h1, h2⟩⟩,
        ← intervalIntegral.integral_of_le hτ.2, intervalIntegral.integral_mul_const]
    have hright : ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * ∫ τ in (0 : ℝ)..t, g τ =
        ∫ p : ℝ × ℝ, F p ∂((intervalMeasure T).prod (intervalMeasure T)) := by
      rw [integral_prod _ hF_int, ← integral_intervalMeasure_eq hT.le]
      refine integral_congr_ae ?_
      filter_upwards [hmem] with t ht
      have hind : (fun τ ↦ F (t, τ)) =
          Set.indicator (Iio t) (fun τ ↦ cosineBasisFun T i t * g τ) := by
        ext τ; by_cases hτ : τ < t <;> simp [F, S, hτ]
      rw [congrArg (fun μ ↦ ∫ τ : ℝ, F (t, τ) ∂μ) (intervalMeasure_eq_Ioc T), hind,
        MeasureTheory.integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        show Iio t ∩ Ioc 0 T = Ioo 0 t by
          ext τ; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ht.2⟩⟩,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_const_mul]
    rw [hleft, ← hright]
  simp_rw [hw_coeff] at hparseval
  rwa [hrhs] at hparseval

private noncomputable def sineBasisFun (T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / T) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T)

private lemma memLp_sineBasisFun (T : ℝ) (k : ℕ) :
    MemLp (sineBasisFun T k) 2 (intervalMeasure T) := by
  have hfin : IsFiniteMeasure (intervalMeasure T) := by
    rw [intervalMeasure_def]; exact isFiniteMeasure_restrict.mpr (by simp)
  refine MemLp.of_bound
    ((continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).aestronglyMeasurable)
    (Real.sqrt (2 / T)) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, sineBasisFun, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans_eq
    (mul_one _)

private noncomputable def sineBasisLp (T : ℝ) (k : ℕ) : L2Signal T :=
  (memLp_sineBasisFun T k).toLp (sineBasisFun T k)

private lemma coeFn_sineBasisLp (T : ℝ) (k : ℕ) :
    ⇑(sineBasisLp T k) =ᵐ[intervalMeasure T] sineBasisFun T k :=
  MemLp.coeFn_toLp (memLp_sineBasisFun T k)

private lemma inner_sineBasisLp {T : ℝ} (hT : 0 < T) (k : ℕ) (f : L2Signal T) :
    @inner ℝ (L2Signal T) _ (sineBasisLp T k) f =
      ∫ t in (0 : ℝ)..T, sineBasisFun T k t * f t := by
  rw [L2.inner_def]
  have h1 : ∫ a : ℝ, @inner ℝ ℝ _ ((sineBasisLp T k) a) (f a) ∂intervalMeasure T =
      ∫ a : ℝ, sineBasisFun T k a * f a ∂intervalMeasure T := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sineBasisLp T k] with t ht
    rw [ht]; simp [RCLike.inner_apply, mul_comm]
  rw [h1, integral_intervalMeasure_eq hT.le]

private lemma orthonormal_sineBasisLp {T : ℝ} (hT : 0 < T) :
    Orthonormal ℝ (sineBasisLp T) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_sineBasisLp hT i (sineBasisLp T j)]
  have hcongr : ∫ t in (0 : ℝ)..T, sineBasisFun T i t * (sineBasisLp T j) t =
      ∫ t in (0 : ℝ)..T, sineBasisFun T i t * sineBasisFun T j t := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [coeFn_sineBasisLp T j] with t ht
    rw [ht]
  rw [hcongr]
  have hsqrt : Real.sqrt (2 / T) * Real.sqrt (2 / T) = 2 / T := Real.mul_self_sqrt (by positivity)
  have hpt : (fun t : ℝ ↦ sineBasisFun T i t * sineBasisFun T j t) = fun t ↦
      (2 / T) * (Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * t / T) *
        Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t / T)) := by
    ext t; simp only [sineBasisFun]; calc
      _ = (Real.sqrt (2 / T) * Real.sqrt (2 / T)) *
            (Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * t / T) *
              Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t / T)) := by ring
      _ = _ := by rw [hsqrt]
  rw [hpt, intervalIntegral.integral_const_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    set c : ℝ := ((i + 1 : ℕ) : ℝ) * Real.pi / T
    have hc : c ≠ 0 := by positivity
    let F : ℝ → ℝ := fun t ↦ t / 2 - (1 / (4 * c)) * Real.sin (2 * c * t)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt F (Real.sin (c * t) * Real.sin (c * t)) t := by
      intro t _
      have h2c : HasDerivAt (fun x : ℝ ↦ 2 * c * x) (2 * c) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * c)
      convert ((hasDerivAt_id t).div_const (2 : ℝ)).sub
        (((Real.hasDerivAt_sin _).comp t h2c).const_mul (1 / (4 * c))) using 1
      · rfl
      · have hcos2 : Real.cos (2 * c * t) = 1 - 2 * Real.sin (c * t) ^ 2 := by
          rw [show 2 * c * t = 2 * (c * t) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (c * t)]
        rw [hcos2]; field_simp [hc]; ring
    have heq : ∫ t in (0 : ℝ)..T, Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * t / T) *
        Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * t / T) = F T - F 0 := by
      have harg : (fun t : ℝ ↦ Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * t / T) *
          Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * t / T)) =
          fun t : ℝ ↦ Real.sin (c * t) * Real.sin (c * t) := by
        ext t; simp only [c, mul_div_right_comm]
      rw [harg]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_sin.comp (by fun_prop)).mul
          (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable _ _)
    have h2cT : 2 * c * T = ((2 * (i + 1) : ℕ) : ℝ) * Real.pi := by
      simp only [c]; push_cast; field_simp [hT.ne']
    rw [heq]; simp only [F, mul_zero, Real.sin_zero, zero_div, sub_zero, h2cT, Real.sin_nat_mul_pi]
    field_simp [hT.ne']
  · simp only [hij, ↓reduceIte]
    set a : ℝ := ((i + 1 : ℕ) : ℝ) * Real.pi / T
    set b : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / T
    have hab_sub : a - b ≠ 0 := by
      intro h0; apply hij
      have heq : ((i + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
        have h1 : (((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * (Real.pi / T) = a - b := by
          simp only [a, b]; ring
        rw [h0, mul_eq_zero] at h1
        exact sub_eq_zero.mp (h1.resolve_right (by positivity))
      exact Nat.succ.inj (Nat.cast_injective heq)
    have hab_add : a + b ≠ 0 := by positivity
    let F : ℝ → ℝ := fun t ↦
      (Real.sin ((a - b) * t) / (a - b) - Real.sin ((a + b) * t) / (a + b)) / 2
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt F (Real.sin (a * t) * Real.sin (b * t)) t := by
      intro t _
      have hs1 := ((Real.hasDerivAt_sin _).comp t
        (by simpa using (hasDerivAt_id t).const_mul (a - b))).div_const (a - b)
      have hs2 := ((Real.hasDerivAt_sin _).comp t
        (by simpa using (hasDerivAt_id t).const_mul (a + b))).div_const (a + b)
      convert (hs1.sub hs2).div_const (2 : ℝ) using 1
      · rfl
      · have hc1 : Real.cos ((a - b) * t) = Real.cos (a * t - b * t) := by ring_nf
        have hc2 : Real.cos ((a + b) * t) = Real.cos (a * t + b * t) := by ring_nf
        rw [hc1, hc2, Real.cos_sub, Real.cos_add]; field_simp [hab_sub, hab_add]; ring
    have heq : ∫ t in (0 : ℝ)..T, Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * t / T) *
        Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t / T) = F T - F 0 := by
      have harg : (fun t : ℝ ↦ Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * t / T) *
          Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * t / T)) =
          fun t : ℝ ↦ Real.sin (a * t) * Real.sin (b * t) := by
        ext t; simp only [a, b, mul_div_right_comm]
      rw [harg]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_sin.comp (by fun_prop)).mul
          (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable _ _)
    have hsubT : (a - b) * T = (((i : ℤ) - (j : ℤ)) : ℤ) * Real.pi := by
      simp only [a, b]; push_cast; field_simp [hT.ne']; ring
    have haddT : (a + b) * T = ((i + j + 2 : ℕ) : ℝ) * Real.pi := by
      simp only [a, b]; push_cast; field_simp [hT.ne']; ring
    rw [heq]; simp only [F, mul_zero, Real.sin_zero, zero_div, sub_zero, hsubT, haddT,
      Real.sin_int_mul_pi, Real.sin_nat_mul_pi]

private lemma norm_sub_proj_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : ℕ → H} (hb : Orthonormal ℝ b) (x : H) (s : Finset ℕ) :
    ‖x - ∑ k ∈ s, @inner ℝ H _ (b k) x • b k‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ k ∈ s, (@inner ℝ H _ (b k) x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, hb.inner_sum _ _ s, sum_inner, inner_sum,
    real_inner_self_eq_norm_sq]
  have h1 : (∑ k ∈ s, @inner ℝ H _ ((@inner ℝ H _ (b k) x) • b k) x) =
      ∑ k ∈ s, (@inner ℝ H _ (b k) x) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left, ← sq]
  have h2 : (∑ k ∈ s, @inner ℝ H _ x ((@inner ℝ H _ (b k) x) • b k)) =
      ∑ k ∈ s, (@inner ℝ H _ (b k) x) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right, real_inner_comm x (b k), ← sq]
  have h3 : (∑ k ∈ s, starRingEnd ℝ (@inner ℝ H _ (b k) x) * @inner ℝ H _ (b k) x) =
      ∑ k ∈ s, (@inner ℝ H _ (b k) x) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [sq]
  rw [h1, h2, h3]; ring

private lemma hasSum_inner_mul_inner_of_orthonormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : ℕ → H} (hb : Orthonormal ℝ b) (φ ψ : H)
    (hφ : HasSum (fun k : ℕ ↦ (@inner ℝ H _ (b k) φ) ^ 2) (‖φ‖ ^ 2)) :
    HasSum (fun k : ℕ ↦ @inner ℝ H _ (b k) φ * @inner ℝ H _ (b k) ψ) (@inner ℝ H _ φ ψ) := by
  have hbessel : ∀ (x : H) (s : Finset ℕ), ∑ k ∈ s, (@inner ℝ H _ (b k) x) ^ 2 ≤ ‖x‖ ^ 2 := by
    intro x s
    linarith [sq_nonneg ‖x - ∑ k ∈ s, @inner ℝ H _ (b k) x • b k‖, norm_sub_proj_sq hb x s]
  have hsumm_prod : Summable (fun k : ℕ ↦ ‖@inner ℝ H _ (b k) φ * @inner ℝ H _ (b k) ψ‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((hφ.summable.add (summable_of_sum_le (fun _ ↦ sq_nonneg _) (hbessel ψ))).div_const 2)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (@inner ℝ H _ (b k) φ), sq_abs (@inner ℝ H _ (b k) ψ),
      sq_nonneg (|@inner ℝ H _ (b k) φ| - |@inner ℝ H _ (b k) ψ|),
      abs_mul (@inner ℝ H _ (b k) φ) (@inner ℝ H _ (b k) ψ)]
  have htend_φ : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, @inner ℝ H _ (b k) φ • b k)
      atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim_sq : Tendsto (fun N : ℕ ↦
        ‖(∑ k ∈ Finset.range N, @inner ℝ H _ (b k) φ • b k) - φ‖ ^ 2) atTop (𝓝 0) := by
      have hrew : ∀ N : ℕ, ‖(∑ k ∈ Finset.range N, @inner ℝ H _ (b k) φ • b k) - φ‖ ^ 2 =
          ‖φ‖ ^ 2 - ∑ k ∈ Finset.range N, (@inner ℝ H _ (b k) φ) ^ 2 := fun N ↦ by
        rw [norm_sub_rev, norm_sub_proj_sq hb φ (Finset.range N)]
      simp_rw [hrew]
      rw [← sub_self (‖φ‖ ^ 2)]
      exact tendsto_const_nhds.sub
        ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) (‖φ‖ ^ 2)).mp hφ)
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hcomp
  have htend_inner : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range N, @inner ℝ H _ (b k) φ * @inner ℝ H _ (b k) ψ)
      atTop (𝓝 (@inner ℝ H _ φ ψ)) := by
    have hcont : Continuous (fun x : H ↦ @inner ℝ H _ x ψ) :=
      continuous_inner.comp (continuous_id.prodMk continuous_const)
    refine ((hcont.tendsto φ).comp htend_φ).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]; rw [sum_inner]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsumm_prod).mpr htend_inner

private lemma hasSum_spectralTransform_mul_cosineBasisFun_T {T : ℝ} (hT : 0 < T)
    {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (intervalMeasure T)) :
    HasSum (fun j : ℕ ↦ spectralTransform T f j * cosineBasisFun T j T) (f T) := by
  have hfin : IsFiniteMeasure (intervalMeasure T) := by
    rw [intervalMeasure_def]
    exact isFiniteMeasure_restrict.mpr (by simp)
  let φ : ℝ → ℝ := fun t ↦ t / T
  let φ_lp : L2Signal T := (memLp_of_continuous_interval T (continuous_id.div_const T)).toLp φ
  let f'_lp : L2Signal T := hf'.toLp f'
  have hφ_coe : ⇑φ_lp =ᵐ[intervalMeasure T] φ := MemLp.coeFn_toLp _
  have hf'_coe : ⇑f'_lp =ᵐ[intervalMeasure T] f' := MemLp.coeFn_toLp _
  have hnorm_φ : ‖φ_lp‖ ^ 2 = T / 3 := by
    rw [← real_inner_self_eq_norm_sq, inner_L2Signal_eq_integral hT.le]
    have hcongr : ∫ t in (0 : ℝ)..T, φ_lp t * φ_lp t = ∫ t in (0 : ℝ)..T, (t / T) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hφ_coe] with t ht; rw [ht]; dsimp [φ]; ring
    rw [hcongr]
    have hderiv_φ : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun x ↦ x ^ 3 / (3 * T ^ 2)) ((t / T) ^ 2) t := fun t _ ↦ by
      convert ((hasDerivAt_pow 3 t).div_const (3 * T ^ 2)) using 1
      field_simp [hT.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_φ
      (((continuous_id.div_const T).pow 2).intervalIntegrable _ _)]
    field_simp [hT.ne']; ring
  have hcoeff_φ : ∀ k : ℕ, @inner ℝ (L2Signal T) _ (sineBasisLp T k) φ_lp =
      -((-1 : ℝ) ^ (k + 1)) * Real.sqrt (2 * T) / (((k + 1 : ℕ) : ℝ) * Real.pi) := by
    intro k
    rw [inner_sineBasisLp hT k φ_lp]
    have hcongr : ∫ t in (0 : ℝ)..T, sineBasisFun T k t * φ_lp t =
        ∫ t in (0 : ℝ)..T, sineBasisFun T k t * (t / T) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hφ_coe] with t ht; rw [ht]
    rw [hcongr]
    have hpt : (fun t ↦ sineBasisFun T k t * (t / T)) =
        fun t ↦ (Real.sqrt (2 / T) / T) *
          (t * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T)) := by
      ext t; simp only [sineBasisFun]; ring
    rw [hpt, intervalIntegral.integral_const_mul]
    set c : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / T
    have hc : c ≠ 0 := by positivity
    let G : ℝ → ℝ := fun t ↦ -(t / c) * Real.cos (c * t) + (1 / c ^ 2) * Real.sin (c * t)
    have hderiv_G : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt G (t * Real.sin (c * t)) t := by
      intro t _
      have hct : HasDerivAt (fun x : ℝ ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
      convert (((hasDerivAt_id t).div_const c).neg.mul ((Real.hasDerivAt_cos _).comp t hct)).add
        (((Real.hasDerivAt_sin _).comp t hct).const_mul (1 / c ^ 2)) using 1
      · ext x; simp [G]
      · dsimp; field_simp [hc]; ring
    have heq : ∫ t in (0 : ℝ)..T, t * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T) =
        G T - G 0 := by
      have harg : (fun t : ℝ ↦ t * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T)) =
          fun t : ℝ ↦ t * Real.sin (c * t) := by ext t; simp only [c, mul_div_right_comm]
      rw [harg]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G
        ((continuous_id.mul (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable _ _)
    have hcT : c * T = ((k + 1 : ℕ) : ℝ) * Real.pi := by simp only [c]; field_simp [hT.ne']
    rw [heq]; simp only [G, mul_zero, Real.cos_zero, Real.sin_zero, zero_div, neg_zero,
      mul_one, add_zero, sub_zero, hcT, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    have hsqrt : Real.sqrt (2 / T) * T = Real.sqrt (2 * T) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      calc
        _ = Real.sqrt 2 * (T / Real.sqrt T) := by ring
        _ = Real.sqrt 2 * Real.sqrt T := by rw [Real.div_sqrt]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← hsqrt]; simp only [c]; field_simp [hT.ne', hk_ne, hpi]
  have hφ_sum : HasSum (fun k : ℕ ↦ (@inner ℝ (L2Signal T) _ (sineBasisLp T k) φ_lp) ^ 2)
      (‖φ_lp‖ ^ 2) := by
    have hz1 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
      simpa [add_comm] using
        ((hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two)
    have hterm : ∀ k : ℕ, (@inner ℝ (L2Signal T) _ (sineBasisLp T k) φ_lp) ^ 2 =
        (2 * T / Real.pi ^ 2) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      intro k
      rw [hcoeff_φ k, div_pow, mul_pow, neg_sq, ← pow_mul, mul_comm (k + 1) 2, pow_mul,
        show ((-1 : ℝ) ^ 2) = 1 by norm_num, one_pow, one_mul,
        Real.sq_sqrt (by positivity), mul_pow]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hpi, hk_ne]
    simp_rw [hterm]; rw [hnorm_φ]
    convert hz1.mul_left (2 * T / Real.pi ^ 2) using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; norm_num
  have hparseval := hasSum_inner_mul_inner_of_orthonormal (orthonormal_sineBasisLp hT) φ_lp f'_lp
    hφ_sum
  have hf'_int : IntervalIntegrable f' volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn, ← intervalMeasure_eq_Ioc]
    exact hf'.integrable one_le_two
  have hterm_eq : ∀ k : ℕ,
      spectralTransform T f (k + 1) * cosineBasisFun T (k + 1) T =
        @inner ℝ (L2Signal T) _ (sineBasisLp T k) φ_lp *
          @inner ℝ (L2Signal T) _ (sineBasisLp T k) f'_lp := by
    intro k
    have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hk_r : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [spectralTransform_apply, cosineBasisFun_of_ne_zero hk_ne, hcoeff_φ k,
      inner_sineBasisLp hT k f'_lp]
    have hcongr_f' : ∫ t in (0 : ℝ)..T, sineBasisFun T k t * f'_lp t =
        ∫ t in (0 : ℝ)..T, sineBasisFun T k t * f' t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hf'_coe] with t ht; rw [ht]
    rw [hcongr_f']
    have hv_deriv : ∀ t : ℝ, HasDerivAt
        (fun x ↦ (T / (((k + 1 : ℕ) : ℝ) * Real.pi)) *
          Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / T))
        (Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t / T)) t := fun t ↦ by
      convert ((Real.hasDerivAt_sin _).comp t
        (hasDerivAt_mul_pi_div ((k + 1 : ℕ) : ℝ) T t)).const_mul
          (T / (((k + 1 : ℕ) : ℝ) * Real.pi)) using 1
      · rfl
      · field_simp [hT.ne', hk_r, hpi]
    have hibp' := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht ↦ hderiv t ht) (fun t _ ↦ hv_deriv t)
      hf'_int ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 T)
    have hsinT : Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * T / T) = 0 := by
      rw [show ((k + 1 : ℕ) : ℝ) * Real.pi * T / T = ((k + 1 : ℕ) : ℝ) * Real.pi by
        field_simp [hT.ne']]
      exact Real.sin_nat_mul_pi (k + 1)
    simp only [hsinT, mul_zero, Real.sin_zero, zero_div, sub_zero] at hibp'
    have hcomm1 : ∫ t in (0 : ℝ)..T, cosineBasisFun T (k + 1) t * f t =
        Real.sqrt (2 / T) * ∫ t in (0 : ℝ)..T,
          f t * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t / T) := by
      have hp1 : (fun t ↦ cosineBasisFun T (k + 1) t * f t) =
          fun t ↦ Real.sqrt (2 / T) *
            (f t * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t / T)) := by
        ext t; rw [cosineBasisFun_of_ne_zero hk_ne]; ring
      rw [hp1, intervalIntegral.integral_const_mul]
    have hcomm2 : ∫ t in (0 : ℝ)..T, f' t *
        ((T / (((k + 1 : ℕ) : ℝ) * Real.pi)) *
          Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T)) =
        (T / (((k + 1 : ℕ) : ℝ) * Real.pi)) *
          ∫ t in (0 : ℝ)..T, Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T) * f' t := by
      have hp2 : (fun t ↦ f' t * ((T / (((k + 1 : ℕ) : ℝ) * Real.pi)) *
          Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T))) =
          fun t ↦ (T / (((k + 1 : ℕ) : ℝ) * Real.pi)) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T) * f' t) := by ext t; ring
      rw [hp2, intervalIntegral.integral_const_mul]
    have hcomm3 : ∫ t in (0 : ℝ)..T, sineBasisFun T k t * f' t =
        Real.sqrt (2 / T) *
          ∫ t in (0 : ℝ)..T, Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T) * f' t := by
      have hp3 : (fun t ↦ sineBasisFun T k t * f' t) =
          fun t ↦ Real.sqrt (2 / T) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T) * f' t) := by
        ext t; simp only [sineBasisFun]; ring
      rw [hp3, intervalIntegral.integral_const_mul]
    rw [hcomm2] at hibp'
    have hargT : ((k + 1 : ℕ) : ℝ) * Real.pi * T / T = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      field_simp [hT.ne']
    rw [hcomm1, hcomm3, hibp', hargT, Real.cos_nat_mul_pi]
    have hsq2T : Real.sqrt (2 / T) * Real.sqrt (2 / T) = 2 / T := Real.mul_self_sqrt (by positivity)
    have hs2T : Real.sqrt (2 * T) * Real.sqrt (2 / T) = 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      calc
        _ = Real.sqrt (2 ^ 2) := by congr 1; field_simp [hT.ne']
        _ = 2 := Real.sqrt_sq zero_le_two
    calc
      _ = -(Real.sqrt (2 / T) * Real.sqrt (2 / T)) * (-1 : ℝ) ^ (k + 1) *
            (T / (((k + 1 : ℕ) : ℝ) * Real.pi)) *
            ∫ t in (0 : ℝ)..T, Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T) * f' t := by ring
      _ = -((Real.sqrt (2 * T) * Real.sqrt (2 / T)) * (-1 : ℝ) ^ (k + 1) /
            (((k + 1 : ℕ) : ℝ) * Real.pi)) *
            ∫ t in (0 : ℝ)..T, Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * t / T) * f' t := by
          rw [hsq2T, hs2T]; field_simp [hT.ne', hk_r, hpi]
      _ = _ := by ring
  have hinner_eq : @inner ℝ (L2Signal T) _ φ_lp f'_lp =
      f T - spectralTransform T f 0 * cosineBasisFun T 0 T := by
    rw [inner_L2Signal_eq_integral hT.le]
    have hcongr : ∫ t in (0 : ℝ)..T, φ_lp t * f'_lp t = ∫ t in (0 : ℝ)..T, (t / T) * f' t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hφ_coe, hf'_coe] with t ht1 ht2; rw [ht1, ht2]
    rw [hcongr]
    have hphi_deriv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun x : ℝ ↦ x / T) (1 / T) t :=
      fun t _ ↦ by simpa [one_div] using (hasDerivAt_id t).div_const T
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hphi_deriv (fun t ht ↦ hderiv t ht)
      ((continuous_const (y := 1 / T)).intervalIntegrable 0 T) hf'_int
    have hf0_term : spectralTransform T f 0 * cosineBasisFun T 0 T =
        (1 / T) * ∫ t in (0 : ℝ)..T, f t := by
      have hpt : (fun t : ℝ ↦ cosineBasisFun T 0 t * f t) = fun t ↦ Real.sqrt (1 / T) * f t := by
        ext t; rw [cosineBasisFun_zero]
      rw [spectralTransform_apply, hpt, intervalIntegral.integral_const_mul, cosineBasisFun_zero]
      have hsq : Real.sqrt (1 / T) * Real.sqrt (1 / T) = 1 / T := Real.mul_self_sqrt (by positivity)
      calc
        _ = (Real.sqrt (1 / T) * Real.sqrt (1 / T)) * ∫ t in (0 : ℝ)..T, f t := by ring
        _ = _ := by rw [hsq]
    have hconst_int : ∫ x in (0 : ℝ)..T, (1 / T) * f x = (1 / T) * ∫ x in (0 : ℝ)..T, f x :=
      intervalIntegral.integral_const_mul _ _
    rw [div_self hT.ne', zero_div, one_mul, zero_mul, sub_zero, hconst_int] at hibp
    linarith [hibp, hf0_term]
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  simp_rw [hterm_eq]
  rw [← hinner_eq]
  exact hparseval

/-- Spectral matrix action $(P F)_i = \mathbb{S}[f']_i + q(i, 0) f(0)$ for the derivative block
$P$ on differentiable signals $f$ with square-integrable derivative $f'$ on $[0, T]$
(Section 3, line 205). -/
theorem hasSum_diffBlockEntry_mul_spectralTransform {T : ℝ} (hT : 0 < T)
    {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (intervalMeasure T)) (i : ℕ) :
    HasSum (fun j : ℕ ↦ diffBlockEntry T i j * spectralTransform T f j)
      (spectralTransform T f' i + cosineBasisFun T i 0 * f 0) := by
  have hcont_f : ContinuousOn f (Icc 0 T) := fun t ht ↦
    (hderiv t (uIcc_of_le hT.le ▸ ht)).continuousAt.continuousWithinAt
  have hfin : IsFiniteMeasure (intervalMeasure T) := by
    rw [intervalMeasure_def]; exact isFiniteMeasure_restrict.mpr (by simp)
  have hf_memLp : MemLp f 2 (intervalMeasure T) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_f
    refine MemLp.of_bound ?_ C ?_
    · have haes : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)) :=
        (hcont_f.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      simpa only [intervalMeasure_eq_Ioc] using haes
    · rw [intervalMeasure_eq_Ioc, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht ↦ hC t (Ioc_subset_Icc_self ht)
  let q'_lp : L2Signal T :=
    (memLp_of_continuous_interval T (continuous_cosineBasisDeriv T i)).toLp (cosineBasisDeriv T i)
  let f_lp : L2Signal T := hf_memLp.toLp f
  have hq'_coe : ⇑q'_lp =ᵐ[intervalMeasure T] cosineBasisDeriv T i := MemLp.coeFn_toLp _
  have hf_coe : ⇑f_lp =ᵐ[intervalMeasure T] f := MemLp.coeFn_toLp _
  have hparseval := hasSum_spectralTransform_mul hT q'_lp f_lp
  have hq'_coeff : ∀ j : ℕ, spectralTransform T (⇑q'_lp) j =
      cosineBasisFun T i T * cosineBasisFun T j T - diffBlockEntry T i j := by
    intro j; rw [diffBlockEntry_apply, spectralTransform_apply]
    have hcongr : ∫ t in (0 : ℝ)..T, cosineBasisFun T j t * q'_lp t =
        ∫ t in (0 : ℝ)..T, cosineBasisDeriv T i t * cosineBasisFun T j t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hq'_coe] with t ht; rw [ht, mul_comm]
    rw [hcongr]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_cosineBasisFun T i t)
      (fun t _ ↦ hasDerivAt_cosineBasisFun T j t)
      ((continuous_cosineBasisDeriv T i).intervalIntegrable 0 T)
      ((continuous_cosineBasisDeriv T j).intervalIntegrable 0 T)
    linarith
  have hf_coeff : ∀ j : ℕ, spectralTransform T (⇑f_lp) j = spectralTransform T f j := by
    intro j; rw [spectralTransform_apply, spectralTransform_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [hf_coe] with t ht; rw [ht]
  have hf'_int : IntervalIntegrable f' volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le, IntegrableOn, ← intervalMeasure_eq_Ioc]
    exact hf'.integrable one_le_two
  have hibp_rhs : ∫ t in (0 : ℝ)..T, q'_lp t * f_lp t =
      cosineBasisFun T i T * f T - cosineBasisFun T i 0 * f 0 - spectralTransform T f' i := by
    have hcongr : ∫ t in (0 : ℝ)..T, q'_lp t * f_lp t =
        ∫ t in (0 : ℝ)..T, cosineBasisDeriv T i t * f t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hq'_coe, hf_coe] with t ht1 ht2; rw [ht1, ht2]
    rw [hcongr, spectralTransform_apply]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_cosineBasisFun T i t) (fun t ht ↦ hderiv t ht)
      ((continuous_cosineBasisDeriv T i).intervalIntegrable 0 T) hf'_int
    linarith
  simp_rw [hq'_coeff, hf_coeff] at hparseval
  rw [hibp_rhs] at hparseval
  have hsub := ((hasSum_spectralTransform_mul_cosineBasisFun_T hT hderiv hf').mul_left
    (cosineBasisFun T i T)).sub hparseval
  convert hsub using 1 <;> [ext j; skip] <;> ring

/-- Spectral differentiation law $(P F)_i = \mathbb{S}[f']_i$ under zero initial condition
$f(0) = 0$ (Section 3, line 205). -/
theorem hasSum_diffBlockEntry_mul_spectralTransform_of_zero {T : ℝ} (hT : 0 < T)
    {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (intervalMeasure T)) (hf0 : f 0 = 0) (i : ℕ) :
    HasSum (fun j : ℕ ↦ diffBlockEntry T i j * spectralTransform T f j)
      (spectralTransform T f' i) := by
  simpa [hf0] using hasSum_diffBlockEntry_mul_spectralTransform hT hderiv hf' i

/-- Finite-truncation spectral action of the pure time-shift block $S(\tau)$: shifting a finite
cosine expansion $\sum_{j=0}^{L-1} c_j q(j, \cdot)$ by $\tau$ multiplies the coefficient vector
by $S(\tau)$ (Section 3, line 209; Section 5, eq. (29) and line 626). -/
theorem spectralTransform_shift_finiteSum (T τ : ℝ) (c : ℕ → ℝ) (L i : ℕ) :
    spectralTransform T
        (fun t ↦ ∑ j ∈ Finset.range L, c j * cosineBasisFun T j (t + τ)) i =
      ∑ j ∈ Finset.range L, shiftBlockNaturalEntry T τ i j * c j := by
  induction L with
  | zero => simp [spectralTransform_apply]
  | succ L ih =>
    have hcont_sum : ∀ M : ℕ,
        Continuous (fun t ↦ ∑ j ∈ Finset.range M, c j * cosineBasisFun T j (t + τ)) := by
      intro M
      induction M with
      | zero => simp [continuous_const]
      | succ M ihM =>
        simp only [Finset.sum_range_succ]
        exact ihM.add (continuous_const.mul ((continuous_cosineBasisFun T M).comp
          (continuous_id.add continuous_const)))
    have hpt : (fun t ↦ cosineBasisFun T i t *
        ∑ j ∈ Finset.range (L + 1), c j * cosineBasisFun T j (t + τ)) =
        fun t ↦ (cosineBasisFun T i t *
          ∑ j ∈ Finset.range L, c j * cosineBasisFun T j (t + τ)) +
          c L * (cosineBasisFun T i t * cosineBasisFun T L (t + τ)) := by
      ext t; rw [Finset.sum_range_succ]; ring
    have hi1 : IntervalIntegrable (fun t ↦ cosineBasisFun T i t *
        ∑ j ∈ Finset.range L, c j * cosineBasisFun T j (t + τ)) volume 0 T :=
      ((continuous_cosineBasisFun T i).mul (hcont_sum L)).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable (fun t ↦ c L *
        (cosineBasisFun T i t * cosineBasisFun T L (t + τ))) volume 0 T :=
      (continuous_const.mul ((continuous_cosineBasisFun T i).mul
        ((continuous_cosineBasisFun T L).comp
          (continuous_id.add continuous_const)))).intervalIntegrable 0 T
    rw [spectralTransform_apply, hpt, intervalIntegral.integral_add hi1 hi2,
      ← spectralTransform_apply, ih, intervalIntegral.integral_const_mul,
      ← shiftBlockNaturalEntry_apply, Finset.sum_range_succ]
    ring

/-- Infinite-series spectral action $(S(\tau) C)_i = \mathbb{S}[t \mapsto c^*(t + \tau)]_i$ of
the natural-extension time-shift block for any $\ell^1$ cosine coefficient sequence $c$
(Section 3, lines 209 and 247; Section 5, eq. (29)). -/
theorem hasSum_shiftBlockNaturalEntry_mul_coeff {T : ℝ} (hT : 0 < T) (τ : ℝ)
    {c : ℕ → ℝ} (hc : Summable (fun j : ℕ ↦ |c j|)) (i : ℕ) :
    HasSum (fun j : ℕ ↦ shiftBlockNaturalEntry T τ i j * c j)
      (spectralTransform T (fun t ↦ spectralInvTransform T c (t + τ)) i) := by
  have hfin : IsFiniteMeasure (intervalMeasure T) := by
    rw [intervalMeasure_def]; exact isFiniteMeasure_restrict.mpr (by simp)
  let F : ℕ → ℝ → ℝ := fun j t ↦ cosineBasisFun T i t * (c j * cosineBasisFun T j (t + τ))
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) (intervalMeasure T) := fun j ↦
    ((continuous_cosineBasisFun T i).mul (continuous_const.mul
      ((continuous_cosineBasisFun T j).comp
        (continuous_id.add continuous_const)))).aestronglyMeasurable
  have hF_bound : ∀ (j : ℕ) (t : ℝ), ‖F j t‖ ≤ (2 / T) * |c j| := fun j t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      |cosineBasisFun T i t| * (|c j| * |cosineBasisFun T j (t + τ)|)
          ≤ Real.sqrt (2 / T) * (|c j| * Real.sqrt (2 / T)) := by
            refine mul_le_mul (cosineBasisFun_abs_le hT i t)
              (mul_le_mul_of_nonneg_left (cosineBasisFun_abs_le hT j (t + τ)) (abs_nonneg _))
              (by positivity) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2 / T) * Real.sqrt (2 / T)) * |c j| := by ring
      _ = (2 / T) * |c j| := by rw [Real.mul_self_sqrt (by positivity)]
  have hbound_int : ∀ j : ℕ, ∫ t : ℝ, ‖F j t‖ ∂intervalMeasure T ≤ 2 * |c j| := fun j ↦ by
    have hle : ∫ t : ℝ, ‖F j t‖ ∂intervalMeasure T ≤
        ∫ _t : ℝ, (2 / T) * |c j| ∂intervalMeasure T := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun t ↦ hF_bound j t)
    have hconst_int : ∫ _t : ℝ, (2 / T) * |c j| ∂intervalMeasure T = 2 * |c j| := by
      rw [integral_intervalMeasure_eq hT.le, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      field_simp [hT.ne']
    exact hle.trans_eq hconst_int
  have hF_int : ∀ j : ℕ, Integrable (F j) (intervalMeasure T) := fun j ↦
    Integrable.of_bound (hF_meas j) ((2 / T) * |c j|)
      (Filter.Eventually.of_forall (hF_bound j))
  have hF_int_tsum : Summable (fun j : ℕ ↦ ∫ t : ℝ, ‖F j t‖ ∂intervalMeasure T) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound_int
      (hc.mul_left 2)
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hF_int_tsum
  have hrew_lhs : (fun j : ℕ ↦ ∫ t : ℝ, F j t ∂intervalMeasure T) =
      fun j : ℕ ↦ shiftBlockNaturalEntry T τ i j * c j := by
    ext j
    rw [integral_intervalMeasure_eq hT.le, shiftBlockNaturalEntry_apply]
    have hpt : (fun t ↦ F j t) =
        fun t ↦ c j * (cosineBasisFun T i t * cosineBasisFun T j (t + τ)) := by
      ext t; dsimp [F]; ring
    rw [hpt, intervalIntegral.integral_const_mul, mul_comm]
  have hrew_rhs : ∫ t : ℝ, (∑' j : ℕ, F j t) ∂intervalMeasure T =
      spectralTransform T (fun t ↦ spectralInvTransform T c (t + τ)) i := by
    rw [spectralTransform_apply, ← integral_intervalMeasure_eq hT.le]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [spectralInvTransform_apply]
    have hterm_sum : Summable (fun j : ℕ ↦ c j * cosineBasisFun T j (t + τ)) := by
      refine Summable.of_norm_bounded (hc.mul_left (Real.sqrt (2 / T))) fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm |c j|]
      exact mul_le_mul_of_nonneg_right (cosineBasisFun_abs_le hT j (t + τ)) (abs_nonneg _)
    have hpt_mul : (fun j : ℕ ↦ F j t) =
        fun j : ℕ ↦ cosineBasisFun T i t * (c j * cosineBasisFun T j (t + τ)) := rfl
    rw [hpt_mul, (hterm_sum.hasSum.mul_left (cosineBasisFun T i t)).tsum_eq]
  rw [hrew_lhs, hrew_rhs] at htsum
  exact htsum

/-! ### Integral-block rewriting of rational spectral transfer operators (line 215) -/

private lemma pow_inv_mul_aeval_polynomial {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (P Pinv : A) (hinv : Pinv * P = 1) (p : R[X]) {k : ℕ} (hk : p.natDegree ≤ k) :
    Pinv ^ k * aeval P p = ∑ i ∈ Finset.range (k + 1), p.coeff i • Pinv ^ (k - i) := by
  have hp_eq : p = ∑ i ∈ Finset.range (k + 1), C (p.coeff i) * X ^ i := by
    ext m
    have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → R[X]),
        (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [ha]
    rw [hcoeff_sum]
    simp only [coeff_C_mul_X_pow]
    by_cases hm : m < k + 1
    · rw [Finset.sum_eq_single m (fun i _ him ↦ by simp [him.symm])
        (fun hm' ↦ absurd (Finset.mem_range.mpr hm) hm')]
      simp
    · have hm_gt : p.natDegree < m := lt_of_le_of_lt hk (Nat.not_lt.mp hm |> fun h ↦ by omega)
      rw [coeff_eq_zero_of_natDegree_lt hm_gt]
      refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
      simp only [Finset.mem_range] at hi
      simp [show m ≠ i by omega]
  conv_lhs => rw [hp_eq]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, ← mul_assoc,
    ← Algebra.commutes (p.coeff i) (Pinv ^ k), mul_assoc]
  congr 1
  have hpow : Pinv ^ k * P ^ i = Pinv ^ (k - i) := by
    have hcancel : ∀ n : ℕ, Pinv ^ n * P ^ n = 1 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ Pinv n, pow_succ' P n, mul_assoc (Pinv ^ n) Pinv,
          ← mul_assoc Pinv P (P ^ n), hinv, one_mul, ih]
    conv_lhs => rw [show k = (k - i) + i by omega]
    rw [pow_add, mul_assoc, hcancel i, mul_one]
  exact hpow

/-- Rewriting the rational spectral transfer operator $W = D(P)^{-1} N(P)$ in terms of the
integral block $P^{-1}$ whenever $P$ and $P^{-1}$ are mutually inverse ($P P^{-1} = P^{-1} P = E$)
and $k \ge \max(\deg N, \deg D)$ (Section 3, line 215). -/
theorem spectralRationalOp_eq_integralForm {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (num den : R[X]) (P Pinv : A) (hl : Pinv * P = 1) (hr : P * Pinv = 1)
    {k : ℕ} (hnum : num.natDegree ≤ k) (hden : den.natDegree ≤ k)
    (hunit_den : IsUnit (aeval P den)) :
    spectralRationalOp num den P Ring.inverse =
      Ring.inverse (∑ i ∈ Finset.range (k + 1), den.coeff i • Pinv ^ (k - i)) *
        (∑ j ∈ Finset.range (k + 1), num.coeff j • Pinv ^ (k - j)) := by
  rw [spectralRationalOp_def]
  set D_inv : A := ∑ i ∈ Finset.range (k + 1), den.coeff i • Pinv ^ (k - i)
  set N_inv : A := ∑ j ∈ Finset.range (k + 1), num.coeff j • Pinv ^ (k - j)
  have hD : Pinv ^ k * aeval P den = D_inv := pow_inv_mul_aeval_polynomial P Pinv hl den hden
  have hN : Pinv ^ k * aeval P num = N_inv := pow_inv_mul_aeval_polynomial P Pinv hl num hnum
  have hPinv_unit : IsUnit Pinv := ⟨⟨Pinv, P, hl, hr⟩, rfl⟩
  have hPk_unit : IsUnit (Pinv ^ k) := hPinv_unit.pow k
  have hD_unit : IsUnit D_inv := hD ▸ hPk_unit.mul hunit_den
  have hcancel_left : ∀ n : ℕ, Pinv ^ n * P ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ Pinv m, pow_succ' P m, mul_assoc (Pinv ^ m) Pinv,
        ← mul_assoc Pinv P (P ^ m), hl, one_mul, ih]
  have hcancel_right : ∀ n : ℕ, P ^ n * Pinv ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ P m, pow_succ' Pinv m, mul_assoc (P ^ m) P,
        ← mul_assoc P Pinv (Pinv ^ m), hr, one_mul, ih]
  have hD_inv : Ring.inverse D_inv = Ring.inverse (aeval P den) * P ^ k := by
    have hmul : D_inv * (Ring.inverse (aeval P den) * P ^ k) = 1 := by
      rw [← hD, mul_assoc, ← mul_assoc (aeval P den), Ring.mul_inverse_cancel _ hunit_den,
        one_mul, hcancel_left k]
    calc
      Ring.inverse D_inv
          = Ring.inverse D_inv * (D_inv * (Ring.inverse (aeval P den) * P ^ k)) := by
            rw [hmul, mul_one]
      _ = Ring.inverse (aeval P den) * P ^ k :=
            Ring.inverse_mul_cancel_left D_inv (Ring.inverse (aeval P den) * P ^ k) hD_unit
  rw [hD_inv, ← hN, mul_assoc, ← mul_assoc (P ^ k), hcancel_right k, one_mul]

end Papers.arxiv_2508_07206
