module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Infinite Time Averages and the Kronecker–Weyl Ergodic Theorem

Develops the infinite-time-average calculus (`HasTimeAvg`) and proves the continuous-time
Kronecker–Weyl equidistribution theorem on `UnitAddTorus (Fin N)` with Haar probability measure
`torusHaarMeasure N` for `ℚ`-linearly independent frequency vectors `E : Fin N → ℝ`, together with
weak convergence of finite-time window distributions (`timeWindowLaw`) to torus pushforward laws
(`torusLaw`) and a cutoff extension for bounded observables with isolated one-dimensional
singularities (used in the free-fermion log-normal limit theorem).

## Main declarations

- `Papers.arxiv_2505_05199.hasTimeAvg_cexp_neg_I_mul`: infinite time average
  `lim_{T → ∞} T⁻¹ ∫_0^T e^{-i t ω} dt = δ_{ω, 0}`.
- `Papers.arxiv_2505_05199.hasTimeAvg_of_tendsto`: Cesàro time-average limit of a convergent
  function.
- `Papers.arxiv_2505_05199.integral_prod_torusHaarMeasure`: Fubini product factorization over
  `torusHaarMeasure N`.
- `Papers.arxiv_2505_05199.hasTimeAvg_continuous_torusFlow`: Kronecker–Weyl ergodic theorem on
  `UnitAddTorus (Fin N)` for continuous complex-valued functions.
- `Papers.arxiv_2505_05199.tendsto_timeWindowLaw_torusLaw`: weak convergence of the finite-time
  empirical law `timeWindowLaw (Φ ∘ torusFlow E)` to `torusLaw Φ` as `T → ∞`.
- `Papers.arxiv_2505_05199.hasTimeAvg_prod_torusFlow_of_continuousOn_compl`: cutoff extension of
  Kronecker–Weyl for finite products of bounded 1D factors continuous away from `1/2 ∈ 𝕋`.

## Source correspondence

- `SFF_v5.tex` §II (Kronecker–Weyl ergodic theorem, L499–503), Appendix A (L899, L922),
  Appendix B (L938–940), Appendix F (L1288–1296).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Basic `HasTimeAvg` calculus -/

lemma hasTimeAvg_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : E) :
    HasTimeAvg (fun _ : ℝ ↦ c) c := by
  rw [hasTimeAvg_def]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]

lemma HasTimeAvg.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {Lf Lg : E}
    (hf : HasTimeAvg f Lf) (hg : HasTimeAvg g Lg)
    (hfi : ∀ T ≥ 0, IntervalIntegrable f volume 0 T)
    (hgi : ∀ T ≥ 0, IntervalIntegrable g volume 0 T) :
    HasTimeAvg (fun t ↦ f t + g t) (Lf + Lg) := by
  rw [hasTimeAvg_def]
  refine Tendsto.congr' ?_ (Tendsto.add hf hg)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_add (hfi T hT.le) (hgi T hT.le), smul_add]

lemma HasTimeAvg.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : E} (c : ℝ) (hf : HasTimeAvg f L) :
    HasTimeAvg (fun t ↦ c • f t) (c • L) := by
  rw [hasTimeAvg_def]
  have h := (continuous_const_smul c).continuousAt.tendsto.comp hf
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
  simp only [Function.comp_def, intervalIntegral.integral_smul]
  rw [smul_comm]

lemma HasTimeAvg.const_mul_complex {f : ℝ → ℂ} {L : ℂ} (c : ℂ) (hf : HasTimeAvg f L) :
    HasTimeAvg (fun t ↦ c * f t) (c * L) := by
  rw [hasTimeAvg_def]
  have h : Tendsto (fun T : ℝ ↦ c * (T⁻¹ • ∫ t in (0 : ℝ)..T, f t)) atTop (𝓝 (c * L)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hf
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
  simp only [intervalIntegral.integral_const_mul, Complex.real_smul]
  ring

lemma HasTimeAvg.finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) {f : ι → ℝ → E} {L : ι → E}
    (hf : ∀ i ∈ s, HasTimeAvg (f i) (L i))
    (hfi : ∀ i ∈ s, ∀ T ≥ 0, IntervalIntegrable (f i) volume 0 T) :
    HasTimeAvg (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasTimeAvg_const (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfi i (Finset.mem_insert_of_mem hi)))
      (hfi a (Finset.mem_insert_self a s))
      (fun T hT ↦ by
        have hs := IntervalIntegrable.sum s fun i hi ↦
          hfi i (Finset.mem_insert_of_mem hi) T hT
        have hfun : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by
          ext t; simp
        rw [hfun]
        exact hs)

/-- Applying a continuous `ℝ`-linear map preserves `HasTimeAvg`. -/
lemma HasTimeAvg.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (φ : E →L[ℝ] F) {f : ℝ → E} {L : E}
    (hf : HasTimeAvg f L) (hfi : ∀ T ≥ 0, IntervalIntegrable f volume 0 T) :
    HasTimeAvg (fun t ↦ φ (f t)) (φ L) := by
  rw [hasTimeAvg_def]
  have h := φ.continuous.continuousAt.tendsto.comp hf
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_def, map_smul]
  rw [φ.intervalIntegral_comp_comm (hfi T hT.le)]

lemma HasTimeAvg.re {f : ℝ → ℂ} {L : ℂ}
    (hf : HasTimeAvg f L) (hfi : ∀ T ≥ 0, IntervalIntegrable f volume 0 T) :
    HasTimeAvg (fun t ↦ (f t).re) L.re :=
  hf.comp_clm Complex.reCLM hfi

/-- Infinite time average of a complex oscillation `e^{i t ω}` equals `1` if `ω = 0` and `0`
otherwise. -/
theorem hasTimeAvg_cexp_I_mul (ω : ℝ) :
    HasTimeAvg (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))
      (if ω = 0 then 1 else 0) := by
  by_cases hω : ω = 0
  · subst hω
    simpa using hasTimeAvg_const (1 : ℂ)
  · simp only [hω, ↓reduceIte, hasTimeAvg_def]
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (4 / (|ω| * ε)), fun T hT ↦ ?_⟩
    have hT1 : (1 : ℝ) ≤ T := le_trans (le_max_left _ _) hT
    have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    have hT2 : 4 / (|ω| * ε) ≤ T := le_trans (le_max_right _ _) hT
    have hωc : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt
          (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)))
          (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (ω : ℂ)) (Complex.I * (ω : ℂ)) t := by
        simpa [mul_assoc, mul_comm] using (h1.const_mul Complex.I).mul_const (ω : ℂ)
      have h3 := h2.cexp.div_const (Complex.I * (ω : ℂ))
      simpa [mul_div_cancel_right₀ _ hωc] using h3
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))
        volume 0 T :=
      (Continuous.intervalIntegrable (by fun_prop) 0 T)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [dist_zero_right, hval, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0)]
    have hnum : ‖Complex.exp (Complex.I * (T : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)) -
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ))‖ ≤ 2 / |ω| := by
      rw [← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
      calc
        ‖Complex.exp (Complex.I * (T : ℂ) * (ω : ℂ)) -
            Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (ω : ℂ))‖
            ≤ ‖Complex.exp (Complex.I * (T : ℂ) * (ω : ℂ))‖ +
              ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (ω : ℂ))‖ := norm_sub_le _ _
        _ = 1 + 1 := by
          have ha : Complex.I * (T : ℂ) * (ω : ℂ) = ((T * ω : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [ha, Complex.norm_exp_ofReal_mul_I]
          simp
        _ = 2 := by norm_num
    have hωpos : 0 < |ω| := abs_pos.mpr hω
    calc
      T⁻¹ * ‖Complex.exp (Complex.I * (T : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)) -
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ))‖
          ≤ T⁻¹ * (2 / |ω|) := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hT0.le)
      _ = 2 / (|ω| * T) := by ring
      _ < 4 / (|ω| * T) := div_lt_div_of_pos_right (by norm_num) (mul_pos hωpos hT0)
      _ ≤ ε := by
        rw [div_le_iff₀ (mul_pos hωpos hT0)]
        have hmul : 4 ≤ T * (|ω| * ε) := (div_le_iff₀ (mul_pos hωpos hε)).mp hT2
        linarith

/-- Infinite time average of `e^{-i t ω}` equals `1` if `ω = 0` and `0` otherwise. -/
theorem hasTimeAvg_cexp_neg_I_mul (ω : ℝ) :
    HasTimeAvg (fun t : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ))))
      (if ω = 0 then 1 else 0) := by
  have h := hasTimeAvg_cexp_I_mul (-ω)
  have hfn : (fun t : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ)))) =
      (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((-ω : ℝ) : ℂ))) := by
    ext t; congr 1; push_cast; ring
  rw [hfn]
  simpa [neg_eq_zero] using h

/-- Cesàro time-average theorem: if `f` is locally integrable on `[0, ∞)` and converges to `L` as
`t → ∞`, then its infinite time average converges to `L`. -/
theorem hasTimeAvg_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {L : E}
    (hfi : ∀ T ≥ 0, IntervalIntegrable f volume 0 T)
    (hlim : Tendsto f atTop (𝓝 L)) :
    HasTimeAvg f L := by
  rw [hasTimeAvg_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM_le : M ≤ M₀ := le_max_left M 1
  set C : ℝ := ‖∫ t in (0 : ℝ)..M₀, (f t - L)‖
  refine ⟨max M₀ (2 * (C + 1) / ε), fun T hT ↦ ?_⟩
  have hMT : M₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := lt_of_lt_of_le hM₀_pos hMT
  have hCT : 2 * (C + 1) / ε ≤ T := le_trans (le_max_right _ _) hT
  have hsub_int1 : IntervalIntegrable (fun t ↦ f t - L) volume 0 M₀ :=
    (hfi M₀ hM₀_pos.le).sub intervalIntegrable_const
  have hsub_int2 : IntervalIntegrable (fun t ↦ f t - L) volume M₀ T :=
    ((hfi T hT_pos.le).mono_set
      (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hM₀_pos.le, hMT⟩)))).sub
      intervalIntegrable_const
  have hdiff : T⁻¹ • (∫ t in (0 : ℝ)..T, f t) - L =
      T⁻¹ • ∫ t in (0 : ℝ)..T, (f t - L) := by
    rw [intervalIntegral.integral_sub (hfi T hT_pos.le) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
      inv_mul_cancel₀ hT_pos.ne', one_smul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_pos)]
  rw [← intervalIntegral.integral_add_adjacent_intervals hsub_int1 hsub_int2]
  have htail : ‖∫ t in M₀..T, (f t - L)‖ ≤ (ε / 2) * (T - M₀) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := M₀) (b := T)
      (C := ε / 2) (f := fun t ↦ f t - L) fun t ht ↦ by
        rw [Set.uIoc_of_le hMT] at ht
        rw [← dist_eq_norm]
        exact (hM t (le_trans hM_le ht.1.le)).le
    simpa [abs_of_nonneg (sub_nonneg.mpr hMT)] using hb
  have h1 : ‖(∫ t in (0 : ℝ)..M₀, (f t - L)) + ∫ t in M₀..T, (f t - L)‖ ≤
      C + (ε / 2) * (T - M₀) :=
    (norm_add_le _ _).trans (add_le_add le_rfl htail)
  have h2 : T⁻¹ * (C + (ε / 2) * (T - M₀)) < ε := by
    have hC1 : C / T < ε / 2 := by
      rw [div_lt_iff₀ hT_pos]
      have hmul : 2 * (C + 1) ≤ T * ε := (div_le_iff₀ hε).mp hCT
      linarith
    have hM2 : (ε / 2) * ((T - M₀) / T) ≤ ε / 2 := by
      have hle : (T - M₀) / T ≤ 1 := by
        rw [div_le_one hT_pos]; linarith
      nlinarith
    calc
      T⁻¹ * (C + (ε / 2) * (T - M₀)) = C / T + (ε / 2) * ((T - M₀) / T) := by ring
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hC1 hM2
      _ = ε := add_halves ε
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT_pos.le)).trans_lt h2

/-- Stability of `HasTimeAvg` under `L^1`-dominated time-average approximation. -/
theorem hasTimeAvg_of_timeAvg_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : E}
    (hfi : ∀ T ≥ 0, IntervalIntegrable f volume 0 T)
    (happrox : ∀ ε > 0, ∃ (g : ℝ → E) (Lg : E) (h : ℝ → ℝ) (Mh : ℝ),
      (∀ T ≥ 0, IntervalIntegrable g volume 0 T) ∧
      (∀ T ≥ 0, IntervalIntegrable h volume 0 T) ∧
      HasTimeAvg g Lg ∧ HasTimeAvg h Mh ∧
      ‖L - Lg‖ ≤ ε ∧ Mh ≤ ε ∧ ∀ t : ℝ, ‖f t - g t‖ ≤ h t) :
    HasTimeAvg f L := by
  rw [hasTimeAvg_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, Lg, h, Mh, hgi, hhi, hglim, hhlim, hLdist, hMh, hbound⟩ :=
    happrox (ε / 4) (by positivity)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hglim (ε / 4) (by positivity)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hhlim (ε / 4) (by positivity)
  refine ⟨max (max T₁ T₂) 1, fun T hT ↦ ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hT)
  have hdiff_int : ‖T⁻¹ • (∫ t in (0 : ℝ)..T, f t) - T⁻¹ • (∫ t in (0 : ℝ)..T, g t)‖ ≤
      T⁻¹ • ∫ t in (0 : ℝ)..T, h t := by
    rw [← smul_sub, ← intervalIntegral.integral_sub (hfi T hT0.le) (hgi T hT0.le),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0), smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT0.le)
    exact intervalIntegral.norm_integral_le_of_norm_le hT0.le
      (Eventually.of_forall fun t _ ↦ hbound t) (hhi T hT0.le)
  have hterm_h : T⁻¹ • (∫ t in (0 : ℝ)..T, h t) < Mh + ε / 4 := by
    have hd := hT₂ T hT2
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hterm_g : ‖T⁻¹ • (∫ t in (0 : ℝ)..T, g t) - Lg‖ < ε / 4 := by
    simpa [dist_eq_norm] using hT₁ T hT1
  rw [dist_eq_norm]
  calc
    ‖T⁻¹ • (∫ t in (0 : ℝ)..T, f t) - L‖
        = ‖(T⁻¹ • (∫ t in (0 : ℝ)..T, f t) - T⁻¹ • (∫ t in (0 : ℝ)..T, g t)) +
            (T⁻¹ • (∫ t in (0 : ℝ)..T, g t) - Lg) + (Lg - L)‖ := by
          congr 1; abel
    _ ≤ ‖T⁻¹ • (∫ t in (0 : ℝ)..T, f t) - T⁻¹ • (∫ t in (0 : ℝ)..T, g t)‖ +
          ‖T⁻¹ • (∫ t in (0 : ℝ)..T, g t) - Lg‖ + ‖Lg - L‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < (Mh + ε / 4) + ε / 4 + ε / 4 := by
      have hsym : ‖Lg - L‖ ≤ ε / 4 := by rwa [norm_sub_rev]
      linarith
    _ ≤ ε := by linarith

/-! ### Haar integration and Kronecker–Weyl on `UnitAddTorus (Fin N)` -/

/-- Integrating a function on `UnitAddCircle` against `AddCircle.haarAddCircle` equals the
interval integral over `[0, 1]`. -/
lemma integral_haarAddCircle_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddCircle → E) :
    ∫ θ : UnitAddCircle, f θ ∂AddCircle.haarAddCircle =
      ∫ x in (0 : ℝ)..1, f (x : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)) f, zero_add,
    intervalIntegral.integral_of_le zero_le_one]

/-- Fubini product factorization for `torusHaarMeasure N`. -/
theorem integral_prod_torusHaarMeasure {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (f : Fin N → UnitAddCircle → 𝕜) :
    ∫ θ : UnitAddTorus (Fin N), (∏ j : Fin N, f j (θ j)) ∂(torusHaarMeasure N) =
      ∏ j : Fin N, ∫ u : UnitAddCircle, f j u ∂AddCircle.haarAddCircle := by
  rw [torusHaarMeasure_def]
  exact MeasureTheory.integral_fintype_prod_eq_prod f

lemma integral_fourier_haarAddCircle (m : ℤ) :
    ∫ u : UnitAddCircle, fourier m u ∂AddCircle.haarAddCircle = if m = 0 then 1 else 0 := by
  rw [integral_haarAddCircle_unit]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hmc : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun t : ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * m * t) / (2 * Real.pi * Complex.I * m))
          (fourier m (x : UnitAddCircle)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Complex.I * m * (t : ℂ))
          (2 * Real.pi * Complex.I * m) x := by
        simpa using h1.const_mul (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
      have h3 := h2.cexp.div_const (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
      have hEq : Complex.exp (2 * Real.pi * Complex.I * m * (x : ℂ)) =
          fourier m (x : UnitAddCircle) := by
        rw [fourier_coe_apply]; congr 1; simp [mul_comm, mul_left_comm]
      rw [← hEq]
      simpa [mul_div_cancel_right₀ _ hmc] using h3
    have hint : IntervalIntegrable (fun x : ℝ ↦ fourier m (x : UnitAddCircle)) volume 0 1 :=
      ((fourier m).continuous.comp QuotientAddGroup.continuous_mk).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by
      simp
    rw [h1, h0, sub_self]

lemma integral_mFourier_torusHaarMeasure {N : ℕ} (n : Fin N → ℤ) :
    ∫ θ : UnitAddTorus (Fin N), UnitAddTorus.mFourier n θ ∂(torusHaarMeasure N) =
      if n = 0 then 1 else 0 := by
  have hprod : ∫ θ : UnitAddTorus (Fin N), UnitAddTorus.mFourier n θ ∂(torusHaarMeasure N) =
      ∏ j : Fin N, ∫ u : UnitAddCircle, fourier (n j) u ∂AddCircle.haarAddCircle :=
    integral_prod_torusHaarMeasure (fun j u ↦ fourier (n j) u)
  rw [hprod]
  simp_rw [integral_fourier_haarAddCircle]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    have hex : ∃ j : Fin N, n j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hn (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma mFourier_torusFlow {N : ℕ} (E : Fin N → ℝ) (n : Fin N → ℤ) (t : ℝ) :
    UnitAddTorus.mFourier n (torusFlow E t) =
      Complex.exp (Complex.I * (t : ℂ) * ((∑ j : Fin N, (n j : ℝ) * E j : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, torusFlow_def, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hpi]

lemma hasTimeAvg_mFourier_torusFlow {N : ℕ} {E : Fin N → ℝ}
    (hE : LinearIndependent ℚ E) (n : Fin N → ℤ) :
    HasTimeAvg (fun t : ℝ ↦ UnitAddTorus.mFourier n (torusFlow E t))
      (∫ θ : UnitAddTorus (Fin N), UnitAddTorus.mFourier n θ ∂(torusHaarMeasure N)) := by
  simp_rw [mFourier_torusFlow, integral_mFourier_torusHaarMeasure]
  have hzero : (∑ j : Fin N, (n j : ℝ) * E j = 0) ↔ n = 0 := by
    constructor
    · intro hsum
      have hq : ∑ j : Fin N, ((n j : ℚ) • E j) = 0 := by
        simpa [Rat.smul_def] using hsum
      have hcoeff := (Fintype.linearIndependent_iff.mp hE) (fun j ↦ (n j : ℚ)) hq
      ext j
      exact Int.cast_eq_zero.mp (hcoeff j)
    · rintro rfl; simp
  simpa [hzero] using hasTimeAvg_cexp_I_mul (∑ j : Fin N, (n j : ℝ) * E j)

private lemma hasTimeAvg_span_mFourier_torusFlow {N : ℕ} {E : Fin N → ℝ}
    (hE : LinearIndependent ℚ E) {P : C(UnitAddTorus (Fin N), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin N)))) :
    HasTimeAvg (fun t : ℝ ↦ P (torusFlow E t))
      (∫ θ : UnitAddTorus (Fin N), P θ ∂(torusHaarMeasure N)) := by
  have : IsProbabilityMeasure (torusHaarMeasure N) := isProbabilityMeasure_torusHaarMeasure N
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩
    exact hasTimeAvg_mFourier_torusFlow hE n
  | zero =>
    simpa using hasTimeAvg_const (0 : ℂ)
  | add x y _ _ ihx ihy =>
    have hxint : Integrable (fun θ : UnitAddTorus (Fin N) ↦ x θ) (torusHaarMeasure N) :=
      x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hyint : Integrable (fun θ : UnitAddTorus (Fin N) ↦ y θ) (torusHaarMeasure N) :=
      y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa [ContinuousMap.add_apply, integral_add hxint hyint] using
      ihx.add ihy
        (fun T _ ↦ (x.continuous.comp (continuous_torusFlow E)).intervalIntegrable 0 T)
        (fun T _ ↦ (y.continuous.comp (continuous_torusFlow E)).intervalIntegrable 0 T)
  | smul c x _ ihx =>
    simpa [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] using
      ihx.const_mul_complex c

/-- **Kronecker–Weyl ergodic theorem** on `UnitAddTorus (Fin N)`: if `E : Fin N → ℝ` is linearly
independent over `ℚ`, then for every continuous function `F : C(UnitAddTorus (Fin N), ℂ)`, the
infinite time average along `torusFlow E` equals the Haar integral against `torusHaarMeasure N`. -/
theorem hasTimeAvg_continuous_torusFlow {N : ℕ} {E : Fin N → ℝ}
    (hE : LinearIndependent ℚ E) (F : C(UnitAddTorus (Fin N), ℂ)) :
    HasTimeAvg (fun t : ℝ ↦ F (torusFlow E t))
      (∫ θ : UnitAddTorus (Fin N), F θ ∂(torusHaarMeasure N)) := by
  have : IsProbabilityMeasure (torusHaarMeasure N) := isProbabilityMeasure_torusHaarMeasure N
  have hfi : ∀ T ≥ 0, IntervalIntegrable (fun t : ℝ ↦ F (torusFlow E t)) volume 0 T :=
    fun T _ ↦ (F.continuous.comp (continuous_torusFlow E)).intervalIntegrable 0 T
  refine hasTimeAvg_of_timeAvg_bound hfi fun ε hε ↦ ?_
  have hdense : Dense (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin N))) :
      Set C(UnitAddTorus (Fin N), ℂ)) := by
    rw [dense_iff_closure_eq]
    have htop := UnitAddTorus.span_mFourier_closure_eq_top (d := Fin N)
    rw [← Submodule.topologicalClosure_coe, htop]
    rfl
  obtain ⟨P, hPmem, hPdist⟩ := Metric.mem_closure_iff.mp (hdense F) ε hε
  have hPavg := hasTimeAvg_span_mFourier_torusFlow hE hPmem
  refine ⟨fun t ↦ P (torusFlow E t), ∫ θ, P θ ∂(torusHaarMeasure N), fun _ ↦ ε, ε,
    fun T _ ↦ (P.continuous.comp (continuous_torusFlow E)).intervalIntegrable 0 T,
    fun T _ ↦ intervalIntegrable_const, hPavg, hasTimeAvg_const ε, ?_, le_rfl, ?_⟩
  · have hFint : Integrable (fun θ : UnitAddTorus (Fin N) ↦ F θ) (torusHaarMeasure N) :=
      F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hPint : Integrable (fun θ : UnitAddTorus (Fin N) ↦ P θ) (torusHaarMeasure N) :=
      P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hFint hPint]
    calc
      ‖∫ θ : UnitAddTorus (Fin N), (F θ - P θ) ∂(torusHaarMeasure N)‖
          ≤ ∫ θ : UnitAddTorus (Fin N), ‖F θ - P θ‖ ∂(torusHaarMeasure N) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ : UnitAddTorus (Fin N), ε ∂(torusHaarMeasure N) := by
        refine integral_mono (hFint.sub hPint).norm (integrable_const ε) fun θ ↦ ?_
        exact (ContinuousMap.norm_coe_le_norm (F - P) θ).trans (by
          simpa [dist_eq_norm] using hPdist.le)
      _ = ε := by simp
  · intro t
    exact (ContinuousMap.norm_coe_le_norm (F - P) (torusFlow E t)).trans (by
      simpa [dist_eq_norm] using hPdist.le)

/-- Real-valued Kronecker–Weyl ergodic theorem on `UnitAddTorus (Fin N)`. -/
theorem hasTimeAvg_continuous_torusFlow_real {N : ℕ} {E : Fin N → ℝ}
    (hE : LinearIndependent ℚ E) (F : C(UnitAddTorus (Fin N), ℝ)) :
    HasTimeAvg (fun t : ℝ ↦ F (torusFlow E t))
      (∫ θ : UnitAddTorus (Fin N), F θ ∂(torusHaarMeasure N)) := by
  have : IsProbabilityMeasure (torusHaarMeasure N) := isProbabilityMeasure_torusHaarMeasure N
  let Fc : C(UnitAddTorus (Fin N), ℂ) :=
    ⟨fun θ ↦ (F θ : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  have h := (hasTimeAvg_continuous_torusFlow hE Fc).re
    (fun T _ ↦ (Fc.continuous.comp (continuous_torusFlow E)).intervalIntegrable 0 T)
  have hre : (∫ θ : UnitAddTorus (Fin N), Fc θ ∂(torusHaarMeasure N)).re =
      ∫ θ : UnitAddTorus (Fin N), F θ ∂(torusHaarMeasure N) := by
    have hFint : Integrable (fun θ : UnitAddTorus (Fin N) ↦ Fc θ) (torusHaarMeasure N) :=
      Fc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hFint]
    simp [Fc]
  rw [← hre]
  exact h

/-! ### Weak convergence of finite-time window distributions to torus laws -/

lemma integral_timeWindowMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (g : ℝ → E) :
    ∫ t, g t ∂(timeWindowMeasure T) = T⁻¹ • ∫ t in (0 : ℝ)..T, g t := by
  rw [timeWindowMeasure_def, TauCeti.Probability.integral_uniformMeasure hT.le g, sub_zero]

/-- Under `ℚ`-linear independence of `E`, the finite-time window expectation of any bounded
continuous observable `g (Φ (torusFlow E t))` converges to the expectation under `torusLaw Φ`. -/
theorem tendsto_integral_timeWindowMeasure_torusLaw {N : ℕ} {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Fin N → ℝ} (hE : LinearIndependent ℚ E)
    (Φ : UnitAddTorus (Fin N) → X) (hΦ : Continuous Φ)
    (g : BoundedContinuousFunction X ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ x, g x ∂((timeWindowMeasure T).map (Φ ∘ torusFlow E)))
      atTop (𝓝 (∫ x, g x ∂(torusLaw Φ hΦ.measurable : Measure X))) := by
  let F : C(UnitAddTorus (Fin N), ℝ) := ⟨fun θ ↦ g (Φ θ), g.continuous.comp hΦ⟩
  have hkw := hasTimeAvg_continuous_torusFlow_real hE F
  have htorus : ∫ x, g x ∂(torusLaw Φ hΦ.measurable : Measure X) =
      ∫ θ : UnitAddTorus (Fin N), F θ ∂(torusHaarMeasure N) := by
    rw [coe_torusLaw]
    exact integral_map hΦ.measurable.aemeasurable g.continuous.aestronglyMeasurable
  rw [htorus]
  refine Tendsto.congr' ?_ hkw
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have : IsProbabilityMeasure (timeWindowMeasure T) := isProbabilityMeasure_timeWindowMeasure hT
  rw [integral_map (hΦ.comp (continuous_torusFlow E)).measurable.aemeasurable
    g.continuous.aestronglyMeasurable, integral_timeWindowMeasure hT]
  rfl

/-- Under `ℚ`-linear independence of `E`, for any sequence of window horizons `τ k → ∞` with
`0 < τ k`, the finite-time empirical law `timeWindowLaw (Φ ∘ torusFlow E) (τ k)` converges weakly
in `ProbabilityMeasure X` to `torusLaw Φ`. -/
theorem tendsto_timeWindowLaw_torusLaw {N : ℕ} {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Fin N → ℝ} (hE : LinearIndependent ℚ E)
    (Φ : UnitAddTorus (Fin N) → X) (hΦ : Continuous Φ)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_top : Tendsto τ atTop atTop) :
    Tendsto
      (fun k ↦ timeWindowLaw (Φ ∘ torusFlow E)
        (hΦ.comp (continuous_torusFlow E)).measurable (hτ_pos k))
      atTop (𝓝 (torusLaw Φ hΦ.measurable)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  exact (tendsto_integral_timeWindowMeasure_torusLaw hE Φ hΦ g).comp hτ_top

/-! ### Cutoff extension of Kronecker–Weyl for isolated 1D singularities -/

private lemma norm_finset_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpa : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _)
        (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
    calc
      ‖(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
          ≤ ‖(a x - b x) * ∏ i ∈ s, a i‖ + ‖b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ :=
        norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ s, a i‖ + ‖b x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ ‖a x - b x‖ * 1 + 1 * ∑ i ∈ s, ‖a i - b i‖ := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left hpa (norm_nonneg _))
          (mul_le_mul (hb x (Finset.mem_insert_self x s))
            (ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
                (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)))
            (norm_nonneg _) zero_le_one)
      _ = ‖a x - b x‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

private noncomputable def circleCutoff (δ : ℝ) : C(UnitAddCircle, ℝ) where
  toFun θ := min 1 (max 0 ((dist θ ((1 / 2 : ℝ) : UnitAddCircle) - δ / 2) / (δ / 2)))
  continuous_toFun := by
    refine continuous_const.min (continuous_const.max ?_)
    exact (((continuous_id.dist continuous_const).sub continuous_const).div_const _)

private lemma circleCutoff_nonneg (δ : ℝ) (θ : UnitAddCircle) : 0 ≤ circleCutoff δ θ :=
  le_min zero_le_one (le_max_left _ _)

private lemma circleCutoff_le_one (δ : ℝ) (θ : UnitAddCircle) : circleCutoff δ θ ≤ 1 :=
  min_le_left _ _

private lemma circleCutoff_eq_zero_of_dist_le {δ : ℝ} (hδ : 0 < δ) {θ : UnitAddCircle}
    (hdist : dist θ ((1 / 2 : ℝ) : UnitAddCircle) ≤ δ / 2) : circleCutoff δ θ = 0 := by
  have hle : (dist θ ((1 / 2 : ℝ) : UnitAddCircle) - δ / 2) / (δ / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdist) (by positivity)
  change min 1 (max 0 ((dist θ ((1 / 2 : ℝ) : UnitAddCircle) - δ / 2) / (δ / 2))) = 0
  rw [max_eq_left hle, min_eq_right zero_le_one]

private lemma circleCutoff_eq_one_of_dist_ge {δ : ℝ} (hδ : 0 < δ) {θ : UnitAddCircle}
    (hdist : δ ≤ dist θ ((1 / 2 : ℝ) : UnitAddCircle)) : circleCutoff δ θ = 1 := by
  have hge : 1 ≤ (dist θ ((1 / 2 : ℝ) : UnitAddCircle) - δ / 2) / (δ / 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  change min 1 (max 0 ((dist θ ((1 / 2 : ℝ) : UnitAddCircle) - δ / 2) / (δ / 2))) = 1
  rw [max_eq_right (le_trans zero_le_one hge), min_eq_left hge]

private lemma integral_one_sub_circleCutoff_le {δ : ℝ} (hδ : 0 < δ) :
    ∫ θ : UnitAddCircle, (1 - circleCutoff δ θ) ∂AddCircle.haarAddCircle ≤ 2 * δ := by
  rw [integral_haarAddCircle_unit, intervalIntegral.integral_of_le zero_le_one]
  have hset_le : ∫ x in Set.Ioc (0 : ℝ) 1, (1 - circleCutoff δ (x : UnitAddCircle)) ≤
      ∫ x in Set.Ioc (0 : ℝ) 1,
        (Set.Icc (1 / 2 - δ) (1 / 2 + δ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) x := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun x hx ↦ ?_
    · exact ((continuous_const.sub (circleCutoff δ).continuous).comp
        QuotientAddGroup.continuous_mk).integrableOn_Ioc
    · exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc
    · by_cases hmem : x ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)
      · rw [Set.indicator_of_mem hmem]
        linarith [circleCutoff_nonneg δ (x : UnitAddCircle)]
      · rw [Set.indicator_of_notMem hmem]
        have hdist : δ ≤ dist (x : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) := by
          have habs : δ < |x - 1 / 2| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
            rcases hmem with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hle_half : |x - 1 / 2| ≤ (1 : ℝ) / 2 := by
            rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          have hdist_eq :
              dist (x : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = |x - 1 / 2| := by
            rw [dist_eq_norm, ← QuotientAddGroup.mk_sub,
              AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (by norm_num)]
            simpa using hle_half
          rw [hdist_eq]
          exact habs.le
        rw [circleCutoff_eq_one_of_dist_ge hδ hdist, sub_self]
  refine hset_le.trans ?_
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ) ⊆
      Set.Icc (1 / 2 - δ) (1 / 2 + δ) := Set.inter_subset_right
  calc
    (volume (Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (1 / 2 - δ) (1 / 2 + δ))).toReal
        ≤ (volume (Set.Icc (1 / 2 - δ) (1 / 2 + δ))).toReal :=
      ENNReal.toReal_mono (measure_Icc_lt_top.ne) (measure_mono hsub)
    _ = 2 * δ := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring

private lemma continuous_circleCutoff_mul {δ : ℝ} (hδ : 0 < δ)
    {f : UnitAddCircle → ℂ} (hfc : ContinuousOn f {((1 / 2 : ℝ) : UnitAddCircle)}ᶜ) :
    Continuous (fun θ : UnitAddCircle ↦ (circleCutoff δ θ : ℂ) * f θ) := by
  rw [continuous_iff_continuousAt]
  intro θ
  by_cases hθ : θ = ((1 / 2 : ℝ) : UnitAddCircle)
  · subst hθ
    have hnbd : Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (δ / 2) ∈
        𝓝 ((1 / 2 : ℝ) : UnitAddCircle) :=
      Metric.ball_mem_nhds _ (by positivity)
    have hzero :
        (fun x : UnitAddCircle ↦ (circleCutoff δ x : ℂ) * f x) =ᶠ[𝓝 ((1 / 2 : ℝ) : UnitAddCircle)]
          fun _ ↦ (0 : ℂ) := by
      filter_upwards [hnbd] with x hx
      rw [circleCutoff_eq_zero_of_dist_le hδ (Metric.mem_ball.mp hx).le]
      simp
    exact continuousAt_const.congr hzero.symm
  · have hopen : IsOpen ({((1 / 2 : ℝ) : UnitAddCircle)}ᶜ : Set UnitAddCircle) :=
      isOpen_compl_singleton
    have hcont_f : ContinuousAt f θ := hfc.continuousAt (hopen.mem_nhds hθ)
    exact (Complex.continuous_ofReal.comp (circleCutoff δ).continuous).continuousAt.mul hcont_f

/-- Cutoff Kronecker–Weyl ergodic theorem for finite products of bounded 1D factors continuous away
from `1 / 2 ∈ UnitAddCircle`. -/
theorem hasTimeAvg_prod_torusFlow_of_continuousOn_compl {N : ℕ} {E : Fin N → ℝ}
    (hE : LinearIndependent ℚ E) (f : Fin N → UnitAddCircle → ℂ)
    (hfm : ∀ j, Measurable (f j))
    (hfb : ∀ j θ, ‖f j θ‖ ≤ 1)
    (hfc : ∀ j, ContinuousOn (f j) {((1 / 2 : ℝ) : UnitAddCircle)}ᶜ) :
    HasTimeAvg (fun t : ℝ ↦ ∏ j : Fin N, f j (torusFlow E t j))
      (∫ θ : UnitAddTorus (Fin N), (∏ j : Fin N, f j (θ j)) ∂(torusHaarMeasure N)) := by
  have : IsProbabilityMeasure (torusHaarMeasure N) := isProbabilityMeasure_torusHaarMeasure N
  have hFmeas : Measurable (fun θ : UnitAddTorus (Fin N) ↦ ∏ j : Fin N, f j (θ j)) :=
    Finset.measurable_prod _ fun j _ ↦ (hfm j).comp (measurable_pi_apply j)
  have hFbound : ∀ θ : UnitAddTorus (Fin N), ‖∏ j : Fin N, f j (θ j)‖ ≤ 1 := fun θ ↦ by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hfb j (θ j))
  have hFint :
      Integrable (fun θ : UnitAddTorus (Fin N) ↦ ∏ j : Fin N, f j (θ j)) (torusHaarMeasure N) :=
    Integrable.of_bound hFmeas.aestronglyMeasurable 1 (Eventually.of_forall hFbound)
  have hfi : ∀ T ≥ 0, IntervalIntegrable (fun t : ℝ ↦ ∏ j : Fin N, f j (torusFlow E t j))
      volume 0 T := by
    intro T _
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const ?_ ?_
    · exact (hFmeas.comp (continuous_torusFlow E).measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun t ↦ hFbound (torusFlow E t)
  refine hasTimeAvg_of_timeAvg_bound hfi fun ε hε ↦ ?_
  set δ : ℝ := min (1 / 8) (ε / (2 * ((N : ℝ) + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hNδ : 2 * (N : ℝ) * δ ≤ ε := by
    have hle : δ ≤ ε / (2 * ((N : ℝ) + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
    have h1 : 2 * ((N : ℝ) + 1) * δ ≤ ε := (le_div_iff₀' hpos).mp hle
    nlinarith
  have hGcont : Continuous
      (fun θ : UnitAddTorus (Fin N) ↦ ∏ j : Fin N, (circleCutoff δ (θ j) : ℂ) * f j (θ j)) := by
    have hcomp : ∀ j : Fin N,
        Continuous (fun θ : UnitAddTorus (Fin N) ↦ (circleCutoff δ (θ j) : ℂ) * f j (θ j)) :=
      fun j ↦ (continuous_circleCutoff_mul hδ (hfc j)).comp (continuous_apply j)
    fun_prop
  have hHcont : Continuous
      (fun θ : UnitAddTorus (Fin N) ↦ ∑ j : Fin N, (1 - circleCutoff δ (θ j))) := by
    fun_prop
  let G : C(UnitAddTorus (Fin N), ℂ) := ⟨_, hGcont⟩
  let H : C(UnitAddTorus (Fin N), ℝ) := ⟨_, hHcont⟩
  have hdiff_pt : ∀ θ : UnitAddTorus (Fin N),
      ‖(∏ j : Fin N, f j (θ j)) - G θ‖ ≤ H θ := by
    intro θ
    calc
      ‖(∏ j : Fin N, f j (θ j)) - G θ‖
          ≤ ∑ j : Fin N, ‖f j (θ j) - (circleCutoff δ (θ j) : ℂ) * f j (θ j)‖ := by
            refine norm_finset_prod_sub_prod_le Finset.univ _ _ (fun j _ ↦ hfb j (θ j))
              fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (circleCutoff_nonneg δ (θ j))]
            calc
              circleCutoff δ (θ j) * ‖f j (θ j)‖ ≤ 1 * 1 :=
                mul_le_mul (circleCutoff_le_one δ (θ j)) (hfb j (θ j)) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ ≤ ∑ j : Fin N, (1 - circleCutoff δ (θ j)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfac : f j (θ j) - (circleCutoff δ (θ j) : ℂ) * f j (θ j) =
            ((1 - circleCutoff δ (θ j) : ℝ) : ℂ) * f j (θ j) := by
          push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (circleCutoff_le_one δ (θ j)))]
        exact mul_le_of_le_one_right
          (sub_nonneg.mpr (circleCutoff_le_one δ (θ j))) (hfb j (θ j))
  have hH_int_le : ∫ θ : UnitAddTorus (Fin N), H θ ∂(torusHaarMeasure N) ≤ ε := by
    have hint_j : ∀ j : Fin N,
        Integrable (fun θ : UnitAddTorus (Fin N) ↦ 1 - circleCutoff δ (θ j))
          (torusHaarMeasure N) := fun j ↦
      (continuous_const.sub
        ((circleCutoff δ).continuous.comp (continuous_apply j))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum_int : ∀ s : Finset (Fin N),
        ∫ θ : UnitAddTorus (Fin N), (∑ j ∈ s, (1 - circleCutoff δ (θ j))) ∂(torusHaarMeasure N) =
          ∑ j ∈ s,
            ∫ θ : UnitAddTorus (Fin N), (1 - circleCutoff δ (θ j)) ∂(torusHaarMeasure N) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hsint : Integrable
            (fun θ : UnitAddTorus (Fin N) ↦ ∑ j ∈ s, (1 - circleCutoff δ (θ j)))
            (torusHaarMeasure N) := by
          have : Continuous
              (fun θ : UnitAddTorus (Fin N) ↦ ∑ j ∈ s, (1 - circleCutoff δ (θ j))) := by
            fun_prop
          exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_add (hint_j a) hsint, ih]
    change ∫ θ : UnitAddTorus (Fin N),
      (∑ j ∈ Finset.univ, (1 - circleCutoff δ (θ j))) ∂(torusHaarMeasure N) ≤ ε
    rw [hsum_int Finset.univ]
    have heach : ∀ j : Fin N,
        ∫ θ : UnitAddTorus (Fin N), (1 - circleCutoff δ (θ j)) ∂(torusHaarMeasure N) ≤ 2 * δ := by
      intro j
      have hmp : MeasurePreserving (Function.eval j)
          (torusHaarMeasure N) (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
        MeasureTheory.measurePreserving_eval
          (fun _ : Fin N ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) j
      have heq : ∫ θ : UnitAddTorus (Fin N), (1 - circleCutoff δ (θ j)) ∂(torusHaarMeasure N) =
          ∫ u : UnitAddCircle, (1 - circleCutoff δ u) ∂AddCircle.haarAddCircle := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply j).aemeasurable
          (continuous_const.sub (circleCutoff δ).continuous).aestronglyMeasurable]
      rw [heq]
      exact integral_one_sub_circleCutoff_le hδ
    calc
      ∑ j : Fin N,
          ∫ θ : UnitAddTorus (Fin N), (1 - circleCutoff δ (θ j)) ∂(torusHaarMeasure N)
          ≤ ∑ _j : Fin N, (2 * δ) := Finset.sum_le_sum fun j _ ↦ heach j
      _ = 2 * (N : ℝ) * δ := by simp; ring
      _ ≤ ε := hNδ
  refine ⟨fun t ↦ G (torusFlow E t), ∫ θ, G θ ∂(torusHaarMeasure N),
    fun t ↦ H (torusFlow E t), ∫ θ, H θ ∂(torusHaarMeasure N),
    fun T _ ↦ (G.continuous.comp (continuous_torusFlow E)).intervalIntegrable 0 T,
    fun T _ ↦ (H.continuous.comp (continuous_torusFlow E)).intervalIntegrable 0 T,
    hasTimeAvg_continuous_torusFlow hE G, hasTimeAvg_continuous_torusFlow_real hE H,
    ?_, hH_int_le, fun t ↦ hdiff_pt (torusFlow E t)⟩
  have hGint : Integrable (fun θ : UnitAddTorus (Fin N) ↦ G θ) (torusHaarMeasure N) :=
    G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHint : Integrable (fun θ : UnitAddTorus (Fin N) ↦ H θ) (torusHaarMeasure N) :=
    H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hFint hGint]
  calc
    ‖∫ θ : UnitAddTorus (Fin N), ((∏ j : Fin N, f j (θ j)) - G θ) ∂(torusHaarMeasure N)‖
        ≤ ∫ θ : UnitAddTorus (Fin N), ‖(∏ j : Fin N, f j (θ j)) - G θ‖ ∂(torusHaarMeasure N) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ θ : UnitAddTorus (Fin N), H θ ∂(torusHaarMeasure N) :=
      integral_mono (hFint.sub hGint).norm hHint hdiff_pt
    _ ≤ ε := hH_int_le

end Papers.arxiv_2505_05199
