module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modelling with given
   reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$
   decomposable in series with independent elements", arXiv:2505.02302v1,
   https://arxiv.org/abs/2505.02302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02302.Defs
public import Mathlib.Probability.ProductMeasure

import Papers.arxiv_2505_02302.KarhunenLoeve
import Papers.arxiv_2505_02302.Mercer
import Papers.arxiv_2505_02302.SeriesModels
import Papers.arxiv_2505_02302.SpecificGenerators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.InfinitePi

/-!
# Non-Vacuity Witness for Theorems 9 and 10 (`arXiv:2505.02302v1`)

Constructs an explicit intended-domain non-vacuity witness on the infinite Rademacher product
space `Ω = ℕ → ℝ` with orthonormal sine eigenfunctions `a_k(t) = √2 sin((k + 1) π t)` on
`[0, 1]` and Mercer covariance kernel `B(t, s) = ∑' k, a_k(t) a_k(s) / 2^{k + 1}` satisfying
all hypotheses of `theorem_9_karhunen_loeve_piecewise` and `theorem_10_karhunen_loeve_mercer`
jointly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_02302.karhunenLoeve_nonvacuity_witness`: joint non-vacuity witness for
  Theorems 9 and 10 on `Ω = ℕ → ℝ` with `α = 1 / 2` and `δ = 100`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02302

section NonVacuity

private lemma half_sq_le_piecewisePowerOrliczGen_three (t : ℝ) :
    t ^ 2 / 2 ≤ piecewisePowerOrliczGen 3 (t * 2) := by
  simp only [piecewisePowerOrliczGen_apply]
  split_ifs with hlt
  · nlinarith [sq_nonneg t]
  · have hge : 1 ≤ |t * 2| := not_lt.mp hlt
    have habs_cube : (t * 2) ^ 2 ≤ |t * 2| ^ (3 : ℝ) := by
      have h1 : |t * 2| ^ (2 : ℝ) ≤ |t * 2| ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
      rwa [Real.rpow_two, sq_abs] at h1
    linarith [sq_nonneg t]

private lemma rademacher_hasSubPhiMGF_piecewise_three :
    HasSubPhiMGF (piecewisePowerOrliczGen 3) ⊤ id 2 TauCeti.Probability.rademacherMeasure := by
  refine ⟨by norm_num, fun _ lam _ ↦ ?_⟩
  refine ⟨TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure lam, ?_⟩
  rw [TauCeti.Probability.mgf_id_rademacherMeasure]
  exact (Real.cosh_le_exp_half_sq lam).trans
    (Real.exp_le_exp.mpr (half_sq_le_piecewisePowerOrliczGen_three lam))

private lemma isSubPhiConvex_piecewisePowerOrliczGen_three :
    IsSubPhiConvex (piecewisePowerOrliczGen 3) ⊤ := by
  have hφ := isNOrliczFunction_piecewisePowerOrliczGen (by norm_num : (2 : ℝ) < 3)
  refine ⟨by simp, fun x _ ↦ hφ.even x, hφ.map_zero, hφ.1.continuousOn,
    by simpa only [subPhiDom_top] using hφ.2.2.1,
    by simpa only [subPhiPosDom_top] using hφ.2.2.2.1,
    ⟨1 / 3, 1 / 3, 1, by norm_num, by norm_num, by norm_num, fun x hx _ ↦ ?_⟩⟩
  simp only [piecewisePowerOrliczGen_apply, hx, ↓reduceIte]
  constructor <;> linarith

private lemma continuous_finset_sum' {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_sum_range' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf : ∀ k : ℕ, AEStronglyMeasurable (f k) μ) (M : ℕ) :
    AEStronglyMeasurable (fun x : α ↦ ∑ k ∈ Finset.range M, f k x) μ := by
  induction M with
  | zero => simp [aestronglyMeasurable_const]
  | succ m ih =>
    have hstep : (fun x : α ↦ ∑ k ∈ Finset.range (m + 1), f k x) =
        fun x : α ↦ (∑ k ∈ Finset.range m, f k x) + f m x :=
      funext fun x ↦ Finset.sum_range_succ _ m
    rw [hstep]; exact ih.add (hf m)

private lemma aestronglyMeasurable_tsum_of_summable' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) μ)
    (hf_sum : ∀ᵐ x ∂μ, Summable (fun k : ℕ ↦ f k x)) :
    AEStronglyMeasurable (fun x : α ↦ ∑' k : ℕ, f k x) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (aestronglyMeasurable_sum_range' hf_meas) ?_
  filter_upwards [hf_sum] with x hx; exact hx.hasSum.tendsto_sum_nat

private lemma integral_cos_int_mul_pi_zero {c : ℤ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos ((c : ℝ) * Real.pi * t) = 0 := by
  have hcpi : (c : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hc) Real.pi_ne_zero
  let F : ℝ → ℝ := fun t ↦ Real.sin ((c : ℝ) * Real.pi * t) / ((c : ℝ) * Real.pi)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos ((c : ℝ) * Real.pi * t)) t :=
    fun t _ ↦ by
      have hin : HasDerivAt (fun s : ℝ ↦ (c : ℝ) * Real.pi * s) ((c : ℝ) * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul ((c : ℝ) * Real.pi)
      simpa [F, mul_div_cancel_right₀ _ hcpi] using
        ((Real.hasDerivAt_sin _).comp t hin).div_const ((c : ℝ) * Real.pi)
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((c : ℝ) * Real.pi * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_int_mul_pi]

private def sinEig (k : ℕ) (t : ℝ) : ℝ := Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * t)
private def sinLam (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 1)
private def sinKer (t s : ℝ) : ℝ := ∑' k : ℕ, sinEig k t * sinEig k s / sinLam k

private lemma sinEig_continuous (k : ℕ) : Continuous (sinEig k) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

private lemma sinEig_abs_le (k : ℕ) (t : ℝ) : |sinEig k t| ≤ Real.sqrt 2 := by
  rw [sinEig, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

private lemma sinEig_sq_le (k : ℕ) (t : ℝ) : sinEig k t ^ 2 ≤ 2 := by
  have h : |sinEig k t| ^ 2 ≤ Real.sqrt 2 ^ 2 :=
    sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]; exact sinEig_abs_le k t)
  rwa [sq_abs, Real.sq_sqrt zero_le_two] at h

private lemma sinEig_diff_sq_le (k : ℕ) (t s : ℝ) : (sinEig k t - sinEig k s) ^ 2 ≤ 8 := by
  nlinarith [sq_nonneg (sinEig k t + sinEig k s), sinEig_sq_le k t, sinEig_sq_le k s]

private lemma sinEig_prod_le (k : ℕ) (t s : ℝ) :
    |sinEig k t * sinEig k s / sinLam k| ≤ (1 / 2 : ℝ) ^ k := by
  have hlam : 0 < sinLam k := by dsimp [sinLam]; positivity
  rw [abs_div, abs_of_pos hlam, abs_mul]
  have hm : |sinEig k t| * |sinEig k s| ≤ 2 :=
    (mul_le_mul (sinEig_abs_le k t) (sinEig_abs_le k s) (abs_nonneg _)
      (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
  calc |sinEig k t| * |sinEig k s| / sinLam k
      ≤ 2 / (2 : ℝ) ^ (k + 1) := div_le_div_of_nonneg_right hm hlam.le
    _ = (1 / 2 : ℝ) ^ k := by rw [pow_succ', one_div, inv_pow]; ring

private lemma sinEig_ortho (k m : ℕ) :
    ∫ t in (0 : ℝ)..1, sinEig k t * sinEig m t = if k = m then 1 else 0 := by
  have hprod : ∀ t : ℝ, sinEig k t * sinEig m t =
      Real.cos (((k : ℤ) - m : ℤ) * Real.pi * t) -
        Real.cos (((k : ℤ) + m + 2 : ℤ) * Real.pi * t) := fun t ↦ by
    have h1 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have htrig := Real.two_mul_sin_mul_sin
      (((k : ℝ) + 1) * Real.pi * t) (((m : ℝ) + 1) * Real.pi * t)
    calc sinEig k t * sinEig m t
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin (((k : ℝ) + 1) * Real.pi * t) *
              Real.sin (((m : ℝ) + 1) * Real.pi * t)) := by dsimp [sinEig]; ring
      _ = 2 * Real.sin (((k : ℝ) + 1) * Real.pi * t) *
            Real.sin (((m : ℝ) + 1) * Real.pi * t) := by rw [h1]; ring
      _ = Real.cos ((((k : ℝ) + 1) * Real.pi * t) - (((m : ℝ) + 1) * Real.pi * t)) -
            Real.cos ((((k : ℝ) + 1) * Real.pi * t) + (((m : ℝ) + 1) * Real.pi * t)) := htrig
      _ = Real.cos (((k : ℤ) - m : ℤ) * Real.pi * t) -
            Real.cos (((k : ℤ) + m + 2 : ℤ) * Real.pi * t) := by
          congr 2 <;> push_cast <;> ring
  simp_rw [hprod]
  have hi : ∀ c : ℤ, IntervalIntegrable (fun t : ℝ ↦ Real.cos ((c : ℝ) * Real.pi * t)) volume 0 1 :=
    fun _ ↦ (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hi _) (hi _),
    integral_cos_int_mul_pi_zero (by omega : (k : ℤ) + m + 2 ≠ 0), sub_zero]
  by_cases hkm : k = m
  · subst hkm; simp [intervalIntegral.integral_const]
  · rw [integral_cos_int_mul_pi_zero (by omega : (k : ℤ) - m ≠ 0)]
    simp only [hkm, ↓reduceIte]

private lemma summable_half_pow : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma sinKer_int_swap {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (t : ℝ) :
    ∫ s in (0 : ℝ)..1, sinKer t s * u s =
      ∑' k : ℕ, (sinEig k t / sinLam k) * ∫ s in (0 : ℝ)..1, sinEig k s * u s := by
  obtain ⟨M_u, hM_u⟩ := (isCompact_Icc.image_of_continuousOn hu_cont.abs).bddAbove
  let C_u : ℝ := max M_u 0
  have hu_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, |u s| ≤ C_u := fun s hs ↦
    (hM_u ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hsum_t : ∀ s : ℝ, sinKer t s * u s =
      ∑' k : ℕ, (sinEig k t * sinEig k s / sinLam k) * u s := fun s ↦ by
    have hsumm : Summable (fun k : ℕ ↦ sinEig k t * sinEig k s / sinLam k) :=
      Summable.of_norm_bounded summable_half_pow fun k ↦ by
        rw [Real.norm_eq_abs]; exact sinEig_prod_le k t s
    dsimp only [sinKer]; rw [← hsumm.tsum_mul_right]
  simp_rw [hsum_t]
  rw [intervalIntegral_tsum_of_uniform zero_lt_one
    (f := fun k s ↦ (sinEig k t * sinEig k s / sinLam k) * u s)
    (fun k ↦ (((sinEig_continuous k).continuousOn.const_mul _).div_const _).mul hu_cont)
    (summable_half_pow.mul_right C_u) fun k s hs ↦ by
      rw [abs_mul]; exact mul_le_mul (sinEig_prod_le k t s) (hu_le s hs) (abs_nonneg _)
        (by positivity)]
  refine tsum_congr fun k ↦ ?_
  rw [show (fun s : ℝ ↦ (sinEig k t * sinEig k s / sinLam k) * u s) =
      fun s ↦ (sinEig k t / sinLam k) * (sinEig k s * u s) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul]

private lemma sinKer_psd (u : ℝ → ℝ) (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1)) :
    0 ≤ ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, sinKer t s * u t * u s := by
  have hinner : ∀ t : ℝ, ∫ s in (0 : ℝ)..1, sinKer t s * u t * u s =
      ∑' k : ℕ, (sinEig k t * u t / sinLam k) * ∫ s in (0 : ℝ)..1, sinEig k s * u s := fun t ↦ by
    rw [show (fun s : ℝ ↦ sinKer t s * u t * u s) = fun s ↦ u t * (sinKer t s * u s) from
      funext fun _ ↦ by ring, intervalIntegral.integral_const_mul, sinKer_int_swap hu_cont t,
      ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  obtain ⟨M_u, hM_u⟩ := (isCompact_Icc.image_of_continuousOn hu_cont.abs).bddAbove
  let C_u : ℝ := max M_u 0
  have hu_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, |u s| ≤ C_u := fun s hs ↦
    (hM_u ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hint_le : ∀ k : ℕ, |∫ s in (0 : ℝ)..1, sinEig k s * u s| ≤ Real.sqrt 2 * C_u := fun k ↦ by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hi_mono := intervalIntegral.integral_mono_on zero_le_one
      ((ContinuousOn.mul (sinEig_continuous k).continuousOn hu_cont).abs.intervalIntegrable_of_Icc
        zero_le_one)
      (intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := Real.sqrt 2 * C_u))
      fun s hs ↦ by
        dsimp; rw [abs_mul]
        exact mul_le_mul (sinEig_abs_le k s) (hu_le s hs) (abs_nonneg _) (Real.sqrt_nonneg 2)
    simpa [intervalIntegral.integral_const] using hi_mono
  simp_rw [hinner]
  rw [intervalIntegral_tsum_of_uniform zero_lt_one
    (f := fun k t ↦ (sinEig k t * u t / sinLam k) * ∫ s in (0 : ℝ)..1, sinEig k s * u s)
    (fun k ↦ ((((sinEig_continuous k).continuousOn.mul hu_cont).div_const _).mul_const _))
    (summable_half_pow.mul_right (C_u ^ 2)) fun k t ht ↦ by
      have hlam : 0 < sinLam k := by dsimp [sinLam]; positivity
      rw [abs_mul, abs_div, abs_of_pos hlam, abs_mul]
      have hprod1 : |sinEig k t| * |u t| * |∫ s in (0 : ℝ)..1, sinEig k s * u s| ≤
          Real.sqrt 2 * C_u * (Real.sqrt 2 * C_u) :=
        mul_le_mul (mul_le_mul (sinEig_abs_le k t) (hu_le t ht) (abs_nonneg _)
          (Real.sqrt_nonneg 2)) (hint_le k) (abs_nonneg _) (by positivity)
      have hprod2 : Real.sqrt 2 * C_u * (Real.sqrt 2 * C_u) = 2 * C_u ^ 2 := by
        nlinarith [Real.mul_self_sqrt zero_le_two]
      calc |sinEig k t| * |u t| / sinLam k * |∫ s in (0 : ℝ)..1, sinEig k s * u s|
          = (|sinEig k t| * |u t| * |∫ s in (0 : ℝ)..1, sinEig k s * u s|) / (2 : ℝ) ^ (k + 1) := by
            dsimp [sinLam]; ring
        _ ≤ (2 * C_u ^ 2) / (2 : ℝ) ^ (k + 1) :=
            div_le_div_of_nonneg_right (hprod1.trans_eq hprod2) hlam.le
        _ = (1 / 2 : ℝ) ^ k * C_u ^ 2 := by rw [pow_succ', one_div, inv_pow]; ring]
  refine tsum_nonneg fun k ↦ ?_
  have hlam : 0 < sinLam k := by dsimp [sinLam]; positivity
  rw [show (fun t : ℝ ↦ (sinEig k t * u t / sinLam k) * ∫ s in (0 : ℝ)..1, sinEig k s * u s) =
      fun t ↦ ((∫ s in (0 : ℝ)..1, sinEig k s * u s) / sinLam k) * (sinEig k t * u t) from
      funext fun _ ↦ by ring, intervalIntegral.integral_const_mul,
    show ((∫ s in (0 : ℝ)..1, sinEig k s * u s) / sinLam k) *
      (∫ t in (0 : ℝ)..1, sinEig k t * u t) = (∫ s in (0 : ℝ)..1, sinEig k s * u s) ^ 2 / sinLam k
      by ring]
  exact div_nonneg (sq_nonneg _) hlam.le

private lemma sinEig_coeff_summable :
    Summable (fun k : ℕ ↦ Real.sqrt 2 / Real.sqrt (2 ^ (k + 1))) := by
  have hlt1 : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr two_pos), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have heq : (fun k : ℕ ↦ Real.sqrt 2 / Real.sqrt (2 ^ (k + 1))) =
      fun k ↦ Real.sqrt 2 * (1 / Real.sqrt 2) ^ (k + 1) := funext fun k ↦ by
    have hsq : Real.sqrt ((2 : ℝ) ^ (k + 1)) = Real.sqrt 2 ^ (k + 1) := by
      rw [show (2 : ℝ) ^ (k + 1) = (Real.sqrt 2 ^ 2) ^ (k + 1) by rw [Real.sq_sqrt zero_le_two],
        ← pow_mul, mul_comm 2 (k + 1), pow_mul, Real.sqrt_sq (by positivity)]
    rw [hsq, div_eq_mul_inv, one_div, inv_pow]
  rw [heq]
  exact ((summable_geometric_of_lt_one (by positivity) hlt1).comp_injective
    (add_left_injective 1)).mul_left _

private lemma sinEig_ae_summable {P : Measure (ℕ → ℝ)}
    (hae_rad : ∀ᵐ ω ∂P, ∀ k : ℕ, ω k = 1 ∨ ω k = -1) (t : ℝ) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ (sinEig k t / Real.sqrt (sinLam k)) * ω k) := by
  filter_upwards [hae_rad] with ω hω
  refine Summable.of_norm_bounded sinEig_coeff_summable fun k ↦ ?_
  have hlam : 0 < sinLam k := by dsimp [sinLam]; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hlam),
    show |ω k| = 1 by rcases hω k with h1 | h1 <;> rw [h1] <;> norm_num, mul_one]
  exact div_le_div_of_nonneg_right (sinEig_abs_le k t) (Real.sqrt_nonneg _)

private lemma sinEig_series_tauPhi_summable {P : Measure (ℕ → ℝ)} {τ : ℝ}
    (hτ_eq : ∀ k : ℕ, tauPhi (piecewisePowerOrliczGen 3) (fun ω : ℕ → ℝ ↦ ω k) P = τ) (t : ℝ) :
    Summable (fun k : ℕ ↦
      (tauPhi (piecewisePowerOrliczGen 3) (fun ω : ℕ → ℝ ↦ ω k) P) ^ 2 *
        sinEig k t ^ 2 / sinLam k) := by
  refine Summable.of_norm_bounded (summable_half_pow.mul_left (τ ^ 2)) fun k ↦ ?_
  have hlam : 0 < sinLam k := by dsimp [sinLam]; positivity
  rw [hτ_eq k, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg τ)
    (sq_nonneg _)) hlam.le)]
  calc τ ^ 2 * sinEig k t ^ 2 / sinLam k
      ≤ τ ^ 2 * 2 / (2 : ℝ) ^ (k + 1) := by dsimp [sinLam]; gcongr; exact sinEig_sq_le k t
    _ = τ ^ 2 * (1 / 2 : ℝ) ^ k := by rw [pow_succ', one_div, inv_pow]; ring

private abbrev radP : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

private abbrev radXi (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k

private abbrev radX (t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (sinEig k t / Real.sqrt (sinLam k)) * ω k

private lemma rademacher_sin_series_memSubPhi {τ : ℝ}
    (h_indep : iIndepFun radXi radP)
    (hξ_sub : ∀ k : ℕ, MemSubPhi (piecewisePowerOrliczGen 3) (radXi k) radP)
    (hτ_eq : ∀ k : ℕ, tauPhi (piecewisePowerOrliczGen 3) (radXi k) radP = τ)
    (hid_dist : ∀ k : ℕ,
      IdentDistrib (radXi k) id radP TauCeti.Probability.rademacherMeasure)
    (hae_rad : ∀ᵐ ω ∂radP, ∀ k : ℕ, ω k = 1 ∨ ω k = -1) (t : ℝ) :
    MemSubPhi (piecewisePowerOrliczGen 3) (radX t) radP := by
  have hlam_pos : ∀ k : ℕ, 0 < sinLam k := fun k ↦ by dsimp [sinLam]; positivity
  refine ⟨?_, lt_of_le_of_lt (subPhiENorm_tsum_le
      (b := fun k : ℕ ↦ sinEig k t / Real.sqrt (sinLam k))
      (isNOrliczFunction_piecewisePowerOrliczGen (by norm_num : (2 : ℝ) < 3)) zero_lt_two
      (isConvOrder_piecewisePowerOrliczGen_two (by norm_num : (2 : ℝ) < 3)) h_indep hξ_sub
      ((sinEig_series_tauPhi_summable hτ_eq t).congr fun k ↦ by
        rw [Real.rpow_two, Real.rpow_two, abs_div, div_pow, sq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (hlam_pos k)), Real.sq_sqrt (hlam_pos k).le]; ring)
      (by filter_upwards [sinEig_ae_summable hae_rad t] with ω hω
          simpa only [radX, radXi, mul_comm] using hω.hasSum.tendsto_sum_nat))
      ENNReal.ofReal_lt_top⟩
  let g : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ (sinEig k t / Real.sqrt (sinLam k)) * ω k
  have hlint : ∑' k : ℕ, ∫⁻ ω, ‖g k ω‖ₑ ∂radP ≠ ⊤ := by
    have hle : ∑' k : ℕ, ∫⁻ ω, ‖g k ω‖ₑ ∂radP ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.sqrt 2 / Real.sqrt (2 ^ (k + 1))) :=
      _root_.tsum_le_tsum fun k ↦ by
        refine (lintegral_mono_ae ?_).trans_eq (by
          rw [lintegral_const, measure_univ, mul_one])
        filter_upwards [hae_rad] with ω hω
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hlam_pos k)),
          show |ω k| = 1 by rcases hω k with h1 | h1 <;> rw [h1] <;> norm_num, mul_one]
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (sinEig_abs_le k t) (Real.sqrt_nonneg _))
    refine ne_of_lt (lt_of_le_of_lt hle ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) sinEig_coeff_summable]
    exact ENNReal.ofReal_lt_top
  have hint0 : ∀ k : ℕ, ∫ ω : ℕ → ℝ, ω k ∂radP = 0 := fun k ↦ by
    simpa using (hid_dist k).integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
  calc radP[radX t] = ∑' k : ℕ, ∫ ω, g k ω ∂radP :=
      integral_tsum (fun k ↦ ((hid_dist k).integrable_iff.mpr
        (TauCeti.Probability.integrable_rademacherMeasure id)).const_mul _
        |>.aestronglyMeasurable) hlint
    _ = 0 := by simp [g, integral_const_mul, hint0]

private lemma rademacher_kl_err_continuous
    (h_indep : iIndepFun radXi radP)
    (hξ_sub : ∀ k : ℕ, MemSubPhi (piecewisePowerOrliczGen 3) (radXi k) radP)
    (hτ_eq : ∀ k : ℕ, tauPhi (piecewisePowerOrliczGen 3) (radXi k) radP =
      tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure)
    (hid_dist : ∀ k : ℕ,
      IdentDistrib (radXi k) id radP TauCeti.Probability.rademacherMeasure)
    (hae_rad : ∀ᵐ ω ∂radP, ∀ k : ℕ, ω k = 1 ∨ ω k = -1) :
    Continuous (fun t : ℝ ↦ tauPhi (piecewisePowerOrliczGen 3)
      (fun ω ↦ radX t ω - karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1 t ω) radP) := by
  let φ := piecewisePowerOrliczGen 3
  let τ := tauPhi φ id TauCeti.Probability.rademacherMeasure
  let Y : ℝ → (ℕ → ℝ) → ℝ := fun t ω ↦
    radX t ω - karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1 t ω
  have hγ : (2 : ℝ) < 3 := by norm_num
  have hφ_ev : ∀ x ∈ subPhiDom ⊤, φ (-x) = φ x := fun x _ ↦
    (isNOrliczFunction_piecewisePowerOrliczGen hγ).even x
  have hlam_pos : ∀ k : ℕ, 0 < sinLam k := fun k ↦ by dsimp [sinLam]; positivity
  have hX_fin : ∀ t : ℝ, subPhiENorm φ ⊤ (radX t) radP < ⊤ := fun t ↦
    (rademacher_sin_series_memSubPhi h_indep hξ_sub hτ_eq hid_dist hae_rad t).2
  have hY_fin : ∀ t : ℝ, subPhiENorm φ ⊤ (Y t) radP < ⊤ := fun t ↦ by
    have hKL_eq : (fun ω : ℕ → ℝ ↦ karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1 t ω) =
        fun ω : ℕ → ℝ ↦ (sinEig 0 t / Real.sqrt 2) * ω 0 :=
      funext fun ω ↦ by simp [karhunenLoeveModel_apply, radXi]
    have hneg_fin : subPhiENorm φ ⊤
        (fun ω : ℕ → ℝ ↦ -karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1 t ω) radP < ⊤ := by
      change subPhiENorm φ ⊤ (-fun ω : ℕ → ℝ ↦
        karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1 t ω) radP < ⊤
      rw [subPhiENorm_neg hφ_ev, hKL_eq, subPhiENorm_const_mul hφ_ev (sinEig 0 t / Real.sqrt 2)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hξ_sub 0).2
    exact lt_of_le_of_lt (subPhiENorm_add_le isSubPhiConvex_piecewisePowerOrliczGen_three)
      (ENNReal.add_lt_top.mpr ⟨hX_fin t, hneg_fin⟩)
  have h_tri : ∀ t s : ℝ, |tauPhi φ (Y t) radP - tauPhi φ (Y s) radP| ≤
      tauPhi φ (fun ω ↦ Y t ω - Y s ω) radP := fun t s ↦ by
    have hle_side : ∀ u v : ℝ,
        tauPhi φ (Y u) radP ≤ tauPhi φ (fun ω ↦ Y u ω - Y v ω) radP + tauPhi φ (Y v) radP :=
      fun u v ↦ by
        have hneg : subPhiENorm φ ⊤ (fun ω ↦ -Y v ω) radP < ⊤ := by
          change subPhiENorm φ ⊤ (-Y v) radP < ⊤; rw [subPhiENorm_neg hφ_ev]; exact hY_fin v
        have hsub : subPhiENorm φ ⊤ (fun ω ↦ Y u ω - Y v ω) radP < ⊤ :=
          lt_of_le_of_lt (subPhiENorm_add_le isSubPhiConvex_piecewisePowerOrliczGen_three)
            (ENNReal.add_lt_top.mpr ⟨hY_fin u, hneg⟩)
        have he := subPhiENorm_add_le isSubPhiConvex_piecewisePowerOrliczGen_three
          (X := fun ω ↦ Y u ω - Y v ω) (Y := Y v) (μ := radP)
        rw [show (fun ω ↦ (Y u ω - Y v ω) + Y v ω) = Y u from funext fun ω ↦ by ring] at he
        simpa only [tauPhi_def, ENNReal.toReal_add hsub.ne (hY_fin v).ne] using
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub.ne, (hY_fin v).ne⟩) he
    have hsym : tauPhi φ (fun ω ↦ Y s ω - Y t ω) radP =
        tauPhi φ (fun ω ↦ Y t ω - Y s ω) radP := by
      rw [tauPhi_def, show (fun ω ↦ Y s ω - Y t ω) = -(fun ω ↦ Y t ω - Y s ω) from
        funext fun _ ↦ by dsimp only [Pi.neg_apply]; ring, subPhiENorm_neg hφ_ev, ← tauPhi_def]
    exact abs_sub_le_iff.mpr ⟨by linarith [hle_side t s], by linarith [hle_side s t, hsym]⟩
  have hY_diff_bound : ∀ t s : ℝ, (tauPhi φ (fun ω ↦ Y t ω - Y s ω) radP) ^ 2 ≤
      ∑' k : ℕ, τ ^ 2 * ((sinEig (k + 1) t - sinEig (k + 1) s) ^ 2 / sinLam (k + 1)) := by
    intro t s
    let ξ' : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω (k + 1)
    let c : ℕ → ℝ := fun k ↦ (sinEig (k + 1) t - sinEig (k + 1) s) / Real.sqrt (sinLam (k + 1))
    have hc_sum : Summable (fun k : ℕ ↦ (tauPhi φ (ξ' k) radP) ^ (2 : ℝ) * |c k| ^ (2 : ℝ)) := by
      refine Summable.of_norm_bounded (summable_half_pow.mul_left (2 * τ ^ 2)) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (tauPhi_nonneg _ _ _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)), Real.rpow_two, Real.rpow_two, hτ_eq (k + 1), sq_abs]
      dsimp only [c]; rw [div_pow, Real.sq_sqrt (hlam_pos (k + 1)).le]
      have hdiff_sq := sinEig_diff_sq_le (k + 1) t s
      calc τ ^ 2 * ((sinEig (k + 1) t - sinEig (k + 1) s) ^ 2 / sinLam (k + 1))
          ≤ τ ^ 2 * (8 / (2 : ℝ) ^ (k + 2)) := by dsimp [sinLam]; gcongr
        _ = 2 * τ ^ 2 * (1 / 2 : ℝ) ^ k := by rw [pow_succ', pow_succ', one_div, inv_pow]; ring
    have hdiff_ae : ∀ᵐ ω ∂radP,
        Tendsto (fun M ↦ ∑ k ∈ Finset.range M, ξ' k ω * c k) atTop (𝓝 (Y t ω - Y s ω)) := by
      filter_upwards [sinEig_ae_summable hae_rad t, sinEig_ae_summable hae_rad s] with ω hωt hωs
      have hY_eq : ∀ u : ℝ, Summable (fun k : ℕ ↦ (sinEig k u / Real.sqrt (sinLam k)) * ω k) →
          Y u ω = ∑' k : ℕ, (sinEig (k + 1) u / Real.sqrt (sinLam (k + 1))) * ω (k + 1) :=
        fun u hωu ↦ by
          simp only [Y, radX, karhunenLoeveModel_apply, Finset.range_one, Finset.sum_singleton,
            radXi]
          rw [show sinEig 0 u / Real.sqrt 2 * ω 0 = (sinEig 0 u / Real.sqrt (sinLam 0)) * ω 0 by
            dsimp [sinLam]; norm_num, ← hωu.sum_add_tsum_nat_add 1, Finset.range_one,
            Finset.sum_singleton]; ring
      rw [hY_eq t hωt, hY_eq s hωs]
      have hsum_t := (summable_nat_add_iff 1).mpr hωt
      have hsum_s := (summable_nat_add_iff 1).mpr hωs
      rw [show (fun k : ℕ ↦ ξ' k ω * c k) = fun k : ℕ ↦
          (sinEig (k + 1) t / Real.sqrt (sinLam (k + 1))) * ω (k + 1) -
            (sinEig (k + 1) s / Real.sqrt (sinLam (k + 1))) * ω (k + 1) from
          funext fun k ↦ by dsimp [ξ', c]; ring, ← hsum_t.tsum_sub hsum_s]
      exact (hsum_t.sub hsum_s).hasSum.tendsto_sum_nat
    have htau := tauPhi_tsum_rpow_le (isNOrliczFunction_piecewisePowerOrliczGen hγ) zero_lt_two
      (isConvOrder_piecewisePowerOrliczGen_two hγ)
      (h_indep.precomp (add_left_injective 1)) (fun k ↦ hξ_sub (k + 1)) hc_sum hdiff_ae
    simp only [Real.rpow_two] at htau
    refine htau.trans_eq (tsum_congr fun k ↦ ?_)
    dsimp only [ξ', c]; rw [hτ_eq (k + 1), sq_abs, div_pow, Real.sq_sqrt (hlam_pos (k + 1)).le]
  rw [Metric.continuous_iff]
  intro s ε hε
  let B_tail : ℕ → ℝ := fun k ↦ 2 * τ ^ 2 * (1 / 2 : ℝ) ^ k
  have hB_sum : Summable B_tail := summable_half_pow.mul_left (2 * τ ^ 2)
  have htail_tend : Tendsto (fun M : ℕ ↦ (∑' k : ℕ, B_tail k) - ∑ k ∈ Finset.range M, B_tail k)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, B_tail k)).sub hB_sum.hasSum.tendsto_sum_nat
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε ^ 2 / 2) (by positivity)
  have hM_bound : ∑' k : ℕ, B_tail (k + M) < ε ^ 2 / 2 := by
    have hdist := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (sub_nonneg.mpr (hB_sum.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity))] at hdist
    rwa [← hB_sum.sum_add_tsum_nat_add M, add_sub_cancel_left] at hdist
  let F_head : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range M, τ ^ 2 * ((sinEig (k + 1) t - sinEig (k + 1) s) ^ 2 / sinLam (k + 1))
  have hF_cont : Continuous F_head := continuous_finset_sum' fun k _ ↦
    continuous_const.mul ((((sinEig_continuous (k + 1)).sub continuous_const).pow 2).div_const _)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hF_cont s (ε ^ 2 / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun t hts ↦ ?_⟩
  have hhead_lt : F_head t < ε ^ 2 / 2 := by
    have hd := hδ t hts
    rwa [Real.dist_eq, show F_head s = 0 by simp [F_head], sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
        (hlam_pos _).le))] at hd
  have hterm_le : ∀ k : ℕ, τ ^ 2 * ((sinEig (k + 1) t - sinEig (k + 1) s) ^ 2 / sinLam (k + 1)) ≤
      B_tail k := fun k ↦ by
    have hdiff_sq := sinEig_diff_sq_le (k + 1) t s
    calc τ ^ 2 * ((sinEig (k + 1) t - sinEig (k + 1) s) ^ 2 / sinLam (k + 1))
        ≤ τ ^ 2 * (8 / (2 : ℝ) ^ (k + 2)) := by dsimp [sinLam]; gcongr
      _ = B_tail k := by dsimp [B_tail]; rw [pow_succ', pow_succ', one_div, inv_pow]; ring
  have hsum_full := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hlam_pos _).le)) hterm_le hB_sum
  have htail_le :
      ∑' k : ℕ, τ ^ 2 * ((sinEig (k + M + 1) t - sinEig (k + M + 1) s) ^ 2 / sinLam (k + M + 1)) ≤
        ∑' k : ℕ, B_tail (k + M) :=
    ((summable_nat_add_iff M).mpr hsum_full).tsum_le_tsum
      (fun k ↦ hterm_le (k + M)) ((summable_nat_add_iff M).mpr hB_sum)
  have hsq_lt : (tauPhi φ (fun ω ↦ Y t ω - Y s ω) radP) ^ 2 < ε ^ 2 :=
    calc (tauPhi φ (fun ω ↦ Y t ω - Y s ω) radP) ^ 2
        ≤ ∑' k : ℕ, τ ^ 2 * ((sinEig (k + 1) t - sinEig (k + 1) s) ^ 2 / sinLam (k + 1)) :=
          hY_diff_bound t s
      _ = F_head t + ∑' k : ℕ, τ ^ 2 *
            ((sinEig (k + M + 1) t - sinEig (k + M + 1) s) ^ 2 / sinLam (k + M + 1)) :=
          (hsum_full.sum_add_tsum_nat_add M).symm
      _ ≤ F_head t + ∑' k : ℕ, B_tail (k + M) := add_le_add le_rfl htail_le
      _ < ε ^ 2 / 2 + ε ^ 2 / 2 := add_lt_add hhead_lt hM_bound
      _ = ε ^ 2 := by ring
  rw [Real.dist_eq]
  refine (h_tri t s).trans_lt ?_
  rw [← Real.sqrt_sq hε.le, ← Real.sqrt_sq (tauPhi_nonneg _ _ _)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

private lemma rademacher_witness_cN_bounds {τ : ℝ} (hτ_nn : 0 ≤ τ) (hτ_le2 : τ ≤ 2) :
    τ ^ 2 / 2 ≤ 100 / ((3 / 2 : ℝ) * Real.log (2 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / (3 / 2)) ∧
      τ ^ 2 / 2 < 100 / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 3)) := by
  have hcN_le2 : τ ^ 2 / 2 ≤ 2 := by nlinarith [mul_self_le_mul_self hτ_nn hτ_le2]
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num]
    have hlog4_le : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hpow_le : ((3 / 2 : ℝ) * Real.log 4) ^ ((2 : ℝ) / (3 / 2)) ≤ 25 := by
      calc ((3 / 2 : ℝ) * Real.log 4) ^ ((2 : ℝ) / (3 / 2))
          ≤ (5 : ℝ) ^ ((2 : ℝ) / (3 / 2)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ (5 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 25 := by norm_num
    have hden_pos : 0 < ((3 / 2 : ℝ) * Real.log 4) ^ ((2 : ℝ) / (3 / 2)) :=
      Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) _
    calc τ ^ 2 / 2 ≤ 2 := hcN_le2
      _ ≤ 100 / 25 := by norm_num
      _ ≤ 100 / ((3 / 2 : ℝ) * Real.log 4) ^ ((2 : ℝ) / (3 / 2)) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hpow_le
  · have hpow_le : (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 3)) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) * (1 - 1 / 3) ≤ 2)).trans_eq (by norm_num)
    have hden_pos : 0 < (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 3)) := Real.rpow_pos_of_pos two_pos _
    calc τ ^ 2 / 2 ≤ 2 := hcN_le2
      _ < 100 / 4 := by norm_num
      _ ≤ 100 / (2 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 3)) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hpow_le

private lemma rademacher_sinKer_properties :
    ContinuousOn (Function.uncurry sinKer) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, sinKer t s = sinKer s t) ∧
    (∀ k : ℕ, IsFredholmEigenpair 1 sinKer (sinEig k) (sinLam k)) ∧
    (∀ u : ℝ → ℝ, ContinuousOn u (Set.Icc (0 : ℝ) 1) →
      (∀ k : ℕ, ∫ t in (0 : ℝ)..1, u t * sinEig k t = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..1, sinKer t s * u s = 0) := by
  have hlam_pos : ∀ k : ℕ, 0 < sinLam k := fun k ↦ by dsimp [sinLam]; positivity
  refine ⟨Continuous.continuousOn (continuous_tsum
      (fun k ↦ (((sinEig_continuous k).comp continuous_fst).mul
        ((sinEig_continuous k).comp continuous_snd)).div_const _)
      summable_half_pow fun k p ↦ by rw [Real.norm_eq_abs]; exact sinEig_prod_le k p.1 p.2),
    fun _ _ _ _ ↦ tsum_congr fun k ↦ by ring,
    fun k ↦ ⟨hlam_pos k, fun t _ ↦ by
      rw [sinKer_int_swap (sinEig_continuous k).continuousOn t]
      simp_rw [fun m : ℕ ↦ show (sinEig m t / sinLam m) *
          ∫ s in (0 : ℝ)..1, sinEig m s * sinEig k s =
          if m = k then sinEig k t / sinLam k else 0 by
        rw [sinEig_ortho m k]; split_ifs with hmk <;> simp [hmk]]
      rw [tsum_ite_eq k (fun _ ↦ sinEig k t / sinLam k)]
      exact (mul_div_cancel₀ (sinEig k t) (hlam_pos k).ne').symm⟩,
    fun u hu_cont hu_ortho t _ ↦ by
      rw [sinKer_int_swap hu_cont t]
      have hzero : ∀ k : ℕ, (sinEig k t / sinLam k) * ∫ s in (0 : ℝ)..1, sinEig k s * u s = 0 :=
        fun k ↦ by rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, hu_ortho k, mul_zero]
      simp [hzero]⟩

private lemma rademacher_witness_hX_meas
    (hae_rad : ∀ᵐ ω ∂radP, ∀ k : ℕ, radXi k ω = 1 ∨ radXi k ω = -1) :
    AEStronglyMeasurable (Function.uncurry radX)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod radP) := by
  refine aestronglyMeasurable_tsum_of_summable' (fun k ↦
    ((((sinEig_continuous k).div_const _).measurable.comp measurable_fst).mul
      ((measurable_pi_apply k).comp measurable_snd)).aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_rad] with p hp
  refine Summable.of_norm_bounded sinEig_coeff_summable fun k ↦ ?_
  have hsq : |Real.sqrt (2 ^ (k + 1))| = Real.sqrt (2 ^ (k + 1)) :=
    abs_of_pos (Real.sqrt_pos.mpr (by positivity))
  have hp_abs : |p.2 k| = 1 := by
    have hk := hp k; dsimp only [radXi] at hk; rcases hk with h1 | h1 <;> rw [h1] <;> norm_num
  dsimp only [sinLam]; rw [Real.norm_eq_abs, abs_mul, abs_div, hsq, hp_abs, mul_one]
  exact div_le_div_of_nonneg_right (sinEig_abs_le k p.1) (Real.sqrt_nonneg _)

private lemma rademacher_witness_thm9
    {τ : ℝ} (hτ_le2 : τ ≤ 2) (h_indep : iIndepFun radXi radP)
    (hξ_meas : ∀ k : ℕ, AEMeasurable (radXi k) radP)
    (hξ_sub : ∀ k : ℕ, MemSubPhi (piecewisePowerOrliczGen 3) (radXi k) radP)
    (hτ_eq : ∀ k : ℕ, tauPhi (piecewisePowerOrliczGen 3) (radXi k) radP = τ)
    (hX_meas : AEStronglyMeasurable (Function.uncurry radX)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod radP))
    (hX_sub : ∀ t : ℝ, MemSubPhi (piecewisePowerOrliczGen 3) (radX t) radP)
    (hX_series : ∀ t : ℝ, ∀ᵐ ω ∂radP,
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, (sinEig k t / Real.sqrt (sinLam k)) * radXi k ω)
        atTop (𝓝 (radX t ω)))
    (h_err_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ tauPhi (piecewisePowerOrliczGen 3)
        (fun ω ↦ radX t ω - karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1 t ω) radP)
      (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ApproxInLp 1 radX (karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1) 2 (1 / 2)
      ((100 : ℝ) ^ ((1 : ℝ) / 2)) radP := by
  let φ := piecewisePowerOrliczGen 3
  let lamHat : ℕ → ℝ := fun _ ↦ 2
  let delta : ℕ → ℝ → ℝ := fun k t ↦ |sinEig k t - sinEig k t|
  let eta : ℕ → ℝ := fun k ↦ |sinLam k - lamHat k|
  have hlam_pos : ∀ k : ℕ, 0 < sinLam k := fun k ↦ by dsimp [sinLam]; positivity
  have hlamHat_pos : ∀ k : ℕ, k < 1 → 0 < lamHat k := fun _ _ ↦ by dsimp [lamHat]; norm_num
  have heta0 : eta 0 = 0 := by dsimp [eta, sinLam, lamHat]; norm_num
  have heta_lt : ∀ k : ℕ, k < 1 → eta k < lamHat k := fun k hk ↦ by
    interval_cases k; rw [heta0]; dsimp [lamHat]; norm_num
  have hdelta_eq0 : ∀ k : ℕ, ∀ t : ℝ, delta k t = 0 := fun k t ↦ by simp [delta]
  have ha_cont : ∀ k : ℕ, ContinuousOn (sinEig k) (Set.Icc (0 : ℝ) 1) :=
    fun k ↦ (sinEig_continuous k).continuousOn
  have hgeom_one : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hgeom_two : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 := by
    simp_rw [fun k : ℕ ↦ show (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) by ring]
    rw [tsum_mul_left, hgeom_one]; norm_num
  have htail_bound : ∀ (k : ℕ) (t : ℝ),
      ‖τ ^ 2 * sinEig (k + 1) t ^ 2 / sinLam (k + 1)‖ ≤ τ ^ 2 * (1 / 2 : ℝ) ^ k := fun k t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hlam_pos _).le)]
    have h2 : (2 : ℝ) / (2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k := by
      have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
      rw [pow_succ', pow_succ', one_div, inv_pow]; field_simp; norm_num
    calc τ ^ 2 * sinEig (k + 1) t ^ 2 / sinLam (k + 1)
        ≤ τ ^ 2 * 2 / (2 : ℝ) ^ (k + 2) := by dsimp [sinLam]; gcongr; exact sinEig_sq_le (k + 1) t
      _ = τ ^ 2 * (2 / (2 : ℝ) ^ (k + 2)) := by ring
      _ ≤ τ ^ 2 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)
  let g9 : ℝ → ℝ := fun t ↦
    (2 * ∑ k ∈ Finset.range 1, (tauPhi φ (radXi k) radP) ^ 2 * (delta k t ^ 2 / (lamHat k - eta k) +
        sinEig k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
          (lamHat k * (lamHat k - eta k))) +
      ∑' k : ℕ, (tauPhi φ (radXi (k + 1)) radP) ^ 2 * sinEig (k + 1) t ^ 2 / sinLam (k + 1)) ^
      ((2 : ℝ) / 2)
  have hg9_eq : ∀ t : ℝ, g9 t = ∑' k : ℕ, τ ^ 2 * sinEig (k + 1) t ^ 2 / sinLam (k + 1) :=
    fun t ↦ by
      dsimp only [g9, lamHat]
      rw [Finset.sum_range_one, hdelta_eq0 0 t, heta0]
      simp only [sub_zero, sub_self, zero_pow two_ne_zero, zero_div, mul_zero, add_zero,
        zero_add, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
      exact tsum_congr fun k ↦ by rw [hτ_eq (k + 1)]
  have hg9_int : Integrable g9 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [show g9 = fun t ↦ ∑' k : ℕ, τ ^ 2 * sinEig (k + 1) t ^ 2 / sinLam (k + 1) from
      funext hg9_eq]
    exact (continuous_tsum
      (fun k ↦ (continuous_const.mul ((sinEig_continuous (k + 1)).pow 2)).div_const _)
      (summable_half_pow.mul_left (τ ^ 2)) htail_bound).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hcN_eq9 : τ ^ 2 / 2 = ∫ t in (0 : ℝ)..1, g9 t := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hg9_eq t,
      intervalIntegral_tsum_of_uniform zero_lt_one
        (f := fun k t ↦ τ ^ 2 * sinEig (k + 1) t ^ 2 / sinLam (k + 1))
        (fun k ↦ ((ha_cont (k + 1)).pow 2).const_mul _ |>.div_const _)
        (summable_half_pow.mul_left (τ ^ 2)) fun k t _ ↦ by
          simpa only [Real.norm_eq_abs] using htail_bound k t]
    simp_rw [fun k : ℕ ↦ show ∫ t in (0 : ℝ)..1, τ ^ 2 * sinEig (k + 1) t ^ 2 / sinLam (k + 1) =
        τ ^ 2 * (1 / 2 : ℝ) ^ (k + 2) by
      rw [show (fun t ↦ τ ^ 2 * sinEig (k + 1) t ^ 2 / sinLam (k + 1)) =
          fun t ↦ (τ ^ 2 / sinLam (k + 1)) * (sinEig (k + 1) t * sinEig (k + 1) t) from
          funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul, sinEig_ortho (k + 1) (k + 1)]
      simp only [↓reduceIte, mul_one, sinLam]; rw [div_eq_mul_inv, ← inv_pow, ← one_div],
      tsum_mul_left, hgeom_two]
    ring
  obtain ⟨hcN_le1, hcN_lt2⟩ := rademacher_witness_cN_bounds (hτ_eq 0 ▸ tauPhi_nonneg _ _ _) hτ_le2
  obtain ⟨_, _, ha_eigen, _⟩ := rademacher_sinKer_properties
  exact theorem_9_karhunen_loeve_piecewise
    (a := sinEig) (aHat := sinEig) (lam := sinLam) (lamHat := lamHat) (eta := eta) (delta := delta)
    (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h_indep hξ_meas hξ_sub ha_eigen hlamHat_pos (fun _ _ ↦ rfl) (fun _ ↦ rfl) heta_lt
    (fun k ↦ ((ha_cont k).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun k ↦ ((ha_cont k).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    hX_meas hX_sub (sinEig_series_tauPhi_summable hτ_eq) hX_series h_err_meas hg9_int hcN_eq9
    hcN_le1 hcN_lt2

private lemma rademacher_sinKer_diag_int :
    ∫ t in (0 : ℝ)..1, sinKer t t = 1 := by
  have ha_cont : ∀ k : ℕ, ContinuousOn (sinEig k) (Set.Icc (0 : ℝ) 1) :=
    fun k ↦ (sinEig_continuous k).continuousOn
  have hgeom_one : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hker : (fun t : ℝ ↦ sinKer t t) = fun t ↦ ∑' k : ℕ, sinEig k t * sinEig k t / sinLam k := rfl
  rw [hker, intervalIntegral_tsum_of_uniform zero_lt_one
    (f := fun k t ↦ sinEig k t * sinEig k t / sinLam k)
    (fun k ↦ (((ha_cont k).mul (ha_cont k)).div_const _))
    summable_half_pow (fun k t _ ↦ sinEig_prod_le k t t)]
  have hterm : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, sinEig k t * sinEig k t / sinLam k =
      (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [show (fun t ↦ sinEig k t * sinEig k t / sinLam k) =
        fun t ↦ (1 / sinLam k) * (sinEig k t * sinEig k t) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, sinEig_ortho k k]
    simp only [↓reduceIte, mul_one, sinLam, one_div, inv_pow]
  rw [tsum_congr hterm, hgeom_one]

private lemma rademacher_witness_g10_int_eq (τ : ℝ) :
    let lamHat : ℕ → ℝ := fun _ ↦ 2
    let delta : ℕ → ℝ → ℝ := fun k t ↦ |sinEig k t - sinEig k t|
    let eta : ℕ → ℝ := fun k ↦ |sinLam k - lamHat k|
    let g10 : ℝ → ℝ := fun t ↦
      ((sinKer t t - ∑ k ∈ Finset.range 1, (sinEig k t - delta k t) ^ 2 / (lamHat k + eta k)) +
        2 * ∑ k ∈ Finset.range 1, (delta k t ^ 2 / (lamHat k - eta k) +
          sinEig k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
            (lamHat k * (lamHat k - eta k)))) ^ ((2 : ℝ) / 2)
    Integrable g10 (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      τ ^ 2 / 2 = τ ^ 2 * ∫ t in (0 : ℝ)..1, g10 t := by
  intro lamHat delta eta g10
  have heta0 : eta 0 = 0 := by dsimp [eta, sinLam, lamHat]; norm_num
  have hdelta_eq0 : ∀ k : ℕ, ∀ t : ℝ, delta k t = 0 := fun k t ↦ by
    simp only [delta, sub_self, abs_zero]
  have ha_cont : ∀ k : ℕ, ContinuousOn (sinEig k) (Set.Icc (0 : ℝ) 1) :=
    fun k ↦ (sinEig_continuous k).continuousOn
  have hB_cont := rademacher_sinKer_properties.1
  have hg10_eq : ∀ t : ℝ, g10 t = sinKer t t - sinEig 0 t ^ 2 / 2 := fun t ↦ by
    dsimp only [g10, lamHat]
    rw [Finset.sum_range_one, Finset.sum_range_one, hdelta_eq0 0 t, heta0]
    simp only [sub_zero, add_zero, sub_self, zero_pow two_ne_zero, zero_div, mul_zero,
      div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  have hB_diag_cont : ContinuousOn (fun t : ℝ ↦ sinKer t t) (Set.Icc (0 : ℝ) 1) :=
    hB_cont.comp (f := fun t : ℝ ↦ (t, t))
      (continuous_id.prodMk continuous_id).continuousOn fun t ht ↦ ⟨ht, ht⟩
  have ha0_sq_cont : ContinuousOn (fun t : ℝ ↦ sinEig 0 t ^ 2 / 2) (Set.Icc (0 : ℝ) 1) :=
    ((ha_cont 0).pow 2).div_const 2
  refine ⟨?_, ?_⟩
  · rw [show g10 = fun t : ℝ ↦ sinKer t t - sinEig 0 t ^ 2 / 2 from funext hg10_eq]
    exact (hB_diag_cont.sub ha0_sq_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · have ha0_int : ∫ t in (0 : ℝ)..1, sinEig 0 t ^ 2 / 2 = 1 / 2 := by
      rw [show (fun t ↦ sinEig 0 t ^ 2 / 2) =
          fun t ↦ (1 / 2 : ℝ) * (sinEig 0 t * sinEig 0 t) from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul, sinEig_ortho 0 0]
      norm_num
    rw [intervalIntegral.integral_congr fun t _ ↦ hg10_eq t, intervalIntegral.integral_sub
      (hB_diag_cont.intervalIntegrable_of_Icc zero_le_one)
      (ha0_sq_cont.intervalIntegrable_of_Icc zero_le_one),
      rademacher_sinKer_diag_int, ha0_int]
    ring

private lemma rademacher_witness_thm10
    {τ : ℝ} (hτ_le2 : τ ≤ 2) (h_indep : iIndepFun radXi radP)
    (hξ_meas : ∀ k : ℕ, AEMeasurable (radXi k) radP)
    (hξ_sub : ∀ k : ℕ, MemSubPhi (piecewisePowerOrliczGen 3) (radXi k) radP)
    (hτ_eq : ∀ k : ℕ, tauPhi (piecewisePowerOrliczGen 3) (radXi k) radP = τ)
    (hX_meas : AEStronglyMeasurable (Function.uncurry radX)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod radP))
    (hX_sub : ∀ t : ℝ, MemSubPhi (piecewisePowerOrliczGen 3) (radX t) radP)
    (hX_series : ∀ t : ℝ, ∀ᵐ ω ∂radP,
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, (sinEig k t / Real.sqrt (sinLam k)) * radXi k ω)
        atTop (𝓝 (radX t ω)))
    (h_err_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ tauPhi (piecewisePowerOrliczGen 3)
        (fun ω ↦ radX t ω - karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1 t ω) radP)
      (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ApproxInLp 1 radX (karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1) 2 (1 / 2)
      ((100 : ℝ) ^ ((1 : ℝ) / 2)) radP := by
  let lamHat : ℕ → ℝ := fun _ ↦ 2
  let delta : ℕ → ℝ → ℝ := fun k t ↦ |sinEig k t - sinEig k t|
  let eta : ℕ → ℝ := fun k ↦ |sinLam k - lamHat k|
  have hlamHat_pos : ∀ k : ℕ, k < 1 → 0 < lamHat k := fun _ _ ↦ by dsimp [lamHat]; norm_num
  have heta_lt : ∀ k : ℕ, k < 1 → eta k < lamHat k := fun k hk ↦ by
    interval_cases k; dsimp [eta, sinLam, lamHat]; norm_num
  have ha_cont : ∀ k : ℕ, ContinuousOn (sinEig k) (Set.Icc (0 : ℝ) 1) :=
    fun k ↦ (sinEig_continuous k).continuousOn
  obtain ⟨hB_cont, hB_symm, ha_eigen, ha_complete⟩ := rademacher_sinKer_properties
  obtain ⟨hg10_int, hcN_eq10⟩ := rademacher_witness_g10_int_eq τ
  obtain ⟨hcN_le1, hcN_lt2⟩ := rademacher_witness_cN_bounds (hτ_eq 0 ▸ tauPhi_nonneg _ _ _) hτ_le2
  exact theorem_10_karhunen_loeve_mercer
    (B := sinKer) (a := sinEig) (aHat := sinEig) (lam := sinLam) (lamHat := lamHat)
    (eta := eta) (delta := delta)
    (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h_indep hξ_meas hξ_sub hτ_eq hB_cont hB_symm sinKer_psd ha_eigen ha_cont sinEig_ortho
    ha_complete hlamHat_pos (fun _ _ ↦ rfl) (fun _ ↦ rfl) heta_lt
    (fun k hk t ht ↦ by
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
      dsimp [sinEig]; simp only [Nat.cast_zero, zero_add, one_mul]
      exact mul_nonneg (Real.sqrt_nonneg 2)
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
          (mul_le_of_le_one_right Real.pi_pos.le ht.2)))
    (fun k ↦ ((ha_cont k).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    hX_meas (fun t _ ↦ hX_sub t) (fun t _ ↦ hX_series t) h_err_meas
    hg10_int (by simpa only [Real.rpow_two] using hcN_eq10) hcN_le1 hcN_lt2

/-- **Non-vacuity witness for Theorems 9 and 10** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`,
lines 369–440): on `Ω = ℕ → ℝ` equipped with the infinite Rademacher product measure
`P = Measure.infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure)`, for `T = 1`, `p = 2`,
`γ = 3`, `N = 1`, `λ_k = 2^{k + 1}`, `\hat{λ}_0 = 2`, orthonormal sine eigenfunctions
`a_k(t) = \hat{a}_k(t) = √2 sin((k + 1) π t)` on `[0, 1]`, Mercer covariance kernel
`B(t, s) = ∑' k, a_k(t) a_k(s) / λ_k`, and `X(t, ω) = ∑' k, (a_k(t) / √(2^{k + 1})) ω_k`, all
hypotheses of `theorem_9_karhunen_loeve_piecewise` and `theorem_10_karhunen_loeve_mercer` hold
jointly for `α = 1 / 2` and `δ = 100`. Established under standard Lean axioms. -/
theorem karhunenLoeve_nonvacuity_witness :
    ApproxInLp 1
      (fun t (ω : ℕ → ℝ) ↦
        ∑' k : ℕ, ((Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * t)) /
          Real.sqrt (2 ^ (k + 1))) * ω k)
      (karhunenLoeveModel (fun k (ω : ℕ → ℝ) ↦ ω k)
        (fun k t ↦ Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * t)) (fun _ ↦ 2) 1)
      2 (1 / 2) ((100 : ℝ) ^ ((1 : ℝ) / 2))
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) := by
  let μ := TauCeti.Probability.rademacherMeasure
  let φ := piecewisePowerOrliczGen 3
  let τ := tauPhi φ id μ
  have h_indep : iIndepFun radXi radP :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hξ_meas : ∀ k : ℕ, AEMeasurable (radXi k) radP := fun k ↦
    (measurable_pi_apply k).aemeasurable
  have hmp : ∀ k : ℕ, MeasurePreserving (radXi k) radP μ := fun k ↦
    measurePreserving_eval_infinitePi _ k
  have hid_dist : ∀ k : ℕ, IdentDistrib (radXi k) id radP μ := fun k ↦
    ⟨hξ_meas k, measurable_id.aemeasurable, by rw [(hmp k).map_eq, Measure.map_id]⟩
  have hsub_id : subPhiENorm φ ⊤ id μ < ⊤ := lt_of_le_of_lt
    (subPhiENorm_le_of_hasSubPhiMGF (τ := 2) rademacher_hasSubPhiMGF_piecewise_three)
    ENNReal.coe_lt_top
  have hτ_le2 : τ ≤ 2 := by
    rw [show τ = (subPhiENorm φ ⊤ id μ).toReal from tauPhi_def _ _ _]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top (subPhiENorm_le_of_hasSubPhiMGF
      (τ := 2) rademacher_hasSubPhiMGF_piecewise_three)).trans_eq (by norm_num)
  have hτ_eq : ∀ k : ℕ, tauPhi φ (radXi k) radP = τ := fun k ↦ by
    simp only [τ, tauPhi_def, subPhiENorm_congr_identDistrib (hid_dist k)]
  have hξ_sub : ∀ k : ℕ, MemSubPhi φ (radXi k) radP := fun k ↦
    ⟨by rw [(hid_dist k).integral_eq]; exact TauCeti.Probability.integral_id_rademacherMeasure,
     by rw [subPhiENorm_congr_identDistrib (hid_dist k)]; exact hsub_id⟩
  have hae_rad : ∀ᵐ ω ∂radP, ∀ k : ℕ, radXi k ω = 1 ∨ radXi k ω = -1 := ae_all_iff.mpr fun k ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp k).map_eq
  have hX_meas : AEStronglyMeasurable (Function.uncurry radX)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod radP) :=
    rademacher_witness_hX_meas hae_rad
  have hX_series : ∀ t : ℝ, ∀ᵐ ω ∂radP,
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, (sinEig k t / Real.sqrt (sinLam k)) * radXi k ω)
        atTop (𝓝 (radX t ω)) := fun t ↦ by
    filter_upwards [sinEig_ae_summable hae_rad t] with ω hω
    simpa only [radX, sinEig, sinLam, radXi, mul_comm] using hω.hasSum.tendsto_sum_nat
  have hX_sub : ∀ t : ℝ, MemSubPhi φ (radX t) radP := fun t ↦
    rademacher_sin_series_memSubPhi h_indep hξ_sub hτ_eq hid_dist hae_rad t
  have h_err_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ tauPhi φ (fun ω ↦ radX t ω - karhunenLoeveModel radXi sinEig (fun _ ↦ 2) 1 t ω)
        radP)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (rademacher_kl_err_continuous h_indep hξ_sub hτ_eq hid_dist hae_rad).aestronglyMeasurable
  have _h9 := rademacher_witness_thm9 hτ_le2 h_indep hξ_meas hξ_sub hτ_eq hX_meas hX_sub
    hX_series h_err_meas
  exact rademacher_witness_thm10 hτ_le2 h_indep hξ_meas hξ_sub hτ_eq hX_meas hX_sub
    hX_series h_err_meas

end NonVacuity

end Papers.arxiv_2505_02302
