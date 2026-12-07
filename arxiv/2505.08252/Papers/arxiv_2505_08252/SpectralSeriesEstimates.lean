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

public import Papers.arxiv_2505_08252.FractionalEnergyEstimate

import Papers.arxiv_2505_08252.HilbertOperatorCalculus
import Papers.arxiv_2505_08252.MittagLefflerEstimates
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Spectral Mittag-Leffler Series and Duhamel Tail Estimates

Develops uniform Mittag-Leffler decay bounds, `ℓ²` tail-summation utilities, and uniform
Duhamel integral `ℓ²`-tail estimates for eigenfunction expansions on `[0, T]`.

## Main declarations

* `Papers.arxiv_2505_08252.mlNegConst`,
  `Papers.arxiv_2505_08252.mlNegConst_pos`,
  `Papers.arxiv_2505_08252.mlNegConst_spec`,
  `Papers.arxiv_2505_08252.norm_mittagLeffler_neg_mul_rpow_le`,
  `Papers.arxiv_2505_08252.norm_lam_rpow_mul_mittagLeffler_neg_le`: uniform negative-axis
  Mittag-Leffler decay bounds from Lemma 2.1.
* `Papers.arxiv_2505_08252.tsum_tail_mono`,
  `Papers.arxiv_2505_08252.tendsto_tsum_tail_zero`,
  `Papers.arxiv_2505_08252.tsum_norm_sq_add_add_le`,
  `Papers.arxiv_2505_08252.tsum_norm_sq_add_le`,
  `Papers.arxiv_2505_08252.inner_eq_of_summable_norm_sq`: `ℓ²`-tail and Hilbert-basis coefficient
  utilities.
* `Papers.arxiv_2505_08252.tsum_norm_rpow_mittagLeffler_integral_tail_le`,
  `Papers.arxiv_2505_08252.exists_tsum_norm_rpow_mittagLeffler_integral_tail_lt`,
  `Papers.arxiv_2505_08252.tsum_norm_mul_duhamel_integral_tail_le`,
  `Papers.arxiv_2505_08252.exists_tsum_norm_mul_duhamel_integral_tail_lt`: uniform Duhamel
  integral `ℓ²`-tail estimates for `u(t)`, `A u(t)`, and `D_t^α u(t)` (Eq. (3.4),
  Eq. (3.7)).

## Source correspondence

* `main.tex`: Section 2 (Lemma 2.1, Lemma 2.6),
  Section 3 (Eq. (3.4), Eq. (3.6), Eq. (3.7)).
-/

public section

namespace Papers.arxiv_2505_08252

noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Interval _root_.LinearPMap NNReal _root_.Real lp

section SpectralSeries

/-- Positive constant $C_{\alpha, \mu} > 0$ from Lemma 2.1 satisfying
$\|E_{\alpha, \mu}(-x)\| \le C / (1 + x)$ for all $x \ge 0$. -/
def mlNegConst {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ℝ) : ℝ :=
  Classical.choose (Complex.exists_norm_mittagLeffler_neg_le hα (μ : ℂ))

theorem mlNegConst_pos {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ℝ) :
    0 < mlNegConst hα μ :=
  (Classical.choose_spec (Complex.exists_norm_mittagLeffler_neg_le hα (μ : ℂ))).1

theorem mlNegConst_spec {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-(x : ℂ))‖ ≤ mlNegConst hα μ / (1 + x) :=
  (Classical.choose_spec (Complex.exists_norm_mittagLeffler_neg_le hα (μ : ℂ))).2 hx

theorem norm_mittagLeffler_neg_mul_rpow_le {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ℝ)
    {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ‖Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * t ^ α : ℝ) : ℂ))‖ ≤ mlNegConst hα μ := by
  have hx : 0 ≤ lam * t ^ α := mul_nonneg hlam (Real.rpow_nonneg ht _)
  calc ‖Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * t ^ α : ℝ) : ℂ))‖
      ≤ mlNegConst hα μ / (1 + lam * t ^ α) := mlNegConst_spec hα μ hx
    _ ≤ mlNegConst hα μ / 1 :=
        div_le_div_of_nonneg_left (mlNegConst_pos hα μ).le zero_lt_one (by linarith)
    _ = mlNegConst hα μ := div_one _

theorem norm_lam_rpow_mul_mittagLeffler_neg_le {α : ℝ} (hα : α ∈ Ioo 0 1) (μ : ℝ)
    {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    lam * t ^ α * ‖Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * t ^ α : ℝ) : ℂ))‖ ≤
      mlNegConst hα μ := by
  have hx : 0 ≤ lam * t ^ α := mul_nonneg hlam (Real.rpow_nonneg ht _)
  calc lam * t ^ α * ‖Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * t ^ α : ℝ) : ℂ))‖
      ≤ (lam * t ^ α) * (mlNegConst hα μ / (1 + lam * t ^ α)) :=
        mul_le_mul_of_nonneg_left (mlNegConst_spec hα μ hx) hx
    _ = mlNegConst hα μ * (lam * t ^ α / (1 + lam * t ^ α)) := by ring
    _ ≤ mlNegConst hα μ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (mlNegConst_pos hα μ).le
        rw [div_le_one (by linarith)]
        linarith
    _ = mlNegConst hα μ := mul_one _

theorem tsum_tail_mono {g : ℕ → ℝ} (hg : Summable g) (hnn : ∀ k, 0 ≤ g k)
    {M₀ N : ℕ} (hMN : M₀ ≤ N) :
    ∑' k : ℕ, g (k + N) ≤ ∑' k : ℕ, g (k + M₀) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hMN
  have hsp := ((summable_nat_add_iff M₀).2 hg).sum_add_tsum_nat_add m
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, g (k + M₀) := Finset.sum_nonneg fun _ _ ↦ hnn _
  have hcg : ∑' k : ℕ, g (k + (m + M₀)) = ∑' k : ℕ, g (k + m + M₀) :=
    tsum_congr fun k ↦ by ring_nf
  linarith

theorem tendsto_tsum_tail_zero {g : ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, g (k + N)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, g k) - ∑ k ∈ Finset.range N, g k) atTop (𝓝 0) := by
    rw [← sub_self (∑' k : ℕ, g k)]
    exact (tendsto_const_nhds (x := ∑' k : ℕ, g k)).sub hg.hasSum.tendsto_sum_nat
  refine h1.congr fun N ↦ ?_
  have hsp := hg.sum_add_tsum_nat_add N; linarith

theorem tsum_norm_sq_add_add_le {a b c : ℕ → ℂ}
    (ha : Summable fun k ↦ ‖a k‖ ^ 2) (hb : Summable fun k ↦ ‖b k‖ ^ 2)
    (hc : Summable fun k ↦ ‖c k‖ ^ 2) :
    Summable (fun k ↦ ‖a k + b k + c k‖ ^ 2) ∧
      ∑' k : ℕ, ‖a k + b k + c k‖ ^ 2 ≤
        3 * ∑' k : ℕ, ‖a k‖ ^ 2 + 3 * ∑' k : ℕ, ‖b k‖ ^ 2 + 3 * ∑' k : ℕ, ‖c k‖ ^ 2 := by
  have hpt : ∀ k : ℕ, ‖a k + b k + c k‖ ^ 2 ≤ 3 * ‖a k‖ ^ 2 + 3 * ‖b k‖ ^ 2 + 3 * ‖c k‖ ^ 2 := by
    intro k
    have htri : ‖a k + b k + c k‖ ≤ ‖a k‖ + ‖b k‖ + ‖c k‖ :=
      (norm_add_le (a k + b k) (c k)).trans (add_le_add_left (norm_add_le (a k) (b k)) ‖c k‖)
    have hsq3 : (‖a k‖ + ‖b k‖ + ‖c k‖) ^ 2 ≤ 3 * ‖a k‖ ^ 2 + 3 * ‖b k‖ ^ 2 + 3 * ‖c k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a k‖ - ‖b k‖), sq_nonneg (‖b k‖ - ‖c k‖), sq_nonneg (‖a k‖ - ‖c k‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq3
  have hsum_rhs := ((ha.mul_left 3).add (hb.mul_left 3)).add (hc.mul_left 3)
  have hsum_lhs : Summable fun k : ℕ ↦ ‖a k + b k + c k‖ ^ 2 :=
    hsum_rhs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' k : ℕ, ‖a k + b k + c k‖ ^ 2
      ≤ ∑' k : ℕ, (3 * ‖a k‖ ^ 2 + 3 * ‖b k‖ ^ 2 + 3 * ‖c k‖ ^ 2) :=
        hsum_lhs.tsum_le_tsum hpt hsum_rhs
    _ = 3 * ∑' k : ℕ, ‖a k‖ ^ 2 + 3 * ∑' k : ℕ, ‖b k‖ ^ 2 + 3 * ∑' k : ℕ, ‖c k‖ ^ 2 := by
        rw [((ha.mul_left 3).add (hb.mul_left 3)).tsum_add (hc.mul_left 3),
          (ha.mul_left 3).tsum_add (hb.mul_left 3), tsum_mul_left, tsum_mul_left, tsum_mul_left]

theorem tsum_norm_sq_add_le {a b : ℕ → ℂ}
    (ha : Summable fun k ↦ ‖a k‖ ^ 2) (hb : Summable fun k ↦ ‖b k‖ ^ 2) :
    Summable (fun k ↦ ‖a k + b k‖ ^ 2) ∧
      ∑' k : ℕ, ‖a k + b k‖ ^ 2 ≤ 2 * ∑' k : ℕ, ‖a k‖ ^ 2 + 2 * ∑' k : ℕ, ‖b k‖ ^ 2 := by
  have hpt : ∀ k : ℕ, ‖a k + b k‖ ^ 2 ≤ 2 * ‖a k‖ ^ 2 + 2 * ‖b k‖ ^ 2 := fun k ↦ by
    have htri : ‖a k + b k‖ ≤ ‖a k‖ + ‖b k‖ := norm_add_le _ _
    have hsq2 : (‖a k‖ + ‖b k‖) ^ 2 ≤ 2 * ‖a k‖ ^ 2 + 2 * ‖b k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a k‖ - ‖b k‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq2
  have hsum_rhs := (ha.mul_left 2).add (hb.mul_left 2)
  have hsum_lhs : Summable fun k : ℕ ↦ ‖a k + b k‖ ^ 2 :=
    hsum_rhs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' k : ℕ, ‖a k + b k‖ ^ 2
      ≤ ∑' k : ℕ, (2 * ‖a k‖ ^ 2 + 2 * ‖b k‖ ^ 2) := hsum_lhs.tsum_le_tsum hpt hsum_rhs
    _ = 2 * ∑' k : ℕ, ‖a k‖ ^ 2 + 2 * ∑' k : ℕ, ‖b k‖ ^ 2 := by
        rw [(ha.mul_left 2).tsum_add (hb.mul_left 2), tsum_mul_left, tsum_mul_left]

theorem inner_eq_of_summable_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {a : ℕ → ℂ}
    (ha : Summable fun k : ℕ ↦ ‖a k‖ ^ 2) (k : ℕ) :
    ⟪v k, ∑' j : ℕ, a j • v j⟫_ℂ = a k := by
  have hmem : Memℓp a 2 :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 (by simpa using ha)
  rw [(v.hasSum_repr_symm ⟨a, hmem⟩).tsum_eq, ← v.repr_apply_apply, v.repr.apply_symm_apply]

theorem integrableOn_rpow_mul_mittagLeffler_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {α γ μ lam t : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (ht : 0 < t) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 t)) (k : ℕ) :
    IntegrableOn (fun η : ℝ ↦ ((t - η) ^ (γ - 1) : ℝ) •
      (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * (t - η) ^ α : ℝ) : ℂ)) *
        ⟪v k, f η⟫_ℂ)) (Ioo 0 t) := by
  have hfk_cont : ContinuousOn (fun η ↦ ⟪v k, f η⟫_ℂ) (Icc 0 t) :=
    ((innerSL ℂ (v k)).restrictScalars ℝ).continuous.comp_continuousOn hf_cont
  have hpow_cont : ContinuousOn (fun η : ℝ ↦ (t - η) ^ α) (Icc 0 t) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hα.le
  have hml_cont : ContinuousOn (fun η : ℝ ↦
      Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * (t - η) ^ α : ℝ) : ℂ))) (Icc 0 t) :=
    (Complex.differentiable_mittagLeffler (by simpa using hα) _).continuous.comp_continuousOn
      ((Complex.ofRealCLM.continuous.comp_continuousOn (continuousOn_const.mul hpow_cont)).neg)
  let hrest : ℝ → ℂ := fun η ↦
    Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam * (t - η) ^ α : ℝ) : ℂ)) * ⟪v k, f η⟫_ℂ
  have hrest_cont : ContinuousOn hrest (Icc 0 t) := hml_cont.mul hfk_cont
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hrest_cont
  have hrpow_ii : IntervalIntegrable (fun η : ℝ ↦ (t - η) ^ (γ - 1)) volume 0 t := by
    simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (r := γ - 1) (by linarith)).comp_sub_left t).symm
  have hrpow_int : IntegrableOn (fun η : ℝ ↦ (((t - η) ^ (γ - 1) : ℝ) : ℂ)) (Ioo 0 t) :=
    Complex.ofRealCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1 hrpow_ii)
  refine (hrpow_int.bdd_mul
    (hrest_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioo_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun η hη ↦
      hM₀ η (Ioo_subset_Icc_self hη))).congr (Eventually.of_forall fun η ↦ ?_)
  dsimp only [hrest]; rw [Complex.real_smul]; ring

theorem tsum_norm_rpow_mittagLeffler_integral_tail_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α γ T M : ℝ} (hα : α ∈ Ioo 0 1) (hγ : 0 < γ)
    (μ : ℝ) (hM : 0 ≤ M) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T)) (N : ℕ)
    (hM_bd : ∀ s ∈ Icc 0 T, ∑' k : ℕ, ‖⟪v (k + N), f s⟫_ℂ‖ ^ 2 ≤ M ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable (fun k : ℕ ↦ ‖∫ η in (0 : ℝ)..t, ((t - η) ^ (γ - 1) : ℝ) •
      (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
        ⟪v (k + N), f η⟫_ℂ)‖ ^ 2) ∧
    ∑' k : ℕ, ‖∫ η in (0 : ℝ)..t, ((t - η) ^ (γ - 1) : ℝ) •
      (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
        ⟪v (k + N), f η⟫_ℂ)‖ ^ 2 ≤
      (mlNegConst hα μ * T ^ γ / γ) ^ 2 * M ^ 2 := by
  let C : ℝ := mlNegConst hα μ
  have hC : 0 < C := mlNegConst_pos hα μ
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hT : 0 ≤ T := ht.2
    simp only [intervalIntegral.integral_same, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, summable_zero, tsum_zero, true_and]
    positivity
  · let g : ℕ → ℝ → ℂ := fun k η ↦ ((t - η) ^ (γ - 1) : ℝ) •
      (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
        ⟪v (k + N), f η⟫_ℂ)
    have hg_int : ∀ k : ℕ, IntegrableOn (g k) (Ioo 0 t) := fun k ↦
      integrableOn_rpow_mul_mittagLeffler_inner v hα.1 hγ ht_pos
        (hf_cont.mono (Icc_subset_Icc_right ht.2)) (k + N)
    have hpt_bd : ∀ η ∈ Ioo 0 t, ∀ k : ℕ, ‖g k η‖ ^ 2 ≤
        (C * (t - η) ^ (γ - 1)) ^ 2 * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2 := by
      intro η hη k
      have hts : 0 < t - η := sub_pos.mpr hη.2
      dsimp only [g]
      have hnorm : ‖((t - η) ^ (γ - 1) : ℝ) •
            (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
              ⟪v (k + N), f η⟫_ℂ)‖ ≤
          (C * (t - η) ^ (γ - 1)) * ‖⟪v (k + N), f η⟫_ℂ‖ := by
        rw [Complex.real_smul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hts.le _)]
        have h1 : ‖Complex.mittagLeffler (α : ℂ) (μ : ℂ)
              (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ ≤ C :=
          norm_mittagLeffler_neg_mul_rpow_le hα μ (hlam (k + N)) hts.le
        calc (t - η) ^ (γ - 1) *
              (‖Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ *
                ‖⟪v (k + N), f η⟫_ℂ‖)
            ≤ (t - η) ^ (γ - 1) * (C * ‖⟪v (k + N), f η⟫_ℂ‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                (Real.rpow_nonneg hts.le _)
          _ = (C * (t - η) ^ (γ - 1)) * ‖⟪v (k + N), f η⟫_ℂ‖ := by ring
      calc _ ≤ ((C * (t - η) ^ (γ - 1)) * ‖⟪v (k + N), f η⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (C * (t - η) ^ (γ - 1)) ^ 2 * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2 := mul_pow _ _ 2
    have hsum_pt : ∀ η ∈ Ioo 0 t, Summable fun k : ℕ ↦ ‖g k η‖ ^ 2 := fun η hη ↦
      (((summable_nat_add_iff N).2 (v.summable_norm_sq_inner (f η))).mul_left _).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) (hpt_bd η hη)
    let B : ℝ → ℝ := fun η ↦ C * M * (t - η) ^ (γ - 1)
    have hB_int : IntegrableOn B (Ioo 0 t) := by
      have h1 : IntervalIntegrable (fun η : ℝ ↦ (t - η) ^ (γ - 1)) volume 0 t := by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
          (r := γ - 1) (by linarith)).comp_sub_left t).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).1 h1).const_mul (C * M)
    have hB_le : ∀ᵐ η ∂volume.restrict (Ioo 0 t),
        Real.sqrt (∑' k : ℕ, ‖g k η‖ ^ 2) ≤ B η := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
      have hη_mem : η ∈ Icc 0 T := ⟨hη.1.le, hη.2.le.trans ht.2⟩
      have hts : 0 < t - η := sub_pos.mpr hη.2
      have hs0 := ((summable_nat_add_iff N).2 (v.summable_norm_sq_inner (f η))).mul_left
        ((C * (t - η) ^ (γ - 1)) ^ 2)
      have htsum_le : ∑' k : ℕ, ‖g k η‖ ^ 2 ≤ (B η) ^ 2 := by
        calc ∑' k : ℕ, ‖g k η‖ ^ 2
            ≤ ∑' k : ℕ, (C * (t - η) ^ (γ - 1)) ^ 2 * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2 :=
              (hsum_pt η hη).tsum_le_tsum (hpt_bd η hη) hs0
          _ = (C * (t - η) ^ (γ - 1)) ^ 2 * ∑' k : ℕ, ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2 := tsum_mul_left
          _ ≤ (C * (t - η) ^ (γ - 1)) ^ 2 * M ^ 2 :=
              mul_le_mul_of_nonneg_left (hM_bd η hη_mem) (sq_nonneg _)
          _ = (B η) ^ 2 := by dsimp only [B]; ring
      exact Real.sqrt_le_iff.mpr ⟨by
        dsimp only [B]
        exact mul_nonneg (mul_nonneg hC.le hM) (Real.rpow_nonneg hts.le _), htsum_le⟩
    obtain ⟨hsumm_g, hmink⟩ := MeasureTheory.tsum_norm_setIntegral_Ioo_sq_le_of_bound ht_pos.le g
      hg_int (ae_restrict_of_forall_mem measurableSet_Ioo hsum_pt) hB_int hB_le
    have hint_eq : ∀ k : ℕ, (∫ η in Ioo 0 t, g k η) = ∫ η in (0 : ℝ)..t, g k η := fun k ↦ by
      rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
    have hB_eval : ∫ η in Ioo 0 t, B η = C * M * (t ^ γ / γ) := by
      simp_rw [B, integral_const_mul]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
        intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (γ - 1)) t, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hγ.ne', sub_zero,
        sub_zero]
    have ht_pow : t ^ γ ≤ T ^ γ := Real.rpow_le_rpow ht.1 ht.2 hγ.le
    refine ⟨hsumm_g.congr fun k ↦ by rw [hint_eq k], ?_⟩
    calc ∑' k : ℕ, ‖∫ η in (0 : ℝ)..t, g k η‖ ^ 2
        = ∑' k : ℕ, ‖∫ η in Ioo 0 t, g k η‖ ^ 2 := tsum_congr fun k ↦ by rw [hint_eq k]
      _ ≤ (∫ η in Ioo 0 t, B η) ^ 2 := hmink
      _ = (C * M * (t ^ γ / γ)) ^ 2 := by rw [hB_eval]
      _ ≤ (C * M * (T ^ γ / γ)) ^ 2 := by gcongr
      _ = (C * T ^ γ / γ) ^ 2 * M ^ 2 := by ring

theorem exists_tsum_norm_rpow_mittagLeffler_integral_tail_lt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hlam : ∀ k : ℕ, 0 ≤ lam k) {α γ T : ℝ} (hα : α ∈ Ioo 0 1) (hγ : 0 < γ)
    (μ : ℝ) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ t ∈ Icc 0 T,
      ∑' k : ℕ, ‖∫ η in (0 : ℝ)..t, ((t - η) ^ (γ - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) (μ : ℂ) (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) *
          ⟪v (k + N), f η⟫_ℂ)‖ ^ 2 < δ := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · exact ⟨0, fun t ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2))⟩
  let Kconst : ℝ := (mlNegConst hα μ * T ^ γ / γ) ^ 2 + 1
  have hK_pos : 0 < Kconst := by positivity
  have hcomp : IsCompact (f '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hf_cont
  obtain ⟨N, hN⟩ := exists_tsum_norm_sq_inner_tail_lt_of_isCompact v hcomp (div_pos hδ hK_pos)
  refine ⟨N, fun t ht ↦ ?_⟩
  let η₀ : ℝ := Real.sqrt (δ / Kconst)
  have hη₀ : 0 < η₀ := Real.sqrt_pos.mpr (div_pos hδ hK_pos)
  have htail := tsum_norm_rpow_mittagLeffler_integral_tail_le v hlam hα hγ μ hη₀.le
    hf_cont N (fun s hs ↦ ?_) ht
  · refine lt_of_le_of_lt htail.2 ?_
    have hη_sq : η₀ ^ 2 = δ / Kconst := Real.sq_sqrt (div_pos hδ hK_pos).le
    calc (mlNegConst hα μ * T ^ γ / γ) ^ 2 * η₀ ^ 2
        < Kconst * (δ / Kconst) := by
          rw [hη_sq]; exact mul_lt_mul_of_pos_right (by dsimp only [Kconst]; linarith)
            (div_pos hδ hK_pos)
      _ = δ := mul_div_cancel₀ δ hK_pos.ne'
  · exact (hN (f s) ⟨s, hs, rfl⟩).le.trans_eq (Real.sq_sqrt (div_pos hδ hK_pos).le).symm

theorem tsum_norm_mul_duhamel_integral_tail_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T M : ℝ} (hα : α ∈ Ioo 0 1) (hβ : 0 < β)
    (hε : ε ∈ Ioo 0 1) (hM : 0 ≤ M) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain) (N : ℕ)
    (hM_bd : ∀ s ∈ Icc 0 T,
      ∑' k : ℕ, (lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f s⟫_ℂ‖ ^ 2 ≤ M ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable (fun k : ℕ ↦ ‖(lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t,
      ((t - η) ^ (α + β - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
          (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) * ⟪v (k + N), f η⟫_ℂ)‖ ^ 2) ∧
    ∑' k : ℕ, ‖(lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t,
      ((t - η) ^ (α + β - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
          (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) * ⟪v (k + N), f η⟫_ℂ)‖ ^ 2 ≤
      (T ^ β * mlRpowConst hα ((α + β : ℝ) : ℂ) hε * T ^ (ε * α) / (ε * α)) ^ 2 * M ^ 2 := by
  let C : ℝ := T ^ β * mlRpowConst hα ((α + β : ℝ) : ℂ) hε
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (ht.1.trans ht.2) _)
    (mlRpowConst_pos hα ((α + β : ℝ) : ℂ) hε).le
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hT : 0 ≤ T := ht.2
    simp only [intervalIntegral.integral_same, mul_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, summable_zero, tsum_zero, true_and]
    positivity
  · have hεα : 0 < ε * α := mul_pos hε.1 hα.1
    let g : ℕ → ℝ → ℂ := fun k η ↦ (lam (k + N) : ℂ) *
      (((t - η) ^ (α + β - 1) : ℝ) •
        (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
          (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) * ⟪v (k + N), f η⟫_ℂ))
    have hg_int : ∀ k : ℕ, IntegrableOn (g k) (Ioo 0 t) := fun k ↦
      (integrableOn_rpow_mul_mittagLeffler_inner v hα.1 (add_pos hα.1 hβ) ht_pos
        (hf_cont.mono (Icc_subset_Icc_right ht.2)) (k + N)).const_mul (lam (k + N) : ℂ)
    have hpt_bd : ∀ η ∈ Ioo 0 t, ∀ k : ℕ, ‖g k η‖ ^ 2 ≤
        (C * (t - η) ^ (ε * α - 1)) ^ 2 *
          ((lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2) := by
      intro η hη k
      have hts : 0 < t - η := sub_pos.mpr hη.2
      have hlam_pos : 0 < lam (k + N) := hlam (k + N)
      have hts_pow : (t - η) ^ (α + β - 1) = (t - η) ^ β * (t - η) ^ (α - 1) := by
        rw [show α + β - 1 = β + (α - 1) by ring, Real.rpow_add hts]
      have hts_le_T : (t - η) ^ β ≤ T ^ β :=
        Real.rpow_le_rpow hts.le (by linarith [hη.1, ht.2]) hβ.le
      dsimp only [g]
      have hbd1 : ‖((t - η) ^ (α - 1) : ℝ) *
            Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
              (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ ≤
          mlRpowConst hα ((α + β : ℝ) : ℂ) hε * (lam (k + N)) ^ (ε - 1) *
            (t - η) ^ (ε * α - 1) :=
        mlRpowConst_spec hα ((α + β : ℝ) : ℂ) hε hlam_pos hts
      have hnorm : ‖(lam (k + N) : ℂ) * (((t - η) ^ (α + β - 1) : ℝ) •
            (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
              (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) * ⟪v (k + N), f η⟫_ℂ))‖ ≤
          (C * (t - η) ^ (ε * α - 1)) * ((lam (k + N)) ^ ε * ‖⟪v (k + N), f η⟫_ℂ‖) := by
        have hrew : ‖(lam (k + N) : ℂ) * (((t - η) ^ (α + β - 1) : ℝ) •
              (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
                (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) * ⟪v (k + N), f η⟫_ℂ))‖ =
            (t - η) ^ β * (lam (k + N) * ‖((t - η) ^ (α - 1) : ℝ) *
              Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
                (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ * ‖⟪v (k + N), f η⟫_ℂ‖) := by
          rw [Complex.real_smul, hts_pow, Complex.ofReal_mul, norm_mul, norm_mul, norm_mul,
            norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
            Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _)]
          ring
        rw [hrew]
        have hstep1 : lam (k + N) * ‖((t - η) ^ (α - 1) : ℝ) *
              Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
                (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ ≤
            (mlRpowConst hα ((α + β : ℝ) : ℂ) hε * (t - η) ^ (ε * α - 1)) *
              (lam (k + N)) ^ ε := by
          calc lam (k + N) * ‖((t - η) ^ (α - 1) : ℝ) *
                Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
                  (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖
              ≤ lam (k + N) * (mlRpowConst hα ((α + β : ℝ) : ℂ) hε * (lam (k + N)) ^ (ε - 1) *
                  (t - η) ^ (ε * α - 1)) :=
                mul_le_mul_of_nonneg_left hbd1 hlam_pos.le
            _ = mlRpowConst hα ((α + β : ℝ) : ℂ) hε * (t - η) ^ (ε * α - 1) *
                  (lam (k + N) * (lam (k + N)) ^ (ε - 1)) := by ring
            _ = (mlRpowConst hα ((α + β : ℝ) : ℂ) hε * (t - η) ^ (ε * α - 1)) *
                  (lam (k + N)) ^ ε := by
                rw [← Real.rpow_one_add' hlam_pos.le (by linarith [hε.1]),
                  show 1 + (ε - 1) = ε by ring]
        calc (t - η) ^ β * (lam (k + N) * ‖((t - η) ^ (α - 1) : ℝ) *
              Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
                (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ))‖ * ‖⟪v (k + N), f η⟫_ℂ‖)
            ≤ T ^ β * (((mlRpowConst hα ((α + β : ℝ) : ℂ) hε * (t - η) ^ (ε * α - 1)) *
                (lam (k + N)) ^ ε) * ‖⟪v (k + N), f η⟫_ℂ‖) :=
              mul_le_mul hts_le_T
                (mul_le_mul_of_nonneg_right hstep1 (norm_nonneg _))
                (by positivity) (Real.rpow_nonneg (ht.1.trans ht.2) _)
          _ = (C * (t - η) ^ (ε * α - 1)) * ((lam (k + N)) ^ ε * ‖⟪v (k + N), f η⟫_ℂ‖) := by
              dsimp only [C]; ring
      calc _ ≤ ((C * (t - η) ^ (ε * α - 1)) * ((lam (k + N)) ^ ε * ‖⟪v (k + N), f η⟫_ℂ‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (C * (t - η) ^ (ε * α - 1)) ^ 2 *
              ((lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2) := by
            dsimp only [C]
            rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((lam (k + N)) ^ ε) 2,
              ← Real.rpow_mul hlam_pos.le]
            ring_nf
    have hsum_pt : ∀ η ∈ Ioo 0 t, Summable fun k : ℕ ↦ ‖g k η‖ ^ 2 := by
      intro η hη
      have hη_mem : η ∈ Icc 0 T := ⟨hη.1.le, hη.2.le.trans ht.2⟩
      have hs0 := (LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis hA hA_nn v hv
        (fun j ↦ (hlam j).le) ε (f η)).1 (hf_dom η hη_mem)
      exact (((summable_nat_add_iff N).2 hs0).mul_left _).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) (hpt_bd η hη)
    let B : ℝ → ℝ := fun η ↦ C * M * (t - η) ^ (ε * α - 1)
    have hB_int : IntegrableOn B (Ioo 0 t) := by
      have h1 : IntervalIntegrable (fun η : ℝ ↦ (t - η) ^ (ε * α - 1)) volume 0 t := by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
          (r := ε * α - 1) (by linarith)).comp_sub_left t).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).1 h1).const_mul (C * M)
    have hB_le : ∀ᵐ η ∂volume.restrict (Ioo 0 t),
        Real.sqrt (∑' k : ℕ, ‖g k η‖ ^ 2) ≤ B η := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
      have hη_mem : η ∈ Icc 0 T := ⟨hη.1.le, hη.2.le.trans ht.2⟩
      have hts : 0 < t - η := sub_pos.mpr hη.2
      have hs0 := ((summable_nat_add_iff N).2
        ((LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis
          hA hA_nn v hv (fun j ↦ (hlam j).le) ε (f η)).1 (hf_dom η hη_mem))).mul_left
        ((C * (t - η) ^ (ε * α - 1)) ^ 2)
      have htsum_le : ∑' k : ℕ, ‖g k η‖ ^ 2 ≤ (B η) ^ 2 := by
        calc ∑' k : ℕ, ‖g k η‖ ^ 2
            ≤ ∑' k : ℕ, (C * (t - η) ^ (ε * α - 1)) ^ 2 *
                ((lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2) :=
              (hsum_pt η hη).tsum_le_tsum (hpt_bd η hη) hs0
          _ = (C * (t - η) ^ (ε * α - 1)) ^ 2 *
                ∑' k : ℕ, (lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f η⟫_ℂ‖ ^ 2 := tsum_mul_left
          _ ≤ (C * (t - η) ^ (ε * α - 1)) ^ 2 * M ^ 2 :=
              mul_le_mul_of_nonneg_left (hM_bd η hη_mem) (sq_nonneg _)
          _ = (B η) ^ 2 := by dsimp only [B]; ring
      exact Real.sqrt_le_iff.mpr ⟨by
        dsimp only [B]
        exact mul_nonneg (mul_nonneg hC hM) (Real.rpow_nonneg hts.le _), htsum_le⟩
    obtain ⟨hsumm_g, hmink⟩ := MeasureTheory.tsum_norm_setIntegral_Ioo_sq_le_of_bound ht_pos.le g
      hg_int (ae_restrict_of_forall_mem measurableSet_Ioo hsum_pt) hB_int hB_le
    have hint_eq : ∀ k : ℕ, (∫ η in Ioo 0 t, g k η) = (lam (k + N) : ℂ) *
        ∫ η in (0 : ℝ)..t, ((t - η) ^ (α + β - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
            (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) * ⟪v (k + N), f η⟫_ℂ) := fun k ↦ by
      rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
    have hB_eval : ∫ η in Ioo 0 t, B η = C * M * (t ^ (ε * α) / (ε * α)) := by
      simp_rw [B, integral_const_mul]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
        intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (ε * α - 1)) t, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hεα.ne', sub_zero,
        sub_zero]
    have ht_pow : t ^ (ε * α) ≤ T ^ (ε * α) := Real.rpow_le_rpow ht.1 ht.2 hεα.le
    refine ⟨hsumm_g.congr fun k ↦ by rw [hint_eq k], ?_⟩
    calc ∑' k : ℕ, ‖(lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t,
            ((t - η) ^ (α + β - 1) : ℝ) •
              (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
                (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) * ⟪v (k + N), f η⟫_ℂ)‖ ^ 2
        = ∑' k : ℕ, ‖∫ η in Ioo 0 t, g k η‖ ^ 2 := tsum_congr fun k ↦ by rw [hint_eq k]
      _ ≤ (∫ η in Ioo 0 t, B η) ^ 2 := hmink
      _ = (C * M * (t ^ (ε * α) / (ε * α))) ^ 2 := by rw [hB_eval]
      _ ≤ (C * M * (T ^ (ε * α) / (ε * α))) ^ 2 := by gcongr
      _ = (C * T ^ (ε * α) / (ε * α)) ^ 2 * M ^ 2 := by ring

theorem exists_tsum_norm_mul_duhamel_integral_tail_lt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (v : HilbertBasis ℕ ℂ H) {lam : ℕ → ℝ}
    (hv : ∀ k : ℕ, ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k)
    (hlam : ∀ k : ℕ, 0 < lam k) {α β ε T : ℝ} (hα : α ∈ Ioo 0 1) (hβ : 0 < β)
    (hε : ε ∈ Ioo 0 1) {f : ℝ → H} (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_dom : ∀ s ∈ Icc 0 T, f s ∈ (A.rpow hA hA_nn ε).domain)
    (hf_rpow_cont : ContinuousOn (fun s ↦ if hs : s ∈ Icc 0 T then
      A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0) (Icc 0 T))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ t ∈ Icc 0 T,
      ∑' k : ℕ, ‖(lam (k + N) : ℂ) * ∫ η in (0 : ℝ)..t,
        ((t - η) ^ (α + β - 1) : ℝ) •
          (Complex.mittagLeffler (α : ℂ) ((α + β : ℝ) : ℂ)
            (-((lam (k + N) * (t - η) ^ α : ℝ) : ℂ)) * ⟪v (k + N), f η⟫_ℂ)‖ ^ 2 < δ := by
  rcases lt_or_ge T 0 with hT_neg | hT
  · exact ⟨0, fun t ht ↦ False.elim (not_le_of_gt hT_neg (ht.1.trans ht.2))⟩
  let Kconst : ℝ := (T ^ β * mlRpowConst hα ((α + β : ℝ) : ℂ) hε * T ^ (ε * α) / (ε * α)) ^ 2 + 1
  have hK_pos : 0 < Kconst := by positivity
  let Φ : ℝ → H := fun s ↦ if hs : s ∈ Icc 0 T then A.rpow hA hA_nn ε ⟨f s, hf_dom s hs⟩ else 0
  have hcomp : IsCompact (Φ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hf_rpow_cont
  obtain ⟨N, hN⟩ := exists_tsum_norm_sq_inner_tail_lt_of_isCompact v hcomp (div_pos hδ hK_pos)
  refine ⟨N, fun t ht ↦ ?_⟩
  let η₀ : ℝ := Real.sqrt (δ / Kconst)
  have hη₀ : 0 < η₀ := Real.sqrt_pos.mpr (div_pos hδ hK_pos)
  have htail := tsum_norm_mul_duhamel_integral_tail_le hA hA_nn v hv
    hlam hα hβ hε hη₀.le hf_cont hf_dom N (fun s hs ↦ ?_) ht
  · refine lt_of_le_of_lt htail.2 ?_
    have hη_sq : η₀ ^ 2 = δ / Kconst := Real.sq_sqrt (div_pos hδ hK_pos).le
    calc (T ^ β * mlRpowConst hα ((α + β : ℝ) : ℂ) hε * T ^ (ε * α) / (ε * α)) ^ 2 * η₀ ^ 2
        < Kconst * (δ / Kconst) := by
          rw [hη_sq]; exact mul_lt_mul_of_pos_right (by dsimp only [Kconst]; linarith)
            (div_pos hδ hK_pos)
      _ = δ := mul_div_cancel₀ δ hK_pos.ne'
  · have hΦ_mem : Φ s ∈ Φ '' Icc 0 T := ⟨s, hs, rfl⟩
    have htail_lt := hN (Φ s) hΦ_mem
    have hinner_eq : ∀ k : ℕ, ‖⟪v (k + N), Φ s⟫_ℂ‖ ^ 2 =
        (lam (k + N)) ^ (2 * ε) * ‖⟪v (k + N), f s⟫_ℂ‖ ^ 2 := fun k ↦ by
      dsimp only [Φ]
      rw [dite_eq_left hs, LinearPMap.inner_eigenbasis_rpow_apply hA hA_nn v hv
        (fun j ↦ (hlam j).le) ε ⟨f s, hf_dom s hs⟩ (k + N), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hlam _).le _), mul_pow,
        ← Real.rpow_natCast ((lam (k + N)) ^ ε) 2, ← Real.rpow_mul (hlam _).le]
      congr 2; ring
    simp_rw [hinner_eq] at htail_lt
    exact htail_lt.le.trans_eq (Real.sq_sqrt (div_pos hδ hK_pos).le).symm

end SpectralSeries

end

end Papers.arxiv_2505_08252
