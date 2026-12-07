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

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mercer's Diagonal Identity for Positive Semidefinite Fredholm Kernels

Proves Mercer's diagonal series identity
`B t t = ∑' k : ℕ, a k t ^ 2 / lam k` for `t ∈ [0, T]` from the Fredholm integral equation
`IsFredholmEigenpair T B (a k) (lam k)`, continuity, symmetry, positive semidefiniteness of `B`,
and orthonormality and completeness of the eigenfunction system `(a k)`.

All proofs are established under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_02302.mercer_diag_eq_tsum`: pointwise Mercer diagonal identity on `[0, T]`.
* `Papers.arxiv_2505_02302.mercer_psd_of_cov`: positive semidefiniteness of a stochastic
  covariance kernel `B t s = 𝔼[X t * X s]`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2505_02302

section MercerHelpers

private lemma continuousOn_intervalIntegral_kernel {T : ℝ} (hT : 0 < T)
    {K : ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) T)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..T, K t s * f s) (Set.Icc (0 : ℝ) T) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  have hcomp_prod : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    hcomp.prod hcomp
  have hK_unif : UniformContinuousOn (Function.uncurry K)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    hcomp_prod.uniformContinuousOn_of_continuous hK_cont
  have hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, |f s| ≤ M := by
    obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hf_cont.abs).bddAbove
    refine ⟨max M 0, le_max_right M 0, fun s hs ↦ ?_⟩
    exact (hM ⟨s, hs, rfl⟩).trans (le_max_left M 0)
  obtain ⟨M, hM_nn, hM_le⟩ := hf_bdd
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let denom : ℝ := T * (M + 1)
  have hdenom_pos : 0 < denom := mul_pos hT (by linarith)
  rw [Metric.uniformContinuousOn_iff] at hK_unif
  obtain ⟨δ, hδ_pos, hδ⟩ := hK_unif (ε / (2 * denom)) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have hK_int0 : IntervalIntegrable (fun s ↦ K t₀ s * f s) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT.le]
    exact (hK_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      (fun s hs ↦ ⟨ht₀, hs⟩)).mul hf_cont
  have hK_int1 : IntervalIntegrable (fun s ↦ K t s * f s) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT.le]
    exact (hK_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      (fun s hs ↦ ⟨ht, hs⟩)).mul hf_cont
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hK_int1 hK_int0]
  have hsub_le : |∫ s in (0 : ℝ)..T, (K t s * f s - K t₀ s * f s)| ≤
      ∫ s in (0 : ℝ)..T, |K t s * f s - K t₀ s * f s| :=
    intervalIntegral.abs_integral_le_integral_abs hT.le
  have hpt_le : ∀ s ∈ Set.Icc (0 : ℝ) T,
      |K t s * f s - K t₀ s * f s| ≤ ε / (2 * denom) * M := by
    intro s hs
    have hpair_dist : dist (t, s) (t₀, s) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hdist hδ_pos
    have hKs := hδ (t, s) ⟨ht, hs⟩ (t₀, s) ⟨ht₀, hs⟩ hpair_dist
    rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair] at hKs
    calc |K t s * f s - K t₀ s * f s|
        = |K t s - K t₀ s| * |f s| := by rw [← sub_mul, abs_mul]
      _ ≤ (ε / (2 * denom)) * M :=
          mul_le_mul hKs.le (hM_le s hs) (abs_nonneg _) (by positivity)
  have hint_sub : IntervalIntegrable (fun s ↦ |K t s * f s - K t₀ s * f s|) volume 0 T :=
    (hK_int1.sub hK_int0).abs
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ ε / (2 * denom) * M) volume 0 T :=
    intervalIntegrable_const
  have hint_le : ∫ s in (0 : ℝ)..T, |K t s * f s - K t₀ s * f s| ≤
      ∫ _ in (0 : ℝ)..T, ε / (2 * denom) * M :=
    intervalIntegral.integral_mono_on hT.le hint_sub hint_const hpt_le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have hfin : T * (ε / (2 * denom) * M) < ε := by
    have h1 : T * M < denom := by dsimp [denom]; nlinarith
    calc T * (ε / (2 * denom) * M)
        = (T * M) / (2 * denom) * ε := by ring
      _ < denom / (2 * denom) * ε :=
          mul_lt_mul_of_pos_right (div_lt_div_of_pos_right h1 (by positivity)) hε
      _ = ε / 2 := by field_simp [hdenom_pos.ne']
      _ < ε := by linarith
  exact (hsub_le.trans hint_le).trans_lt hfin

private lemma intervalIntegrable_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) : IntervalIntegrable f volume 0 T := by
  refine ContinuousOn.intervalIntegrable ?_
  rwa [Set.uIcc_of_le hT.le]

private lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum' {ι : Type*} {a b : ℝ} {s : Finset ι}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert k s hk ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [h1]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum' {ι : Type*} {a b : ℝ} {s : Finset ι}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [h1, intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finset_sum' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hk]

private lemma continuousOn_of_tendstoUniformlyOn {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {s : Set ℝ} (hF : ∀ n : ℕ, ContinuousOn (F n) s)
    (h_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ s, |F n x - f x| < ε) :
    ContinuousOn f s := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  obtain ⟨N, hN⟩ := h_unif (ε / 3) (by linarith)
  have hFN := Metric.continuousOn_iff.mp (hF N) x₀ hx₀ (ε / 3) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := hFN
  refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
  have h1 := hN N le_rfl x hx
  have h2 := hδ x hx hdist
  have h3 := hN N le_rfl x₀ hx₀
  rw [Real.dist_eq] at h2 ⊢
  calc |f x - f x₀|
      = |(f x - F N x) + ((F N x - F N x₀) + (F N x₀ - f x₀))| := by ring_nf
    _ ≤ |f x - F N x| + |(F N x - F N x₀) + (F N x₀ - f x₀)| := abs_add_le _ _
    _ ≤ |f x - F N x| + (|F N x - F N x₀| + |F N x₀ - f x₀|) :=
        add_le_add le_rfl (abs_add_le _ _)
    _ = |F N x - f x| + (|F N x - F N x₀| + |F N x₀ - f x₀|) := by
        rw [abs_sub_comm (f x) (F N x)]
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
    _ = ε := by ring

private lemma intervalIntegral_tendsto_of_uniform {T : ℝ} (hT : 0 < T)
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF_int : ∀ n : ℕ, IntervalIntegrable (F n) volume 0 T)
    (hf_int : IntervalIntegrable f volume 0 T)
    (h_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ x ∈ Set.Icc (0 : ℝ) T, |F n x - f x| < ε) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..T, F n x) atTop
      (𝓝 (∫ x in (0 : ℝ)..T, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h_unif (ε / (2 * T)) (div_pos hε (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hF_int n) hf_int]
  have hle1 : |∫ x in (0 : ℝ)..T, (F n x - f x)| ≤
      ∫ x in (0 : ℝ)..T, |F n x - f x| :=
    intervalIntegral.abs_integral_le_integral_abs hT.le
  have hle2 : ∫ x in (0 : ℝ)..T, |F n x - f x| ≤ ∫ _ in (0 : ℝ)..T, ε / (2 * T) :=
    intervalIntegral.integral_mono_on hT.le ((hF_int n).sub hf_int).abs
      intervalIntegrable_const (fun x hx ↦ (hN n hn x hx).le)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle2
  have hlt : T * (ε / (2 * T)) < ε := by
    have heq : T * (ε / (2 * T)) = ε / 2 := by field_simp [hT.ne']
    rw [heq]; linarith
  exact (hle1.trans hle2).trans_lt hlt

private lemma diag_nonneg_of_psd {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T))
    (hK_psd : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, K t s * f t * f s) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ K t t := by
  intro t₀ ht₀
  by_contra hneg
  push Not at hneg
  let c : ℝ := -K t₀ t₀
  have hc_pos : 0 < c := neg_pos.mpr hneg
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hK_cont (t₀, t₀) ⟨ht₀, ht₀⟩
    (c / 2) (by linarith)
  let f : ℝ → ℝ := fun t ↦ max 0 (1 - |t - t₀| / r)
  have hf_cont : Continuous f :=
    continuous_const.max
      (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const r))
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t ↦ le_max_left 0 _
  have hf_t0 : f t₀ = 1 := by dsimp [f]; simp
  have hf_zero : ∀ t : ℝ, r ≤ |t - t₀| → f t = 0 := fun t ht ↦ by
    dsimp [f]
    have h1 : 1 ≤ |t - t₀| / r := (one_le_div hr_pos).mpr ht
    exact max_eq_left (by linarith)
  have hK_ball : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      |t - t₀| < r → |s - t₀| < r → K t s < -(c / 2) := by
    intro t ht s hs hdt hds
    have hdist : dist (t, s) (t₀, t₀) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hdt hds
    have h1 := hr (t, s) ⟨ht, hs⟩ hdist
    rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair] at h1
    have h2 : K t s - K t₀ t₀ < c / 2 := (abs_lt.mp h1).2
    dsimp [c] at h2 ⊢; linarith
  have hprod_le : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      K t s * f t * f s ≤ 0 := by
    intro t ht s hs
    by_cases hdt : |t - t₀| < r
    · by_cases hds : |s - t₀| < r
      · have hKneg : K t s < 0 := (hK_ball t ht s hs hdt hds).trans (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hKneg.le (hf_nn t)) (hf_nn s)
      · rw [hf_zero s (not_lt.mp hds), mul_zero]
    · rw [hf_zero t (not_lt.mp hdt), mul_zero, zero_mul]
  let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..T, -(K t s * f t * f s)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) T) := by
    have hkern : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..T, K t s * f s) (Set.Icc (0 : ℝ) T) :=
      continuousOn_intervalIntegral_kernel hT hK_cont hf_cont.continuousOn
    have hmul : ContinuousOn (fun t : ℝ ↦ -(f t * ∫ s in (0 : ℝ)..T, K t s * f s))
        (Set.Icc (0 : ℝ) T) :=
      (hf_cont.continuousOn.mul hkern).neg
    refine hmul.congr fun t _ ↦ ?_
    dsimp [g]
    have hre : (fun s : ℝ ↦ -(K t s * f t * f s)) = fun s ↦ (-f t) * (K t s * f s) := by
      ext s; ring
    rw [hre, intervalIntegral.integral_const_mul]
    ring
  have hg_nn : ∀ t ∈ Set.Ioc (0 : ℝ) T, 0 ≤ g t := by
    intro t ht
    exact intervalIntegral.integral_nonneg hT.le fun s hs ↦
      neg_nonneg.mpr (hprod_le t (Set.Ioc_subset_Icc_self ht) s hs)
  have hg_t0 : 0 < g t₀ := by
    refine intervalIntegral.integral_pos hT ?_ ?_ ⟨t₀, ht₀, ?_⟩
    · have hKt0 : ContinuousOn (fun s ↦ K t₀ s) (Set.Icc (0 : ℝ) T) :=
        hK_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
          (fun s hs ↦ ⟨ht₀, hs⟩)
      exact ((hKt0.mul_const (f t₀)).mul hf_cont.continuousOn).neg
    · intro s hs
      exact neg_nonneg.mpr (hprod_le t₀ ht₀ s (Set.Ioc_subset_Icc_self hs))
    · rw [hf_t0]; simp only [mul_one]; exact hc_pos
  have hg_int_pos : 0 < ∫ t in (0 : ℝ)..T, g t :=
    intervalIntegral.integral_pos hT hg_cont hg_nn ⟨t₀, ht₀, hg_t0⟩
  have hneg_int : (∫ t in (0 : ℝ)..T, g t) =
      - ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, K t s * f t * f s := by
    have hg_eq : g = fun t ↦ -(∫ s in (0 : ℝ)..T, K t s * f t * f s) := by
      ext t; dsimp [g]; exact intervalIntegral.integral_neg
    rw [hg_eq, intervalIntegral.integral_neg]
  have hpsd := hK_psd f hf_cont.continuousOn
  linarith

private lemma prod_continuous_integrableOn {T : ℝ} (hT : 0 < T)
    {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T)) :
    IntegrableOn (Function.uncurry F) (Set.uIoc 0 T ×ˢ Set.uIoc 0 T) := by
  have hF' : ContinuousOn (Function.uncurry F) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) := hF_cont
  have hint_Icc : IntegrableOn (Function.uncurry F) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    hF'.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Set.uIoc_of_le hT.le]
  exact hint_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma intervalIntegral_swap_of_continuousOn {T : ℝ} (hT : 0 < T)
    {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T)) :
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, F t s =
      ∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, F t s :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap (prod_continuous_integrableOn hT hF_cont)

private lemma mercer_partial_sum_le {T : ℝ} (hT : 0 < T) {B : ℝ → ℝ → ℝ}
    (hB_cont : ContinuousOn (Function.uncurry B) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T))
    (hB_symm : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, B t s = B s t)
    (hB_psd : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * f t * f s)
    {a : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    (ha_eigen : ∀ k : ℕ, IsFredholmEigenpair T B (a k) (lam k))
    (ha_cont : ∀ k : ℕ, ContinuousOn (a k) (Set.Icc (0 : ℝ) T))
    (ha_ortho : ∀ k m : ℕ, ∫ t in (0 : ℝ)..T, a k t * a m t = if k = m then 1 else 0)
    (N : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∑ k ∈ Finset.range N, a k t ^ 2 / lam k ≤ B t t := by
  let K : ℝ → ℝ → ℝ := fun t s ↦ B t s - ∑ k ∈ Finset.range N, a k t * a k s / lam k
  have hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) := by
    refine hB_cont.sub (continuousOn_finset_sum' fun k _ ↦ ?_)
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ a k p.1) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
      (ha_cont k).comp continuousOn_fst (fun p hp ↦ hp.1)
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ a k p.2) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
      (ha_cont k).comp continuousOn_snd (fun p hp ↦ hp.2)
    exact (h1.mul h2).div_const _
  have hK_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ K t t := by
    refine diag_nonneg_of_psd hT hK_cont fun f hf_cont ↦ ?_
    let c : ℕ → ℝ := fun k ↦ ∫ t in (0 : ℝ)..T, f t * a k t
    let h : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range N, c k * a k t
    let g : ℝ → ℝ := fun t ↦ f t - h t
    have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) T) :=
      continuousOn_finset_sum' fun k _ ↦ (ha_cont k).const_mul (c k)
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) T) := hf_cont.sub hh_cont
    have hint_Bfa : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫ s in (0 : ℝ)..T, B t s * a k s = a k t / lam k := by
      intro k t ht
      have hlam := (ha_eigen k).1
      have heq := (ha_eigen k).2 t ht
      rw [eq_div_iff hlam.ne', mul_comm, ← heq]
    have hBf_cont : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..T, B t s * f s)
        (Set.Icc (0 : ℝ) T) :=
      continuousOn_intervalIntegral_kernel hT hB_cont hf_cont
    have hBh_val : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫ s in (0 : ℝ)..T, B t s * h s = ∑ k ∈ Finset.range N, c k * (a k t / lam k) := by
      intro t ht
      have hsum_eq : (fun s : ℝ ↦ B t s * h s) =
          fun s : ℝ ↦ ∑ k ∈ Finset.range N, c k * (B t s * a k s) := by
        ext s; dsimp [h]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq, intervalIntegral_finset_sum']
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, hint_Bfa k t ht]
      · intro k _
        refine intervalIntegrable_Icc hT ?_
        have hBt : ContinuousOn (fun s ↦ B t s) (Set.Icc (0 : ℝ) T) :=
          hB_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
            (fun s hs ↦ ⟨ht, hs⟩)
        exact ((hBt.mul (ha_cont k)).const_mul (c k))
    have hBht_val : ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∫ t in (0 : ℝ)..T, B t s * h t = ∑ k ∈ Finset.range N, c k * (a k s / lam k) := by
      intro s hs
      have hsym : ∫ t in (0 : ℝ)..T, B t s * h t = ∫ t in (0 : ℝ)..T, B s t * h t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        rw [hB_symm t ht s hs]
      rw [hsym, hBh_val s hs]
    have hf_sum_int :
        ∫ t in (0 : ℝ)..T, f t * ∑ k ∈ Finset.range N, c k * (a k t / lam k) =
          ∑ k ∈ Finset.range N, c k ^ 2 / lam k := by
      have hrew : (fun t : ℝ ↦ f t * ∑ k ∈ Finset.range N, c k * (a k t / lam k)) =
          fun t : ℝ ↦ ∑ k ∈ Finset.range N, (c k / lam k) * (f t * a k t) := by
        ext t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew, intervalIntegral_finset_sum']
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]; dsimp [c]; ring
      · intro k _
        exact intervalIntegrable_Icc hT ((hf_cont.mul (ha_cont k)).const_mul _)
    have hh_sum_int :
        ∫ t in (0 : ℝ)..T, h t * ∑ k ∈ Finset.range N, c k * (a k t / lam k) =
          ∑ k ∈ Finset.range N, c k ^ 2 / lam k := by
      have hrew : (fun t : ℝ ↦ h t * ∑ k ∈ Finset.range N, c k * (a k t / lam k)) =
          fun t : ℝ ↦ ∑ k ∈ Finset.range N,
            (c k / lam k) * ∑ m ∈ Finset.range N, c m * (a k t * a m t) := by
        ext t; dsimp [h]; rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hrew, intervalIntegral_finset_sum']
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum']
        · have hkm : ∑ m ∈ Finset.range N, c m * ∫ t in (0 : ℝ)..T, a k t * a m t = c k := by
            have hterm : ∀ m : ℕ, c m * ∫ t in (0 : ℝ)..T, a k t * a m t =
                if m = k then c k else 0 := fun m ↦ by
              rw [ha_ortho k m]
              by_cases hmk : m = k
              · subst hmk; simp
              · simp [Ne.symm hmk, hmk]
            simp [hterm, Finset.mem_range.mp hk]
          have hinterm : (fun m : ℕ ↦ c m * ∫ t in (0 : ℝ)..T, a k t * a m t) =
              fun m ↦ ∫ t in (0 : ℝ)..T, c m * (a k t * a m t) := by
            ext m; rw [intervalIntegral.integral_const_mul]
          rw [← hinterm, hkm]; ring
        · intro m _
          exact intervalIntegrable_Icc hT (((ha_cont k).mul (ha_cont m)).const_mul _)
      · intro k _
        refine intervalIntegrable_Icc hT ?_
        exact (continuousOn_finset_sum' fun m _ ↦
          ((ha_cont k).mul (ha_cont m)).const_mul _).const_mul _
    have hBh_prod :
        ∫ t in (0 : ℝ)..T, h t * ∫ s in (0 : ℝ)..T, B t s * f s =
          ∑ k ∈ Finset.range N, c k ^ 2 / lam k := by
      have hprod_cont : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2 * h p.1 * f p.2)
          (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
        ((hB_cont.mul (hh_cont.comp continuousOn_fst fun _ hp ↦ hp.1)).mul
          (hf_cont.comp continuousOn_snd fun _ hp ↦ hp.2))
      have hleft :
          ∫ t in (0 : ℝ)..T, h t * ∫ s in (0 : ℝ)..T, B t s * f s =
            ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * h t * f s := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      have hright :
          ∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, B t s * h t * f s =
            ∫ s in (0 : ℝ)..T, f s * ∑ k ∈ Finset.range N, c k * (a k s / lam k) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hT.le] at hs
        have hpull : (fun t : ℝ ↦ B t s * h t * f s) = fun t : ℝ ↦ f s * (B t s * h t) := by
          ext t; ring
        rw [hpull, intervalIntegral.integral_const_mul, hBht_val s hs]
      rw [hleft, intervalIntegral_swap_of_continuousOn hT hprod_cont, hright, hf_sum_int]
    have hBg_inner : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫ s in (0 : ℝ)..T, B t s * g t * g s =
          g t * ((∫ s in (0 : ℝ)..T, B t s * f s) -
            ∑ k ∈ Finset.range N, c k * (a k t / lam k)) := by
      intro t ht
      have hBt : ContinuousOn (fun s ↦ B t s) (Set.Icc (0 : ℝ) T) :=
        hB_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
          (fun s hs ↦ ⟨ht, hs⟩)
      have hrew : (fun s : ℝ ↦ B t s * g t * g s) =
          fun s : ℝ ↦ g t * (B t s * f s - B t s * h s) := by
        ext s; dsimp [g]; ring
      have hBtf : IntervalIntegrable (fun s : ℝ ↦ B t s * f s) volume 0 T :=
        intervalIntegrable_Icc hT (hBt.mul hf_cont)
      have hBth : IntervalIntegrable (fun s : ℝ ↦ B t s * h s) volume 0 T :=
        intervalIntegrable_Icc hT (hBt.mul hh_cont)
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hBtf hBth,
        hBh_val t ht]
    have hBg_eq :
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * g t * g s =
          (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * f t * f s) -
            ∑ k ∈ Finset.range N, c k ^ 2 / lam k := by
      have hcong :
          ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * g t * g s =
            ∫ t in (0 : ℝ)..T,
              (f t * (∫ s in (0 : ℝ)..T, B t s * f s) -
                f t * ∑ k ∈ Finset.range N, c k * (a k t / lam k) -
                h t * (∫ s in (0 : ℝ)..T, B t s * f s) +
                h t * ∑ k ∈ Finset.range N, c k * (a k t / lam k)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        rw [hBg_inner t ht]
        dsimp [g]; ring
      have hsum_cont : ContinuousOn (fun t : ℝ ↦ ∑ k ∈ Finset.range N, c k * (a k t / lam k))
          (Set.Icc (0 : ℝ) T) :=
        continuousOn_finset_sum' fun k _ ↦ ((ha_cont k).div_const _).const_mul _
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ f t * ∫ s in (0 : ℝ)..T, B t s * f s)
          volume 0 T :=
        intervalIntegrable_Icc hT (hf_cont.mul hBf_cont)
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ f t * ∑ k ∈ Finset.range N, c k * (a k t / lam k))
          volume 0 T :=
        intervalIntegrable_Icc hT (hf_cont.mul hsum_cont)
      have hi3 : IntervalIntegrable (fun t : ℝ ↦ h t * ∫ s in (0 : ℝ)..T, B t s * f s)
          volume 0 T :=
        intervalIntegrable_Icc hT (hh_cont.mul hBf_cont)
      have hi4 : IntervalIntegrable (fun t : ℝ ↦ h t * ∑ k ∈ Finset.range N, c k * (a k t / lam k))
          volume 0 T :=
        intervalIntegrable_Icc hT (hh_cont.mul hsum_cont)
      have h1_eq : ∫ t in (0 : ℝ)..T, f t * (∫ s in (0 : ℝ)..T, B t s * f s) =
          ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * f t * f s := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      have hsub12 : IntervalIntegrable
          (fun t : ℝ ↦ f t * (∫ s in (0 : ℝ)..T, B t s * f s) -
            f t * ∑ k ∈ Finset.range N, c k * (a k t / lam k)) volume 0 T :=
        hi1.sub hi2
      have hsub123 : IntervalIntegrable
          (fun t : ℝ ↦ f t * (∫ s in (0 : ℝ)..T, B t s * f s) -
            f t * ∑ k ∈ Finset.range N, c k * (a k t / lam k) -
            h t * (∫ s in (0 : ℝ)..T, B t s * f s)) volume 0 T :=
        hsub12.sub hi3
      rw [hcong, intervalIntegral.integral_add hsub123 hi4,
        intervalIntegral.integral_sub hsub12 hi3, intervalIntegral.integral_sub hi1 hi2,
        h1_eq, hf_sum_int, hBh_prod, hh_sum_int]
      ring
    have hK_eq :
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, K t s * f t * f s =
          (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * f t * f s) -
            ∑ k ∈ Finset.range N, c k ^ 2 / lam k := by
      have hinner : ∀ t ∈ Set.Icc (0 : ℝ) T,
          ∫ s in (0 : ℝ)..T, K t s * f t * f s =
            (∫ s in (0 : ℝ)..T, B t s * f t * f s) -
              ∑ k ∈ Finset.range N, (f t * a k t / lam k) * c k := by
        intro t ht
        have hBt : ContinuousOn (fun s ↦ B t s) (Set.Icc (0 : ℝ) T) :=
          hB_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
            (fun s hs ↦ ⟨ht, hs⟩)
        have hsplit : (fun s : ℝ ↦ K t s * f t * f s) = fun s : ℝ ↦
            B t s * f t * f s - ∑ k ∈ Finset.range N, (f t * a k t / lam k) * (f s * a k s) := by
          ext s; dsimp [K]; rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hBtff : IntervalIntegrable (fun s : ℝ ↦ B t s * f t * f s) volume 0 T :=
          intervalIntegrable_Icc hT ((hBt.mul_const (f t)).mul hf_cont)
        have hsum_f : IntervalIntegrable
            (fun s : ℝ ↦ ∑ k ∈ Finset.range N, (f t * a k t / lam k) * (f s * a k s))
            volume 0 T :=
          intervalIntegrable_Icc hT (continuousOn_finset_sum' fun k _ ↦
            (hf_cont.mul (ha_cont k)).const_mul _)
        rw [hsplit, intervalIntegral.integral_sub hBtff hsum_f, intervalIntegral_finset_sum']
        · congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul]
        · intro k _
          exact intervalIntegrable_Icc hT ((hf_cont.mul (ha_cont k)).const_mul _)
      have houter :
          ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, K t s * f t * f s =
            ∫ t in (0 : ℝ)..T,
              ((∫ s in (0 : ℝ)..T, B t s * f t * f s) -
                ∑ k ∈ Finset.range N, (f t * a k t / lam k) * c k) :=
        intervalIntegral.integral_congr fun t ht ↦
          hinner t (by rw [Set.uIcc_of_le hT.le] at ht; exact ht)
      have hBf_prod_int : IntervalIntegrable (fun t : ℝ ↦ ∫ s in (0 : ℝ)..T, B t s * f t * f s)
          volume 0 T := by
        refine intervalIntegrable_Icc hT ((hf_cont.mul hBf_cont).congr fun t _ ↦ ?_)
        dsimp only [Pi.mul_apply]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      have htail_int : IntervalIntegrable
          (fun t : ℝ ↦ ∑ k ∈ Finset.range N, (f t * a k t / lam k) * c k) volume 0 T :=
        intervalIntegrable_Icc hT (continuousOn_finset_sum' fun k _ ↦
          (((hf_cont.mul (ha_cont k)).div_const _).mul_const _))
      rw [houter, intervalIntegral.integral_sub hBf_prod_int htail_int,
        intervalIntegral_finset_sum']
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hre : (fun t : ℝ ↦ (f t * a k t / lam k) * c k) =
            fun t : ℝ ↦ (c k / lam k) * (f t * a k t) := by
          ext t; ring
        rw [hre, intervalIntegral.integral_const_mul]; dsimp [c]; ring
      · intro k _
        exact intervalIntegrable_Icc hT (((hf_cont.mul (ha_cont k)).div_const _).mul_const _)
    rw [hK_eq, ← hBg_eq]
    exact hB_psd g hg_cont
  intro t ht
  have h0 := hK_nonneg t ht
  dsimp [K] at h0
  have hsq : ∀ k : ℕ, a k t * a k t / lam k = a k t ^ 2 / lam k := fun k ↦ by ring
  simp_rw [hsq] at h0
  linarith

private lemma tendstoUniformlyOn_sum_mul_of_l2 {u : ℕ → ℝ} {v : ℕ → ℝ → ℝ}
    {S : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : Summable (fun k : ℕ ↦ (u k) ^ 2))
    (hv_bdd : ∀ N : ℕ, ∀ x ∈ S, ∑ k ∈ Finset.range N, (v k x) ^ 2 ≤ C) :
    (∀ x ∈ S, Summable (fun k : ℕ ↦ u k * v k x)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ S,
        |∑ k ∈ Finset.range n, u k * v k x - ∑' k : ℕ, u k * v k x| < ε) := by
  have hv_sum : ∀ x ∈ S, Summable (fun k : ℕ ↦ (v k x) ^ 2) := fun x hx ↦
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (fun N ↦ hv_bdd N x hx)
  have huv_sum : ∀ x ∈ S, Summable (fun k : ℕ ↦ u k * v k x) := by
    intro x hx
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (((hu.add (hv_sum x hx)).div_const 2))
    have h1 : |u k * v k x| ≤ ((u k) ^ 2 + (v k x) ^ 2) / 2 := by
      have h2 := two_mul_le_add_sq |u k| |v k x|
      rw [sq_abs, sq_abs, mul_assoc, ← abs_mul] at h2
      linarith
    exact h1
  refine ⟨huv_sum, ?_⟩
  intro ε hε
  have htail_tendsto : Tendsto (fun n : ℕ ↦ (∑' k : ℕ, (u k) ^ 2) -
      ∑ k ∈ Finset.range n, (u k) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (∑' k : ℕ, (u k) ^ 2) -
        ∑ k ∈ Finset.range n, (u k) ^ 2) atTop
        (𝓝 ((∑' k : ℕ, (u k) ^ 2) - (∑' k : ℕ, (u k) ^ 2))) :=
      tendsto_const_nhds.sub hu.hasSum.tendsto_sum_nat
    rwa [sub_self] at h1
  let Bnd : ℝ := Real.sqrt C + 1
  have hBnd_pos : 0 < Bnd := by positivity
  have hδ_pos : 0 < (ε / Bnd) ^ 2 := sq_pos_of_pos (div_pos hε hBnd_pos)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tendsto) ((ε / Bnd) ^ 2) hδ_pos
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  have htail_bound : (∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2 < (ε / Bnd) ^ 2 := by
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hdist
    · exact hdist
    · exact sub_nonneg.mpr (hu.sum_le_tsum (Finset.range n) fun k _ ↦ sq_nonneg _)
  have hlim : Tendsto (fun m : ℕ ↦ |∑ k ∈ Finset.range n, u k * v k x -
      ∑ k ∈ Finset.range m, u k * v k x|) atTop
      (𝓝 |∑ k ∈ Finset.range n, u k * v k x - ∑' k : ℕ, u k * v k x|) :=
    (tendsto_const_nhds.sub (huv_sum x hx).hasSum.tendsto_sum_nat).abs
  have hbound : ∀ᶠ m in atTop,
      |∑ k ∈ Finset.range n, u k * v k x - ∑ k ∈ Finset.range m, u k * v k x| ≤
        Real.sqrt ((∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2) * Real.sqrt C := by
    rw [eventually_atTop]
    refine ⟨n, fun m hm ↦ ?_⟩
    have hsub_eq : ∑ k ∈ Finset.range m, u k * v k x - ∑ k ∈ Finset.range n, u k * v k x =
        ∑ k ∈ Finset.Ico n m, u k * v k x := by
      rw [← Finset.sum_range_add_sum_Ico _ hm, add_sub_cancel_left]
    rw [abs_sub_comm, hsub_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico n m) u (fun k ↦ v k x)
    have hu_ico : ∑ k ∈ Finset.Ico n m, (u k) ^ 2 ≤
        (∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2 := by
      have h1 : ∑ k ∈ Finset.range n, (u k) ^ 2 + ∑ k ∈ Finset.Ico n m, (u k) ^ 2 =
          ∑ k ∈ Finset.range m, (u k) ^ 2 := Finset.sum_range_add_sum_Ico _ hm
      have h2 := hu.sum_le_tsum (Finset.range m) (fun _ _ ↦ sq_nonneg _)
      linarith
    have hv_ico : ∑ k ∈ Finset.Ico n m, (v k x) ^ 2 ≤ C := by
      have h1 : ∑ k ∈ Finset.Ico n m, (v k x) ^ 2 ≤ ∑ k ∈ Finset.range m, (v k x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun _ _ _ ↦ sq_nonneg _
      exact h1.trans (hv_bdd m x hx)
    have hsq_le : (∑ k ∈ Finset.Ico n m, u k * v k x) ^ 2 ≤
        ((∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2) * C :=
      hcs.trans (mul_le_mul hu_ico hv_ico (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sub_nonneg.mpr (hu.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _)))
    have hrhs_sq :
        (Real.sqrt ((∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2) * Real.sqrt C) ^ 2 =
          ((∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2) * C := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr
        (hu.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _)), Real.sq_sqrt hC]
    rw [← hrhs_sq] at hsq_le
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
  have hle_fin :
      |∑ k ∈ Finset.range n, u k * v k x - ∑' k : ℕ, u k * v k x| ≤
        Real.sqrt ((∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2) * Real.sqrt C :=
    le_of_tendsto hlim hbound
  have hsqrt_lt :
      Real.sqrt ((∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2) < ε / Bnd := by
    rw [← Real.sqrt_sq (div_pos hε hBnd_pos).le]
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (hu.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _))
      htail_bound
  have hlt_eps :
      Real.sqrt ((∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2) * Real.sqrt C < ε := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg C) with hC0 | hCpos
    · rw [← hC0, mul_zero]; exact hε
    · calc Real.sqrt ((∑' k : ℕ, (u k) ^ 2) - ∑ k ∈ Finset.range n, (u k) ^ 2) * Real.sqrt C
          < (ε / Bnd) * Real.sqrt C := mul_lt_mul_of_pos_right hsqrt_lt hCpos
        _ ≤ (ε / Bnd) * Bnd := mul_le_mul_of_nonneg_left (by dsimp [Bnd]; linarith) (by positivity)
        _ = ε := div_mul_cancel₀ ε hBnd_pos.ne'
  exact hle_fin.trans_lt hlt_eps

end MercerHelpers

section MainMercerTheorems

/-- **Mercer's diagonal identity**: on `[0, T]` (`0 < T`), for a continuous symmetric positive
semidefinite kernel `B` with complete orthonormal Fredholm eigenpairs `(a k, lam k)`,
`B t t = ∑' k : ℕ, a k t ^ 2 / lam k` holds pointwise for all `t ∈ [0, T]`.
Established under standard Lean axioms. -/
theorem mercer_diag_eq_tsum {T : ℝ} (hT : 0 < T) {B : ℝ → ℝ → ℝ}
    (hB_cont : ContinuousOn (Function.uncurry B) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T))
    (hB_symm : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, B t s = B s t)
    (hB_psd : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * f t * f s)
    {a : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    (ha_eigen : ∀ k : ℕ, IsFredholmEigenpair T B (a k) (lam k))
    (ha_cont : ∀ k : ℕ, ContinuousOn (a k) (Set.Icc (0 : ℝ) T))
    (ha_ortho : ∀ k m : ℕ, ∫ t in (0 : ℝ)..T, a k t * a m t = if k = m then 1 else 0)
    (ha_complete : ∀ u : ℝ → ℝ, ContinuousOn u (Set.Icc (0 : ℝ) T) →
      (∀ k : ℕ, ∫ t in (0 : ℝ)..T, u t * a k t = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∫ s in (0 : ℝ)..T, B t s * u s = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, B t t = ∑' k : ℕ, a k t ^ 2 / lam k := by
  have hpartial : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∑ k ∈ Finset.range N, a k t ^ 2 / lam k ≤ B t t :=
    mercer_partial_sum_le hT hB_cont hB_symm hB_psd ha_eigen ha_cont ha_ortho
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  have hBdiag_cont : ContinuousOn (fun t : ℝ ↦ B t t) (Set.Icc (0 : ℝ) T) :=
    hB_cont.comp (Continuous.continuousOn (continuous_id.prodMk continuous_id))
      fun t ht ↦ ⟨ht, ht⟩
  obtain ⟨M_B, hM_B⟩ := (hcomp.image_of_continuousOn hBdiag_cont).bddAbove
  let M : ℝ := max M_B 0
  have hM_nn : 0 ≤ M := le_max_right M_B 0
  have hB_le_M : ∀ t ∈ Set.Icc (0 : ℝ) T, B t t ≤ M := fun t ht ↦
    (hM_B ⟨t, ht, rfl⟩).trans (le_max_left M_B 0)
  have hdiag_sum : ∀ t ∈ Set.Icc (0 : ℝ) T, Summable (fun k : ℕ ↦ a k t ^ 2 / lam k) := by
    intro t ht
    refine summable_of_sum_range_le (fun k ↦ ?_) (fun N ↦ hpartial N t ht)
    exact div_nonneg (sq_nonneg _) (ha_eigen k).1.le
  have hinv_lam_sum : Summable (fun k : ℕ ↦ 1 / lam k) := by
    refine summable_of_sum_range_le (c := ∫ t in (0 : ℝ)..T, B t t)
      (fun k ↦ div_nonneg zero_le_one (ha_eigen k).1.le) fun N ↦ ?_
    have hint_le : ∫ t in (0 : ℝ)..T, ∑ k ∈ Finset.range N, a k t ^ 2 / lam k ≤
        ∫ t in (0 : ℝ)..T, B t t :=
      intervalIntegral.integral_mono_on hT.le
        (intervalIntegrable_Icc hT (continuousOn_finset_sum' fun k _ ↦
          ((ha_cont k).pow 2).div_const _))
        (intervalIntegrable_Icc hT hBdiag_cont)
        (fun t ht ↦ hpartial N t ht)
    have hsum_eq : ∫ t in (0 : ℝ)..T, ∑ k ∈ Finset.range N, a k t ^ 2 / lam k =
        ∑ k ∈ Finset.range N, 1 / lam k := by
      rw [intervalIntegral_finset_sum']
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrew : (fun t : ℝ ↦ a k t ^ 2 / lam k) =
            fun t : ℝ ↦ (1 / lam k) * (a k t * a k t) := by
          ext t; ring
        rw [hrew, intervalIntegral.integral_const_mul, ha_ortho k k]; simp
      · intro k _
        exact intervalIntegrable_Icc hT (((ha_cont k).pow 2).div_const _)
    exact hsum_eq ▸ hint_le
  intro t₀ ht₀
  let u : ℕ → ℝ := fun k ↦ a k t₀ / Real.sqrt (lam k)
  let v : ℕ → ℝ → ℝ := fun k s ↦ a k s / Real.sqrt (lam k)
  have hu_sq : ∀ k : ℕ, (u k) ^ 2 = a k t₀ ^ 2 / lam k := fun k ↦ by
    dsimp [u]; rw [div_pow, Real.sq_sqrt (ha_eigen k).1.le]
  have hv_sq : ∀ k : ℕ, ∀ s : ℝ, (v k s) ^ 2 = a k s ^ 2 / lam k := fun k s ↦ by
    dsimp [v]; rw [div_pow, Real.sq_sqrt (ha_eigen k).1.le]
  have huv_eq : ∀ k : ℕ, ∀ s : ℝ, u k * v k s = a k t₀ * a k s / lam k := fun k s ↦ by
    dsimp [u, v]
    have hsq : Real.sqrt (lam k) * Real.sqrt (lam k) = lam k :=
      Real.mul_self_sqrt (ha_eigen k).1.le
    calc (a k t₀ / Real.sqrt (lam k)) * (a k s / Real.sqrt (lam k))
        = (a k t₀ * a k s) / (Real.sqrt (lam k) * Real.sqrt (lam k)) := by ring
      _ = a k t₀ * a k s / lam k := by rw [hsq]
  obtain ⟨hS_sum, hS_unif⟩ := tendstoUniformlyOn_sum_mul_of_l2 hM_nn
    ((hdiag_sum t₀ ht₀).congr fun k ↦ (hu_sq k).symm)
    (fun N s hs ↦ by
      have hsum : ∑ k ∈ Finset.range N, (v k s) ^ 2 = ∑ k ∈ Finset.range N, a k s ^ 2 / lam k :=
        Finset.sum_congr rfl fun k _ ↦ hv_sq k s
      rw [hsum]
      exact (hpartial N s hs).trans (hB_le_M s hs))
  let S : ℝ → ℝ := fun s ↦ ∑' k : ℕ, a k t₀ * a k s / lam k
  let R : ℝ → ℝ := fun s ↦ B t₀ s - S s
  have hS_cont : ContinuousOn S (Set.Icc (0 : ℝ) T) := by
    have hS_eq : S = fun s ↦ ∑' k : ℕ, u k * v k s := by
      ext s; exact tsum_congr fun k ↦ (huv_eq k s).symm
    rw [hS_eq]
    refine continuousOn_of_tendstoUniformlyOn (fun n ↦ ?_) hS_unif
    exact continuousOn_finset_sum' fun k _ ↦ ((ha_cont k).div_const _).const_mul _
  have hBt₀_cont : ContinuousOn (fun s : ℝ ↦ B t₀ s) (Set.Icc (0 : ℝ) T) :=
    hB_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      (fun s hs ↦ ⟨ht₀, hs⟩)
  have hR_cont : ContinuousOn R (Set.Icc (0 : ℝ) T) := hBt₀_cont.sub hS_cont
  have hortho_int : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
      ∫ s in (0 : ℝ)..T, R s * f s = 0 := by
    intro f hf_cont
    let c : ℕ → ℝ := fun k ↦ ∫ s in (0 : ℝ)..T, f s * a k s
    have hc_sum : Summable (fun k : ℕ ↦ (c k) ^ 2) := by
      refine summable_of_sum_range_le (c := ∫ s in (0 : ℝ)..T, f s ^ 2)
        (fun _ ↦ sq_nonneg _) fun N ↦ ?_
      have hsq_nn : 0 ≤ ∫ s in (0 : ℝ)..T, (f s - ∑ k ∈ Finset.range N, c k * a k s) ^ 2 :=
        intervalIntegral.integral_nonneg hT.le fun s _ ↦ sq_nonneg _
      have hf_sum_cont : ContinuousOn (fun s ↦ ∑ k ∈ Finset.range N, c k * a k s)
          (Set.Icc (0 : ℝ) T) :=
        continuousOn_finset_sum' fun k _ ↦ (ha_cont k).const_mul (c k)
      have hdiff_sq :
          (fun s : ℝ ↦ (f s - ∑ k ∈ Finset.range N, c k * a k s) ^ 2) =
            fun s : ℝ ↦ f s ^ 2 - 2 * ∑ k ∈ Finset.range N, c k * (f s * a k s) +
              (∑ k ∈ Finset.range N, c k * a k s) ^ 2 := by
        ext s
        have h1 : ∑ k ∈ Finset.range N, c k * (f s * a k s) =
            f s * ∑ k ∈ Finset.range N, c k * a k s := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1]; ring
      have hint_sq :
          ∫ s in (0 : ℝ)..T, (∑ k ∈ Finset.range N, c k * a k s) ^ 2 =
            ∑ k ∈ Finset.range N, (c k) ^ 2 := by
        have hrew : (fun s : ℝ ↦ (∑ k ∈ Finset.range N, c k * a k s) ^ 2) =
            fun s : ℝ ↦ ∑ k ∈ Finset.range N,
              c k * ∑ m ∈ Finset.range N, c m * (a k s * a m s) := by
          ext s; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hrew, intervalIntegral_finset_sum']
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum']
          · have hkm : ∑ m ∈ Finset.range N, c m * ∫ s in (0 : ℝ)..T, a k s * a m s = c k := by
              have hterm : ∀ m : ℕ, c m * ∫ s in (0 : ℝ)..T, a k s * a m s =
                  if m = k then c k else 0 := fun m ↦ by
                rw [ha_ortho k m]
                by_cases hmk : m = k
                · subst hmk; simp
                · simp [Ne.symm hmk, hmk]
              simp [hterm, Finset.mem_range.mp hk]
            have hinterm : (fun m : ℕ ↦ c m * ∫ s in (0 : ℝ)..T, a k s * a m s) =
                fun m ↦ ∫ s in (0 : ℝ)..T, c m * (a k s * a m s) := by
              ext m; rw [intervalIntegral.integral_const_mul]
            rw [← hinterm, hkm, sq]
          · intro m _
            exact intervalIntegrable_Icc hT (((ha_cont k).mul (ha_cont m)).const_mul _)
        · intro k _
          exact intervalIntegrable_Icc hT ((continuousOn_finset_sum' fun m _ ↦
            ((ha_cont k).mul (ha_cont m)).const_mul _).const_mul _)
      have hi1 : IntervalIntegrable (fun s : ℝ ↦ f s ^ 2) volume 0 T :=
        intervalIntegrable_Icc hT (hf_cont.pow 2)
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ 2 * ∑ k ∈ Finset.range N, c k * (f s * a k s))
          volume 0 T :=
        intervalIntegrable_Icc hT ((continuousOn_finset_sum' fun k _ ↦
          (hf_cont.mul (ha_cont k)).const_mul (c k)).const_mul 2)
      have hi3 : IntervalIntegrable (fun s : ℝ ↦ (∑ k ∈ Finset.range N, c k * a k s) ^ 2)
          volume 0 T :=
        intervalIntegrable_Icc hT (hf_sum_cont.pow 2)
      have hsub12 : IntervalIntegrable
          (fun s : ℝ ↦ f s ^ 2 - 2 * ∑ k ∈ Finset.range N, c k * (f s * a k s)) volume 0 T :=
        hi1.sub hi2
      rw [hdiff_sq, intervalIntegral.integral_add hsub12 hi3,
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral_finset_sum', hint_sq] at hsq_nn
      · have hcross : ∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..T, c k * (f s * a k s) =
            ∑ k ∈ Finset.range N, (c k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, sq]
        rw [hcross] at hsq_nn
        linarith
      · intro k _
        exact intervalIntegrable_Icc hT ((hf_cont.mul (ha_cont k)).const_mul _)
    let C_inv : ℝ := ∑' j : ℕ, 1 / lam j
    have hC_inv_nn : 0 ≤ C_inv := tsum_nonneg fun j ↦ div_nonneg zero_le_one (ha_eigen j).1.le
    let w : ℕ → ℝ → ℝ := fun k t ↦ a k t / lam k
    have hw_bdd : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∑ k ∈ Finset.range N, (w k t) ^ 2 ≤ C_inv * M := by
      intro N t ht
      have hterm : ∀ k : ℕ, (w k t) ^ 2 ≤ C_inv * (a k t ^ 2 / lam k) := fun k ↦ by
        dsimp [w]
        have h1lam : 1 / lam k ≤ C_inv :=
          hinv_lam_sum.le_tsum k (fun j _ ↦ div_nonneg zero_le_one (ha_eigen j).1.le)
        calc (a k t / lam k) ^ 2
            = (1 / lam k) * (a k t ^ 2 / lam k) := by ring
          _ ≤ C_inv * (a k t ^ 2 / lam k) :=
              mul_le_mul_of_nonneg_right h1lam (div_nonneg (sq_nonneg _) (ha_eigen k).1.le)
      calc ∑ k ∈ Finset.range N, (w k t) ^ 2
          ≤ ∑ k ∈ Finset.range N, C_inv * (a k t ^ 2 / lam k) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = C_inv * ∑ k ∈ Finset.range N, a k t ^ 2 / lam k := by rw [← Finset.mul_sum]
        _ ≤ C_inv * M := mul_le_mul_of_nonneg_left ((hpartial N t ht).trans (hB_le_M t ht))
            hC_inv_nn
    obtain ⟨hcw_sum, hcw_unif⟩ := tendstoUniformlyOn_sum_mul_of_l2 (mul_nonneg hC_inv_nn hM_nn)
      hc_sum hw_bdd
    let fM : ℕ → ℝ → ℝ := fun N s ↦ f s - ∑ k ∈ Finset.range N, c k * a k s
    let uM : ℕ → ℝ → ℝ := fun N t ↦ ∫ s in (0 : ℝ)..T, B t s * fM N s
    let uLim : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..T, B t s * f s) - ∑' k : ℕ, c k * (a k t / lam k)
    have hBf_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..T, B t s * f s) (Set.Icc (0 : ℝ) T) :=
      continuousOn_intervalIntegral_kernel hT hB_cont hf_cont
    have huM_eq : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        uM N t = (∫ s in (0 : ℝ)..T, B t s * f s) -
          ∑ k ∈ Finset.range N, c k * (a k t / lam k) := by
      intro N t ht
      dsimp [uM, fM]
      have hBt : ContinuousOn (fun s ↦ B t s) (Set.Icc (0 : ℝ) T) :=
        hB_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
          (fun s hs ↦ ⟨ht, hs⟩)
      have hsplit : (fun s : ℝ ↦ B t s * (f s - ∑ k ∈ Finset.range N, c k * a k s)) =
          fun s : ℝ ↦ B t s * f s - ∑ k ∈ Finset.range N, c k * (B t s * a k s) := by
        ext s; rw [mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hBtf : IntervalIntegrable (fun s : ℝ ↦ B t s * f s) volume 0 T :=
        intervalIntegrable_Icc hT (hBt.mul hf_cont)
      have hBtsum : IntervalIntegrable (fun s : ℝ ↦ ∑ k ∈ Finset.range N, c k * (B t s * a k s))
          volume 0 T :=
        intervalIntegrable_Icc hT (continuousOn_finset_sum' fun k _ ↦
          (hBt.mul (ha_cont k)).const_mul _)
      rw [hsplit, intervalIntegral.integral_sub hBtf hBtsum, intervalIntegral_finset_sum']
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
        have hlam := (ha_eigen k).1
        have heq := (ha_eigen k).2 t ht
        have hB_eq : ∫ s in (0 : ℝ)..T, B t s * a k s = a k t / lam k := by
          rw [eq_div_iff hlam.ne', mul_comm, ← heq]
        rw [hB_eq]
      · intro k _
        exact intervalIntegrable_Icc hT ((hBt.mul (ha_cont k)).const_mul _)
    have huM_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) T,
        |uM n t - uLim t| < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hcw_unif ε hε
      refine ⟨N, fun n hn t ht ↦ ?_⟩
      rw [huM_eq n t ht]
      dsimp [uLim]
      have hsub_eq : ((∫ s in (0 : ℝ)..T, B t s * f s) - ∑ k ∈ Finset.range n, c k * w k t) -
          ((∫ s in (0 : ℝ)..T, B t s * f s) - ∑' k : ℕ, c k * w k t) =
          -(∑ k ∈ Finset.range n, c k * w k t - ∑' k : ℕ, c k * w k t) := by ring
      rw [hsub_eq, abs_neg]
      exact hN n hn t ht
    have huM_cont : ∀ n : ℕ, ContinuousOn (uM n) (Set.Icc (0 : ℝ) T) := fun n ↦
      continuousOn_intervalIntegral_kernel hT hB_cont
        (hf_cont.sub (continuousOn_finset_sum' fun k _ ↦ (ha_cont k).const_mul (c k)))
    have huLim_cont : ContinuousOn uLim (Set.Icc (0 : ℝ) T) :=
      continuousOn_of_tendstoUniformlyOn huM_cont huM_unif
    have huM_ortho : ∀ m n : ℕ, m < n → ∫ t in (0 : ℝ)..T, uM n t * a m t = 0 := by
      intro m n hmn
      have hfM_cont : ContinuousOn (fM n) (Set.Icc (0 : ℝ) T) :=
        hf_cont.sub (continuousOn_finset_sum' fun k _ ↦ (ha_cont k).const_mul (c k))
      have hprod_cont : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2 * fM n p.2 * a m p.1)
          (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
        (hB_cont.mul (hfM_cont.comp continuousOn_snd fun _ hp ↦ hp.2)).mul
          ((ha_cont m).comp continuousOn_fst fun _ hp ↦ hp.1)
      have hlhs :
          ∫ t in (0 : ℝ)..T, uM n t * a m t =
            ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * fM n s * a m t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp [uM]
        rw [← intervalIntegral.integral_mul_const]
      rw [hlhs, intervalIntegral_swap_of_continuousOn hT hprod_cont]
      have hinner : ∀ s ∈ Set.Icc (0 : ℝ) T,
          ∫ t in (0 : ℝ)..T, B t s * fM n s * a m t = (fM n s / lam m) * a m s := by
        intro s hs
        have hsym_eq :
            ∫ t in (0 : ℝ)..T, B t s * fM n s * a m t =
              ∫ t in (0 : ℝ)..T, fM n s * (B s t * a m t) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hT.le] at ht
          rw [hB_symm t ht s hs]; ring
        rw [hsym_eq, intervalIntegral.integral_const_mul]
        have hlam := (ha_eigen m).1
        have heq := (ha_eigen m).2 s hs
        have hB_eq : ∫ t in (0 : ℝ)..T, B s t * a m t = a m s / lam m := by
          rw [eq_div_iff hlam.ne', mul_comm, ← heq]
        rw [hB_eq]
        ring
      have houter :
          ∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, B t s * fM n s * a m t =
            (1 / lam m) * ∫ s in (0 : ℝ)..T, fM n s * a m s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hT.le] at hs
        rw [hinner s hs]; ring
      rw [houter]
      have hfM_ortho : ∫ s in (0 : ℝ)..T, fM n s * a m s = 0 := by
        dsimp [fM]
        have hsplit : (fun s : ℝ ↦ (f s - ∑ k ∈ Finset.range n, c k * a k s) * a m s) =
            fun s : ℝ ↦ f s * a m s - ∑ k ∈ Finset.range n, c k * (a k s * a m s) := by
          ext s; rw [sub_mul, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hfa : IntervalIntegrable (fun s : ℝ ↦ f s * a m s) volume 0 T :=
          intervalIntegrable_Icc hT (hf_cont.mul (ha_cont m))
        have hsum_fa : IntervalIntegrable
            (fun s : ℝ ↦ ∑ k ∈ Finset.range n, c k * (a k s * a m s)) volume 0 T :=
          intervalIntegrable_Icc hT (continuousOn_finset_sum' fun k _ ↦
            ((ha_cont k).mul (ha_cont m)).const_mul _)
        rw [hsplit, intervalIntegral.integral_sub hfa hsum_fa, intervalIntegral_finset_sum']
        · have hkm : ∑ k ∈ Finset.range n, ∫ s in (0 : ℝ)..T, c k * (a k s * a m s) = c m := by
            have hterm : ∀ k : ℕ, ∫ s in (0 : ℝ)..T, c k * (a k s * a m s) =
                if k = m then c m else 0 := fun k ↦ by
              rw [intervalIntegral.integral_const_mul, ha_ortho k m]
              by_cases hkm_eq : k = m
              · subst hkm_eq; simp
              · simp [hkm_eq]
            simp [hterm, hmn]
          rw [hkm]; dsimp [c]; ring
        · intro k _
          exact intervalIntegrable_Icc hT (((ha_cont k).mul (ha_cont m)).const_mul _)
      rw [hfM_ortho, mul_zero]
    have huLim_ortho : ∀ m : ℕ, ∫ t in (0 : ℝ)..T, uLim t * a m t = 0 := by
      intro m
      obtain ⟨M_a, hM_a⟩ := (hcomp.image_of_continuousOn (ha_cont m).abs).bddAbove
      let B_a : ℝ := max M_a 0 + 1
      have hBa_pos : 0 < B_a := by
        have hnn : 0 ≤ max M_a 0 := le_max_right _ _
        linarith
      have ha_le : ∀ t ∈ Set.Icc (0 : ℝ) T, |a m t| ≤ B_a := fun t ht ↦ by
        have h1 : |a m t| ≤ max M_a 0 := (hM_a ⟨t, ht, rfl⟩).trans (le_max_left _ _)
        linarith
      have hprod_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) T,
          |uM n t * a m t - uLim t * a m t| < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := huM_unif (ε / B_a) (div_pos hε hBa_pos)
        refine ⟨N, fun n hn t ht ↦ ?_⟩
        rw [← sub_mul, abs_mul]
        calc |uM n t - uLim t| * |a m t|
            ≤ |uM n t - uLim t| * B_a := mul_le_mul_of_nonneg_left (ha_le t ht) (abs_nonneg _)
          _ < (ε / B_a) * B_a := mul_lt_mul_of_pos_right (hN n hn t ht) hBa_pos
          _ = ε := div_mul_cancel₀ ε hBa_pos.ne'
      have htend := intervalIntegral_tendsto_of_uniform hT
        (fun n ↦ intervalIntegrable_Icc hT ((huM_cont n).mul (ha_cont m)))
        (intervalIntegrable_Icc hT (huLim_cont.mul (ha_cont m))) hprod_unif
      have hev : ∀ᶠ n in atTop, ∫ t in (0 : ℝ)..T, uM n t * a m t = 0 :=
        eventually_atTop.mpr ⟨m + 1, fun n hn ↦ huM_ortho m n hn⟩
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hBuLim : ∀ s ∈ Set.Icc (0 : ℝ) T, ∫ t in (0 : ℝ)..T, B s t * uLim t = 0 :=
      ha_complete uLim huLim_cont huLim_ortho
    have huLim_uM_zero : ∀ n : ℕ, ∫ t in (0 : ℝ)..T, uLim t * uM n t = 0 := by
      intro n
      have hfM_cont : ContinuousOn (fM n) (Set.Icc (0 : ℝ) T) :=
        hf_cont.sub (continuousOn_finset_sum' fun k _ ↦ (ha_cont k).const_mul (c k))
      have hprod_cont : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2 * fM n p.2 * uLim p.1)
          (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
        (hB_cont.mul (hfM_cont.comp continuousOn_snd fun _ hp ↦ hp.2)).mul
          (huLim_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
      have hlhs :
          ∫ t in (0 : ℝ)..T, uLim t * uM n t =
            ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * fM n s * uLim t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp [uM]; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hlhs, intervalIntegral_swap_of_continuousOn hT hprod_cont]
      have hinner0 : ∀ s ∈ Set.Icc (0 : ℝ) T,
          ∫ t in (0 : ℝ)..T, B t s * fM n s * uLim t = 0 := by
        intro s hs
        have hsym :
            ∫ t in (0 : ℝ)..T, B t s * fM n s * uLim t =
              ∫ t in (0 : ℝ)..T, fM n s * (B s t * uLim t) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hT.le] at ht
          rw [hB_symm t ht s hs]; ring
        rw [hsym, intervalIntegral.integral_const_mul, hBuLim s hs, mul_zero]
      have hzero :
          ∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, B t s * fM n s * uLim t =
            ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hT.le] at hs; exact hinner0 s hs
      rw [hzero, intervalIntegral.integral_zero]
    have huLim_sq_zero : ∫ t in (0 : ℝ)..T, uLim t * uLim t = 0 := by
      obtain ⟨M_u, hM_u⟩ := (hcomp.image_of_continuousOn huLim_cont.abs).bddAbove
      let B_u : ℝ := max M_u 0 + 1
      have hBu_pos : 0 < B_u := by
        have hnn : 0 ≤ max M_u 0 := le_max_right _ _
        linarith
      have hu_le : ∀ t ∈ Set.Icc (0 : ℝ) T, |uLim t| ≤ B_u := fun t ht ↦ by
        have h1 : |uLim t| ≤ max M_u 0 := (hM_u ⟨t, ht, rfl⟩).trans (le_max_left _ _)
        linarith
      have hprod_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) T,
          |uLim t * uM n t - uLim t * uLim t| < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := huM_unif (ε / B_u) (div_pos hε hBu_pos)
        refine ⟨N, fun n hn t ht ↦ ?_⟩
        rw [← mul_sub, abs_mul]
        calc |uLim t| * |uM n t - uLim t|
            ≤ B_u * |uM n t - uLim t| := mul_le_mul_of_nonneg_right (hu_le t ht) (abs_nonneg _)
          _ < B_u * (ε / B_u) := mul_lt_mul_of_pos_left (hN n hn t ht) hBu_pos
          _ = ε := mul_div_cancel₀ ε hBu_pos.ne'
      have htend :
          Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..T, uLim t * uM n t) atTop
            (𝓝 (∫ t in (0 : ℝ)..T, uLim t * uLim t)) :=
        intervalIntegral_tendsto_of_uniform hT
          (fun n ↦ intervalIntegrable_Icc hT (huLim_cont.mul (huM_cont n)))
          (intervalIntegrable_Icc hT (huLim_cont.mul huLim_cont)) hprod_unif
      have hev : (fun n : ℕ ↦ ∫ t in (0 : ℝ)..T, uLim t * uM n t) = fun _ ↦ 0 :=
        funext huLim_uM_zero
      rw [hev] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have huLim_t0 : uLim t₀ = 0 := by
      by_contra hne
      have hpos : 0 < uLim t₀ * uLim t₀ := mul_self_pos.mpr hne
      have hint_pos : 0 < ∫ t in (0 : ℝ)..T, uLim t * uLim t :=
        intervalIntegral.integral_pos hT (huLim_cont.mul huLim_cont)
          (fun t _ ↦ mul_self_nonneg (uLim t)) ⟨t₀, ht₀, hpos⟩
      linarith
    have hBf_eq_sum : ∫ s in (0 : ℝ)..T, B t₀ s * f s = ∑' k : ℕ, c k * (a k t₀ / lam k) := by
      dsimp [uLim] at huLim_t0; linarith
    have hS_int_eq : ∫ s in (0 : ℝ)..T, S s * f s = ∑' k : ℕ, c k * (a k t₀ / lam k) := by
      obtain ⟨M_f, hM_f⟩ := (hcomp.image_of_continuousOn hf_cont.abs).bddAbove
      let B_f : ℝ := max M_f 0 + 1
      have hBf_pos : 0 < B_f := by
        have hnn : 0 ≤ max M_f 0 := le_max_right _ _
        linarith
      have hf_le : ∀ s ∈ Set.Icc (0 : ℝ) T, |f s| ≤ B_f := fun s hs ↦ by
        have h1 : |f s| ≤ max M_f 0 := (hM_f ⟨s, hs, rfl⟩).trans (le_max_left _ _)
        linarith
      let F : ℕ → ℝ → ℝ := fun n s ↦ (∑ k ∈ Finset.range n, a k t₀ * a k s / lam k) * f s
      have hF_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s ∈ Set.Icc (0 : ℝ) T,
          |F n s - S s * f s| < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := hS_unif (ε / B_f) (div_pos hε hBf_pos)
        refine ⟨N, fun n hn s hs ↦ ?_⟩
        dsimp [F, S]
        rw [← sub_mul, abs_mul]
        have hN_eq : |∑ k ∈ Finset.range n, u k * v k s - ∑' k : ℕ, u k * v k s| =
            |∑ k ∈ Finset.range n, a k t₀ * a k s / lam k - ∑' k : ℕ, a k t₀ * a k s / lam k| := by
          simp_rw [huv_eq]
        rw [← hN_eq]
        calc |∑ k ∈ Finset.range n, u k * v k s - ∑' k : ℕ, u k * v k s| * |f s|
            ≤ |∑ k ∈ Finset.range n, u k * v k s - ∑' k : ℕ, u k * v k s| * B_f :=
              mul_le_mul_of_nonneg_left (hf_le s hs) (abs_nonneg _)
          _ < (ε / B_f) * B_f := mul_lt_mul_of_pos_right (hN n hn s hs) hBf_pos
          _ = ε := div_mul_cancel₀ ε hBf_pos.ne'
      have htend := intervalIntegral_tendsto_of_uniform hT
        (fun n ↦ intervalIntegrable_Icc hT
          ((continuousOn_finset_sum' fun k _ ↦
            ((ha_cont k).const_mul (a k t₀)).div_const (lam k)).mul hf_cont))
        (intervalIntegrable_Icc hT (hS_cont.mul hf_cont)) hF_unif
      have hF_int_eq : ∀ n : ℕ, ∫ s in (0 : ℝ)..T, F n s =
          ∑ k ∈ Finset.range n, c k * (a k t₀ / lam k) := by
        intro n
        have hrew : F n = fun s : ℝ ↦ ∑ k ∈ Finset.range n, (a k t₀ / lam k) * (f s * a k s) := by
          ext s; dsimp [F]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hrew, intervalIntegral_finset_sum']
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]; dsimp [c]; ring
        · intro k _
          exact intervalIntegrable_Icc hT ((hf_cont.mul (ha_cont k)).const_mul _)
      have htend' : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, c k * (a k t₀ / lam k))
          atTop (𝓝 (∫ s in (0 : ℝ)..T, S s * f s)) :=
        htend.congr hF_int_eq
      have hcw_t0 : Summable (fun k : ℕ ↦ c k * (a k t₀ / lam k)) := hcw_sum t₀ ht₀
      exact tendsto_nhds_unique htend' hcw_t0.hasSum.tendsto_sum_nat
    have hR_split : (fun s : ℝ ↦ R s * f s) = fun s : ℝ ↦ B t₀ s * f s - S s * f s := by
      ext s; dsimp [R]; ring
    have hBtf : IntervalIntegrable (fun s : ℝ ↦ B t₀ s * f s) volume 0 T :=
      intervalIntegrable_Icc hT (hBt₀_cont.mul hf_cont)
    have hSf : IntervalIntegrable (fun s : ℝ ↦ S s * f s) volume 0 T :=
      intervalIntegrable_Icc hT (hS_cont.mul hf_cont)
    rw [hR_split, intervalIntegral.integral_sub hBtf hSf, hBf_eq_sum, hS_int_eq, sub_self]
  have hRR : ∫ s in (0 : ℝ)..T, R s * R s = 0 := hortho_int R hR_cont
  have hRt₀ : R t₀ = 0 := by
    by_contra hne
    have hpos : 0 < R t₀ * R t₀ := mul_self_pos.mpr hne
    have hint_pos : 0 < ∫ s in (0 : ℝ)..T, R s * R s :=
      intervalIntegral.integral_pos hT (hR_cont.mul hR_cont) (fun s _ ↦ mul_self_nonneg (R s))
        ⟨t₀, ht₀, hpos⟩
    linarith
  dsimp [R, S] at hRt₀
  have hres : B t₀ t₀ = ∑' k : ℕ, a k t₀ * a k t₀ / lam k := sub_eq_zero.mp hRt₀
  refine hres.trans (tsum_congr fun k ↦ ?_)
  ring

/-- **Mercer diagonal summability** (`B`-independent view of the summability part of
`mercer_diag_eq_tsum`): `∑' k, a k t ^ 2 / lam k` converges for every `t ∈ [0, T]`.
Established under standard Lean axioms. -/
theorem mercer_diag_summable {T : ℝ} (hT : 0 < T) {B : ℝ → ℝ → ℝ}
    (hB_cont : ContinuousOn (Function.uncurry B) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T))
    (hB_symm : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, B t s = B s t)
    (hB_psd : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * f t * f s)
    {a : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    (ha_eigen : ∀ k : ℕ, IsFredholmEigenpair T B (a k) (lam k))
    (ha_cont : ∀ k : ℕ, ContinuousOn (a k) (Set.Icc (0 : ℝ) T))
    (ha_ortho : ∀ k m : ℕ, ∫ t in (0 : ℝ)..T, a k t * a m t = if k = m then 1 else 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, Summable (fun k : ℕ ↦ a k t ^ 2 / lam k) := by
  intro t ht
  refine summable_of_sum_range_le (c := B t t)
    (fun k ↦ div_nonneg (sq_nonneg _) (ha_eigen k).1.le) fun N ↦ ?_
  exact mercer_partial_sum_le hT hB_cont hB_symm hB_psd ha_eigen ha_cont ha_ortho N t ht

/-- **Positive semidefiniteness of a stochastic covariance kernel**:
if `B t s = ∫ ω, X t ω * X s ω ∂P` for `t, s ∈ [0, T]` with `X` measurable and square-integrable
on `[0, T] × Ω`, then `0 ≤ ∫ t in 0..T, ∫ s in 0..T, B t s * f t * f s` for every continuous
`f` on `[0, T]`. Established under standard Lean axioms. -/
theorem mercer_psd_of_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ} (hT : 0 < T) {B : ℝ → ℝ → ℝ} {X : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_l2 : Integrable (fun p : ℝ × Ω ↦ X p.1 p.2 ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hB_cov : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      B t s = ∫ ω, X t ω * X s ω ∂P) :
    ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * f t * f s := by
  intro f hf_cont
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hf_cont.abs).bddAbove
  let C : ℝ := max M 0
  have hC_nn : 0 ≤ C := le_max_right M 0
  have hf_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, |f t| ≤ C := fun t ht ↦
    (hM ⟨t, ht, rfl⟩).trans (le_max_left M 0)
  have hf_meas : AEStronglyMeasurable f μ := by
    have h1 : ContinuousOn f (Set.Ioc (0 : ℝ) T) := hf_cont.mono Set.Ioc_subset_Icc_self
    exact h1.aestronglyMeasurable measurableSet_Ioc
  have hG_meas : AEStronglyMeasurable (fun p : ℝ × Ω ↦ f p.1 * X p.1 p.2) (μ.prod P) :=
    (hf_meas.comp_fst).mul hX_meas
  have hae_fst : ∀ᵐ p : ℝ × Ω ∂(μ.prod P), p.1 ∈ Set.Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hG_l2 : Integrable (fun p : ℝ × Ω ↦ (f p.1 * X p.1 p.2) ^ 2) (μ.prod P) := by
    refine (hX_l2.const_mul (C ^ 2)).mono' (hG_meas.pow 2) ?_
    filter_upwards [hae_fst] with p hp
    have hpt : p.1 ∈ Set.Icc (0 : ℝ) T := Set.Ioc_subset_Icc_self hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have hsq : f p.1 ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using
        sq_le_sq.mpr (by rw [abs_of_nonneg hC_nn]; exact hf_bdd p.1 hpt)
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hG_int : Integrable (fun p : ℝ × Ω ↦ f p.1 * X p.1 p.2) (μ.prod P) := by
    have hconst : Integrable (fun _ : ℝ × Ω ↦ (1 : ℝ)) (μ.prod P) := integrable_const 1
    refine ((hG_l2.add hconst).div_const 2).mono' hG_meas (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f p.1 * X p.1 p.2| - 1), sq_abs (f p.1 * X p.1 p.2)]
  let Y : Ω → ℝ := fun ω ↦ ∫ s, f s * X s ω ∂μ
  have hY_int : Integrable Y P := hG_int.integral_prod_right
  have hG_l2_right : Integrable (fun ω : Ω ↦ ∫ s, (f s * X s ω) ^ 2 ∂μ) P :=
    hG_l2.integral_prod_right
  have hG_sq_ae : ∀ᵐ ω ∂P, Integrable (fun s : ℝ ↦ (f s * X s ω) ^ 2) μ :=
    hG_l2.prod_left_ae
  have hG_ae : ∀ᵐ ω ∂P, Integrable (fun s : ℝ ↦ f s * X s ω) μ :=
    hG_int.prod_left_ae
  have hY_sq_le : ∀ᵐ ω ∂P, Y ω ^ 2 ≤ T * ∫ s, (f s * X s ω) ^ 2 ∂μ := by
    filter_upwards [hG_sq_ae, hG_ae] with ω hsq_int hg_int
    let I1 : ℝ := ∫ s, f s * X s ω ∂μ
    have hm_nn : 0 ≤ ∫ s, (f s * X s ω - I1 / T) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun s : ℝ ↦ (f s * X s ω - I1 / T) ^ 2) =
        fun s ↦ ((f s * X s ω) ^ 2 - 2 * (I1 / T) * (f s * X s ω)) + (I1 / T) ^ 2 := by
      ext s; ring
    have hi2 : Integrable (fun s : ℝ ↦ 2 * (I1 / T) * (f s * X s ω)) μ := hg_int.const_mul _
    have hi3 : Integrable (fun _ : ℝ ↦ (I1 / T) ^ 2) μ := integrable_const _
    have hadd := integral_add (hsq_int.sub hi2) hi3
    have hsub := integral_sub hsq_int hi2
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    rw [hexp, hadd, hsub, integral_const_mul, integral_const] at hm_nn
    have hμ_real : μ.real Set.univ = T := by
      dsimp [μ]
      rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
    rw [smul_eq_mul, hμ_real] at hm_nn
    have hcalc : (∫ s, (f s * X s ω) ^ 2 ∂μ) - 2 * (I1 / T) * I1 + T * (I1 / T) ^ 2 =
        (∫ s, (f s * X s ω) ^ 2 ∂μ) - I1 ^ 2 / T := by
      field_simp [hT.ne']; ring
    rw [hcalc] at hm_nn
    have hdiv_le : I1 ^ 2 / T ≤ ∫ s, (f s * X s ω) ^ 2 ∂μ := by linarith
    exact (div_le_iff₀' hT).mp hdiv_le
  have hY_sq_int : Integrable (fun ω : Ω ↦ Y ω ^ 2) P := by
    refine (hG_l2_right.const_mul T).mono' (hY_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hY_sq_le] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω
  have hGY_int : Integrable (fun p : ℝ × Ω ↦ (f p.1 * X p.1 p.2) * Y p.2) (μ.prod P) := by
    have hY_prod : Integrable (fun p : ℝ × Ω ↦ Y p.2 ^ 2) (μ.prod P) :=
      hY_sq_int.comp_snd μ
    refine ((hG_l2.add hY_prod).div_const 2).mono'
      (hG_meas.mul hY_int.aestronglyMeasurable.comp_snd) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have h1 : 2 * |(f p.1 * X p.1 p.2) * Y p.2| ≤ (f p.1 * X p.1 p.2) ^ 2 + Y p.2 ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|f p.1 * X p.1 p.2| - |Y p.2|),
        sq_abs (f p.1 * X p.1 p.2), sq_abs (Y p.2)]
    linarith
  have hG_t_sq_ae : ∀ᵐ t ∂μ, Integrable (fun ω : Ω ↦ (f t * X t ω) ^ 2) P :=
    hG_l2.prod_right_ae
  have hG_t_ae : ∀ᵐ t ∂μ, Integrable (fun ω : Ω ↦ f t * X t ω) P :=
    hG_int.prod_right_ae
  have hinner_eq : ∀ᵐ t ∂μ,
      (∫ s in (0 : ℝ)..T, B t s * f t * f s) =
        ∫ ω : Ω, (f t * X t ω) * Y ω ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hG_t_sq_ae, hG_t_ae] with t ht hgt_sq hgt
    have hts : t ∈ Set.Icc (0 : ℝ) T := Set.Ioc_subset_Icc_self ht
    have hprod_int : Integrable (fun p : ℝ × Ω ↦ (f t * X t p.2) * (f p.1 * X p.1 p.2))
        (μ.prod P) := by
      have hleft_prod : Integrable (fun p : ℝ × Ω ↦ (f t * X t p.2) ^ 2) (μ.prod P) :=
        hgt_sq.comp_snd μ
      have hm_left : AEStronglyMeasurable (fun p : ℝ × Ω ↦ f t * X t p.2) (μ.prod P) :=
        hgt.aestronglyMeasurable.comp_snd
      refine ((hleft_prod.add hG_l2).div_const 2).mono' (hm_left.mul hG_meas)
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      simp only [Pi.add_apply]
      have h1 : 2 * |(f t * X t p.2) * (f p.1 * X p.1 p.2)| ≤
          (f t * X t p.2) ^ 2 + (f p.1 * X p.1 p.2) ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|f t * X t p.2| - |f p.1 * X p.1 p.2|),
          sq_abs (f t * X t p.2), sq_abs (f p.1 * X p.1 p.2)]
      linarith
    rw [intervalIntegral.integral_of_le hT.le]
    have hcongr : ∀ᵐ s ∂μ, B t s * f t * f s = ∫ ω : Ω, (f t * X t ω) * (f s * X s ω) ∂P := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hss : s ∈ Set.Icc (0 : ℝ) T := Set.Ioc_subset_Icc_self hs
      rw [hB_cov t hts s hss, ← integral_mul_const, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all P fun ω ↦ by ring)
    rw [integral_congr_ae hcongr,
      integral_integral_swap (f := fun s ω ↦ (f t * X t ω) * (f s * X s ω)) hprod_int]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp [Y]; rw [integral_const_mul]
  have houter_eq :
      ∫ t in Set.Ioc (0 : ℝ) T, (∫ s in (0 : ℝ)..T, B t s * f t * f s) =
        ∫ ω, Y ω * Y ω ∂P := by
    have h1 : ∫ t, (∫ s in (0 : ℝ)..T, B t s * f t * f s) ∂μ =
        ∫ t, ∫ ω, (f t * X t ω) * Y ω ∂P ∂μ :=
      integral_congr_ae hinner_eq
    change ∫ t, (∫ s in (0 : ℝ)..T, B t s * f t * f s) ∂μ = ∫ ω, Y ω * Y ω ∂P
    rw [h1, integral_integral_swap (f := fun t ω ↦ (f t * X t ω) * Y ω) hGY_int]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [integral_mul_const]
  rw [intervalIntegral.integral_of_le hT.le, houter_eq]
  exact integral_nonneg fun ω ↦ mul_self_nonneg (Y ω)

/-- Continuity on `s` of a series uniformly dominated by a summable sequence. Established under
standard Lean axioms. -/
theorem continuousOn_tsum_of_uniform {f : ℕ → ℝ → ℝ} {s : Set ℝ}
    (hf_cont : ∀ k : ℕ, ContinuousOn (f k) s)
    {b : ℕ → ℝ} (hb_sum : Summable b) (hb_nn : ∀ k : ℕ, 0 ≤ b k)
    (hf_le : ∀ k : ℕ, ∀ x ∈ s, |f k x| ≤ b k) :
    ContinuousOn (fun x ↦ ∑' k : ℕ, f k x) s := by
  have hsum_x : ∀ x ∈ s, Summable (fun k : ℕ ↦ f k x) := fun x hx ↦
    Summable.of_norm_bounded hb_sum (fun k ↦ hf_le k x hx)
  refine continuousOn_of_tendstoUniformlyOn
    (F := fun n x ↦ ∑ k ∈ Finset.range n, f k x)
    (fun n ↦ continuousOn_finset_sum' fun k _ ↦ hf_cont k) fun ε hε ↦ ?_
  have htail : Tendsto (fun n : ℕ ↦ (∑' k : ℕ, b k) - ∑ k ∈ Finset.range n, b k)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, b k)).sub hb_sum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) ε hε
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  rw [← (hsum_x x hx).sum_add_tsum_nat_add n, sub_add_cancel_left, abs_neg]
  have hrem : Summable (fun k : ℕ ↦ f (k + n) x) := (summable_nat_add_iff n).mpr (hsum_x x hx)
  have h_le : |∑' k : ℕ, f (k + n) x| ≤ (∑' k : ℕ, b k) - ∑ k ∈ Finset.range n, b k := by
    calc |∑' k : ℕ, f (k + n) x|
        ≤ ∑' k : ℕ, |f (k + n) x| := norm_tsum_le_tsum_norm hrem.norm
      _ ≤ ∑' k : ℕ, b (k + n) :=
          hrem.norm.tsum_le_tsum (fun k ↦ hf_le (k + n) x hx)
            ((summable_nat_add_iff n).mpr hb_sum)
      _ = (∑' k : ℕ, b k) - ∑ k ∈ Finset.range n, b k := by
          rw [← hb_sum.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (sub_nonneg.mpr (hb_sum.sum_le_tsum (Finset.range n) fun k _ ↦ hb_nn k))] at hdist
  exact h_le.trans_lt hdist

/-- Termwise interval integration over `[0, T]` for uniformly bounded continuous series.
Established under standard Lean axioms. -/
theorem intervalIntegral_tsum_of_uniform {T : ℝ} (hT : 0 < T)
    {f : ℕ → ℝ → ℝ} (hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Set.Icc (0 : ℝ) T))
    {b : ℕ → ℝ} (hb_sum : Summable b)
    (hf_le : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, |f k t| ≤ b k) :
    ∫ t in (0 : ℝ)..T, ∑' k : ℕ, f k t = ∑' k : ℕ, ∫ t in (0 : ℝ)..T, f k t := by
  have hsum_t : ∀ t ∈ Set.Icc (0 : ℝ) T, Summable (fun k : ℕ ↦ f k t) := fun t ht ↦
    Summable.of_norm_bounded hb_sum (fun k ↦ hf_le k t ht)
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k ↦ (abs_nonneg _).trans (hf_le k 0 ⟨le_rfl, hT.le⟩)
  have hF_cont : ∀ n : ℕ, ContinuousOn (fun t : ℝ ↦ ∑ k ∈ Finset.range n, f k t)
      (Set.Icc (0 : ℝ) T) := fun n ↦ continuousOn_finset_sum' fun k _ ↦ hf_cont k
  have hf_sum_cont := continuousOn_tsum_of_uniform hf_cont hb_sum hb_nn hf_le
  have htend := intervalIntegral_tendsto_of_uniform hT
    (fun n ↦ intervalIntegrable_Icc hT (hF_cont n)) (intervalIntegrable_Icc hT hf_sum_cont)
    fun ε hε ↦ by
      have htail : Tendsto (fun n : ℕ ↦ (∑' k : ℕ, b k) - ∑ k ∈ Finset.range n, b k)
          atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' k : ℕ, b k)).sub hb_sum.hasSum.tendsto_sum_nat
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) ε hε
      refine ⟨N, fun n hn x hx ↦ ?_⟩
      rw [← (hsum_t x hx).sum_add_tsum_nat_add n, sub_add_cancel_left, abs_neg]
      have hrem : Summable (fun k : ℕ ↦ f (k + n) x) := (summable_nat_add_iff n).mpr (hsum_t x hx)
      have h_le : |∑' k : ℕ, f (k + n) x| ≤ (∑' k : ℕ, b k) - ∑ k ∈ Finset.range n, b k := by
        calc |∑' k : ℕ, f (k + n) x|
            ≤ ∑' k : ℕ, |f (k + n) x| := norm_tsum_le_tsum_norm hrem.norm
          _ ≤ ∑' k : ℕ, b (k + n) :=
              hrem.norm.tsum_le_tsum (fun k ↦ hf_le (k + n) x hx)
                ((summable_nat_add_iff n).mpr hb_sum)
          _ = (∑' k : ℕ, b k) - ∑ k ∈ Finset.range n, b k := by
              rw [← hb_sum.sum_add_tsum_nat_add n, add_sub_cancel_left]
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (sub_nonneg.mpr (hb_sum.sum_le_tsum (Finset.range n) fun k _ ↦ hb_nn k))] at hdist
      exact h_le.trans_lt hdist
  have hsum_eq : ∀ n : ℕ, (∫ t in (0 : ℝ)..T, ∑ k ∈ Finset.range n, f k t) =
      ∑ k ∈ Finset.range n, ∫ t in (0 : ℝ)..T, f k t := fun n ↦
    intervalIntegral_finset_sum' fun k _ ↦ intervalIntegrable_Icc hT (hf_cont k)
  have hint_b : Summable (fun k : ℕ ↦ ∫ t in (0 : ℝ)..T, f k t) := by
    refine Summable.of_norm_bounded (hb_sum.mul_left T) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |∫ t in (0 : ℝ)..T, f k t| ≤ ∫ t in (0 : ℝ)..T, |f k t| :=
      intervalIntegral.abs_integral_le_integral_abs hT.le
    have h2 : ∫ t in (0 : ℝ)..T, |f k t| ≤ ∫ _ in (0 : ℝ)..T, b k :=
      intervalIntegral.integral_mono_on hT.le
        ((intervalIntegrable_Icc hT (hf_cont k)).abs) intervalIntegrable_const (hf_le k)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    exact h1.trans h2
  exact tendsto_nhds_unique (htend.congr fun n ↦ hsum_eq n) hint_b.hasSum.tendsto_sum_nat

end MainMercerTheorems

end Papers.arxiv_2505_02302
