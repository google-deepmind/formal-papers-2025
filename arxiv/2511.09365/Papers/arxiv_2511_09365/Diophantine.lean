module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.DiophantineBasic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Diophantine Concatenation Base Cases

This module proves the logarithmic and uniform Diophantine concatenation base cases for averages
of the form $\mathbb{E}_{n} \mathbb{E}_{t, t' \in [T]} \mathbb{E}_{s \in S} f(n + ts)
\overline{f(n + t's)}$ over $(L, L', D)$-diophantine sets $S \subseteq [-4D, 4D]$, deducing large
local $U^1$-norms along short-modulus progressions under standard Lean axioms.

## Main declarations

* `input_concat`: logarithmic Diophantine concatenation base case yielding a progression modulus
  $1 \le q \le (L'/\delta)^{8L}$ with $\|f\|_{U^1_{\log}[N; q, H]} \ge (\delta/L')^{25L}$.
* `input_concat_unif`: uniform Diophantine concatenation base case yielding a progression modulus
  $1 \le q \le (L'/\delta)^{8L}$ with $\|f\|_{U^1[X; q, H]} \ge (\delta/L')^{25L}$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 2:
* `\label{lem:input-concat}`: `input_concat`.
* `\label{lem:input-concat-2}`: `input_concat_unif`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset MeasureTheory

/-! ### 1. Exponent, Distance, Integral, and Weighted-Average Helpers -/

private lemma two_pow_200_le_div {δ L' : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ ((2 : ℝ) ^ 200)⁻¹)
    (hL' : 1 ≤ L') : (2 : ℝ) ^ 200 ≤ L' / δ :=
  ((le_inv_comm₀ hδ0 (by positivity)).mp hδ).trans
    (by rw [← one_div]; exact div_le_div_of_nonneg_right hL' hδ0.le)
private lemma one_le_div_delta {δ L' : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ ((2 : ℝ) ^ 200)⁻¹)
    (hL' : 1 ≤ L') : (1 : ℝ) ≤ L' / δ :=
  (one_le_div hδ0).mpr ((hδ.trans (by norm_num)).trans hL')
private lemma rpow_quarter_ge_two_pow_fifty {δ L L' : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ ((2 : ℝ) ^ 200)⁻¹) (hL : 1 ≤ L) (hL' : 1 ≤ L') :
    (2 : ℝ) ^ 50 ≤ (L' / δ) ^ ((1 / 4 : ℝ) * L) := by
  have hbase := two_pow_200_le_div hδ0 hδ hL'
  have hRL : (2 : ℝ) ^ 200 ≤ (L' / δ) ^ L :=
    (by rw [Real.rpow_one]; exact hbase : (2 : ℝ) ^ 200 ≤ (L' / δ) ^ (1 : ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hbase) hL)
  calc (2 : ℝ) ^ 50 = (((2 : ℝ) ^ 50) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
    _ = ((2 : ℝ) ^ 200 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    _ ≤ ((L' / δ) ^ L) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hRL (by positivity)
    _ = (L' / δ) ^ ((1 / 4 : ℝ) * L) := by rw [← Real.rpow_mul (by positivity), mul_comm]
private lemma div_rpow_eq_neg_rpow {δ L' : ℝ} (hδ0 : 0 < δ) (hL' : 1 ≤ L') (x : ℝ) :
    (δ / L') ^ x = (L' / δ) ^ (-x) := by
  rw [← inv_div L' δ, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
private lemma neg_rpow_le_pow_delta {δ L L' : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hL : 1 ≤ L) (hL' : 1 ≤ L') (k : ℕ) : (L' / δ) ^ (-(k : ℝ) * L) ≤ δ ^ k := by
  have hd_le : δ / L' ≤ δ := div_le_self hδ0.le hL'
  rw [show -(k : ℝ) * L = -((k : ℝ) * L) by ring, ← div_rpow_eq_neg_rpow hδ0 hL']
  exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) (hd_le.trans hδ1.le)
    (le_mul_of_one_le_right (Nat.cast_nonneg k) hL)).trans
    ((Real.rpow_natCast _ k).trans_le (pow_le_pow_left₀ (by positivity) hd_le k))
private lemma inv_sq_delta_le_rpow {δ L L' : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hL : 1 ≤ L) (hL' : 1 ≤ L') : (δ ^ 2)⁻¹ ≤ (L' / δ) ^ (2 * L) :=
  (inv_anti₀ (by positivity) (neg_rpow_le_pow_delta hδ0 hδ1 hL hL' 2)).trans_eq
    (by rw [← Real.rpow_neg (by positivity), neg_mul, neg_neg]; push_cast; rfl)
private lemma rpow_mul_const_le {δ L L' C a b : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ ((2 : ℝ) ^ 200)⁻¹) (hL : 1 ≤ L) (hL' : 1 ≤ L')
    (hC : C ≤ (2 : ℝ) ^ 50) (hab : a + 1 / 4 ≤ b) :
    C * (L' / δ) ^ (a * L) ≤ (L' / δ) ^ (b * L) :=
  calc C * (L' / δ) ^ (a * L)
      ≤ (L' / δ) ^ ((1 / 4 : ℝ) * L) * (L' / δ) ^ (a * L) :=
        mul_le_mul_of_nonneg_right (hC.trans (rpow_quarter_ge_two_pow_fifty hδ0 hδ hL hL'))
          (by positivity)
    _ = (L' / δ) ^ ((a + 1 / 4) * L) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
    _ ≤ (L' / δ) ^ (b * L) := Real.rpow_le_rpow_of_exponent_le (one_le_div_delta hδ0 hδ hL')
        (mul_le_mul_of_nonneg_right hab (by linarith))

private lemma distInt_mul_nat_le (x : ℝ) (h : ℕ) :
    Real.distInt (x * (h : ℝ)) ≤ (h : ℝ) * Real.distInt x := by
  induction h with
  | zero => simp [Real.distInt_zero]
  | succ k ih =>
    rw [show x * ((k + 1 : ℕ) : ℝ) = x * (k : ℝ) + x by push_cast; ring]
    exact (Real.distInt_add_le _ _).trans (by push_cast; linarith)
private lemma norm_stdExp_sub_one_le (β : ℝ) :
    ‖CircleMethod.stdExp β - 1‖ ≤ 2 * Real.pi * Real.distInt β := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq β
  rw [hm, ← CircleMethod.stdExp_intCast m]; exact CircleMethod.norm_stdExp_sub_stdExp_le β m
private lemma integral_inv_sq_pos_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (∫ x in A..B, (x ^ 2)⁻¹) ≤ A⁻¹ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ by rw [Set.uIcc_of_le hAB] at hx; exact hasDerivAt_inv (by linarith [hx.1]))
    (ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hAB]
      exact ((continuousOn_pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])).neg))
  rw [intervalIntegral.integral_neg] at hftc; linarith [inv_nonneg.mpr (hA.le.trans hAB)]

private noncomputable def wAvg (K : Finset ℕ) (w : ℕ → ℝ) (φ : ℕ → ℂ) : ℂ :=
  ∑ n ∈ K, (w n : ℂ) * φ n
private lemma wAvg_unifAvg_comm {ι : Type*} (K : Finset ℕ) (w : ℕ → ℝ) (A : Finset ι)
    (F : ℕ → ι → ℂ) :
    wAvg K w (fun n ↦ unifAvg A (F n)) = unifAvg A (fun a ↦ wAvg K w (fun n ↦ F n a)) := by
  simp_rw [wAvg, unifAvg_def, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma wAvg_sub_unifAvg {ι : Type*} {K : Finset ℕ} {w : ℕ → ℝ} {A : Finset ι}
    (hA : A.Nonempty) (Φ : ℕ → ℂ) (Ψ : ℕ → ι → ℂ) :
    wAvg K w Φ - wAvg K w (fun n ↦ unifAvg A (fun i ↦ Ψ n i)) =
      unifAvg A (fun i ↦ wAvg K w Φ - wAvg K w (fun n ↦ Ψ n i)) := by
  rw [wAvg_unifAvg_comm]
  simp only [unifAvg_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hA.card_pos.ne'), one_mul]
private lemma norm_wAvg_mul_sq_le {K : Finset ℕ} {w : ℕ → ℝ} (hw0 : ∀ n ∈ K, 0 ≤ w n)
    (φ₁ φ₂ : ℕ → ℂ) :
    ‖wAvg K w (fun n ↦ φ₁ n * φ₂ n)‖ ^ 2 ≤
      (∑ n ∈ K, w n * ‖φ₁ n‖ ^ 2) * (∑ n ∈ K, w n * ‖φ₂ n‖ ^ 2) := by
  have htri : ‖wAvg K w (fun n ↦ φ₁ n * φ₂ n)‖ ≤
      ∑ n ∈ K, (Real.sqrt (w n) * ‖φ₁ n‖) * (Real.sqrt (w n) * ‖φ₂ n‖) :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 n hn),
        mul_mul_mul_comm, Real.mul_self_sqrt (hw0 n hn)])
  have hsq : ∀ ψ : ℕ → ℂ, (∑ n ∈ K, (Real.sqrt (w n) * ‖ψ n‖) ^ 2) = ∑ n ∈ K, w n * ‖ψ n‖ ^ 2 :=
    fun _ ↦ Finset.sum_congr rfl fun n hn ↦ by rw [mul_pow, Real.sq_sqrt (hw0 n hn)]
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  simpa only [hsq] using Finset.sum_mul_sq_le_sq_mul_sq K
    (fun n ↦ Real.sqrt (w n) * ‖φ₁ n‖) (fun n ↦ Real.sqrt (w n) * ‖φ₂ n‖)

private lemma unifAvg_mul_prod {α β : Type*} (A : Finset α) (B : Finset β)
    (F : α → ℂ) (G : β → ℂ) :
    unifAvg (A ×ˢ B) (fun p ↦ F p.1 * G p.2) = unifAvg A F * unifAvg B G := by
  simp only [unifAvg_def, Finset.card_product, Nat.cast_mul, mul_inv, Finset.sum_product]
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
private lemma unifAvg_norm_sq_eq {α : Type*} (A : Finset α) (Φ : α → ℂ) :
    ((‖unifAvg A Φ‖ ^ 2 : ℝ) : ℂ) =
      unifAvg (A ×ˢ A) (fun p ↦ Φ p.1 * starRingEnd ℂ (Φ p.2)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    unifAvg_mul_prod A A Φ (fun a ↦ starRingEnd ℂ (Φ a))]
  congr 1; simp [unifAvg_def, map_mul, map_inv₀, map_sum]
private lemma prod_avg_sub {α : Type*} (A : Finset α) (F G : α → ℂ) :
    unifAvg A F - unifAvg A G = unifAvg A (fun a ↦ F a - G a) := by
  rw [unifAvg_def, unifAvg_def, unifAvg_def, ← mul_sub, ← Finset.sum_sub_distrib]
private lemma abs_nat_sub_le {a b N : ℕ} (ha : a ∈ intervalIcc N) (hb : b ∈ intervalIcc N) :
    |((a : ℤ) - b)| ≤ (N : ℤ) := by
  have ha' := mem_intervalIcc.mp ha; have hb' := mem_intervalIcc.mp hb
  exact abs_le.mpr ⟨by omega, by omega⟩
private lemma exists_fiber_ge {α : Type*} {A : Finset α} {Q : ℕ} (hQ : 1 ≤ Q)
    {μ : α → ℝ} {c : α → ℕ} {B : ℝ} (hmaps : ∀ a ∈ A, c a ∈ intervalIcc Q)
    (hB : B ≤ ∑ a ∈ A, μ a) :
    ∃ q ∈ intervalIcc Q, B / (Q : ℝ) ≤ ∑ a ∈ A.filter (fun a ↦ c a = q), μ a := by
  classical
  by_contra! hall
  have hlt := Finset.sum_lt_sum_of_nonempty (intervalIcc_nonempty_iff.mpr hQ) hall
  rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
    Finset.sum_fiberwise_of_maps_to hmaps μ] at hlt
  linarith
private lemma sum_weighted_filter_ge {α : Type*} (K : Finset α) {w v : α → ℝ} {c : ℝ}
    (hw0 : ∀ a ∈ K, 0 ≤ w a) (hv1 : ∀ a ∈ K, v a ≤ 1) (hc0 : 0 ≤ c) :
    ∑ a ∈ K, w a * v a ≤ (∑ a ∈ K.filter (fun a ↦ c ≤ v a), w a) + (∑ a ∈ K, w a) * c := by
  classical
  calc ∑ a ∈ K, w a * v a
      ≤ ∑ a ∈ K, ((if c ≤ v a then w a else 0) + w a * c) := Finset.sum_le_sum fun a ha ↦ by
        split_ifs with hge
        · linarith [mul_le_mul_of_nonneg_left (hv1 a ha) (hw0 a ha), mul_nonneg (hw0 a ha) hc0]
        · push Not at hge; linarith [mul_le_mul_of_nonneg_left hge.le (hw0 a ha)]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]

/-! ### 2. Step A: Reduction to Local Correlation on `N₀` -/

private noncomputable def localCorr (f : ℤ → ℂ) (T M : ℕ) (S : Finset ℤ) (n : ℤ) : ℝ :=
  let B := (intervalIcc T ×ˢ intervalIcc T) ×ˢ S
  ‖unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun hp ↦
    unifAvg (B ×ˢ B) (fun q ↦
      f (n + ((hp.1 : ℤ) - hp.2) + ((q.1.1.1 : ℤ) - q.1.1.2) * q.1.2) *
        starRingEnd ℂ (f (n + ((hp.1 : ℤ) - hp.2) + ((q.2.1.1 : ℤ) - q.2.1.2) * q.2.2))))‖

private lemma stepA_local_corr {δ L L' D : ℝ} {T : ℕ} {S : Finset ℤ} {f : ℤ → ℂ}
    {K : Finset ℕ} {w : ℕ → ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ ((2 : ℝ) ^ 200)⁻¹) (hL : 1 ≤ L) (hL' : 1 ≤ L')
    (hD1 : 1 ≤ D) (hT1 : 1 ≤ T) (hS_diam : ∀ s ∈ S, |(s : ℝ)| ≤ 4 * D)
    (hf : IsOneBounded f) (hw0 : ∀ n ∈ K, 0 ≤ w n) (hw1 : ∑ n ∈ K, w n = 1)
    (hshift : ∀ {g : ℤ → ℂ}, IsOneBounded g → ∀ {h : ℤ}, |(h : ℝ)| ≤ 16 * ((T : ℝ) * D) →
      ‖wAvg K w (fun n ↦ g (n : ℤ)) - wAvg K w (fun n ↦ g ((n : ℤ) + h))‖ ≤
        (δ / L') ^ (49 * L))
    (havg : δ ≤ (wAvg K w (fun n ↦
      unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun p ↦
        unifAvg S (fun s ↦
          f ((n : ℤ) + (p.1 : ℤ) * s) *
            starRingEnd ℂ (f ((n : ℤ) + (p.2 : ℤ) * s)))))).re) :
    S.Nonempty ∧
      δ ^ 2 / 16 ≤
        ∑ n ∈ K.filter (fun n : ℕ ↦ δ ^ 2 / 16 ≤ localCorr f T ⌊(T : ℝ) * D⌋₊ S (n : ℤ)),
          w n := by
  classical
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ (by norm_num)
  have hSne : S.Nonempty := by
    by_contra hSno; rw [Finset.not_nonempty_iff_eq_empty] at hSno; subst hSno
    simp [wAvg, unifAvg_def] at havg; linarith
  have herr_bd : (δ / L') ^ (49 * L) ≤ δ ^ 2 / 8 := by
    rw [div_rpow_eq_neg_rpow hδ0 hL', ← neg_mul]
    have h3 : (L' / δ) ^ (-(49 : ℝ) * L) ≤ δ ^ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_div_delta hδ0 hδ hL')
        (by push_cast; linarith)).trans (neg_rpow_le_pow_delta hδ0 hδ1 hL hL' 3)
    have hδ8 : δ ≤ 1 / 8 := hδ.trans (by norm_num)
    nlinarith
  let B := (intervalIcc T ×ˢ intervalIcc T) ×ˢ S
  let A₀ : ℂ := wAvg K w (fun n ↦ unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun p ↦
    unifAvg S (fun s ↦ f ((n : ℤ) + (p.1 : ℤ) * s) *
      starRingEnd ℂ (f ((n : ℤ) + (p.2 : ℤ) * s)))))
  let A₁ : ℂ := wAvg K w (fun n ↦ f (n : ℤ) *
    unifAvg B (fun b ↦ starRingEnd ℂ (f ((n : ℤ) + ((b.1.2 : ℤ) - b.1.1) * b.2))))
  have hstep1 : δ / 2 ≤ ‖A₁‖ := by
    have hrew1 : A₀ = unifAvg B (fun b ↦ wAvg K w (fun n ↦
        f ((n : ℤ) + (b.1.1 : ℤ) * b.2) * starRingEnd ℂ (f ((n : ℤ) + (b.1.2 : ℤ) * b.2)))) := by
      dsimp [A₀]; simp_rw [← unifAvg_product]; exact wAvg_unifAvg_comm K w B _
    have hrew2 : A₁ = unifAvg B (fun b ↦ wAvg K w (fun n ↦
        f (n : ℤ) * starRingEnd ℂ (f ((n : ℤ) + ((b.1.2 : ℤ) - b.1.1) * b.2)))) := by
      have hmul : ∀ n : ℕ, f (n : ℤ) *
          unifAvg B (fun b ↦ starRingEnd ℂ (f ((n : ℤ) + ((b.1.2 : ℤ) - b.1.1) * b.2))) =
          unifAvg B (fun b ↦
            f (n : ℤ) * starRingEnd ℂ (f ((n : ℤ) + ((b.1.2 : ℤ) - b.1.1) * b.2))) := fun n ↦ by
        rw [unifAvg_def, unifAvg_def, ← mul_assoc, mul_comm (f (n : ℤ)), mul_assoc, Finset.mul_sum]
      dsimp [A₁]; simp_rw [hmul]; exact wAvg_unifAvg_comm K w B _
    have hdiff : ‖A₁ - A₀‖ ≤ δ / 2 := by
      rw [hrew1, hrew2, prod_avg_sub]
      refine norm_unifAvg_le B _ (by positivity) fun b hb ↦ ?_
      have hb1 : (b.1.1 : ℝ) ≤ T := by
        exact_mod_cast (mem_intervalIcc.mp (Finset.mem_product.mp (Finset.mem_product.mp hb).1).1).2
      let g : ℤ → ℂ := fun x ↦ f x * starRingEnd ℂ (f (x + ((b.1.2 : ℤ) - b.1.1) * b.2))
      have hh_bd : |(((b.1.1 : ℤ) * b.2 : ℤ) : ℝ)| ≤ 16 * ((T : ℝ) * D) := by
        push_cast; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have := mul_le_mul hb1 (hS_diam b.2 (Finset.mem_product.mp hb).2)
          (abs_nonneg _) (Nat.cast_nonneg _)
        nlinarith
      have hsh := hshift (hf.mul (hf.shift (((b.1.2 : ℤ) - b.1.1) * b.2)).conj) hh_bd
      have heq : (fun n : ℕ ↦ g ((n : ℤ) + (b.1.1 : ℤ) * b.2)) =
          fun n : ℕ ↦ f ((n : ℤ) + (b.1.1 : ℤ) * b.2) *
            starRingEnd ℂ (f ((n : ℤ) + (b.1.2 : ℤ) * b.2)) := by
        ext n; dsimp [g]; congr 3; ring
      rw [heq] at hsh; exact hsh.trans (herr_bd.trans (by nlinarith))
    rw [norm_sub_rev] at hdiff
    linarith [Complex.re_le_norm A₀, norm_sub_norm_le A₀ A₁, havg]
  have hcs : δ ^ 2 / 4 ≤ ∑ n ∈ K, w n *
      ‖unifAvg B (fun b ↦ f ((n : ℤ) + ((b.1.1 : ℤ) - b.1.2) * b.2))‖ ^ 2 := by
    have hraw := norm_wAvg_mul_sq_le hw0 (fun n ↦ f (n : ℤ))
      (fun n ↦ unifAvg B (fun b ↦ starRingEnd ℂ (f ((n : ℤ) + ((b.1.2 : ℤ) - b.1.1) * b.2))))
    have hf_le : ∑ n ∈ K, w n * ‖f (n : ℤ)‖ ^ 2 ≤ 1 := by
      calc ∑ n ∈ K, w n * ‖f (n : ℤ)‖ ^ 2
          ≤ ∑ n ∈ K, w n * 1 := Finset.sum_le_sum fun n hn ↦
            mul_le_mul_of_nonneg_left (by nlinarith [hf n, norm_nonneg (f n)]) (hw0 n hn)
        _ = 1 := by rw [← Finset.sum_mul, hw1, mul_one]
    have hsymm : ∀ n : ℕ,
        ‖unifAvg B (fun b ↦ starRingEnd ℂ (f ((n : ℤ) + ((b.1.2 : ℤ) - b.1.1) * b.2)))‖ =
          ‖unifAvg B (fun b ↦ f ((n : ℤ) + ((b.1.1 : ℤ) - b.1.2) * b.2))‖ := fun n ↦ by
      have hconj : unifAvg B (fun b ↦
            starRingEnd ℂ (f ((n : ℤ) + ((b.1.2 : ℤ) - b.1.1) * b.2))) =
          starRingEnd ℂ (unifAvg B (fun b ↦ f ((n : ℤ) + ((b.1.2 : ℤ) - b.1.1) * b.2))) := by
        simp [unifAvg_def, map_mul, map_inv₀, map_sum]
      rw [hconj, RingHomIsometric.norm_map]; congr 1; rw [unifAvg_def, unifAvg_def]; congr 1
      refine Finset.sum_equiv (Equiv.prodCongr (Equiv.prodComm ℕ ℕ) (Equiv.refl ℤ))
        (fun b ↦ by simp [B, and_comm]) (fun _ _ ↦ rfl)
    simp_rw [hsymm] at hraw
    have hnn : 0 ≤ ∑ n ∈ K, w n *
        ‖unifAvg B (fun b ↦ f ((n : ℤ) + ((b.1.1 : ℤ) - b.1.2) * b.2))‖ ^ 2 :=
      Finset.sum_nonneg fun n hn ↦ mul_nonneg (hw0 n hn) (sq_nonneg _)
    nlinarith [pow_le_pow_left₀ (by positivity) hstep1 2]
  let M : ℕ := ⌊(T : ℝ) * D⌋₊
  have hM_le : (M : ℝ) ≤ (T : ℝ) * D := Nat.floor_le (by positivity)
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hT1) hD1)
  have hstep2 : δ ^ 2 / 8 ≤ ∑ n ∈ K, w n * localCorr f T M S (n : ℤ) := by
    let Φ : ℤ → ℂ := fun x ↦
      ((‖unifAvg B (fun b ↦ f (x + ((b.1.1 : ℤ) - b.1.2) * b.2))‖ ^ 2 : ℝ) : ℂ)
    let W₀ : ℂ := wAvg K w (fun n ↦ Φ (n : ℤ))
    let W₁ : ℂ := wAvg K w (fun n ↦ unifAvg (intervalIcc M ×ˢ intervalIcc M)
      (fun hp ↦ Φ ((n : ℤ) + ((hp.1 : ℤ) - hp.2))))
    have hΦ_bd : IsOneBounded Φ := fun x ↦ by
      dsimp [Φ]; rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := norm_unifAvg_le B (fun b ↦ f (x + ((b.1.1 : ℤ) - b.1.2) * b.2)) zero_le_one
        fun _ _ ↦ hf _
      nlinarith [norm_nonneg (unifAvg B (fun b ↦ f (x + ((b.1.1 : ℤ) - b.1.2) * b.2)))]
    have hΦ_avg : W₀.re =
        ∑ n ∈ K, w n * ‖unifAvg B (fun b ↦ f ((n : ℤ) + ((b.1.1 : ℤ) - b.1.2) * b.2))‖ ^ 2 := by
      have hcast : W₀ = (((∑ n ∈ K, w n *
          ‖unifAvg B (fun b ↦ f ((n : ℤ) + ((b.1.1 : ℤ) - b.1.2) * b.2))‖ ^ 2 : ℝ)) : ℂ) := by
        dsimp [W₀, wAvg, Φ]; push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    have hshift_M : ‖W₀ - W₁‖ ≤ δ ^ 2 / 8 := by
      rw [wAvg_sub_unifAvg
        ((intervalIcc_nonempty_iff.mpr hM1).product (intervalIcc_nonempty_iff.mpr hM1))]
      refine norm_unifAvg_le _ _ (by positivity) fun hp hhp ↦ ?_
      have hle_R : |(((hp.1 : ℤ) - hp.2 : ℤ) : ℝ)| ≤ (M : ℝ) := by
        exact_mod_cast abs_nat_sub_le (Finset.mem_product.mp hhp).1 (Finset.mem_product.mp hhp).2
      exact (hshift hΦ_bd (by nlinarith)).trans herr_bd
    have hnorm_le : ‖W₁‖ ≤ ∑ n ∈ K, w n * localCorr f T M S (n : ℤ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 n hn)]
        refine le_of_eq (congrArg (w n * ·) ?_)
        dsimp [localCorr, Φ]; congr 2; ext hp
        exact unifAvg_norm_sq_eq B (fun b ↦ f ((n : ℤ) + ((hp.1 : ℤ) - hp.2) +
          ((b.1.1 : ℤ) - b.1.2) * b.2)))
    linarith [Complex.re_le_norm W₀, norm_sub_norm_le W₀ W₁]
  refine ⟨hSne, ?_⟩
  have hsplit := sum_weighted_filter_ge K hw0 (v := fun n ↦ localCorr f T M S (n : ℤ))
    (fun _ _ ↦ norm_unifAvg_le _ _ zero_le_one fun _ _ ↦
      norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ by
        rw [norm_mul, RingHomIsometric.norm_map]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _))
    (show (0 : ℝ) ≤ δ ^ 2 / 16 by positivity)
  rw [hw1, one_mul] at hsplit; linarith

/-! ### 3. Step B1: Fourier Expansion and Weighted `L²` Lower Bound -/

private noncomputable def psiExp (T : ℕ) (S : Finset ℤ) (θ : ℝ) : ℂ :=
  unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun p ↦
    unifAvg S (fun s ↦ CircleMethod.stdExp (θ * ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * (s : ℝ)))))
private lemma continuous_psiExp (T : ℕ) (S : Finset ℤ) : Continuous (psiExp T S) := by
  unfold psiExp; simp_rw [unifAvg_def]
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const)))
private lemma psiExp_periodic (T : ℕ) (S : Finset ℤ) : Function.Periodic (psiExp T S) 1 := by
  intro θ; dsimp [psiExp]; congr 1; ext p; congr 1; ext s
  rw [show (θ + 1) * ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * (s : ℝ)) =
    θ * ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * (s : ℝ)) + (((p.1 : ℤ) - p.2) * s : ℤ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]
private lemma norm_psiExp_le_one (T : ℕ) (S : Finset ℤ) (θ : ℝ) : ‖psiExp T S θ‖ ≤ 1 :=
  norm_unifAvg_le _ _ zero_le_one fun _ _ ↦
    norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ (CircleMethod.norm_stdExp _).le
private lemma fourier_conj_of_mem {I : Finset ℤ} {g : ℤ → ℂ} {m : ℤ} (hm : m ∈ I) :
    (∫ θ in (0 : ℝ)..1,
      starRingEnd ℂ (intFourier I g θ) * CircleMethod.stdExp (-(θ * (m : ℝ)))) =
      starRingEnd ℂ (g m) := by
  let J : Finset ℤ := I.image Neg.neg
  let h : ℤ → ℂ := fun k ↦ starRingEnd ℂ (g (-k))
  have hmJ : -m ∈ J := Finset.mem_image.mpr ⟨m, hm, rfl⟩
  have hinv := integral_intFourier_mul_stdExp_of_mem (g := h) hmJ
  have heq : ∀ θ : ℝ, intFourier J h θ * CircleMethod.stdExp (θ * ((-m : ℤ) : ℝ)) =
      starRingEnd ℂ (intFourier I g θ) * CircleMethod.stdExp (-(θ * (m : ℝ))) := fun θ ↦ by
    have hf : intFourier J h θ = starRingEnd ℂ (intFourier I g θ) := by
      rw [intFourier_apply, intFourier_apply, map_sum,
        Finset.sum_image (fun _ _ _ _ h12 ↦ neg_injective h12)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [h]; rw [neg_neg, map_mul, ← Complex.star_def, CircleMethod.star_stdExp]
      exact congrArg (starRingEnd ℂ (g k) * ·) (congrArg CircleMethod.stdExp (by push_cast; ring))
    rw [hf]
    exact congrArg (starRingEnd ℂ (intFourier I g θ) * ·)
      (congrArg CircleMethod.stdExp (by push_cast; ring))
  simp_rw [← heq]; simpa [h] using hinv
private lemma parseval_Icc_le {M : ℕ} (hM1 : 1 ≤ M) {f : ℤ → ℂ} (hf : IsOneBounded f) (n : ℤ) :
    let I := Finset.Icc (-(16 * (M : ℤ))) (16 * (M : ℤ))
    let g : ℤ → ℂ := fun m ↦ if m ∈ I then f (n + m) else 0
    (∫ θ in (0 : ℝ)..1, ‖intFourier I g θ‖ ^ 2) ≤ 33 * (M : ℝ) := by
  intro I g; rw [integral_norm_intFourier_sq]
  have hnat : I.card = 32 * M + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
  have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  calc ∑ m ∈ I, ‖g m‖ ^ 2 ≤ ∑ _m ∈ I, (1 : ℝ) := Finset.sum_le_sum fun m hm ↦ by
        have hg1 : ‖g m‖ ≤ 1 := by
          dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim]; exact hf _
        nlinarith [norm_nonneg (g m)]
    _ = (I.card : ℝ) := by simp
    _ ≤ 33 * (M : ℝ) := by rw [hnat]; push_cast; linarith

private lemma stepB1_fourier_l2_psi {δ D : ℝ} {T M : ℕ} {S : Finset ℤ} {f : ℤ → ℂ} {n : ℤ}
    (hδ0 : 0 < δ) (hM_large : 4224 / δ ^ 2 ≤ (M : ℝ))
    (hTD_M : (T : ℝ) * D ≤ 2 * (M : ℝ)) (hS_diam : ∀ s ∈ S, |(s : ℝ)| ≤ 4 * D)
    (hf : IsOneBounded f) (hn_corr : δ ^ 2 / 16 ≤ localCorr f T M S n) :
    let I := Finset.Icc (-(16 * (M : ℤ))) (16 * (M : ℤ))
    let g : ℤ → ℂ := fun m ↦ if m ∈ I then f (n + m) else 0
    (δ ^ 4 * (M : ℝ)) / 270336 ≤
      ∫ θ in (0 : ℝ)..1, ‖intFourier I g θ‖ ^ 2 * ‖psiExp T S θ‖ ^ 2 := by
  intro I g
  have hM1 : 1 ≤ M := by
    by_contra! hM0; have hMz : M = 0 := by omega
    rw [hMz, Nat.cast_zero] at hM_large; linarith [show (0 : ℝ) < 4224 / δ ^ 2 by positivity]
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let B := (intervalIcc T ×ˢ intervalIcc T) ×ˢ S
  let HM : ℝ → ℂ := fun β ↦ unifAvg (intervalIcc M ×ˢ intervalIcc M)
    (fun hp ↦ CircleMethod.stdExp (β * (((hp.1 : ℤ) - hp.2 : ℤ) : ℝ)))
  have hcHM : Continuous HM := by
    unfold HM; simp_rw [unifAvg_def]
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      CircleMethod.continuous_stdExp.comp (continuous_id.mul continuous_const))
  have hmem_I : ∀ hp ∈ intervalIcc M ×ˢ intervalIcc M, ∀ b ∈ B,
      ((hp.1 : ℤ) - hp.2) + ((b.1.1 : ℤ) - b.1.2) * b.2 ∈ I := fun hp hhp b hb ↦ by
    rcases Finset.mem_product.mp hb with ⟨hpt, hs⟩
    have hp_bd : |(((hp.1 : ℤ) - hp.2 : ℤ) : ℝ)| ≤ M := by
      exact_mod_cast abs_nat_sub_le (Finset.mem_product.mp hhp).1 (Finset.mem_product.mp hhp).2
    have ht_bd : |(((b.1.1 : ℤ) - b.1.2 : ℤ) : ℝ)| ≤ T := by
      exact_mod_cast abs_nat_sub_le (Finset.mem_product.mp hpt).1 (Finset.mem_product.mp hpt).2
    have h_abs :
        |((((hp.1 : ℤ) - hp.2) + ((b.1.1 : ℤ) - b.1.2) * b.2 : ℤ) : ℝ)| ≤ 16 * (M : ℝ) := by
      push_cast at hp_bd ht_bd ⊢
      calc |((hp.1 : ℝ) - hp.2) + ((b.1.1 : ℝ) - b.1.2) * b.2|
          ≤ |(hp.1 : ℝ) - hp.2| + |(b.1.1 : ℝ) - b.1.2| * |(b.2 : ℝ)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ (M : ℝ) + (T : ℝ) * (4 * D) := add_le_add hp_bd
            (mul_le_mul ht_bd (hS_diam b.2 hs) (abs_nonneg _) (Nat.cast_nonneg T))
        _ ≤ 16 * (M : ℝ) := by nlinarith
    rw [Finset.mem_Icc]; exact abs_le.mp (by exact_mod_cast h_abs)
  let Ψ2 : ℝ → ℝ → ℂ := fun θ θ' ↦
    intFourier I g θ * starRingEnd ℂ (intFourier I g θ') *
      HM (θ - θ') * psiExp T S θ * starRingEnd ℂ (psiExp T S θ')
  have hcorr_int :
      unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun hp ↦
        unifAvg (B ×ˢ B) (fun q ↦
          f (n + ((hp.1 : ℤ) - hp.2) + ((q.1.1.1 : ℤ) - q.1.1.2) * q.1.2) *
            starRingEnd ℂ (f (n + ((hp.1 : ℤ) - hp.2) + ((q.2.1.1 : ℤ) - q.2.1.2) * q.2.2)))) =
      ∫ θ in (0 : ℝ)..1, ∫ θ' in (0 : ℝ)..1, Ψ2 θ θ' := by
    let P := (intervalIcc M ×ˢ intervalIcc M) ×ˢ (B ×ˢ B)
    let m1 : (ℕ × ℕ) × (((ℕ × ℕ) × ℤ) × ((ℕ × ℕ) × ℤ)) → ℤ :=
      fun r ↦ ((r.1.1 : ℤ) - r.1.2) + ((r.2.1.1.1 : ℤ) - r.2.1.1.2) * r.2.1.2
    let m2 : (ℕ × ℕ) × (((ℕ × ℕ) × ℤ) × ((ℕ × ℕ) × ℤ)) → ℤ :=
      fun r ↦ ((r.1.1 : ℤ) - r.1.2) + ((r.2.2.1.1 : ℤ) - r.2.2.1.2) * r.2.2.2
    let Ker : ((ℕ × ℕ) × (((ℕ × ℕ) × ℤ) × ((ℕ × ℕ) × ℤ))) → ℝ → ℝ → ℂ := fun r θ θ' ↦
      intFourier I g θ * starRingEnd ℂ (intFourier I g θ') *
        CircleMethod.stdExp (θ * (m1 r : ℝ)) * CircleMethod.stdExp (-(θ' * (m2 r : ℝ)))
    have hlhs : unifAvg (intervalIcc M ×ˢ intervalIcc M) (fun hp ↦
          unifAvg (B ×ˢ B) (fun q ↦
            f (n + ((hp.1 : ℤ) - hp.2) + ((q.1.1.1 : ℤ) - q.1.1.2) * q.1.2) *
              starRingEnd ℂ (f (n + ((hp.1 : ℤ) - hp.2) +
                ((q.2.1.1 : ℤ) - q.2.1.2) * q.2.2)))) =
        ((P.card : ℂ)⁻¹) * ∑ r ∈ P, ∫ θ in (0 : ℝ)..1, ∫ θ' in (0 : ℝ)..1, Ker r θ θ' := by
      rw [← unifAvg_product, unifAvg_def]; congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rcases Finset.mem_product.mp hr with ⟨hhp, hq⟩
      rcases Finset.mem_product.mp hq with ⟨hb1, hb2⟩
      have hm1 := hmem_I r.1 hhp r.2.1 hb1; have hm2 := hmem_I r.1 hhp r.2.2 hb2
      have hg1 : f (n + m1 r) = g (m1 r) := (ite_eq_left_iff.mpr fun h ↦ (h hm1).elim).symm
      have hg2 : f (n + m2 r) = g (m2 r) := (ite_eq_left_iff.mpr fun h ↦ (h hm2).elim).symm
      rw [show n + ((r.1.1 : ℤ) - r.1.2) + ((r.2.1.1.1 : ℤ) - r.2.1.1.2) * r.2.1.2 = n + m1 r by
            dsimp [m1]; ring,
        show n + ((r.1.1 : ℤ) - r.1.2) + ((r.2.2.1.1 : ℤ) - r.2.2.1.2) * r.2.2.2 = n + m2 r by
            dsimp [m2]; ring,
        hg1, hg2, ← integral_intFourier_mul_stdExp_of_mem (g := g) hm1,
        ← fourier_conj_of_mem (g := g) hm2]
      have hpull : ∀ θ : ℝ, (∫ θ' in (0 : ℝ)..1, Ker r θ θ') =
          (intFourier I g θ * CircleMethod.stdExp (θ * (m1 r : ℝ))) *
            (∫ θ' in (0 : ℝ)..1, starRingEnd ℂ (intFourier I g θ') *
              CircleMethod.stdExp (-(θ' * (m2 r : ℝ)))) := fun θ ↦ by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ'; dsimp [Ker]; ring
      simp_rw [hpull]; exact (intervalIntegral.integral_mul_const _ _).symm
    rw [hlhs]
    have hcont_r : ∀ r ∈ P, Continuous (Function.uncurry (Ker r)) := fun _ _ ↦
      (((((continuous_intFourier I g).comp continuous_fst).mul
        (Complex.continuous_conj.comp ((continuous_intFourier I g).comp continuous_snd))).mul
        (CircleMethod.continuous_stdExp.comp (continuous_fst.mul continuous_const))).mul
        (CircleMethod.continuous_stdExp.comp (continuous_snd.mul continuous_const).neg))
    rw [(intervalIntegral_sum_finset P fun r hr ↦
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hcont_r r hr) 0 1).intervalIntegrable 0 1).symm,
      ← intervalIntegral.integral_const_mul]
    congr 1; ext θ
    rw [(intervalIntegral_sum_finset P fun r hr ↦
        (show Continuous (fun t ↦ Ker r θ t) from
          (hcont_r r hr).comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          0 1).symm, ← intervalIntegral.integral_const_mul]
    congr 1; ext θ'
    have hpsiB : ∀ φ : ℝ, psiExp T S φ =
        unifAvg B (fun b ↦ CircleMethod.stdExp (φ * ((((b.1.1 : ℤ) - b.1.2 : ℤ) : ℝ) * b.2))) :=
      fun _ ↦ by dsimp [psiExp, B]; rw [← unifAvg_product]
    have hker : unifAvg P (fun r ↦
          CircleMethod.stdExp (θ * (m1 r : ℝ)) * CircleMethod.stdExp (-(θ' * (m2 r : ℝ)))) =
        HM (θ - θ') * psiExp T S θ * starRingEnd ℂ (psiExp T S θ') := by
      have hconj : starRingEnd ℂ (psiExp T S θ') =
          unifAvg B (fun b ↦
            CircleMethod.stdExp (-(θ' * ((((b.1.1 : ℤ) - b.1.2 : ℤ) : ℝ) * b.2)))) := by
        rw [hpsiB θ']
        simp only [unifAvg_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Complex.star_def, CircleMethod.star_stdExp]
      rw [hpsiB θ, hconj, mul_assoc, ← unifAvg_mul_prod]; dsimp [HM, P]; rw [← unifAvg_mul_prod]
      congr 1; ext r; dsimp [m1, m2]; simp_rw [← CircleMethod.stdExp_add]
      exact congrArg CircleMethod.stdExp (by push_cast; ring)
    have hfac : ((P.card : ℂ)⁻¹) * ∑ r ∈ P, Ker r θ θ' =
        (intFourier I g θ * starRingEnd ℂ (intFourier I g θ')) *
          unifAvg P (fun r ↦
            CircleMethod.stdExp (θ * (m1 r : ℝ)) * CircleMethod.stdExp (-(θ' * (m2 r : ℝ)))) := by
      rw [unifAvg_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Ker]; ring
    rw [hfac, hker]; dsimp [Ψ2]; ring
  let F : ℝ → ℝ := fun θ ↦ ‖intFourier I g θ‖ * ‖psiExp T S θ‖
  have hF_cont : Continuous F := (continuous_intFourier I g).norm.mul (continuous_psiExp T S).norm
  have hF_per : Function.Periodic F 1 := fun θ ↦ by
    dsimp [F]; rw [intFourier_periodic I g θ, psiExp_periodic T S θ]
  have hHM_per : ∀ β : ℝ, ‖HM (β + 1)‖ = ‖HM β‖ := fun β ↦ by
    dsimp [HM]; congr 2; ext hp
    rw [show (β + 1) * (((hp.1 : ℤ) - hp.2 : ℤ) : ℝ) =
      β * (((hp.1 : ℤ) - hp.2 : ℤ) : ℝ) + ((hp.1 : ℤ) - hp.2 : ℤ) by ring,
      CircleMethod.stdExp_add_intCast]
  have hHM_even : ∀ β : ℝ, ‖HM (-β)‖ = ‖HM β‖ := fun β ↦ by
    have hconj : HM (-β) = starRingEnd ℂ (HM β) := by
      dsimp [HM]; simp only [unifAvg_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Complex.star_def, CircleMethod.star_stdExp]
      exact congrArg CircleMethod.stdExp (by ring)
    rw [hconj, RingHomIsometric.norm_map]
  have hlow1 : δ ^ 2 / 16 ≤
      ∫ α in (-1 / 2 : ℝ)..(1 / 2), ∫ θ in (0 : ℝ)..1, F θ * F (θ + α) * ‖HM α‖ := by
    have h1 : δ ^ 2 / 16 ≤ ∫ θ in (0 : ℝ)..1, ∫ θ' in (0 : ℝ)..1, F θ * F θ' * ‖HM (θ - θ')‖ := by
      have hcont2 : Continuous (Function.uncurry Ψ2) :=
        (((((continuous_intFourier I g).comp continuous_fst).mul
          (Complex.continuous_conj.comp ((continuous_intFourier I g).comp continuous_snd))).mul
          (hcHM.comp (continuous_fst.sub continuous_snd))).mul
          ((continuous_psiExp T S).comp continuous_fst)).mul
          (Complex.continuous_conj.comp ((continuous_psiExp T S).comp continuous_snd))
      have hcont_rhs : Continuous (Function.uncurry fun θ θ' : ℝ ↦ F θ * F θ' * ‖HM (θ - θ')‖) :=
        ((hF_cont.comp continuous_fst).mul (hF_cont.comp continuous_snd)).mul
          (hcHM.norm.comp (continuous_fst.sub continuous_snd))
      have hn1 : localCorr f T M S n ≤ ∫ θ in (0 : ℝ)..1, ‖∫ θ' in (0 : ℝ)..1, Ψ2 θ θ'‖ := by
        dsimp [localCorr]; rw [hcorr_int]
        exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      refine hn_corr.trans (hn1.trans (intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hcont2 0 1).norm.intervalIntegrable 0 1)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hcont_rhs 0 1).intervalIntegrable 0 1) fun θ _ ↦ ?_))
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
      congr 1; ext θ'; dsimp [Ψ2, F]; simp only [norm_mul, RingHomIsometric.norm_map]; ring
    have hshift_in : ∀ θ : ℝ, (∫ θ' in (0 : ℝ)..1, F θ * F θ' * ‖HM (θ - θ')‖) =
          ∫ α in (-1 / 2 : ℝ)..(1 / 2), F θ * F (θ + α) * ‖HM α‖ := fun θ ↦ by
      have hper : Function.Periodic (fun α : ℝ ↦ F θ * F (θ + α) * ‖HM α‖) 1 := fun α ↦ by
        dsimp only; rw [show θ + (α + 1) = (θ + α) + 1 by ring, hF_per (θ + α), hHM_per α]
      have hshift_eq : (∫ α in (-1 / 2 : ℝ)..(1 / 2), F θ * F (θ + α) * ‖HM α‖) =
          ∫ α in (-θ)..(-θ + 1), F θ * F (θ + α) * ‖HM α‖ := by
        conv_lhs => rw [show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num]
        exact hper.intervalIntegral_add_eq (-1 / 2) (-θ)
      rw [hshift_eq]
      have hc := intervalIntegral.integral_comp_add_left
        (fun θ' : ℝ ↦ F θ * F θ' * ‖HM (θ' - θ)‖) θ (a := -θ) (b := -θ + 1)
      have hsub : (∫ α in (-θ)..(-θ + 1), F θ * F (θ + α) * ‖HM α‖) =
          ∫ θ' in (0 : ℝ)..1, F θ * F θ' * ‖HM (θ' - θ)‖ := by
        simpa [add_neg_cancel, show θ + (-θ + 1) = 1 by ring, add_sub_cancel_left] using hc
      rw [hsub]; congr 1; ext θ'; rw [show θ' - θ = -(θ - θ') by ring, hHM_even]
    simp_rw [hshift_in] at h1
    rwa [intervalIntegral_swap_of_continuous zero_le_one (by norm_num)
      (show Continuous (Function.uncurry fun θ α : ℝ ↦ F θ * F (θ + α) * ‖HM α‖) from
        (((hF_cont.comp continuous_fst).mul (hF_cont.comp (continuous_fst.add continuous_snd))).mul
          (hcHM.norm.comp continuous_snd)))] at h1
  let G : ℝ → ℝ := fun α ↦ ∫ θ in (0 : ℝ)..1, F θ * F (θ + α)
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hF_cont.comp continuous_snd).mul (hF_cont.comp (continuous_snd.add continuous_fst))) 0 1
  have hG_le_amgm : ∀ α : ℝ, G α ≤ ∫ θ in (0 : ℝ)..1, F θ ^ 2 := fun α ↦ by
    have hF_sh : Continuous (fun θ : ℝ ↦ F (θ + α)) :=
      hF_cont.comp (continuous_id.add continuous_const)
    have hmono : G α ≤ ∫ θ in (0 : ℝ)..1, (F θ ^ 2 + F (θ + α) ^ 2) / 2 :=
      intervalIntegral.integral_mono_on zero_le_one ((hF_cont.mul hF_sh).intervalIntegrable 0 1)
        ((((hF_cont.pow 2).add (hF_sh.pow 2)).div_const 2).intervalIntegrable 0 1)
        fun θ _ ↦ by nlinarith [sq_nonneg (F θ - F (θ + α))]
    have hshift_sq : (∫ θ in (0 : ℝ)..1, F (θ + α) ^ 2) = ∫ θ in (0 : ℝ)..1, F θ ^ 2 := by
      have hper2 : Function.Periodic (fun θ : ℝ ↦ F θ ^ 2) 1 := fun θ ↦ by simp [hF_per θ]
      rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ ↦ F θ ^ 2) α, zero_add,
        add_comm (1 : ℝ) α]
      simpa using hper2.intervalIntegral_add_eq α 0
    have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 1) (μ := volume)
      (f := fun θ : ℝ ↦ F θ ^ 2) (g := fun θ : ℝ ↦ F (θ + α) ^ 2)
      ((hF_cont.pow 2).intervalIntegrable 0 1) ((hF_sh.pow 2).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_div, hadd, hshift_sq] at hmono; linarith
  have hG_le_parseval : ∀ α : ℝ, G α ≤ 33 * (M : ℝ) := fun α ↦
    (hG_le_amgm α).trans ((intervalIntegral.integral_mono_on zero_le_one
      ((hF_cont.pow 2).intervalIntegrable 0 1)
      (((continuous_intFourier I g).norm.pow 2).intervalIntegrable 0 1) fun θ _ ↦ by
        dsimp [F]; rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (by nlinarith [norm_psiExp_le_one T S θ, norm_nonneg (psiExp T S θ)])).trans
      (parseval_Icc_le hM1 hf n))
  simp_rw [intervalIntegral.integral_mul_const] at hlow1
  let A : ℝ := 2112 / (δ ^ 2 * (M : ℝ))
  have hA_pos : 0 < A := by positivity
  have hA_le_half : A ≤ 1 / 2 := by
    dsimp [A]; rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (by positivity)).mp hM_large]
  have hGHM_int : ∀ a b : ℝ, IntervalIntegrable (fun α ↦ G α * ‖HM α‖) volume a b := fun a b ↦
    (hG_cont.mul hcHM.norm).intervalIntegrable a b
  have hsplit_int : (∫ α in (-1 / 2 : ℝ)..(1 / 2), G α * ‖HM α‖) =
      (∫ α in (-1 / 2 : ℝ)..(-A), G α * ‖HM α‖) + (∫ α in (-A)..A, G α * ‖HM α‖) +
      (∫ α in A..(1 / 2 : ℝ), G α * ‖HM α‖) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hGHM_int _ _) (hGHM_int _ _),
      intervalIntegral.integral_add_adjacent_intervals (hGHM_int _ _) (hGHM_int _ _)]
  have htail_pos : (∫ α in A..(1 / 2 : ℝ), G α * ‖HM α‖) ≤ δ ^ 2 / 64 := by
    have hpt : ∀ α ∈ Set.Icc A (1 / 2 : ℝ), G α * ‖HM α‖ ≤ (33 / (M : ℝ)) * (α ^ 2)⁻¹ := by
      intro α hα
      have hα_pos : 0 < α := lt_of_lt_of_le hA_pos hα.1
      have hdist : Real.distInt α = α := by
        rw [distInt_eq_abs_of_abs_le_half (by rw [abs_of_pos hα_pos]; exact hα.2),
          abs_of_pos hα_pos]
      have hcap : Real.expSumCap (M : ℝ) α ≤ α⁻¹ :=
        (Real.expSumCap_le_inv_distInt (by rw [hdist]; exact hα_pos)).trans_eq (by rw [hdist])
      have hhm : ‖HM α‖ ≤ ((M : ℝ) ^ 2 * α ^ 2)⁻¹ :=
        calc ‖HM α‖ ≤ (Real.expSumCap (M : ℝ) α / (M : ℝ)) ^ 2 := norm_unifAvg_diff_stdExp_le hM1 α
          _ ≤ (α⁻¹ / (M : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (Real.expSumCap_nonneg hM0.le α) hM0.le)
                (div_le_div_of_nonneg_right hcap hM0.le) 2
          _ = ((M : ℝ) ^ 2 * α ^ 2)⁻¹ := by
              rw [div_pow, inv_pow, div_eq_mul_inv, mul_inv, mul_comm]
      calc G α * ‖HM α‖ ≤ (33 * (M : ℝ)) * ((M : ℝ) ^ 2 * α ^ 2)⁻¹ :=
            mul_le_mul (hG_le_parseval α) hhm (norm_nonneg _) (by positivity)
        _ = (33 / (M : ℝ)) * (α ^ 2)⁻¹ := by field_simp [hM0.ne']
    have hrhs_int : IntervalIntegrable (fun α : ℝ ↦ (33 / (M : ℝ)) * (α ^ 2)⁻¹)
        volume A (1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hA_le_half]
      exact continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun x hx ↦
        pow_ne_zero 2 (by linarith [hx.1]))
    calc (∫ α in A..(1 / 2 : ℝ), G α * ‖HM α‖)
        ≤ ∫ α in A..(1 / 2 : ℝ), (33 / (M : ℝ)) * (α ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on hA_le_half (hGHM_int _ _) hrhs_int hpt
      _ = (33 / (M : ℝ)) * ∫ α in A..(1 / 2 : ℝ), (α ^ 2)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (33 / (M : ℝ)) * A⁻¹ :=
          mul_le_mul_of_nonneg_left (integral_inv_sq_pos_le hA_pos hA_le_half) (by positivity)
      _ = δ ^ 2 / 64 := by dsimp [A]; field_simp [hM0.ne', hδ0.ne']; ring
  have htail_neg : (∫ α in (-1 / 2 : ℝ)..(-A), G α * ‖HM α‖) ≤ δ ^ 2 / 64 := by
    have hG_even : ∀ α : ℝ, G (-α) = G α := fun α ↦ by
      dsimp [G]
      have hc := intervalIntegral.integral_comp_add_right (fun θ : ℝ ↦ F θ * F (θ + α)) (-α)
        (a := 0) (b := 1)
      have heq : (∫ x in (0 : ℝ)..1, F (x + -α) * F (x + -α + α)) =
          ∫ x in (0 : ℝ)..1, F x * F (x + -α) := by
        congr 1; ext x; rw [neg_add_cancel_right, mul_comm]
      have hp2 : (∫ x in (-α)..(1 + -α), F x * F (x + α)) = ∫ x in (0 : ℝ)..1, F x * F (x + α) := by
        have hper' : Function.Periodic (fun θ : ℝ ↦ F θ * F (θ + α)) 1 := fun θ ↦ by
          dsimp only; rw [hF_per θ, show θ + 1 + α = (θ + α) + 1 by ring, hF_per]
        rw [add_comm (1 : ℝ) (-α)]; simpa using hper'.intervalIntegral_add_eq (-α) 0
      rw [zero_add] at hc; linarith
    have hc := intervalIntegral.integral_comp_neg (f := fun α ↦ G α * ‖HM α‖) (a := A) (b := 1 / 2)
    have hfn : (fun α : ℝ ↦ G (-α) * ‖HM (-α)‖) = fun α : ℝ ↦ G α * ‖HM α‖ := by
      ext α; rw [hG_even, hHM_even]
    rw [hfn, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hc; rw [← hc]; exact htail_pos
  have hmid_le : (∫ α in (-A)..A, G α * ‖HM α‖) ≤ (2 * A) * ∫ θ in (0 : ℝ)..1, F θ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : -A ≤ A) (hGHM_int (-A) A)
      intervalIntegrable_const fun α _ ↦
        (mul_le_of_le_one_right
          (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by dsimp [F]; positivity)
          (norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ (CircleMethod.norm_stdExp _).le)).trans
          (hG_le_amgm α)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  have hmid_ge : δ ^ 2 / 32 ≤ (2 * A) * ∫ θ in (0 : ℝ)..1, F θ ^ 2 := by
    linarith [hlow1, hsplit_int, htail_pos, htail_neg, hmid_le]
  rw [show (∫ θ in (0 : ℝ)..1, ‖intFourier I g θ‖ ^ 2 * ‖psiExp T S θ‖ ^ 2) =
      ∫ θ in (0 : ℝ)..1, F θ ^ 2 by congr 1; ext θ; dsimp [F]; ring]
  have hpos : 0 < δ ^ 2 * (M : ℝ) := by positivity
  have hmul : (δ ^ 2 / 32) * (δ ^ 2 * (M : ℝ)) ≤ 4224 * ∫ θ in (0 : ℝ)..1, F θ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hmid_ge hpos.le
    have hr : (2 * A * ∫ θ in (0 : ℝ)..1, F θ ^ 2) * (δ ^ 2 * (M : ℝ)) =
        4224 * ∫ θ in (0 : ℝ)..1, F θ ^ 2 := by dsimp [A]; field_simp [hpos.ne']; ring
    linarith
  have hlhs : (δ ^ 2 / 32) * (δ ^ 2 * (M : ℝ)) = δ ^ 4 * (M : ℝ) / 32 := by ring
  have hnn : 0 ≤ δ ^ 4 * (M : ℝ) := by positivity
  linarith

/-! ### 4. Step B2: Pointwise Major-Arc Structure on Large `|ψ(θ)|` -/

private lemma stepB2_major_arc_of_psi {δ L L' D θ : ℝ} {T : ℕ} {S : Finset ℤ}
    (hδ0 : 0 < δ) (hδ : δ ≤ ((2 : ℝ) ^ 200)⁻¹) (hL : 1 ≤ L) (hL' : 1 ≤ L')
    (hD1 : 1 ≤ D) (hT1 : 1 ≤ T) (hS_dioph : IsDiophantine L L' D S)
    (hD_ge : (L' / δ) ^ (8 * L) ≤ D) (hT_ge : (L' / δ) ^ (8 * L) ≤ (T : ℝ))
    (hpsi : δ ^ 2 / 4224 ≤ ‖psiExp T S θ‖) :
    ∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ (L' / δ) ^ (7 * L) ∧
      Real.distInt ((q' : ℝ) * θ) ≤ (L' / δ) ^ (7 * L) / ((T : ℝ) * D) := by
  classical
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ (by norm_num)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hbase : 1 ≤ L' / δ := one_le_div_delta hδ0 hδ hL'
  let c₀ : ℝ := δ ^ 2 / 4224
  have hc₀_pos : 0 < c₀ := by positivity
  let φS : ℤ → ℝ := fun u ↦ ‖unifAvg S (fun s ↦ CircleMethod.stdExp ((θ * (u : ℝ)) * (s : ℝ)))‖
  have hφS_le1 : ∀ u : ℤ, φS u ≤ 1 := fun _ ↦
    norm_unifAvg_le S _ zero_le_one fun _ _ ↦ (CircleMethod.norm_stdExp _).le
  have hφS_neg : ∀ u : ℤ, φS (-u) = φS u := fun u ↦ by
    dsimp [φS]
    have hconj : unifAvg S (fun s ↦ CircleMethod.stdExp ((θ * ((-u : ℤ) : ℝ)) * (s : ℝ))) =
        starRingEnd ℂ (unifAvg S (fun s ↦ CircleMethod.stdExp ((θ * (u : ℝ)) * (s : ℝ)))) := by
      simp only [unifAvg_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Complex.star_def, CircleMethod.star_stdExp]
      exact congrArg CircleMethod.stdExp (by push_cast; ring)
    rw [hconj, RingHomIsometric.norm_map]
  have hpsi_tri : c₀ ≤
      ((T : ℝ) ^ 2)⁻¹ * ∑ p ∈ intervalIcc T ×ˢ intervalIcc T, φS ((p.1 : ℤ) - p.2) := by
    refine hpsi.trans ?_; dsimp [psiExp, φS]
    rw [unifAvg_def, Finset.card_product, card_intervalIcc, Nat.cast_mul, norm_mul, norm_inv,
      norm_mul, Complex.norm_natCast, ← sq]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
    exact Finset.sum_congr rfl fun _ _ ↦ by
      congr 2; ext s; exact congrArg CircleMethod.stdExp (by ring)
  let U : Finset ℕ := (intervalIcc T).filter (fun u : ℕ ↦ c₀ / 2 ≤ φS (u : ℤ))
  have hU_card : (c₀ / 8) * (T : ℝ) ≤ (U.card : ℝ) := by
    let P_good := (intervalIcc T ×ˢ intervalIcc T).filter
      (fun p : ℕ × ℕ ↦ c₀ / 2 ≤ φS ((p.1 : ℤ) - p.2))
    have hP_ge : (c₀ / 2) * (T : ℝ) ^ 2 ≤ (P_good.card : ℝ) := by
      have hsplit := sum_weighted_filter_ge (intervalIcc T ×ˢ intervalIcc T)
        (w := fun _ ↦ (1 : ℝ)) (v := fun p ↦ φS ((p.1 : ℤ) - p.2))
        (fun _ _ ↦ zero_le_one) (fun p _ ↦ hφS_le1 _) (by positivity : 0 ≤ c₀ / 2)
      change ∑ p ∈ intervalIcc T ×ˢ intervalIcc T, 1 * φS ((p.1 : ℤ) - p.2) ≤
        (∑ _p ∈ P_good, (1 : ℝ)) + (∑ _p ∈ intervalIcc T ×ˢ intervalIcc T, (1 : ℝ)) * (c₀ / 2)
        at hsplit
      simp only [one_mul, Finset.sum_const, Finset.card_product, card_intervalIcc, nsmul_eq_mul,
        mul_one, ← sq, Nat.cast_pow] at hsplit
      have hmul := mul_le_mul_of_nonneg_left hpsi_tri (by positivity : (0 : ℝ) ≤ (T : ℝ) ^ 2)
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hT_pos.ne'), one_mul] at hmul; linarith
    have hP_le : P_good.card ≤ T + 2 * T * U.card := by
      let P_eq := P_good.filter (fun p : ℕ × ℕ ↦ p.1 = p.2)
      let P_gt := P_good.filter (fun p : ℕ × ℕ ↦ p.2 < p.1)
      let P_lt := P_good.filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
      have hcov : P_good ⊆ P_eq ∪ P_gt ∪ P_lt := fun p hp ↦ by
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hlt⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, heq⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hgt⟩))
      have hc_eq : P_eq.card ≤ T := by
        have hsub : P_eq ⊆ (intervalIcc T).image (fun t : ℕ ↦ (t, t)) := fun p hp ↦ by
          obtain ⟨hpG, heq⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_image.mpr ⟨p.1,
            (Finset.mem_product.mp (Finset.mem_filter.mp hpG).1).1, Prod.ext rfl heq⟩
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans_eq (card_intervalIcc T))
      have hc_gt : P_gt.card ≤ T * U.card :=
        (Finset.card_le_card_of_injOn (t := intervalIcc T ×ˢ U) (fun p : ℕ × ℕ ↦ (p.2, p.1 - p.2))
          (fun p hp ↦ by
            obtain ⟨hpG, hlt⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpP, hφ⟩ := Finset.mem_filter.mp hpG
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
            have h1 := mem_intervalIcc.mp hp1; have h2 := mem_intervalIcc.mp hp2; dsimp only
            refine Finset.mem_product.mpr ⟨hp2, Finset.mem_filter.mpr
              ⟨mem_intervalIcc.mpr ⟨by omega, by omega⟩, by rwa [Int.ofNat_sub hlt.le]⟩⟩)
          (fun p₁ hp₁ p₂ hp₂ h12 ↦ by
            have hlt1 := (Finset.mem_filter.mp hp₁).2; have hlt2 := (Finset.mem_filter.mp hp₂).2
            simp only [Prod.mk.injEq] at h12; exact Prod.ext (by omega) h12.1)).trans_eq
          (by rw [Finset.card_product, card_intervalIcc])
      have hc_lt : P_lt.card ≤ T * U.card :=
        (Finset.card_le_card_of_injOn (t := intervalIcc T ×ˢ U) (fun p : ℕ × ℕ ↦ (p.1, p.2 - p.1))
          (fun p hp ↦ by
            obtain ⟨hpG, hlt⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpP, hφ⟩ := Finset.mem_filter.mp hpG
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
            have h1 := mem_intervalIcc.mp hp1; have h2 := mem_intervalIcc.mp hp2; dsimp only
            refine Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr
              ⟨mem_intervalIcc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
            rwa [← hφS_neg, show -(((p.2 - p.1 : ℕ) : ℤ)) = (p.1 : ℤ) - p.2 by
              rw [Int.ofNat_sub hlt.le]; ring])
          (fun p₁ hp₁ p₂ hp₂ h12 ↦ by
            have hlt1 := (Finset.mem_filter.mp hp₁).2; have hlt2 := (Finset.mem_filter.mp hp₂).2
            simp only [Prod.mk.injEq] at h12; exact Prod.ext h12.1 (by omega))).trans_eq
          (by rw [Finset.card_product, card_intervalIcc])
      calc P_good.card ≤ (P_eq ∪ P_gt ∪ P_lt).card := Finset.card_le_card hcov
        _ ≤ (P_eq ∪ P_gt).card + P_lt.card := Finset.card_union_le _ _
        _ ≤ P_eq.card + P_gt.card + P_lt.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ T + 2 * T * U.card := by nlinarith
    have hP_leR : (P_good.card : ℝ) ≤ (T : ℝ) + 2 * (T : ℝ) * (U.card : ℝ) := by
      exact_mod_cast hP_le
    have h1_le : (1 : ℝ) ≤ (c₀ / 4) * (T : ℝ) := by
      have hT_big : 16896 / δ ^ 2 ≤ (T : ℝ) :=
        calc 16896 / δ ^ 2 = 16896 * (δ ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ 16896 * (L' / δ) ^ (2 * L) :=
              mul_le_mul_of_nonneg_left (inv_sq_delta_le_rpow hδ0 hδ1 hL hL') (by norm_num)
          _ ≤ (L' / δ) ^ (8 * L) := rpow_mul_const_le hδ0 hδ hL hL' (by norm_num) (by norm_num)
          _ ≤ (T : ℝ) := hT_ge
      have hmul := (div_le_iff₀ (by positivity)).mp hT_big; dsimp [c₀]; linarith
    have hT_le : (T : ℝ) ≤ (c₀ / 4) * (T : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1_le hT_pos.le; nlinarith
    have h2TU : (c₀ / 4) * (T : ℝ) ^ 2 ≤ 2 * (T : ℝ) * (U.card : ℝ) := by linarith
    nlinarith
  have hQ_rpow : (L' / (c₀ / 2)) ^ L ≤ (L' / δ) ^ ((9 / 4 : ℝ) * L) := by
    have hinv_le : δ⁻¹ ≤ L' / δ := by rw [← one_div]; exact div_le_div_of_nonneg_right hL' hδ0.le
    have h8448_1 : (8448 : ℝ) ≤ (L' / δ) ^ (1 / 4 : ℝ) := by
      have h4 : (8448 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ 200 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      calc (8448 : ℝ) = ((8448 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((2 : ℝ) ^ 200) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by positivity)
        _ ≤ (L' / δ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (two_pow_200_le_div hδ0 hδ hL') (by positivity)
    have hbase_le : L' / (c₀ / 2) ≤ (L' / δ) ^ (9 / 4 : ℝ) :=
      calc L' / (c₀ / 2) = 8448 * (L' / δ) * δ⁻¹ := by dsimp [c₀]; field_simp [hδ0.ne']; ring
        _ ≤ (L' / δ) ^ (1 / 4 : ℝ) * (L' / δ) * (L' / δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h8448_1 (by positivity)) hinv_le
              (by positivity) (by positivity)
        _ = (L' / δ) ^ (9 / 4 : ℝ) := by
            conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (L' / δ)]
            conv_lhs => arg 2; rw [← Real.rpow_one (L' / δ)]
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
            congr 1; norm_num
    exact (Real.rpow_le_rpow (by positivity) hbase_le (by linarith)).trans_eq
      (by rw [← Real.rpow_mul (by positivity)])
  have hdioph_u : ∀ u ∈ U, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / δ) ^ ((9 / 4 : ℝ) * L) ∧
      Real.distInt ((q : ℝ) * (θ * (u : ℝ))) ≤ (L' / δ) ^ ((9 / 4 : ℝ) * L) / D := by
    intro u hu
    obtain ⟨q, hq1, hq_le, hq_dist⟩ := (isDiophantine_iff.mp hS_dioph) (c₀ / 2) (by positivity)
      (by dsimp [c₀]; nlinarith) (θ * (u : ℝ)) (Finset.mem_filter.mp hu).2
    exact ⟨q, hq1, hq_le.trans hQ_rpow,
      hq_dist.trans (div_le_div_of_nonneg_right hQ_rpow (by linarith))⟩
  let Q₀ : ℕ := ⌊(L' / δ) ^ ((9 / 4 : ℝ) * L)⌋₊
  have hQ₀_pos : 1 ≤ Q₀ := Nat.floor_pos.mpr (Real.one_le_rpow hbase (by positivity))
  let chooseQ : ℕ → ℕ := fun u ↦ if hu : u ∈ U then Classical.choose (hdioph_u u hu) else 1
  have hmaps_Q : ∀ u ∈ U, chooseQ u ∈ intervalIcc Q₀ := fun u hu ↦ by
    have hspec := Classical.choose_spec (hdioph_u u hu)
    rw [mem_intervalIcc, show chooseQ u = Classical.choose (hdioph_u u hu) by simp [chooseQ, hu]]
    exact ⟨hspec.1, Nat.le_floor hspec.2.1⟩
  have hU_sum : (c₀ / 8) * (T : ℝ) ≤ ∑ _u ∈ U, (1 : ℝ) := by simpa using hU_card
  obtain ⟨q₀, hq₀_mem, hq₀_card⟩ :=
    exists_fiber_ge hQ₀_pos (μ := fun _ ↦ (1 : ℝ)) hmaps_Q hU_sum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hq₀_card
  have hq₀_1 : 1 ≤ q₀ := (mem_intervalIcc.mp hq₀_mem).1
  have hq₀_le : (q₀ : ℝ) ≤ (L' / δ) ^ ((9 / 4 : ℝ) * L) :=
    (show (q₀ : ℝ) ≤ Q₀ by exact_mod_cast (mem_intervalIcc.mp hq₀_mem).2).trans
      (Nat.floor_le (by positivity))
  let δ₁ : ℝ := (L' / δ) ^ ((9 / 4 : ℝ) * L) / D
  let δ₂ : ℝ := (L' / δ) ^ (-(9 / 2 : ℝ) * L)
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hδ₂_le : δ₂ ≤ (c₀ / 8) / (Q₀ : ℝ) := by
    refine (le_div_iff₀ (Nat.cast_pos.mpr hQ₀_pos)).mpr ?_
    have h1 := (rpow_mul_const_le hδ0 hδ hL hL' (C := 33792) (a := -(9 / 4)) (b := -2)
      (by norm_num) (by norm_num)).trans (neg_rpow_le_pow_delta hδ0 hδ1 hL hL' 2)
    calc δ₂ * (Q₀ : ℝ) ≤ (L' / δ) ^ (-(9 / 2 : ℝ) * L) * (L' / δ) ^ ((9 / 4 : ℝ) * L) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hδ₂_pos.le
      _ = (L' / δ) ^ (-(9 / 4 : ℝ) * L) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
      _ ≤ c₀ / 8 := by dsimp [c₀]; linarith
  have hsub_vino : U.filter (fun u ↦ chooseQ u = q₀) ⊆
      (intervalIcc T).filter (fun t : ℕ ↦ Real.distInt (((q₀ : ℝ) * θ) * (t : ℝ)) ≤ δ₁) := by
    intro u hu; obtain ⟨huU, hchu⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huU).1, ?_⟩
    have hdist := (Classical.choose_spec (hdioph_u u huU)).2.2
    have hch : chooseQ u = Classical.choose (hdioph_u u huU) := by simp [chooseQ, huU]
    rw [← hch, hchu] at hdist; rwa [mul_assoc]
  have hcard_vino : δ₂ * (T : ℝ) ≤
      (((intervalIcc T).filter (fun t : ℕ ↦ Real.distInt (((q₀ : ℝ) * θ) * (t : ℝ)) ≤ δ₁)).card :
        ℝ) := by
    have h1 : δ₂ * (T : ℝ) ≤ ((c₀ / 8) * (T : ℝ)) / (Q₀ : ℝ) := by
      rw [← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_right hδ₂_le hT_pos.le
    exact h1.trans (hq₀_card.trans (by exact_mod_cast Finset.card_le_card hsub_vino))
  have h32 : 32 * δ₁ ≤ δ₂ := by
    dsimp [δ₁]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    calc 32 * (L' / δ) ^ ((9 / 4 : ℝ) * L)
        ≤ (L' / δ) ^ ((7 / 2 : ℝ) * L) :=
          rpow_mul_const_le hδ0 hδ hL hL' (by norm_num) (by norm_num)
      _ = (L' / δ) ^ (-(9 / 2 : ℝ) * L) * (L' / δ) ^ (8 * L) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
      _ ≤ δ₂ * D := mul_le_mul_of_nonneg_left hD_ge hδ₂_pos.le
  have h16_eq : 16 / δ₂ = 16 * (L' / δ) ^ ((9 / 2 : ℝ) * L) := by
    dsimp [δ₂]; rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_mul, neg_neg]
  have hT16 : 16 / δ₂ ≤ (T : ℝ) := by
    rw [h16_eq]; exact (rpow_mul_const_le hδ0 hδ hL hL' (by norm_num) (by norm_num)).trans hT_ge
  obtain ⟨q, hq1, hq_le, hq_dist⟩ := vino_lemma hT1 hδ₁_pos hδ₂_pos h32 hT16 hcard_vino
  refine ⟨q * q₀, Nat.mul_pos hq1 hq₀_1, ?_, ?_⟩
  · rw [h16_eq] at hq_le
    have hq_r : (q : ℝ) ≤ (L' / δ) ^ ((19 / 4 : ℝ) * L) :=
      hq_le.trans (rpow_mul_const_le hδ0 hδ hL hL' (by norm_num) (by norm_num))
    push_cast
    exact (mul_le_mul hq_r hq₀_le (Nat.cast_nonneg q₀) (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by positivity)]; congr 1; ring)
  · rw [show (((q * q₀ : ℕ) : ℝ) * θ) = ((q₀ : ℝ) * θ) * (q : ℝ) by push_cast; ring]
    have hrhs : δ₁ * δ₂⁻¹ * (T : ℝ)⁻¹ = (L' / δ) ^ ((27 / 4 : ℝ) * L) / ((T : ℝ) * D) := by
      dsimp [δ₁, δ₂]; rw [← Real.rpow_neg (by positivity), neg_mul, neg_neg]
      calc (L' / δ) ^ ((9 / 4 : ℝ) * L) / D * (L' / δ) ^ ((9 / 2 : ℝ) * L) * (T : ℝ)⁻¹
          = ((L' / δ) ^ ((9 / 4 : ℝ) * L) * (L' / δ) ^ ((9 / 2 : ℝ) * L)) / ((T : ℝ) * D) := by
            field_simp [hT_pos.ne', (show D ≠ 0 by linarith)]
        _ = (L' / δ) ^ ((27 / 4 : ℝ) * L) / ((T : ℝ) * D) := by
            rw [← Real.rpow_add (by positivity)]; congr 2; ring
    rw [hrhs] at hq_dist
    exact hq_dist.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hbase (by linarith)) (by positivity))

/-! ### 5. Step B3 & B4: Major-Arc Peak and Single-`n` Local `U¹` Correlation -/

private lemma exists_local_u1_of_corr {δ L L' D : ℝ} {T H : ℕ} {S : Finset ℤ} {f : ℤ → ℂ} {n : ℤ}
    (hδ0 : 0 < δ) (hδ : δ ≤ ((2 : ℝ) ^ 200)⁻¹) (hL : 1 ≤ L) (hL' : 1 ≤ L')
    (hD1 : 1 ≤ D) (hT1 : 1 ≤ T) (hH1 : 1 ≤ H)
    (hS_dioph : IsDiophantine L L' D S) (hS_diam : ∀ s ∈ S, |(s : ℝ)| ≤ 4 * D)
    (hD_ge : (L' / δ) ^ (8 * L) ≤ D) (hT_ge : (L' / δ) ^ (8 * L) ≤ (T : ℝ))
    (hH_le : (H : ℝ) ≤ (δ / L') ^ (50 * L) * ((T : ℝ) * D))
    (hf : IsOneBounded f) (hn_corr : δ ^ 2 / 16 ≤ localCorr f T ⌊(T : ℝ) * D⌋₊ S n) :
    let M : ℕ := ⌊(T : ℝ) * D⌋₊
    let I : Finset ℤ := Finset.Icc (-(16 * (M : ℤ))) (16 * (M : ℤ))
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / δ) ^ (7 * L) ∧
      (L' / δ) ^ (-(20 : ℝ) * L) ≤
        (unifAvg I (fun m ↦
          ((‖unifAvg (intervalIcc H) (fun h ↦ f (n + m + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ))).re := by
  intro M I
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ (by norm_num)
  have hbase : 1 ≤ L' / δ := one_le_div_delta hδ0 hδ hL'
  have hTD_ge : (L' / δ) ^ (16 * L) ≤ (T : ℝ) * D :=
    (by rw [← Real.rpow_add (by positivity)]; congr 1; ring :
      (L' / δ) ^ (16 * L) = (L' / δ) ^ (8 * L) * (L' / δ) ^ (8 * L)).trans_le
      (mul_le_mul hT_ge hD_ge (by positivity) (Nat.cast_nonneg T))
  have hM_ge_half : (T : ℝ) * D / 2 ≤ (M : ℝ) := by
    have hTD2 : 2 ≤ (T : ℝ) * D := (le_trans (by norm_num)
      ((rpow_quarter_ge_two_pow_fifty hδ0 hδ hL hL').trans
        (Real.rpow_le_rpow_of_exponent_le hbase (by linarith)))).trans hTD_ge
    linarith [Nat.lt_floor_add_one ((T : ℝ) * D)]
  have hM_le_TD : (M : ℝ) ≤ (T : ℝ) * D := Nat.floor_le (by positivity)
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hT1) hD1)
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_large : 4224 / δ ^ 2 ≤ (M : ℝ) := by
    have h2 : 8448 / δ ^ 2 ≤ (T : ℝ) * D :=
      calc 8448 / δ ^ 2 = 8448 * (δ ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ 8448 * (L' / δ) ^ (2 * L) :=
            mul_le_mul_of_nonneg_left (inv_sq_delta_le_rpow hδ0 hδ1 hL hL') (by norm_num)
        _ ≤ (L' / δ) ^ (16 * L) := rpow_mul_const_le hδ0 hδ hL hL' (by norm_num) (by norm_num)
        _ ≤ (T : ℝ) * D := hTD_ge
    linarith [show 4224 / δ ^ 2 = (8448 / δ ^ 2) / 2 by ring]
  let g : ℤ → ℂ := fun m ↦ if m ∈ I then f (n + m) else 0
  have hl2_psi := stepB1_fourier_l2_psi hδ0 hM_large (by linarith) hS_diam hf hn_corr
  let Q : ℕ := ⌊(L' / δ) ^ (7 * L)⌋₊
  let Δ : ℝ := (L' / δ) ^ (7 * L) / ((T : ℝ) * D)
  have hΔ_pos : 0 < Δ := by positivity
  let Θ : Set ℝ := ⋃ q ∈ intervalIcc Q, {θ ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((q : ℝ) * θ) ≤ Δ}
  have hΘ_meas : MeasurableSet Θ :=
    Finset.measurableSet_biUnion (intervalIcc Q) fun q _ ↦ measurableSet_Ico_distInt_mul_le q Δ
  have hΘ_sub : Θ ⊆ Set.Ico 0 1 := fun _ hθ ↦ by
    rcases Set.mem_iUnion₂.mp hθ with ⟨_, _, h1, _⟩; exact h1
  have hΘ_vol : (volume Θ).toReal ≤ 2 * (L' / δ) ^ (14 * L) / ((T : ℝ) * D) := by
    have hfin : ∀ q ∈ intervalIcc Q,
        volume {θ ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((q : ℝ) * θ) ≤ Δ} ≠ ⊤ := fun _ _ ↦
      ne_of_lt (lt_of_le_of_lt (measure_mono fun _ h ↦ h.1) (by simp [Real.volume_Ico]))
    have hsum_toReal : (volume Θ).toReal ≤ ∑ q ∈ intervalIcc Q,
        (volume {θ ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((q : ℝ) * θ) ≤ Δ}).toReal :=
      (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) (measure_biUnion_finset_le _ _)).trans_eq
        (ENNReal.toReal_sum hfin)
    calc (volume Θ).toReal
        ≤ ∑ _q ∈ intervalIcc Q, (2 * Δ) := hsum_toReal.trans (Finset.sum_le_sum fun q hq ↦
            volume_Ico_distInt_mul_le (mem_intervalIcc.mp hq).1 hΔ_pos.le)
      _ = (Q : ℝ) * (2 * Δ) := by rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul]
      _ ≤ (L' / δ) ^ (7 * L) * (2 * ((L' / δ) ^ (7 * L) / ((T : ℝ) * D))) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = 2 * (L' / δ) ^ (14 * L) / ((T : ℝ) * D) := by
          rw [show (L' / δ) ^ (7 * L) * (2 * ((L' / δ) ^ (7 * L) / ((T : ℝ) * D))) =
            2 * ((L' / δ) ^ (7 * L) * (L' / δ) ^ (7 * L)) / ((T : ℝ) * D) by ring,
            ← Real.rpow_add (by positivity)]; congr 3; ring
  have hΘ_int : (δ ^ 4 * (M : ℝ)) / 540672 ≤ ∫ θ in Θ, ‖intFourier I g θ‖ ^ 2 := by
    have hint_g2 : IntegrableOn (fun θ : ℝ ↦ ‖intFourier I g θ‖ ^ 2) (Set.Ico 0 1) volume :=
      (((continuous_intFourier I g).norm.pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ico_subset_Icc_self
    have hint_lhs : IntegrableOn (fun θ : ℝ ↦ ‖intFourier I g θ‖ ^ 2 * ‖psiExp T S θ‖ ^ 2)
        (Set.Ico 0 1) volume :=
      ((((continuous_intFourier I g).norm.pow 2).mul
        ((continuous_psiExp T S).norm.pow 2)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ico_subset_Icc_self
    have hint_ind := hint_g2.indicator hΘ_meas
    have hpt_bound : ∀ θ ∈ Set.Ico (0 : ℝ) 1, ‖intFourier I g θ‖ ^ 2 * ‖psiExp T S θ‖ ^ 2 ≤
        Θ.indicator (fun θ ↦ ‖intFourier I g θ‖ ^ 2) θ +
          (δ ^ 2 / 4224) ^ 2 * ‖intFourier I g θ‖ ^ 2 := by
      intro θ hθ
      by_cases hbig : δ ^ 2 / 4224 ≤ ‖psiExp T S θ‖
      · obtain ⟨q', hq'1, hq'le, hq'dist⟩ :=
          stepB2_major_arc_of_psi hδ0 hδ hL hL' hD1 hT1 hS_dioph hD_ge hT_ge hbig
        have hθΘ : θ ∈ Θ := Set.mem_iUnion₂.mpr
          ⟨q', mem_intervalIcc.mpr ⟨hq'1, Nat.le_floor hq'le⟩, ⟨hθ, hq'dist⟩⟩
        rw [Set.indicator_of_mem hθΘ]
        have h1 := mul_le_of_le_one_right (sq_nonneg ‖intFourier I g θ‖)
          (show ‖psiExp T S θ‖ ^ 2 ≤ 1 by
            nlinarith [norm_psiExp_le_one T S θ, norm_nonneg (psiExp T S θ)])
        linarith [show (0 : ℝ) ≤ (δ ^ 2 / 4224) ^ 2 * ‖intFourier I g θ‖ ^ 2 by positivity]
      · push Not at hbig
        have h1 : ‖intFourier I g θ‖ ^ 2 * ‖psiExp T S θ‖ ^ 2 ≤
            (δ ^ 2 / 4224) ^ 2 * ‖intFourier I g θ‖ ^ 2 := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbig.le 2)
            (sq_nonneg _)
        linarith [Set.indicator_nonneg (s := Θ) (fun x _ ↦ sq_nonneg ‖intFourier I g x‖) θ]
    have hIco_eq : ∀ φ : ℝ → ℝ, (∫ θ in (0 : ℝ)..1, φ θ) = ∫ θ in Set.Ico (0 : ℝ) 1, φ θ :=
      fun _ ↦ by rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ico_eq_integral_Ioo]
    have hmono : (∫ θ in Set.Ico (0 : ℝ) 1, ‖intFourier I g θ‖ ^ 2 * ‖psiExp T S θ‖ ^ 2) ≤
        ∫ θ in Set.Ico (0 : ℝ) 1, (Θ.indicator (fun θ ↦ ‖intFourier I g θ‖ ^ 2) θ +
          (δ ^ 2 / 4224) ^ 2 * ‖intFourier I g θ‖ ^ 2) :=
      MeasureTheory.setIntegral_mono_on hint_lhs (hint_ind.add (hint_g2.const_mul _))
        measurableSet_Ico hpt_bound
    rw [MeasureTheory.integral_add hint_ind (hint_g2.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.setIntegral_indicator hΘ_meas, Set.inter_eq_right.mpr hΘ_sub,
      ← hIco_eq, ← hIco_eq] at hmono
    have htail : (δ ^ 2 / 4224) ^ 2 * ∫ θ in (0 : ℝ)..1, ‖intFourier I g θ‖ ^ 2 ≤
        (δ ^ 4 * (M : ℝ)) / 540672 :=
      calc (δ ^ 2 / 4224) ^ 2 * ∫ θ in (0 : ℝ)..1, ‖intFourier I g θ‖ ^ 2
          ≤ (δ ^ 2 / 4224) ^ 2 * (33 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (parseval_Icc_le hM1 hf n) (by positivity)
        _ = (33 / 4224 ^ 2) * (δ ^ 4 * (M : ℝ)) := by ring
        _ ≤ (1 / 540672) * (δ ^ 4 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (δ ^ 4 * (M : ℝ)) / 540672 := by ring
    linarith
  have hpeak_ex : ∃ θ ∈ Θ, (L' / δ) ^ (-(19 / 2 : ℝ) * L) * (M : ℝ) ≤ ‖intFourier I g θ‖ := by
    by_contra! hall
    have hint_Θ : IntegrableOn (fun θ : ℝ ↦ ‖intFourier I g θ‖ ^ 2) Θ volume :=
      (((continuous_intFourier I g).norm.pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set (hΘ_sub.trans Set.Ico_subset_Icc_self)
    have hΘ_fin : volume Θ < ⊤ := lt_of_le_of_lt (measure_mono hΘ_sub) (by simp [Real.volume_Ico])
    have hle := MeasureTheory.setIntegral_mono_on hint_Θ (integrableOn_const hΘ_fin.ne) hΘ_meas
      fun θ hθ ↦ pow_le_pow_left₀ (norm_nonneg _) (hall θ hθ).le 2
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    have h1 : (volume Θ).toReal * ((L' / δ) ^ (-(19 / 2 : ℝ) * L) * (M : ℝ)) ^ 2 ≤
        2 * (L' / δ) ^ (-(5 : ℝ) * L) * (M : ℝ) := by
      have hpow : ((L' / δ) ^ (-(19 / 2 : ℝ) * L)) ^ 2 = (L' / δ) ^ (-(19 : ℝ) * L) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      calc (volume Θ).toReal * ((L' / δ) ^ (-(19 / 2 : ℝ) * L) * (M : ℝ)) ^ 2
          ≤ (2 * (L' / δ) ^ (14 * L) / ((T : ℝ) * D)) *
              ((L' / δ) ^ (-(19 : ℝ) * L) * (M : ℝ) ^ 2) := by
            rw [mul_pow, hpow]; exact mul_le_mul_of_nonneg_right hΘ_vol (by positivity)
        _ = 2 * ((L' / δ) ^ (14 * L) * (L' / δ) ^ (-(19 : ℝ) * L)) *
              ((M : ℝ) / ((T : ℝ) * D)) * (M : ℝ) := by ring
        _ ≤ 2 * (L' / δ) ^ (-(5 : ℝ) * L) * 1 * (M : ℝ) := by
            rw [← Real.rpow_add (by positivity),
              show 14 * L + -(19 : ℝ) * L = -(5 : ℝ) * L by ring]
            have hratio : (M : ℝ) / ((T : ℝ) * D) ≤ 1 := (div_le_one (by positivity)).mpr hM_le_TD
            gcongr
        _ = 2 * (L' / δ) ^ (-(5 : ℝ) * L) * (M : ℝ) := by ring
    have h2 : 2 * (L' / δ) ^ (-(5 : ℝ) * L) < δ ^ 4 / 540672 := by
      have h3 := (rpow_mul_const_le hδ0 hδ hL hL' (C := 2162688) (a := -5) (b := -4)
        (by norm_num) (by norm_num)).trans (neg_rpow_le_pow_delta hδ0 hδ1 hL hL' 4)
      linarith [show (0 : ℝ) < (L' / δ) ^ (-(5 : ℝ) * L) by positivity]
    linarith [(h1.trans_lt (mul_lt_mul_of_pos_right h2 hM0)).trans_eq
      (show (δ ^ 4 / 540672) * (M : ℝ) = (δ ^ 4 * (M : ℝ)) / 540672 by ring)]
  obtain ⟨θ, hθΘ, hpeak⟩ := hpeak_ex
  rcases Set.mem_iUnion₂.mp hθΘ with ⟨q, hq_mem, _, hq_dist⟩
  have hq1 : 1 ≤ q := (mem_intervalIcc.mp hq_mem).1
  have hq_le : (q : ℝ) ≤ (L' / δ) ^ (7 * L) :=
    (show (q : ℝ) ≤ Q by exact_mod_cast (mem_intervalIcc.mp hq_mem).2).trans
      (Nat.floor_le (by positivity))
  refine ⟨q, hq1, hq_le, ?_⟩
  have hI_nat : I.card = 32 * M + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
  have hIcard : (I.card : ℝ) ≤ 33 * (M : ℝ) := by
    have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    rw [hI_nat]; push_cast; linarith
  have hIcard_pos : (0 : ℝ) < I.card := by rw [hI_nat]; positivity
  let S₀ : ℂ := unifAvg I (fun m ↦ f (n + m) * CircleMethod.stdExp (-(θ * (m : ℝ))))
  have hS₀_ge : (L' / δ) ^ (-(19 / 2 : ℝ) * L) / 33 ≤ ‖S₀‖ := by
    have hS₀_eq : S₀ = ((I.card : ℂ)⁻¹) * intFourier I g θ := by
      dsimp [S₀]; rw [unifAvg_def, intFourier_apply]; congr 1
      exact Finset.sum_congr rfl fun m hm ↦ by
        dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
    rw [hS₀_eq, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    calc (L' / δ) ^ (-(19 / 2 : ℝ) * L) / 33
        = ((L' / δ) ^ (-(19 / 2 : ℝ) * L) * (M : ℝ)) / (33 * (M : ℝ)) := by field_simp [hM0.ne']
      _ ≤ ‖intFourier I g θ‖ / (I.card : ℝ) := div_le_div₀ (by positivity) hpeak hIcard_pos hIcard
  let S₁ : ℂ := unifAvg I (fun m ↦ CircleMethod.stdExp (-(θ * (m : ℝ))) *
    unifAvg (intervalIcc H) (fun h ↦ f (n + m + (q : ℤ) * h)))
  have hS_diff : ‖S₀ - S₁‖ ≤ (L' / δ) ^ (-(19 / 2 : ℝ) * L) / 66 := by
    let S_mid : ℂ := unifAvg (intervalIcc H) (fun h ↦
      unifAvg I (fun m ↦ f (n + m) * CircleMethod.stdExp (-(θ * ((m : ℝ) - (q : ℝ) * h)))))
    have h1 : ‖S₀ - S_mid‖ ≤ 8 * (H : ℝ) * Δ := by
      have hH_ne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hconst : S₀ = unifAvg (intervalIcc H) (fun _ ↦ S₀) := by
        rw [unifAvg_def, Finset.sum_const, card_intervalIcc, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hH_ne, one_mul]
      have hrew : S₀ - S_mid = unifAvg (intervalIcc H) (fun h ↦
          unifAvg I (fun m ↦ f (n + m) * CircleMethod.stdExp (-(θ * (m : ℝ))) *
            (1 - CircleMethod.stdExp (((q : ℝ) * θ) * (h : ℝ))))) := by
        conv_lhs => rw [hconst]
        dsimp [S_mid]; rw [prod_avg_sub]; congr 1; ext h; dsimp [S₀]; rw [prod_avg_sub]
        congr 1; ext m
        have hexp : CircleMethod.stdExp (-(θ * ((m : ℝ) - (q : ℝ) * h))) =
            CircleMethod.stdExp (-(θ * (m : ℝ))) *
              CircleMethod.stdExp (((q : ℝ) * θ) * (h : ℝ)) := by
          rw [← CircleMethod.stdExp_add]; exact congrArg CircleMethod.stdExp (by ring)
        rw [hexp]; ring
      rw [hrew]
      refine norm_unifAvg_le _ _ (by positivity) fun h hh ↦
        norm_unifAvg_le _ _ (by positivity) fun m _ ↦ ?_
      rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one, norm_sub_rev]
      have hh_le : (h : ℝ) ≤ H := by exact_mod_cast (mem_intervalIcc.mp hh).2
      refine (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans ?_
      calc ‖CircleMethod.stdExp (((q : ℝ) * θ) * (h : ℝ)) - 1‖
          ≤ 2 * Real.pi * Real.distInt (((q : ℝ) * θ) * (h : ℝ)) := norm_stdExp_sub_one_le _
        _ ≤ 2 * Real.pi * ((h : ℝ) * Real.distInt ((q : ℝ) * θ)) :=
            mul_le_mul_of_nonneg_left (distInt_mul_nat_le _ h) (by positivity)
        _ ≤ 8 * ((H : ℝ) * Δ) := mul_le_mul (by linarith [Real.pi_lt_four])
            (mul_le_mul hh_le hq_dist (Real.distInt_nonneg _) (Nat.cast_nonneg H))
            (mul_nonneg (Nat.cast_nonneg h) (Real.distInt_nonneg _)) (by norm_num)
        _ = 8 * (H : ℝ) * Δ := by ring
    have h2 : ‖S_mid - S₁‖ ≤ (q : ℝ) * (H : ℝ) / (16 * (M : ℝ)) := by
      have hS₁_swap : S₁ = unifAvg (intervalIcc H) (fun h ↦ unifAvg I (fun m ↦
          f (n + (m + (q : ℤ) * h)) * CircleMethod.stdExp (-(θ * (m : ℝ))))) := by
        dsimp [S₁]; simp_rw [unifAvg_def, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [add_assoc]; ring
      rw [hS₁_swap]; dsimp [S_mid]; rw [prod_avg_sub]
      refine norm_unifAvg_le _ _ (by positivity) fun h hh ↦ ?_
      let Φh : ℤ → ℂ := fun x ↦ f (n + x) * CircleMethod.stdExp (-(θ * ((x : ℝ) - (q : ℝ) * h)))
      have hΦh_bd : IsOneBounded Φh := fun x ↦ by
        dsimp [Φh]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; exact hf _
      have hI_eq : I = Finset.Ico (-(16 * (M : ℤ))) (16 * (M : ℤ) + 1) := by
        ext x; simp only [I, Finset.mem_Icc, Finset.mem_Ico]; omega
      have hsh := norm_unifAvg_Ico_sub_shift_le (a := -(16 * (M : ℤ))) (b := 16 * (M : ℤ) + 1)
        (by omega) hΦh_bd ((q : ℤ) * h)
      have hshift_eq : (fun m : ℤ ↦ Φh (m + (q : ℤ) * h)) =
          fun m : ℤ ↦ f (n + (m + (q : ℤ) * h)) * CircleMethod.stdExp (-(θ * (m : ℝ))) := by
        ext m; dsimp [Φh]; congr 1; exact congrArg CircleMethod.stdExp (by push_cast; ring)
      rw [hshift_eq, ← hI_eq] at hsh
      have hden : 32 * (M : ℝ) ≤ ((16 * (M : ℤ) + 1 - -(16 * (M : ℤ))).toNat : ℝ) := by
        rw [show (16 * (M : ℤ) + 1 - -(16 * (M : ℤ))).toNat = 32 * M + 1 by omega]
        push_cast; linarith
      have hnum : (((q : ℤ) * h).natAbs : ℝ) ≤ (q : ℝ) * (H : ℝ) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        exact_mod_cast Nat.mul_le_mul_left q (mem_intervalIcc.mp hh).2
      calc ‖unifAvg I (fun m ↦ Φh m) -
              unifAvg I (fun m ↦ f (n + (m + (q : ℤ) * h)) * CircleMethod.stdExp (-(θ * (m : ℝ))))‖
          ≤ 2 * (((q : ℤ) * h).natAbs : ℝ) / ((16 * (M : ℤ) + 1 - -(16 * (M : ℤ))).toNat : ℝ) := hsh
        _ ≤ 2 * ((q : ℝ) * (H : ℝ)) / (32 * (M : ℝ)) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hden
        _ = (q : ℝ) * (H : ℝ) / (16 * (M : ℝ)) := by ring
    have hH_neg : (H : ℝ) ≤ (L' / δ) ^ (-(50 : ℝ) * L) * ((T : ℝ) * D) := by
      rw [div_rpow_eq_neg_rpow hδ0 hL', ← neg_mul] at hH_le; exact hH_le
    have h1_small : 8 * (H : ℝ) * Δ ≤ (L' / δ) ^ (-(19 / 2 : ℝ) * L) / 132 := by
      have hprod : 8 * (H : ℝ) * Δ ≤ 8 * (L' / δ) ^ (-(43 : ℝ) * L) :=
        calc 8 * (H : ℝ) * ((L' / δ) ^ (7 * L) / ((T : ℝ) * D))
            ≤ 8 * ((L' / δ) ^ (-(50 : ℝ) * L) * ((T : ℝ) * D)) *
                ((L' / δ) ^ (7 * L) / ((T : ℝ) * D)) := by gcongr
          _ = 8 * ((L' / δ) ^ (-(50 : ℝ) * L) * (L' / δ) ^ (7 * L)) := by
              field_simp [(show (T : ℝ) * D ≠ 0 by positivity)]
          _ = 8 * (L' / δ) ^ (-(43 : ℝ) * L) := by
              rw [← Real.rpow_add (by positivity)]; congr 2; ring
      have hconst := rpow_mul_const_le hδ0 hδ hL hL' (C := 1056) (a := -43) (b := -(19 / 2))
        (by norm_num) (by norm_num)
      linarith
    have h2_small : (q : ℝ) * (H : ℝ) / (16 * (M : ℝ)) ≤
        (L' / δ) ^ (-(19 / 2 : ℝ) * L) / 132 := by
      have hprod : (q : ℝ) * (H : ℝ) / (16 * (M : ℝ)) ≤ (L' / δ) ^ (-(43 : ℝ) * L) / 8 :=
        calc (q : ℝ) * (H : ℝ) / (16 * (M : ℝ))
            ≤ ((L' / δ) ^ (7 * L) * ((L' / δ) ^ (-(50 : ℝ) * L) * ((T : ℝ) * D))) /
                (8 * ((T : ℝ) * D)) := div_le_div₀ (by positivity)
              (mul_le_mul hq_le hH_neg (Nat.cast_nonneg H) (by positivity))
              (by positivity) (by linarith)
          _ = ((L' / δ) ^ (7 * L) * (L' / δ) ^ (-(50 : ℝ) * L)) / 8 := by
              field_simp [(show (T : ℝ) * D ≠ 0 by positivity)]
          _ = (L' / δ) ^ (-(43 : ℝ) * L) / 8 := by
              rw [← Real.rpow_add (by positivity)]; congr 2; ring
      have hconst := rpow_mul_const_le hδ0 hδ hL hL' (C := 132) (a := -43) (b := -(19 / 2))
        (by norm_num) (by norm_num)
      linarith [show (0 : ℝ) ≤ (L' / δ) ^ (-(43 : ℝ) * L) by positivity]
    exact (norm_sub_le_norm_sub_add_norm_sub _ S_mid _).trans (by linarith)
  have hS₁_ge : (L' / δ) ^ (-(19 / 2 : ℝ) * L) / 66 ≤ ‖S₁‖ := by
    linarith [norm_sub_norm_le S₀ S₁, hS₀_ge, hS_diff]
  have hcs := norm_unifAvg_mul_sq_le I (fun m ↦ CircleMethod.stdExp (-(θ * (m : ℝ))))
    (fun m ↦ unifAvg (intervalIcc H) (fun h ↦ f (n + m + (q : ℤ) * h)))
  have hphase_one :
      (unifAvg I (fun m ↦ ((‖CircleMethod.stdExp (-(θ * (m : ℝ)))‖ ^ 2 : ℝ) : ℂ))).re = 1 := by
    have hrew : unifAvg I (fun m ↦ ((‖CircleMethod.stdExp (-(θ * (m : ℝ)))‖ ^ 2 : ℝ) : ℂ)) =
        1 := by
      simp only [unifAvg_def, CircleMethod.norm_stdExp, one_pow, Complex.ofReal_one,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    rw [hrew]; simp
  rw [hphase_one, one_mul] at hcs
  have hlow_sq : (L' / δ) ^ (-(20 : ℝ) * L) ≤ ((L' / δ) ^ (-(19 / 2 : ℝ) * L) / 66) ^ 2 := by
    have hpow : ((L' / δ) ^ (-(19 / 2 : ℝ) * L)) ^ 2 = (L' / δ) ^ (-(19 : ℝ) * L) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    rw [div_pow, hpow]
    linarith [rpow_mul_const_le hδ0 hδ hL hL' (C := 66 ^ 2) (a := -20) (b := -19)
      (by norm_num) (by norm_num)]
  exact hlow_sq.trans ((pow_le_pow_left₀ (by positivity) hS₁_ge 2).trans hcs)

/-! ### 6. Step C: Pigeonholing `q`, Dropping `m`, and Main Concatenation Theorems -/

private lemma stepC_weighted_concat {δ L L' D : ℝ} {T H : ℕ} {S : Finset ℤ} {f : ℤ → ℂ}
    {K : Finset ℕ} {w : ℕ → ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ ((2 : ℝ) ^ 200)⁻¹) (hL : 1 ≤ L) (hL' : 1 ≤ L')
    (hD1 : 1 ≤ D) (hT1 : 1 ≤ T) (hH1 : 1 ≤ H)
    (hS_dioph : IsDiophantine L L' D S) (hS_diam : ∀ s ∈ S, |(s : ℝ)| ≤ 4 * D)
    (hD_ge : (L' / δ) ^ (8 * L) ≤ D) (hT_ge : (L' / δ) ^ (8 * L) ≤ (T : ℝ))
    (hH_le : (H : ℝ) ≤ (δ / L') ^ (50 * L) * ((T : ℝ) * D))
    (hf : IsOneBounded f) (hw0 : ∀ n ∈ K, 0 ≤ w n) (hw1 : ∑ n ∈ K, w n = 1)
    (hshift : ∀ {g : ℤ → ℂ}, IsOneBounded g → ∀ {h : ℤ}, |(h : ℝ)| ≤ 16 * ((T : ℝ) * D) →
      ‖wAvg K w (fun n ↦ g (n : ℤ)) - wAvg K w (fun n ↦ g ((n : ℤ) + h))‖ ≤
        (δ / L') ^ (49 * L))
    (havg : δ ≤ (wAvg K w (fun n ↦
      unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun p ↦
        unifAvg S (fun s ↦
          f ((n : ℤ) + (p.1 : ℤ) * s) *
            starRingEnd ℂ (f ((n : ℤ) + (p.2 : ℤ) * s)))))).re) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / δ) ^ (8 * L) ∧
      (δ / L') ^ (50 * L) ≤
        (wAvg K w (fun n ↦
          ((‖unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ))).re := by
  classical
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ (by norm_num)
  have hbase : 1 ≤ L' / δ := one_le_div_delta hδ0 hδ hL'
  let M : ℕ := ⌊(T : ℝ) * D⌋₊
  let I : Finset ℤ := Finset.Icc (-(16 * (M : ℤ))) (16 * (M : ℤ))
  have hM_le_TD : (M : ℝ) ≤ (T : ℝ) * D := Nat.floor_le (by positivity)
  have ⟨_, hN₀_wt⟩ := stepA_local_corr hδ0 hδ hL hL' hD1 hT1 hS_diam hf hw0 hw1 hshift havg
  let N₀ : Finset ℕ := K.filter (fun n : ℕ ↦ δ ^ 2 / 16 ≤ localCorr f T M S (n : ℤ))
  let Q : ℕ := ⌊(L' / δ) ^ (7 * L)⌋₊
  have hQ_pos : 1 ≤ Q := Nat.floor_pos.mpr (Real.one_le_rpow hbase (by positivity))
  have hex_n : ∀ n ∈ N₀, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / δ) ^ (7 * L) ∧
      (L' / δ) ^ (-(20 : ℝ) * L) ≤ (unifAvg I (fun m ↦
        ((‖unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + m + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ))).re :=
    fun n hn ↦ exists_local_u1_of_corr hδ0 hδ hL hL' hD1 hT1 hH1 hS_dioph hS_diam
      hD_ge hT_ge hH_le hf (Finset.mem_filter.mp hn).2
  let chooseQn : ℕ → ℕ := fun n ↦ if hn : n ∈ N₀ then Classical.choose (hex_n n hn) else 1
  have hmaps_n : ∀ n ∈ N₀, chooseQn n ∈ intervalIcc Q := fun n hn ↦ by
    have hspec := Classical.choose_spec (hex_n n hn)
    rw [mem_intervalIcc, show chooseQn n = Classical.choose (hex_n n hn) by simp [chooseQn, hn]]
    exact ⟨hspec.1, Nat.le_floor hspec.2.1⟩
  obtain ⟨q, hq_mem, hq_wt⟩ := exists_fiber_ge hQ_pos hmaps_n hN₀_wt
  have hq1 : 1 ≤ q := (mem_intervalIcc.mp hq_mem).1
  have hq_le8 : (q : ℝ) ≤ (L' / δ) ^ (8 * L) :=
    ((show (q : ℝ) ≤ Q by exact_mod_cast (mem_intervalIcc.mp hq_mem).2).trans
      (Nat.floor_le (by positivity))).trans (Real.rpow_le_rpow_of_exponent_le hbase (by linarith))
  refine ⟨q, hq1, hq_le8, ?_⟩
  let N₁ : Finset ℕ := N₀.filter (fun n ↦ chooseQn n = q)
  have hN₁_sub : N₁ ⊆ K := (Finset.filter_subset _ N₀).trans (Finset.filter_subset _ K)
  let Ψ : ℤ → ℂ := fun x ↦ ((‖unifAvg (intervalIcc H) (fun h ↦ f (x + (q : ℤ) * h))‖ ^ 2 : ℝ) : ℂ)
  have hΨ_bd : IsOneBounded Ψ := fun x ↦ by
    dsimp [Ψ]; rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := norm_unifAvg_le (intervalIcc H) (fun h ↦ f (x + (q : ℤ) * h)) zero_le_one
      fun _ _ ↦ hf _
    nlinarith [norm_nonneg (unifAvg (intervalIcc H) (fun h ↦ f (x + (q : ℤ) * h)))]
  have hΨ_avg_nn : ∀ n : ℕ, 0 ≤ (unifAvg I (fun m ↦ Ψ ((n : ℤ) + m))).re := fun n ↦ by
    have hcast : unifAvg I (fun m ↦ Ψ ((n : ℤ) + m)) = ((((I.card : ℝ)⁻¹ * ∑ m ∈ I,
        ‖unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + m + (q : ℤ) * h))‖ ^ 2 : ℝ)) : ℂ) := by
      dsimp [Ψ]; rw [unifAvg_def]; push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdouble_ge : ((δ ^ 2 / 16) / (Q : ℝ)) * (L' / δ) ^ (-(20 : ℝ) * L) ≤
      (wAvg K w (fun n ↦ unifAvg I (fun m ↦ Ψ ((n : ℤ) + m)))).re := by
    have hre : (wAvg K w (fun n ↦ unifAvg I (fun m ↦ Ψ ((n : ℤ) + m)))).re =
        ∑ n ∈ K, w n * (unifAvg I (fun m ↦ Ψ ((n : ℤ) + m))).re := by
      dsimp [wAvg]; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre]
    calc ((δ ^ 2 / 16) / (Q : ℝ)) * (L' / δ) ^ (-(20 : ℝ) * L)
        ≤ (∑ n ∈ N₁, w n) * (L' / δ) ^ (-(20 : ℝ) * L) :=
          mul_le_mul_of_nonneg_right hq_wt (by positivity)
      _ = ∑ n ∈ N₁, w n * (L' / δ) ^ (-(20 : ℝ) * L) := Finset.sum_mul _ _ _
      _ ≤ ∑ n ∈ N₁, w n * (unifAvg I (fun m ↦ Ψ ((n : ℤ) + m))).re := by
          refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (hw0 n (hN₁_sub hn))
          obtain ⟨hn0, hch_eq⟩ := Finset.mem_filter.mp hn
          have hbd := (Classical.choose_spec (hex_n n hn0)).2.2
          have hch : chooseQn n = Classical.choose (hex_n n hn0) := by simp [chooseQn, hn0]
          rw [← hch, hch_eq] at hbd; exact hbd
      _ ≤ ∑ n ∈ K, w n * (unifAvg I (fun m ↦ Ψ ((n : ℤ) + m))).re :=
          Finset.sum_le_sum_of_subset_of_nonneg hN₁_sub fun n hn _ ↦
            mul_nonneg (hw0 n hn) (hΨ_avg_nn n)
  have hshift_m : ‖wAvg K w (fun n ↦ Ψ (n : ℤ)) -
      wAvg K w (fun n ↦ unifAvg I (fun m ↦ Ψ ((n : ℤ) + m)))‖ ≤ (δ / L') ^ (49 * L) := by
    rw [wAvg_sub_unifAvg ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩]
    refine norm_unifAvg_le I _ (by positivity) fun m hm ↦ ?_
    have hm_R : |(m : ℝ)| ≤ 16 * (M : ℝ) := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hm)
    exact hshift hΨ_bd (by linarith)
  have hdiff_re : (wAvg K w (fun n ↦ unifAvg I (fun m ↦ Ψ ((n : ℤ) + m)))).re -
      (wAvg K w (fun n ↦ Ψ (n : ℤ))).re ≤ (δ / L') ^ (49 * L) := by
    have h1 := Complex.re_le_norm (wAvg K w (fun n ↦ unifAvg I (fun m ↦ Ψ ((n : ℤ) + m))) -
      wAvg K w (fun n ↦ Ψ (n : ℤ)))
    rw [Complex.sub_re, norm_sub_rev] at h1; exact h1.trans hshift_m
  have hmain_ge : 2 * (δ / L') ^ (49 * L) ≤
      ((δ ^ 2 / 16) / (Q : ℝ)) * (L' / δ) ^ (-(20 : ℝ) * L) := by
    have hQ_le : (Q : ℝ) ≤ (L' / δ) ^ (7 * L) := Nat.floor_le (by positivity)
    have hQ_posR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
    have h49 : (δ / L') ^ (49 * L) = (L' / δ) ^ (-(49 : ℝ) * L) := by
      rw [div_rpow_eq_neg_rpow hδ0 hL', neg_mul]
    have hδ2_ge : (L' / δ) ^ (-(2 : ℝ) * L) ≤ δ ^ 2 := neg_rpow_le_pow_delta hδ0 hδ1 hL hL' 2
    have h32 := rpow_mul_const_le hδ0 hδ hL hL' (C := 32) (a := -49) (b := -29)
      (by norm_num) (by norm_num)
    have hprod : (L' / δ) ^ (-(29 : ℝ) * L) ≤ (δ ^ 2 / (Q : ℝ)) * (L' / δ) ^ (-(20 : ℝ) * L) :=
      calc (L' / δ) ^ (-(29 : ℝ) * L)
          = ((L' / δ) ^ (-(2 : ℝ) * L) / (L' / δ) ^ (7 * L)) * (L' / δ) ^ (-(20 : ℝ) * L) := by
            rw [← Real.rpow_sub (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
        _ ≤ (δ ^ 2 / (Q : ℝ)) * (L' / δ) ^ (-(20 : ℝ) * L) := by gcongr
    rw [h49]
    calc 2 * (L' / δ) ^ (-(49 : ℝ) * L) ≤ (L' / δ) ^ (-(29 : ℝ) * L) / 16 := by linarith
      _ ≤ ((δ ^ 2 / (Q : ℝ)) * (L' / δ) ^ (-(20 : ℝ) * L)) / 16 :=
          div_le_div_of_nonneg_right hprod (by norm_num)
      _ = ((δ ^ 2 / 16) / (Q : ℝ)) * (L' / δ) ^ (-(20 : ℝ) * L) := by ring
  have h50_le_49 := Real.rpow_le_rpow_of_exponent_ge (show 0 < δ / L' by positivity)
    ((div_le_one (by linarith)).mpr (hδ1.le.trans hL')) (show 49 * L ≤ 50 * L by linarith)
  linarith

private lemma rpow_50_split {δ L L' C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hL : 1 ≤ L)
    (hL' : 1 ≤ L') (hC : C * δ ≤ 1) (hC0 : 0 ≤ C) :
    C * (δ / L') ^ (50 * L) ≤ (δ / L') ^ (49 * L) := by
  have h1 : (δ / L') ^ L ≤ δ := by
    have h1' := neg_rpow_le_pow_delta hδ0 hδ1 hL hL' 1
    rw [div_rpow_eq_neg_rpow hδ0 hL']; simpa using h1'
  have h50 : (δ / L') ^ (50 * L) = (δ / L') ^ L * (δ / L') ^ (49 * L) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc C * (δ / L') ^ (50 * L) = (C * (δ / L') ^ L) * (δ / L') ^ (49 * L) := by rw [h50]; ring
    _ ≤ 1 * (δ / L') ^ (49 * L) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 hC0).trans hC) (by positivity)
    _ = (δ / L') ^ (49 * L) := one_mul _
private lemma sqrt_rpow_50_le {δ L L' x : ℝ} (hδ0 : 0 < δ) (hL' : 1 ≤ L')
    (hx : (δ / L') ^ (50 * L) ≤ x) : (δ / L') ^ (25 * L) ≤ Real.sqrt x := by
  have hsq : ((δ / L') ^ (25 * L)) ^ 2 = (δ / L') ^ (50 * L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  rw [← Real.sqrt_sq (show 0 ≤ (δ / L') ^ (25 * L) by positivity), hsq]; exact Real.sqrt_le_sqrt hx

/-- Logarithmic Diophantine concatenation base case: a large logarithmic correlation average over
an $(L, L', D)$-diophantine set $S \subseteq [-4D, 4D]$ implies a large logarithmic local
$U^1$-norm along some progression of modulus $1 \le q \le (L'/\delta)^{8L}$. -/
theorem input_concat :
    ∃ δ₀ > 0, δ₀ < 1 / 2 ∧
      ∀ {δ L L' D : ℝ} {N T H : ℕ} {S : Finset ℤ} {f : ℤ → ℂ},
        0 < δ → δ ≤ δ₀ → 1 ≤ L → 1 ≤ L' → 1 ≤ D →
        2 ≤ N → 1 ≤ T → 1 ≤ H →
        IsDiophantine L L' D S → (∀ s ∈ S, |(s : ℝ)| ≤ 4 * D) →
        (L' / δ) ^ (8 * L) ≤ D → (L' / δ) ^ (8 * L) ≤ (T : ℝ) →
        Real.log ((T : ℝ) * D) / Real.log (N : ℝ) ≤ (δ / L') ^ (50 * L) →
        (H : ℝ) ≤ (δ / L') ^ (50 * L) * ((T : ℝ) * D) →
        IsOneBounded f →
        δ ≤ (logAvg (intervalIcc N) (fun n ↦
          unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun p ↦
            unifAvg S (fun s ↦
              f ((n : ℤ) + (p.1 : ℤ) * s) *
                starRingEnd ℂ (f ((n : ℤ) + (p.2 : ℤ) * s)))))).re →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / δ) ^ (8 * L) ∧
          (δ / L') ^ (25 * L) ≤ u1LogNorm N q H f := by
  obtain ⟨C_shift, hC_pos, hlog_shift⟩ := log_avg_shift
  let δ₀ : ℝ := min (((2 : ℝ) ^ 200)⁻¹) ((10 * C_shift + 1)⁻¹)
  refine ⟨δ₀, by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro δ L L' D N T H S f hδ0 hδ hL hL' hD1 hN2 hT1 hH1 hS_dioph hS_diam hD_ge hT_ge
    hlogTD hH_le hf havg
  have hδ200 : δ ≤ ((2 : ℝ) ^ 200)⁻¹ := hδ.trans (min_le_left _ _)
  have hδC : δ ≤ (10 * C_shift + 1)⁻¹ := hδ.trans (min_le_right _ _)
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ200 (by norm_num)
  have hbase : 1 ≤ L' / δ := one_le_div_delta hδ0 hδ200 hL'
  let K : Finset ℕ := intervalIcc N
  let HN : ℝ := ∑ n ∈ K, ((n : ℝ)⁻¹)
  have hHN_pos : 0 < HN := Finset.sum_pos (fun n hn ↦ by
    have := (mem_intervalIcc.mp hn).1; positivity) (intervalIcc_nonempty_iff.mpr (by omega))
  let w : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ / HN
  have hw0 : ∀ n ∈ K, 0 ≤ w n := fun _ _ ↦ by dsimp [w]; positivity
  have hw1 : ∑ n ∈ K, w n = 1 := by dsimp [w]; rw [← Finset.sum_div]; exact div_self hHN_pos.ne'
  have hwAvg_eq : ∀ φ : ℕ → ℂ, wAvg K w φ = logAvg (intervalIcc N) φ := fun φ ↦ by
    dsimp [wAvg, w, K]; rw [logAvg_def]
    have hden : ∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹) = (HN : ℂ) := by dsimp [HN, K]; push_cast; rfl
    rw [hden, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hshift : ∀ {g : ℤ → ℂ}, IsOneBounded g → ∀ {h : ℤ}, |(h : ℝ)| ≤ 16 * ((T : ℝ) * D) →
      ‖wAvg K w (fun n ↦ g (n : ℤ)) - wAvg K w (fun n ↦ g ((n : ℤ) + h))‖ ≤
        (δ / L') ^ (49 * L) := by
    intro g hg h hh_bd; rw [hwAvg_eq, hwAvg_eq]
    by_cases hh0 : h = 0
    · simp only [hh0, add_zero, sub_self, norm_zero]; positivity
    · have hsh := hlog_shift hN2 hg hh0
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hTD_ge : (2 : ℝ) ^ 50 ≤ (T : ℝ) * D := by
        have h1 : (L' / δ) ^ (16 * L) ≤ (T : ℝ) * D :=
          (by rw [← Real.rpow_add (by positivity)]; congr 1; ring :
            (L' / δ) ^ (16 * L) = (L' / δ) ^ (8 * L) * (L' / δ) ^ (8 * L)).trans_le
            (mul_le_mul hT_ge hD_ge (by positivity) (Nat.cast_nonneg T))
        exact ((rpow_quarter_ge_two_pow_fifty hδ0 hδ200 hL hL').trans
          (Real.rpow_le_rpow_of_exponent_le hbase (by linarith))).trans h1
      have hlogTD_ge : (4 : ℝ) ≤ Real.log ((T : ℝ) * D) := by
        have h1 : Real.exp 4 ≤ (2 : ℝ) ^ 50 := by
          have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
          exact (pow_le_pow_left₀ (Real.exp_pos 1).le he3 4).trans (by norm_num)
        rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) (h1.trans hTD_ge)
      have hnatAbs_le : (h.natAbs : ℝ) ≤ 16 * ((T : ℝ) * D) := by
        rwa [Nat.cast_natAbs, Int.cast_abs]
      have hlogh : 1 + Real.log (h.natAbs : ℝ) ≤ 2 * Real.log ((T : ℝ) * D) := by
        have h1 : Real.log (h.natAbs : ℝ) ≤ Real.log 16 + Real.log ((T : ℝ) * D) := by
          rw [← Real.log_mul (by norm_num) (by positivity)]
          exact Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hh0)) hnatAbs_le
        have hlog16 : Real.log 16 ≤ 3 := by
          have he2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h16e : (16 : ℝ) ≤ Real.exp 3 := by
            rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
            exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he2 3)
          exact (Real.log_le_log (by norm_num) h16e).trans_eq (Real.log_exp 3)
        linarith
      have h2C : (2 * C_shift) * δ ≤ 1 := by
        have h2 := mul_le_mul_of_nonneg_right hδC (by positivity : (0 : ℝ) ≤ 10 * C_shift + 1)
        rw [inv_mul_cancel₀ (by positivity)] at h2; nlinarith
      calc ‖logAvg (intervalIcc N) (fun n ↦ g (n : ℤ)) -
              logAvg (intervalIcc N) (fun n ↦ g ((n : ℤ) + h))‖
          ≤ C_shift * (1 + Real.log (h.natAbs : ℝ)) / Real.log (N : ℝ) := hsh
        _ ≤ C_shift * (2 * Real.log ((T : ℝ) * D)) / Real.log (N : ℝ) := by gcongr
        _ = (2 * C_shift) * (Real.log ((T : ℝ) * D) / Real.log (N : ℝ)) := by ring
        _ ≤ (2 * C_shift) * (δ / L') ^ (50 * L) := by gcongr
        _ ≤ (δ / L') ^ (49 * L) := rpow_50_split hδ0 hδ1 hL hL' h2C (by positivity)
  rw [← hwAvg_eq] at havg
  obtain ⟨q, hq1, hq_le, hu1_sq⟩ := stepC_weighted_concat hδ0 hδ200 hL hL' hD1 hT1 hH1
    hS_dioph hS_diam hD_ge hT_ge hH_le hf hw0 hw1 hshift havg
  rw [hwAvg_eq, ← u1LogNormSq_def] at hu1_sq
  exact ⟨q, hq1, hq_le, by rw [u1LogNorm_def]; exact sqrt_rpow_50_le hδ0 hL' hu1_sq⟩

/-- Uniform Diophantine concatenation base case: a large uniform correlation average over an
$(L, L', D)$-diophantine set $S \subseteq [-4D, 4D]$ implies a large uniform local $U^1$-norm
along some progression of modulus $1 \le q \le (L'/\delta)^{8L}$. -/
theorem input_concat_unif :
    ∃ δ₀ > 0, δ₀ < 1 / 2 ∧
      ∀ {δ L L' D : ℝ} {X T H : ℕ} {S : Finset ℤ} {f : ℤ → ℂ},
        0 < δ → δ ≤ δ₀ → 1 ≤ L → 1 ≤ L' → 1 ≤ D →
        1 ≤ X → 1 ≤ T → 1 ≤ H →
        IsDiophantine L L' D S → (∀ s ∈ S, |(s : ℝ)| ≤ 4 * D) →
        (L' / δ) ^ (8 * L) ≤ D → (L' / δ) ^ (8 * L) ≤ (T : ℝ) →
        (T : ℝ) * D ≤ (δ / L') ^ (50 * L) * (X : ℝ) →
        (H : ℝ) ≤ (δ / L') ^ (50 * L) * ((T : ℝ) * D) →
        IsOneBounded f →
        δ ≤ (unifAvg (intervalIcc X) (fun n ↦
          unifAvg (intervalIcc T ×ˢ intervalIcc T) (fun p ↦
            unifAvg S (fun s ↦
              f ((n : ℤ) + (p.1 : ℤ) * s) *
                starRingEnd ℂ (f ((n : ℤ) + (p.2 : ℤ) * s)))))).re →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / δ) ^ (8 * L) ∧
          (δ / L') ^ (25 * L) ≤ u1Norm X q H f := by
  refine ⟨((2 : ℝ) ^ 200)⁻¹, by positivity, by norm_num, ?_⟩
  intro δ L L' D X T H S f hδ0 hδ hL hL' hD1 hX1 hT1 hH1 hS_dioph hS_diam hD_ge hT_ge
    hTDX hH_le hf havg
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ (by norm_num)
  have hX0 : (0 : ℝ) < X := Nat.cast_pos.mpr hX1
  let K : Finset ℕ := intervalIcc X
  let w : ℕ → ℝ := fun _ ↦ (X : ℝ)⁻¹
  have hw0 : ∀ n ∈ K, 0 ≤ w n := fun _ _ ↦ by dsimp [w]; positivity
  have hw1 : ∑ n ∈ K, w n = 1 := by
    dsimp [w, K]; rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul, mul_inv_cancel₀ hX0.ne']
  have hwAvg_eq : ∀ φ : ℕ → ℂ, wAvg K w φ = unifAvg (intervalIcc X) φ := fun φ ↦ by
    dsimp [wAvg, w, K]; rw [unifAvg_def, card_intervalIcc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  have hshift : ∀ {g : ℤ → ℂ}, IsOneBounded g → ∀ {h : ℤ}, |(h : ℝ)| ≤ 16 * ((T : ℝ) * D) →
      ‖wAvg K w (fun n ↦ g (n : ℤ)) - wAvg K w (fun n ↦ g ((n : ℤ) + h))‖ ≤
        (δ / L') ^ (49 * L) := by
    intro g hg h hh_bd; rw [hwAvg_eq, hwAvg_eq]
    have hnatAbs_le : (h.natAbs : ℝ) ≤ 16 * ((T : ℝ) * D) := by rwa [Nat.cast_natAbs, Int.cast_abs]
    calc ‖unifAvg (intervalIcc X) (fun n ↦ g (n : ℤ)) -
            unifAvg (intervalIcc X) (fun n ↦ g ((n : ℤ) + h))‖
        ≤ 2 * (h.natAbs : ℝ) / (X : ℝ) := ord_avg_shift hX1 hg h
      _ ≤ 2 * (16 * ((T : ℝ) * D)) / (X : ℝ) := by gcongr
      _ = 32 * ((T : ℝ) * D / (X : ℝ)) := by ring
      _ ≤ 32 * (δ / L') ^ (50 * L) := by gcongr; exact (div_le_iff₀ hX0).mpr hTDX
      _ ≤ (δ / L') ^ (49 * L) := rpow_50_split hδ0 hδ1 hL hL'
          (by linarith [show δ ≤ 1 / 32 from hδ.trans (by norm_num)]) (by norm_num)
  rw [← hwAvg_eq] at havg
  obtain ⟨q, hq1, hq_le, hu1_sq⟩ := stepC_weighted_concat hδ0 hδ hL hL' hD1 hT1 hH1
    hS_dioph hS_diam hD_ge hT_ge hH_le hf hw0 hw1 hshift havg
  rw [hwAvg_eq, ← u1NormSq_def] at hu1_sq
  exact ⟨q, hq1, hq_le, by rw [u1Norm_def]; exact sqrt_rpow_50_le hδ0 hL' hu1_sq⟩

end Papers.arxiv_2511_09365
