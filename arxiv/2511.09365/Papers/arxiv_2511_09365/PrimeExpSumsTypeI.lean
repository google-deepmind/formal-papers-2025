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

public import PaperLib.NumberTheory.Analytic.VaughanIdentity
public import Papers.arxiv_2511_09365.WeylMinor

import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Type 0/I Vaughan Sums, Fejer Amplification, and Progression Helpers

This module establishes combinatorial dyadic/pigeonhole helpers, homogeneous progression
rational-approximation amplification (`exists_nat_approx_of_dense_linear_distInt`), discrete
Fejer-kernel Weyl amplification (`fejer_sum_weyl_lower`), and the Type 0 and Type I sum bounds
in Vaughan's identity for monomial phases $e(n^m \theta)$, all under standard Lean axioms.

## Main declarations

* `exists_nat_approx_of_dense_linear_distInt`: dense linear circle-distance progression step.
* `fejer_sum_weyl_lower`: discrete Fejer-kernel amplification of polynomial circle-distance sets.
* `norm_vaughanSumZero_lt`: Type 0 bound in Vaughan's decomposition.
* `exists_of_vaughanSumTypeIOne`, `exists_of_vaughanSumTypeITwo`: rational-approximation bounds
  from large Type I sums in Vaughan's decomposition.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`):
* Appendix B (`\label{with-logs}` in the proof of `\label{log-free-weyl}`, lines 1080--1084):
  Type 0/I inputs and Fejer/Dirichlet amplification tools for the log-power prime Weyl estimate.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Scale, Combinatorial, and Dyadic Partition Helpers -/

lemma log_div_eps_real_bounds {X ε : ℝ} (hX : 2 ≤ X) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    4 / 3 < Real.log X / ε ∧ Real.log X ≤ Real.log X / ε ∧
      ε⁻¹ ≤ 2 * (Real.log X / ε) ∧ 1 + Real.log X ≤ 3 * (Real.log X / ε) := by
  have hlog2 : (2 / 3 : ℝ) < Real.log X :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log zero_lt_two hX)
  have hinv : 2 < ε⁻¹ := (lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith)
  have hL_gt : 4 / 3 < Real.log X / ε := by
    rw [div_eq_mul_inv]
    exact (by norm_num : (4 / 3 : ℝ) = (2 / 3) * 2).trans_lt
      (mul_lt_mul'' hlog2 hinv (by norm_num) zero_le_two)
  have hlog_le : Real.log X ≤ Real.log X / ε := by
    rw [div_eq_mul_inv]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hinv_le : ε⁻¹ ≤ 2 * (Real.log X / ε) := by
    rw [div_eq_mul_inv]; nlinarith [mul_lt_mul_of_pos_right hlog2 (inv_pos.mpr hε0)]
  exact ⟨hL_gt, hlog_le, hinv_le, by linarith⟩

private lemma le_pow_of_four_thirds_lt {L : ℝ} (hL : 4 / 3 < L) (K : ℝ) :
    K < L ^ (3 * (⌈K⌉₊ + 1)) := by
  let A : ℕ := 3 * (⌈K⌉₊ + 1)
  have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) A
  rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at hbern
  have hceil : K < (1 : ℝ) + (A : ℝ) * (1 / 3) := by
    dsimp [A]; push_cast; linarith [Nat.le_ceil K]
  exact hceil.trans_le (hbern.trans (pow_le_pow_left₀ (by positivity) hL.le A))

lemma natLog_two_add_one_le {N : ℕ} {X L : ℝ}
    (hN1 : 1 ≤ N) (hNX : (N : ℝ) ≤ X) (hL : 4 / 3 < L) (hlog : Real.log X ≤ L) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * L := by
  set k : ℕ := Nat.log 2 N
  have h2k : (2 : ℝ) ^ k ≤ X :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0) : (2 : ℝ) ^ k ≤ N).trans hNX
  have hlog2k : (k : ℝ) * Real.log 2 ≤ L := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) h2k).trans hlog
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk_lt : (k : ℝ) ≤ 2 * L := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  push_cast; linarith

lemma card_filter_ge_of_sum_ge {α : Type*} {s : Finset α} {g : α → ℝ}
    {B τ M₀ : ℝ} (hB : 0 < B) (hτ : 0 ≤ τ) (hcard : (s.card : ℝ) ≤ M₀)
    (hgB : ∀ x ∈ s, g x ≤ B) (hsum : 2 * τ * M₀ * B ≤ ∑ x ∈ s, g x) :
    τ * M₀ ≤ ((s.filter fun x ↦ τ * B ≤ g x).card : ℝ) := by
  classical
  set s₁ := s.filter fun x ↦ τ * B ≤ g x
  set s₂ := s.filter fun x ↦ ¬(τ * B ≤ g x)
  have hsplit : ∑ x ∈ s, g x = (∑ x ∈ s₁, g x) + ∑ x ∈ s₂, g x :=
    (Finset.sum_filter_add_sum_filter_not s (fun x ↦ τ * B ≤ g x) g).symm
  have hs₁ : ∑ x ∈ s₁, g x ≤ (s₁.card : ℝ) * B :=
    (Finset.sum_le_sum fun x hx ↦ hgB x (Finset.mem_filter.mp hx).1).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hs₂ : ∑ x ∈ s₂, g x ≤ M₀ * (τ * B) := by
    have h1 : ∑ x ∈ s₂, g x ≤ (s₂.card : ℝ) * (τ * B) :=
      (Finset.sum_le_sum (g := fun _ ↦ τ * B) fun x hx ↦ by
        have hnot := (Finset.mem_filter.mp hx).2; linarith).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : (s₂.card : ℝ) ≤ M₀ :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hcard
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  nlinarith

lemma exists_fiber_card_ge {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (ht : t.Nonempty) (f : α → β) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, (s.card : ℝ) / (t.card : ℝ) ≤ ((s.filter fun x ↦ f x = y).card : ℝ) := by
  classical
  have ht_pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht.card_pos
  have hunion : s = t.biUnion fun y ↦ s.filter fun x ↦ f x = y := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨f x, hf x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (t : Set β).PairwiseDisjoint fun y ↦ s.filter fun x ↦ f x = y :=
    fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hcard_eq : (s.card : ℝ) = ∑ y ∈ t, ((s.filter fun x ↦ f x = y).card : ℝ) := by
    conv_lhs => rw [hunion]
    exact_mod_cast Finset.card_biUnion hdisj
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image t
    (fun y ↦ ((s.filter fun x ↦ f x = y).card : ℝ)) ht
  refine ⟨y, hy, (div_le_iff₀ ht_pos).mpr ?_⟩
  have hle := (Finset.sum_le_sum hmax).trans_eq
    (by simp [mul_comm] : ∑ _z ∈ t, ((s.filter fun x ↦ f x = y).card : ℝ) =
      ((s.filter fun x ↦ f x = y).card : ℝ) * (t.card : ℝ))
  linarith

lemma sum_Icc_dyadic_partition {E : Type*} [AddCommMonoid E] {A B : ℕ}
    (hA : 1 ≤ A) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc A B, f n =
      ∑ i ∈ Finset.range (Nat.log 2 B + 1),
        ∑ n ∈ Finset.Icc (max A (2 ^ i)) (min B (2 ^ (i + 1) - 1)), f n := by
  have hdisj : (Finset.range (Nat.log 2 B + 1) : Set ℕ).PairwiseDisjoint
      fun i ↦ Finset.Icc (max A (2 ^ i)) (min B (2 ^ (i + 1) - 1)) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun n hni hnj ↦ hij ?_
    rw [Finset.mem_Icc] at hni hnj
    have hi : Nat.log 2 n = i := (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
      ⟨le_trans (le_max_right _ _) hni.1,
       Nat.lt_of_le_pred (Nat.pow_pos two_pos) (hni.2.trans (min_le_right _ _))⟩
    have hj : Nat.log 2 n = j := (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
      ⟨le_trans (le_max_right _ _) hnj.1,
       Nat.lt_of_le_pred (Nat.pow_pos two_pos) (hnj.2.trans (min_le_right _ _))⟩
    exact hi.symm.trans hj
  have hunion : Finset.Icc A B = (Finset.range (Nat.log 2 B + 1)).biUnion
      fun i ↦ Finset.Icc (max A (2 ^ i)) (min B (2 ^ (i + 1) - 1)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun ⟨hnA, hnB⟩ ↦ ⟨Nat.log 2 n, Nat.lt_succ_of_le (Nat.log_mono_right hnB),
      max_le hnA (Nat.pow_log_le_self 2 (by omega)),
      le_min hnB (Nat.le_pred_of_lt (Nat.lt_pow_succ_log_self one_lt_two n))⟩,
      fun ⟨_, _, hlo, hhi⟩ ↦ ⟨(le_max_left _ _).trans hlo, hhi.trans (min_le_left _ _)⟩⟩
  conv_lhs => rw [hunion]
  exact Finset.sum_biUnion hdisj

lemma norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
  have h := congr_arg Complex.re (Complex.mul_conj' z)
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  exact h.symm

/-! ### 2. Subinterval Polynomial Weyl Rational Approximation Wrapper -/

lemma exists_nat_approx_of_Icc_weylSum {m B_W : ℕ}
    (hweyl : ∀ {N : ℕ} {ε θ : ℝ}, 2 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (Real.log (N : ℝ) / ε) ^ B_W ∧
        Real.distInt ((q : ℝ) * θ) ≤ (Real.log (N : ℝ) / ε) ^ B_W * ((N : ℝ) ^ m)⁻¹)
    {A B N_max : ℕ} {η α : ℝ} (hA : 1 ≤ A) (hBN : B ≤ N_max)
    (hη0 : 0 < η) (hη_lt : η < 1 / 2) (hηN : 4 ≤ η * (N_max : ℝ))
    (hsum : η * (N_max : ℝ) ≤
      ‖∑ n ∈ Finset.Icc A B, CircleMethod.stdExp (α * (n : ℝ) ^ m)‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (2 * Real.log (N_max : ℝ) / η) ^ B_W ∧
      Real.distInt ((q : ℝ) * α) ≤
        (2 * Real.log (N_max : ℝ) / η) ^ B_W * (2 / η) ^ m * ((N_max : ℝ) ^ m)⁻¹ := by
  have hAB : A ≤ B := by
    by_contra! hlt
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero] at hsum; linarith
  have hsplit : ∑ n ∈ Finset.Icc A B, CircleMethod.stdExp (α * (n : ℝ) ^ m) =
      (∑ n ∈ Finset.Icc 1 B, CircleMethod.stdExp (α * (n : ℝ) ^ m)) -
        ∑ n ∈ Finset.Icc 1 (A - 1), CircleMethod.stdExp (α * (n : ℝ) ^ m) := by
    have hunion : Finset.Icc 1 B = Finset.Icc 1 (A - 1) ∪ Finset.Icc A B := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (A - 1)) (Finset.Icc A B) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  have hexY : ∃ Y : ℕ, Y ≤ N_max ∧ (η / 2) * (N_max : ℝ) ≤
      ‖∑ n ∈ Finset.Icc 1 Y, CircleMethod.stdExp (α * (n : ℝ) ^ m)‖ := by
    rw [hsplit] at hsum
    have htri := hsum.trans (norm_sub_le _ _)
    by_cases hB_big : (η / 2) * (N_max : ℝ) ≤
        ‖∑ n ∈ Finset.Icc 1 B, CircleMethod.stdExp (α * (n : ℝ) ^ m)‖
    · exact ⟨B, hBN, hB_big⟩
    · exact ⟨A - 1, (Nat.sub_le A 1).trans (hAB.trans hBN), by linarith⟩
  obtain ⟨Y, hYN, hY_sum⟩ := hexY
  have hY_card : (η / 2) * (N_max : ℝ) ≤ (Y : ℝ) :=
    hY_sum.trans ((CircleMethod.norm_sum_stdExp_le_card _ _).trans_eq (by simp))
  have hY2 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := by linarith
    exact_mod_cast this
  have hY_pos : (0 : ℝ) < Y := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N_max := Nat.cast_pos.mpr (by omega)
  have hY_weyl_in : (η / 2) * (Y : ℝ) ≤
      ‖∑ n ∈ intervalIcc Y, CircleMethod.stdExp (α * (n : ℝ) ^ m)‖ := by
    rw [intervalIcc_def]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hYN) (by positivity)).trans hY_sum
  obtain ⟨q, hq1, hq_le, hq_dist⟩ := hweyl hY2 (by linarith) (by linarith) hY_weyl_in
  have hL_cmp : Real.log (Y : ℝ) / (η / 2) ≤ 2 * Real.log (N_max : ℝ) / η := by
    rw [show Real.log (Y : ℝ) / (η / 2) = 2 * Real.log (Y : ℝ) / η by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log hY_pos (by exact_mod_cast hYN)) zero_le_two)
      hη0.le
  have hpow_cmp : (Real.log (Y : ℝ) / (η / 2)) ^ B_W ≤ (2 * Real.log (N_max : ℝ) / η) ^ B_W :=
    pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y)))
      (by positivity)) hL_cmp B_W
  have hYm_inv : ((Y : ℝ) ^ m)⁻¹ ≤ (2 / η) ^ m * ((N_max : ℝ) ^ m)⁻¹ := by
    have h1 : (N_max : ℝ) ≤ (2 / η) * (Y : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη0]; linarith
    have h2 : (N_max : ℝ) ^ m ≤ (2 / η) ^ m * (Y : ℝ) ^ m :=
      (pow_le_pow_left₀ hN_pos.le h1 m).trans_eq (mul_pow _ _ _)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = ((N_max : ℝ) ^ m) * ((N_max : ℝ) ^ m)⁻¹ :=
          (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ ((2 / η) ^ m * (Y : ℝ) ^ m) * ((N_max : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 / η) ^ m * ((N_max : ℝ) ^ m)⁻¹ * (Y : ℝ) ^ m := by ring
  exact ⟨q, hq1, hq_le.trans hpow_cmp,
    hq_dist.trans ((mul_le_mul hpow_cmp hYm_inv (by positivity) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)⟩

/-! ### 3. Homogeneous Progression Step and Fejer Amplification -/

private lemma card_block_linear_distInt_le {M q k : ℕ} {a : ℤ} {γ Δ : ℝ}
    (hM : 1 ≤ M) (hq1 : 1 ≤ q) (hq2M : q ≤ 2 * M) (hcop : IsCoprime a (q : ℤ))
    (happrox : |γ - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (2 * (M : ℝ) + 1)))
    (hΔ : 0 ≤ Δ) {H : Finset ℕ} (hH_dist : ∀ h ∈ H, Real.distInt ((h : ℝ) * γ) ≤ Δ) :
    (((H.filter fun h ↦ k * q < h ∧ h ≤ (k + 1) * q).card : ℕ) : ℝ) ≤ 4 * (q : ℝ) * Δ + 3 := by
  set B := H.filter fun h ↦ k * q < h ∧ h ≤ (k + 1) * q
  rcases B.eq_empty_or_nonempty with hB_emp | ⟨h₀, hh₀⟩
  · rw [hB_emp]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    set K : ℕ := ⌊2 * (q : ℝ) * Δ + 1⌋₊
    let d : ℕ → ℤ := fun h ↦
      a * ((h : ℤ) - (h₀ : ℤ)) - (q : ℤ) * round ((a : ℝ) * ((h : ℝ) - (h₀ : ℝ)) / q)
    have hd_mem : ∀ h ∈ B, d h ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := fun h hh ↦ by
      have hh_B := Finset.mem_filter.mp hh
      have hh₀_B := Finset.mem_filter.mp hh₀
      rw [Nat.add_one_mul] at hh_B hh₀_B
      have hdiff_lt : |(h : ℝ) - (h₀ : ℝ)| ≤ q := abs_le.mpr
        ⟨by exact_mod_cast (by omega : -(q : ℤ) ≤ (h : ℤ) - (h₀ : ℤ)),
         by exact_mod_cast (by omega : (h : ℤ) - (h₀ : ℤ) ≤ q)⟩
      have herr : |((h : ℝ) - (h₀ : ℝ)) * (γ - (a : ℝ) / q)| ≤ 1 / (2 * (M : ℝ)) := by
        rw [abs_mul]
        refine (mul_le_mul hdiff_lt happrox (abs_nonneg _) hq_pos.le).trans ?_
        rw [show (q : ℝ) * (1 / ((q : ℝ) * (2 * (M : ℝ) + 1))) = 1 / (2 * (M : ℝ) + 1) by
          field_simp [hq_pos.ne']]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hdist_sub : Real.distInt (((h : ℝ) - (h₀ : ℝ)) * γ) ≤ 2 * Δ := by
        rw [sub_mul]
        have h1 := Real.distInt_sub_le ((h : ℝ) * γ) 0 ((h₀ : ℝ) * γ)
        rw [sub_zero, zero_sub, Real.distInt_neg] at h1
        linarith [hH_dist h hh_B.1, hH_dist h₀ hh₀_B.1]
      have hdist_rat : Real.distInt ((a : ℝ) * ((h : ℝ) - (h₀ : ℝ)) / q) ≤
          2 * Δ + 1 / (2 * (M : ℝ)) := by
        have hid : (a : ℝ) * ((h : ℝ) - (h₀ : ℝ)) / q =
            ((h : ℝ) - (h₀ : ℝ)) * γ - ((h : ℝ) - (h₀ : ℝ)) * (γ - (a : ℝ) / q) := by ring
        rw [hid]
        have h1 := Real.distInt_sub_le (((h : ℝ) - (h₀ : ℝ)) * γ) 0
          (((h : ℝ) - (h₀ : ℝ)) * (γ - (a : ℝ) / q))
        rw [sub_zero, zero_sub, Real.distInt_neg] at h1
        have h2 := (Real.distInt_le_abs_sub_int
          (((h : ℝ) - (h₀ : ℝ)) * (γ - (a : ℝ) / q)) 0).trans
          (by simpa only [Int.cast_zero, sub_zero] using herr)
        linarith
      have hd_abs : |(d h : ℝ)| ≤ 2 * (q : ℝ) * Δ + 1 := by
        have hd_eq : |(d h : ℝ)| =
            (q : ℝ) * Real.distInt ((a : ℝ) * ((h : ℝ) - (h₀ : ℝ)) / q) := by
          rw [Real.distInt_def]; dsimp [d]; push_cast
          rw [show (a : ℝ) * ((h : ℝ) - (h₀ : ℝ)) -
              (q : ℝ) * (round ((a : ℝ) * ((h : ℝ) - (h₀ : ℝ)) / q) : ℝ) =
              (q : ℝ) * ((a : ℝ) * ((h : ℝ) - (h₀ : ℝ)) / q -
                round ((a : ℝ) * ((h : ℝ) - (h₀ : ℝ)) / q)) by field_simp [hq_pos.ne'],
            abs_mul, abs_of_pos hq_pos]
        have hq_div_2M : (q : ℝ) * (1 / (2 * (M : ℝ))) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast hq2M
        rw [hd_eq]
        exact (mul_le_mul_of_nonneg_left hdist_rat hq_pos.le).trans (by linarith)
      have hd_natAbs : (d h).natAbs ≤ K :=
        Nat.le_floor (by simpa [Int.cast_abs] using hd_abs)
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    have hd_inj : (B : Set ℕ).InjOn d := fun h₁ hh₁ h₂ hh₂ hdeq ↦ by
      have hh₁_B := (Finset.mem_filter.mp hh₁).2
      have hh₂_B := (Finset.mem_filter.mp hh₂).2
      rw [Nat.add_one_mul] at hh₁_B hh₂_B
      have hdvd_mul : (q : ℤ) ∣ a * ((h₁ : ℤ) - (h₂ : ℤ)) :=
        ⟨round ((a : ℝ) * ((h₁ : ℝ) - (h₀ : ℝ)) / q) -
          round ((a : ℝ) * ((h₂ : ℝ) - (h₀ : ℝ)) / q),
         by dsimp [d] at hdeq; linear_combination hdeq⟩
      obtain ⟨t, ht⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd_mul
      have hlt1 : (h₁ : ℤ) - (h₂ : ℤ) < q := by omega
      have hlt2 : -(q : ℤ) < (h₁ : ℤ) - (h₂ : ℤ) := by omega
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht; omega
    have hcard_int : B.card ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card :=
      Finset.card_le_card_of_injOn d hd_mem hd_inj
    have hIcc_card : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
      rw [Int.card_Icc]; omega
    have hK_le : (K : ℝ) ≤ 2 * (q : ℝ) * Δ + 1 := Nat.floor_le (by positivity)
    have hcardR : (B.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
      exact_mod_cast hcard_int.trans_eq hIcc_card
    linarith

lemma exists_nat_approx_of_dense_linear_distInt {M : ℕ} {γ η Δ : ℝ} {H : Finset ℕ}
    (hM : 1 ≤ M) (hη0 : 0 < η) (hη1 : η ≤ 1) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ η / 24)
    (hηM : 24 ≤ η ^ 2 * (M : ℝ)) (hH_sub : H ⊆ Finset.Icc 1 M)
    (hH_card : η * (M : ℝ) ≤ (H.card : ℝ))
    (hH_dist : ∀ h ∈ H, Real.distInt ((h : ℝ) * γ) ≤ Δ) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 8 / η ∧
      Real.distInt ((q : ℝ) * γ) ≤ 32 * Δ / (η ^ 2 * (M : ℝ)) := by
  have h2M_pos : 0 < 2 * M := by omega
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le γ h2M_pos
  set q : ℕ := r.den; set a : ℤ := r.num
  have hq1 : 1 ≤ q := r.pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hcop : IsCoprime a (q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q ▸ r.reduced)
  have hr_cast : (r : ℝ) = (a : ℝ) / q := by exact_mod_cast (Rat.num_div_den r).symm
  have happrox : |γ - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (2 * (M : ℝ) + 1)) := by
    rw [← hr_cast]; simpa [q, Nat.cast_mul, mul_comm] using hr_approx
  have hcover : H ⊆ (Finset.range (M / q + 1)).biUnion
      fun k ↦ H.filter fun h ↦ k * q < h ∧ h ≤ (k + 1) * q := by
    intro h hh
    obtain ⟨hh1, hhM⟩ := Finset.mem_Icc.mp (hH_sub hh)
    rw [Finset.mem_biUnion]
    refine ⟨(h - 1) / q, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (by omega))), Finset.mem_filter.mpr ⟨hh, ?_, ?_⟩⟩
    · have := Nat.div_mul_le_self (h - 1) q; omega
    · have hmod := Nat.mod_lt (h - 1) hq1
      have hdiv := Nat.div_add_mod (h - 1) q
      have hcomm := Nat.mul_comm q ((h - 1) / q)
      rw [Nat.add_one_mul]; omega
  have hcard_sum : (H.card : ℝ) ≤ ((M : ℝ) / (q : ℝ) + 1) * (4 * (q : ℝ) * Δ + 3) := by
    have h1 : H.card ≤ ∑ k ∈ Finset.range (M / q + 1),
        (H.filter fun h ↦ k * q < h ∧ h ≤ (k + 1) * q).card :=
      (Finset.card_le_card hcover).trans (Finset.card_biUnion_le)
    have h2 : (H.card : ℝ) ≤ ∑ k ∈ Finset.range (M / q + 1),
        (((H.filter fun h ↦ k * q < h ∧ h ≤ (k + 1) * q).card : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ∑ k ∈ Finset.range (M / q + 1),
        (((H.filter fun h ↦ k * q < h ∧ h ≤ (k + 1) * q).card : ℕ) : ℝ) ≤
        ((M / q : ℕ) + 1 : ℝ) * (4 * (q : ℝ) * Δ + 3) :=
      (Finset.sum_le_sum fun k _ ↦
        card_block_linear_distInt_le (k := k) hM hq1 hr_den hcop happrox hΔ0 hH_dist).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one])
    have hdiv_le : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) :=
      (le_div_iff₀ hq_pos).mpr (by exact_mod_cast Nat.div_mul_le_self M q)
    nlinarith [h2.trans h3,
      mul_le_mul_of_nonneg_right hdiv_le (by positivity : 0 ≤ 4 * (q : ℝ) * Δ + 3)]
  have hq_le : (q : ℝ) ≤ 8 / η := by
    have hexp : ((M : ℝ) / (q : ℝ) + 1) * (4 * (q : ℝ) * Δ + 3) =
        4 * (M : ℝ) * Δ + 3 * (M : ℝ) / (q : ℝ) + 4 * (q : ℝ) * Δ + 3 := by
      field_simp [hq_pos.ne']; ring
    have hq2M_R : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hr_den
    have hηM1 : 24 ≤ η * (M : ℝ) := hηM.trans
      (mul_le_mul_of_nonneg_right (by nlinarith : η ^ 2 ≤ η) (Nat.cast_nonneg M))
    have h38 : (3 / 8 : ℝ) * η * (M : ℝ) ≤ 3 * (M : ℝ) / (q : ℝ) := by
      nlinarith [hH_card.trans hcard_sum]
    rw [le_div_iff₀ hq_pos] at h38
    rw [le_div_iff₀ hη0]
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    nlinarith
  obtain ⟨r₀, _, hr₀_card⟩ := exists_fiber_card_ge (s := H) (t := Finset.range q)
    ⟨0, Finset.mem_range.mpr hq1⟩ (fun h ↦ h % q)
    (fun h _ ↦ Finset.mem_range.mpr (Nat.mod_lt h hq1))
  set F := H.filter fun h ↦ h % q = r₀
  have hF_ge : η * (M : ℝ) / (q : ℝ) ≤ (F.card : ℝ) :=
    (div_le_div_of_nonneg_right hH_card (by positivity)).trans (by simpa using hr₀_card)
  have hF_ge2 : (2 : ℝ) ≤ F.card := by
    have h1 : (2 : ℝ) ≤ η * (M : ℝ) / (8 / η) := by
      rw [show η * (M : ℝ) / (8 / η) = η ^ 2 * (M : ℝ) / 8 by field_simp [hη0.ne']]; linarith
    exact h1.trans ((div_le_div_of_nonneg_left (by positivity) hq_pos hq_le).trans hF_ge)
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < F.card))
  set h_min : ℕ := F.min' hF_ne
  set h_max : ℕ := F.max' hF_ne
  set t : ℕ := (h_max - h_min) / q
  have hh_min_F : h_min ∈ F := Finset.min'_mem F hF_ne
  have hh_max_F : h_max ∈ F := Finset.max'_mem F hF_ne
  have hsub_div_q : ∀ h ∈ F, q * (h / q - h_min / q) = h - h_min := fun h hh ↦ by
    have hm := (Finset.mem_filter.mp hh).2
    have hm₀ := (Finset.mem_filter.mp hh_min_F).2
    have eq1 := Nat.div_add_mod h q; rw [hm] at eq1
    have eq0 := Nat.div_add_mod h_min q; rw [hm₀] at eq0
    rw [Nat.mul_sub_left_distrib]; omega
  have ht_card : F.card ≤ t + 1 := by
    have hmap : ∀ h ∈ F, (h - h_min) / q ∈ Finset.range (t + 1) := fun h hh ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.sub_le_sub_right (Finset.le_max' F h hh) h_min)))
    have hinj : (F : Set ℕ).InjOn (fun h ↦ (h - h_min) / q) := fun h₁ hh₁ h₂ hh₂ heq ↦ by
      dsimp only at heq
      have h1 := hsub_div_q h₁ hh₁
      have h2 := hsub_div_q h₂ hh₂
      have hq_div₁ : (h₁ - h_min) / q = h₁ / q - h_min / q := by
        rw [← h1, Nat.mul_div_cancel_left _ hq1]
      have hq_div₂ : (h₂ - h_min) / q = h₂ / q - h_min / q := by
        rw [← h2, Nat.mul_div_cancel_left _ hq1]
      have hle₁ : h_min ≤ h₁ := Finset.min'_le F h₁ hh₁
      have hle₂ : h_min ≤ h₂ := Finset.min'_le F h₂ hh₂
      rw [hq_div₁, hq_div₂] at heq
      have hmul_eq : q * (h₁ / q - h_min / q) = q * (h₂ / q - h_min / q) := by rw [heq]
      omega
    simpa using Finset.card_le_card_of_injOn (fun h ↦ (h - h_min) / q) hmap hinj
  have ht_lb : η * (M : ℝ) / (2 * (q : ℝ)) ≤ (t : ℝ) := by
    have htR : (F.card : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast ht_card
    have hhalf : (F.card : ℝ) / 2 ≤ (t : ℝ) := by linarith
    exact (by ring : η * (M : ℝ) / (2 * (q : ℝ)) = (η * (M : ℝ) / (q : ℝ)) / 2).trans_le
      ((div_le_div_of_nonneg_right hF_ge zero_le_two).trans hhalf)
  have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht_lb
  have htq_eq : t * q = h_max - h_min := by
    have hmax_mul := hsub_div_q h_max hh_max_F
    dsimp [t]
    rw [← hmax_mul, Nat.mul_div_cancel_left _ hq1, mul_comm]
  have ht_le_M : (t : ℝ) ≤ M := by
    have hh_max_M := (Finset.mem_Icc.mp (hH_sub (Finset.mem_filter.mp hh_max_F).1)).2
    have hh_min_1 := (Finset.mem_Icc.mp (hH_sub (Finset.mem_filter.mp hh_min_F).1)).1
    have : t ≤ M := (Nat.le_mul_of_pos_right t hq1).trans (by omega)
    exact_mod_cast this
  set ξ : ℝ := (q : ℝ) * γ - a
  have hξ_abs : |ξ| ≤ 1 / (2 * (M : ℝ) + 1) := by
    have h1 : ξ = (q : ℝ) * (γ - (a : ℝ) / q) := by dsimp [ξ]; field_simp [hq_pos.ne']
    rw [h1, abs_mul, abs_of_pos hq_pos]
    exact (mul_le_mul_of_nonneg_left happrox hq_pos.le).trans_eq (by field_simp [hq_pos.ne'])
  have htξ_lt_half : |(t : ℝ) * ξ| < 1 / 2 := by
    rw [abs_mul, abs_of_pos ht_pos]
    refine (mul_le_mul ht_le_M hξ_abs (abs_nonneg _) (Nat.cast_nonneg M)).trans_lt ?_
    rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  have htξ_dist : Real.distInt ((t : ℝ) * ξ) ≤ 2 * Δ := by
    have hid : (t : ℝ) * ξ = ((h_max : ℝ) * γ - (h_min : ℝ) * γ) - ((t * a : ℤ) : ℝ) := by
      have htqR : (t : ℝ) * (q : ℝ) = (h_max : ℝ) - (h_min : ℝ) := by
        have hle : h_min ≤ h_max := Finset.min'_le F h_max hh_max_F
        have h1 : ((t * q : ℕ) : ℝ) = ((h_max - h_min : ℕ) : ℝ) := by exact_mod_cast htq_eq
        rwa [Nat.cast_mul, Nat.cast_sub hle] at h1
      dsimp [ξ]; push_cast; linear_combination γ * htqR
    rw [hid, Real.distInt_sub_intCast]
    have h1 := Real.distInt_sub_le ((h_max : ℝ) * γ) 0 ((h_min : ℝ) * γ)
    rw [sub_zero, zero_sub, Real.distInt_neg] at h1
    linarith [hH_dist h_max (Finset.mem_filter.mp hh_max_F).1,
              hH_dist h_min (Finset.mem_filter.mp hh_min_F).1]
  have htξ_eq_abs : Real.distInt ((t : ℝ) * ξ) = |(t : ℝ) * ξ| := by
    obtain ⟨z, hz⟩ := Real.exists_int_distInt_eq ((t : ℝ) * ξ)
    have h2Δ_lt : 2 * Δ < 1 / 2 := by linarith
    have hz_abs : |(z : ℝ)| < 1 := by
      have htri := abs_sub_abs_le_abs_sub (z : ℝ) ((t : ℝ) * ξ)
      rw [abs_sub_comm] at htri; linarith [hz ▸ htξ_dist]
    have hz0 : z = 0 := by
      rw [← Int.cast_abs] at hz_abs
      have hlt : |z| < 1 := by exact_mod_cast hz_abs
      exact abs_lt.mp hlt |>.1 |> fun _ ↦ by have := abs_lt.mp hlt; omega
    rw [hz, hz0, Int.cast_zero, sub_zero]
  have hξ_bound : |ξ| ≤ 32 * Δ / (η ^ 2 * (M : ℝ)) := by
    have ht_abs : (t : ℝ) * |ξ| ≤ 2 * Δ := by
      rwa [← abs_of_pos ht_pos, ← abs_mul, ← htξ_eq_abs]
    have hξ1 : |ξ| ≤ 2 * Δ / (t : ℝ) := (le_div_iff₀ ht_pos).mpr (by linarith)
    have hξ2 : 2 * Δ / (t : ℝ) ≤ 2 * Δ / (η * (M : ℝ) / (2 * (q : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht_lb
    have hξ3 : 2 * Δ / (η * (M : ℝ) / (2 * (q : ℝ))) = 4 * (q : ℝ) * Δ / (η * (M : ℝ)) := by
      field_simp [hq_pos.ne', hη0.ne', (show (M : ℝ) ≠ 0 by positivity)]; ring
    have hξ4 : 4 * (q : ℝ) * Δ / (η * (M : ℝ)) ≤ 4 * (8 / η) * Δ / (η * (M : ℝ)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by norm_num)) hΔ0)
        (by positivity)
    exact (hξ1.trans (hξ2.trans_eq hξ3)).trans
      (hξ4.trans_eq (by field_simp [hη0.ne', (show (M : ℝ) ≠ 0 by positivity)]; ring))
  exact ⟨q, hq1, hq_le,
    (Real.distInt_le_abs_sub_int ((q : ℝ) * γ) a).trans hξ_bound⟩

lemma fejer_sum_weyl_lower {m M N₁ : ℕ} {α₁ β₀ δ Δ : ℝ} {S : Finset ℕ}
    (hM1 : 1 ≤ M) (hMΔ : (M : ℝ) * Δ ≤ 1 / 16)
    (hδM : 8 ≤ δ * (M : ℝ)) (hS_sub : S ⊆ Finset.Icc 1 N₁)
    (hS_card : δ * (N₁ : ℝ) ≤ (S.card : ℝ))
    (hS_dist : ∀ r ∈ S, Real.distInt (α₁ * (r : ℝ) ^ m - β₀) ≤ Δ) :
    (δ / 16) * (M : ℝ) * (N₁ : ℝ) ≤
      ∑ h ∈ Finset.Icc 1 M,
        ‖∑ r ∈ Finset.Icc 1 N₁, CircleMethod.stdExp (((h : ℝ) * α₁) * (r : ℝ) ^ m)‖ := by
  let F : ℕ → ℝ := fun r ↦
    ‖∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((j : ℝ) * (α₁ * (r : ℝ) ^ m - β₀))‖ ^ 2
  have hpt : ∀ r ∈ S, ((M : ℝ) / 2) ^ 2 ≤ F r := fun r hr ↦ by
    set x : ℝ := α₁ * (r : ℝ) ^ m - β₀
    obtain ⟨z, hz⟩ := Real.exists_int_distInt_eq x
    have hxz : |x - z| ≤ Δ := hz ▸ hS_dist r hr
    have hdiff_le : ∀ j ∈ Finset.Icc 1 M,
        ‖CircleMethod.stdExp ((j : ℝ) * x) - 1‖ ≤ 1 / 2 := fun j hj ↦ by
      have hjM : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hper : CircleMethod.stdExp ((j : ℝ) * x) =
          CircleMethod.stdExp ((j : ℝ) * (x - z)) := by
        rw [show (j : ℝ) * x = (j : ℝ) * (x - z) + ((j * z : ℤ) : ℝ) by push_cast; ring,
          CircleMethod.stdExp_add_intCast]
      rw [hper, ← CircleMethod.stdExp_zero]
      have h1 := CircleMethod.norm_stdExp_sub_stdExp_le ((j : ℝ) * (x - z)) 0
      rw [sub_zero, abs_mul, abs_of_nonneg hj0] at h1
      have hjx : (j : ℝ) * |x - z| ≤ 1 / 16 :=
        (mul_le_mul hjM hxz (abs_nonneg _) (Nat.cast_nonneg M)).trans hMΔ
      refine h1.trans ?_
      nlinarith [Real.pi_lt_four, Real.pi_pos, mul_nonneg hj0 (abs_nonneg (x - z))]
    have hsum_id : (M : ℂ) = (∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((j : ℝ) * x)) -
        ∑ j ∈ Finset.Icc 1 M, (CircleMethod.stdExp ((j : ℝ) * x) - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    have hnorm_M : (M : ℝ) ≤ ‖∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((j : ℝ) * x)‖ +
        (M : ℝ) * (1 / 2) := by
      have h1 := (Complex.norm_natCast M ▸ congr_arg norm hsum_id).le.trans (norm_sub_le _ _)
      have h2 : ‖∑ j ∈ Finset.Icc 1 M, (CircleMethod.stdExp ((j : ℝ) * x) - 1)‖ ≤
          (M : ℝ) * (1 / 2) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum hdiff_le).trans_eq
          (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]))
      linarith
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hlow : (δ / 4) * (M : ℝ) ^ 2 * (N₁ : ℝ) ≤ ∑ r ∈ Finset.Icc 1 N₁, F r := by
    have hsub : ∑ r ∈ S, F r ≤ ∑ r ∈ Finset.Icc 1 N₁, F r :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun r _ _ ↦ sq_nonneg _)
    have hS_lb : (S.card : ℝ) * ((M : ℝ) / 2) ^ 2 ≤ ∑ r ∈ S, F r :=
      (by simp : (S.card : ℝ) * ((M : ℝ) / 2) ^ 2 = ∑ _r ∈ S, ((M : ℝ) / 2) ^ 2).trans_le
        (Finset.sum_le_sum hpt)
    nlinarith [mul_le_mul_of_nonneg_right hS_card (sq_nonneg ((M : ℝ) / 2))]
  have hup_expand : ∑ r ∈ Finset.Icc 1 N₁, F r ≤
      ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M,
        ‖∑ r ∈ Finset.Icc 1 N₁,
          CircleMethod.stdExp ((((j₁ : ℝ) - (j₂ : ℝ)) * α₁) * (r : ℝ) ^ m)‖ := by
    have hF_re : ∀ r : ℕ, F r = ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M,
        (CircleMethod.stdExp (((j₁ : ℝ) - (j₂ : ℝ)) * (α₁ * (r : ℝ) ^ m - β₀))).re := fun r ↦ by
      dsimp [F]; rw [norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [← RCLike.star_def, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
      congr 2; ring
    simp_rw [hF_re]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j₂ _ ↦ ?_
    rw [← Complex.re_sum]
    refine (Complex.re_le_norm _).trans ?_
    have hfactor : ∑ r ∈ Finset.Icc 1 N₁,
        CircleMethod.stdExp (((j₁ : ℝ) - (j₂ : ℝ)) * (α₁ * (r : ℝ) ^ m - β₀)) =
        CircleMethod.stdExp (-(((j₁ : ℝ) - (j₂ : ℝ)) * β₀)) *
          ∑ r ∈ Finset.Icc 1 N₁,
            CircleMethod.stdExp ((((j₁ : ℝ) - (j₂ : ℝ)) * α₁) * (r : ℝ) ^ m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← CircleMethod.stdExp_add]; congr 1; ring
    rw [hfactor, norm_mul, CircleMethod.norm_stdExp, one_mul]
  let G : ℤ → ℝ := fun d ↦
    ‖∑ r ∈ Finset.Icc 1 N₁, CircleMethod.stdExp (((d : ℝ) * α₁) * (r : ℝ) ^ m)‖
  have hG_neg : ∀ d : ℤ, G (-d) = G d := fun d ↦ by
    dsimp [G]
    have hconj :
        (∑ r ∈ Finset.Icc 1 N₁, CircleMethod.stdExp ((((-d : ℤ) : ℝ) * α₁) * (r : ℝ) ^ m)) =
          star (∑ r ∈ Finset.Icc 1 N₁, CircleMethod.stdExp (((d : ℝ) * α₁) * (r : ℝ) ^ m)) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [CircleMethod.star_stdExp]; congr 1; push_cast; ring
    rw [hconj, norm_star]
  have hG0 : G 0 ≤ N₁ :=
    (CircleMethod.norm_sum_stdExp_le_card _ _).trans_eq (by simp)
  have hdouble_le : ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M,
      G ((j₁ : ℤ) - (j₂ : ℤ)) ≤
      (M : ℝ) * (N₁ : ℝ) + 2 * (M : ℝ) * ∑ h ∈ Finset.Icc 1 M, G (h : ℤ) := by
    have hrow : ∀ j₁ ∈ Finset.Icc 1 M,
        ∑ j₂ ∈ Finset.Icc 1 M, G ((j₁ : ℤ) - (j₂ : ℤ)) ≤
          G 0 + 2 * ∑ h ∈ Finset.Icc 1 M, G (h : ℤ) := fun j₁ hj₁ ↦ by
      have hj₁_M := Finset.mem_Icc.mp hj₁
      have hpart1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (· = j₁)
        (fun j₂ ↦ G ((j₁ : ℤ) - (j₂ : ℤ)))).symm
      have heq_part : ∑ j₂ ∈ (Finset.Icc 1 M).filter (· = j₁), G ((j₁ : ℤ) - (j₂ : ℤ)) = G 0 := by
        have hflt : (Finset.Icc 1 M).filter (· = j₁) = {j₁} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_Icc]; omega
        rw [hflt, Finset.sum_singleton, sub_self]
      have hpart2 : (Finset.Icc 1 M).filter (fun j₂ ↦ ¬(j₂ = j₁)) =
          ((Finset.Icc 1 M).filter (· < j₁)) ∪ ((Finset.Icc 1 M).filter (j₁ < ·)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj2 : Disjoint ((Finset.Icc 1 M).filter (· < j₁))
          ((Finset.Icc 1 M).filter (j₁ < ·)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          rw [Finset.mem_filter] at h1 h2; omega
      have hlt_le : ∑ j₂ ∈ (Finset.Icc 1 M).filter (· < j₁), G ((j₁ : ℤ) - (j₂ : ℤ)) ≤
          ∑ h ∈ Finset.Icc 1 M, G (h : ℤ) := by
        have hinj : ∀ x ∈ (Finset.Icc 1 M).filter (· < j₁),
            ∀ y ∈ (Finset.Icc 1 M).filter (· < j₁), j₁ - x = j₁ - y → x = y := by
          intro x hx y hy hxy; rw [Finset.mem_filter] at hx hy; omega
        have hmaps : ∀ x ∈ (Finset.Icc 1 M).filter (· < j₁), j₁ - x ∈ Finset.Icc 1 M := by
          intro x hx; rw [Finset.mem_filter, Finset.mem_Icc] at hx; rw [Finset.mem_Icc]; omega
        have hrew : ∑ j₂ ∈ (Finset.Icc 1 M).filter (· < j₁), G ((j₁ : ℤ) - (j₂ : ℤ)) =
            ∑ h ∈ ((Finset.Icc 1 M).filter (· < j₁)).image (fun j₂ ↦ j₁ - j₂), G (h : ℤ) := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl fun j₂ hj₂ ↦ by
            rw [Finset.mem_filter] at hj₂; rw [Nat.cast_sub hj₂.2.le]
        rw [hrew]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ ↦ norm_nonneg _)
      have hgt_le : ∑ j₂ ∈ (Finset.Icc 1 M).filter (j₁ < ·), G ((j₁ : ℤ) - (j₂ : ℤ)) ≤
          ∑ h ∈ Finset.Icc 1 M, G (h : ℤ) := by
        have hinj : ∀ x ∈ (Finset.Icc 1 M).filter (j₁ < ·),
            ∀ y ∈ (Finset.Icc 1 M).filter (j₁ < ·), x - j₁ = y - j₁ → x = y := by
          intro x hx y hy hxy; rw [Finset.mem_filter] at hx hy; omega
        have hmaps : ∀ x ∈ (Finset.Icc 1 M).filter (j₁ < ·), x - j₁ ∈ Finset.Icc 1 M := by
          intro x hx; rw [Finset.mem_filter, Finset.mem_Icc] at hx; rw [Finset.mem_Icc]; omega
        have hrew : ∑ j₂ ∈ (Finset.Icc 1 M).filter (j₁ < ·), G ((j₁ : ℤ) - (j₂ : ℤ)) =
            ∑ h ∈ ((Finset.Icc 1 M).filter (j₁ < ·)).image (fun j₂ ↦ j₂ - j₁), G (h : ℤ) := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl fun j₂ hj₂ ↦ by
            rw [Finset.mem_filter] at hj₂
            rw [show (j₁ : ℤ) - (j₂ : ℤ) = -(((j₂ - j₁ : ℕ) : ℤ)) by omega, hG_neg]
        rw [hrew]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ ↦ norm_nonneg _)
      rw [hpart1, heq_part, hpart2, Finset.sum_union hdisj2]; linarith
    have hsum_rows := (Finset.sum_le_sum hrow).trans_eq
      (by simp; ring : ∑ _j₁ ∈ Finset.Icc 1 M, (G 0 + 2 * ∑ h ∈ Finset.Icc 1 M, G (h : ℤ)) =
        (M : ℝ) * (G 0 + 2 * ∑ h ∈ Finset.Icc 1 M, G (h : ℤ)))
    nlinarith [mul_le_mul_of_nonneg_left hG0 (Nat.cast_nonneg M)]
  have hup_G : ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M,
      ‖∑ r ∈ Finset.Icc 1 N₁,
        CircleMethod.stdExp ((((j₁ : ℝ) - (j₂ : ℝ)) * α₁) * (r : ℝ) ^ m)‖ =
      ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M, G ((j₁ : ℤ) - (j₂ : ℤ)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [G]; push_cast; rfl
  have hMN_le : (M : ℝ) * (N₁ : ℝ) ≤ (δ / 8) * (M : ℝ) ^ 2 * (N₁ : ℝ) := by
    have : (M : ℝ) ≤ (δ / 8) * (M : ℝ) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg N₁)).trans_eq (by ring)
  have hcomb := hlow.trans (hup_expand.trans (hup_G ▸ hdouble_le))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have h2M_sum : (δ / 8) * (M : ℝ) ^ 2 * (N₁ : ℝ) ≤
      2 * (M : ℝ) * ∑ h ∈ Finset.Icc 1 M,
        ‖∑ r ∈ Finset.Icc 1 N₁, CircleMethod.stdExp (((h : ℝ) * α₁) * (r : ℝ) ^ m)‖ := by
    dsimp [G] at hcomb; push_cast at hcomb; linarith
  exact le_of_mul_le_mul_left
    ((by ring : 2 * (M : ℝ) * ((δ / 16) * (M : ℝ) * (N₁ : ℝ)) =
      (δ / 8) * (M : ℝ) ^ 2 * (N₁ : ℝ)).trans_le h2M_sum) (by positivity)

/-! ### 4. Type 0 and Type I Sums -/

lemma norm_sum_Icc_log_mul_le_exists_Icc {N : ℕ} (f : ℕ → ℂ) :
    ∃ A₀ : ℕ, 1 ≤ A₀ ∧ A₀ ≤ max 1 N ∧
      ‖∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ) : ℂ) * f k‖ ≤
        Real.log ((max 1 N : ℕ) : ℝ) * ‖∑ k ∈ Finset.Icc A₀ N, f k‖ := by
  rcases le_or_gt N 1 with hN1 | hN2
  · refine ⟨1, le_rfl, le_max_left 1 N, ?_⟩
    interval_cases N <;> simp
  · have hmax_eq : max 1 N = N := max_eq_right (by omega)
    rw [hmax_eq]
    have hlog_tel : ∀ k : ℕ, 1 ≤ k →
        Real.log (k : ℝ) = ∑ j ∈ Finset.Icc 1 (k - 1),
          (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := fun k hk1 ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
      clear hk1
      simp only [Nat.add_sub_cancel_left]
      induction m with
      | zero => simp
      | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ← ih,
            show 1 + (m + 1) = m + 1 + 1 by omega, show 1 + m = m + 1 by omega]
          ring
    have hab : ∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ) : ℂ) * f k =
        ∑ j ∈ Finset.Icc 1 (N - 1),
          (((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc (j + 1) N, f k := by
      have h1 : ∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ) : ℂ) * f k =
          ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N - 1),
            if j ≤ k - 1 then
              (((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) : ℝ) : ℂ) * f k
            else 0 := Finset.sum_congr rfl fun k hk ↦ by
        rw [hlog_tel k (Finset.mem_Icc.mp hk).1, Complex.ofReal_sum, Finset.sum_mul,
          ← Finset.sum_filter]
        have hflt : (Finset.Icc 1 (N - 1)).filter (· ≤ k - 1) = Finset.Icc 1 (k - 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
          have := (Finset.mem_Icc.mp hk).2; omega
        rw [hflt]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hflt2 : (Finset.Icc 1 N).filter (fun k ↦ j ≤ k - 1) = Finset.Icc (j + 1) N := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
        have := (Finset.mem_Icc.mp hj).1; omega
      rw [hflt2]
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.Icc 1 (N - 1))
      (fun j ↦ ‖∑ k ∈ Finset.Icc (j + 1) N, f k‖) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    refine ⟨j₀ + 1, by omega, by rw [Finset.mem_Icc] at hj₀_mem; omega, ?_⟩
    rw [hab]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.Icc 1 (N - 1),
        ‖(((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc (j + 1) N, f k‖ ≤
        (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) *
          ‖∑ k ∈ Finset.Icc (j₀ + 1) N, f k‖ := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hnn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hj1) (by exact_mod_cast Nat.le_succ j))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (hj₀_max j hj) hnn
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_mul, ← hlog_tel N (by omega)]

private lemma exists_nat_approx_of_typeI_subinterval {m B_W A : ℕ} (hA_ge : 36 ≤ A)
    (hweyl : ∀ {N : ℕ} {ε θ : ℝ}, 2 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (Real.log (N : ℝ) / ε) ^ B_W ∧
        Real.distInt ((q : ℝ) * θ) ≤ (Real.log (N : ℝ) / ε) ^ B_W * ((N : ℝ) ^ m)⁻¹)
    {X θ L : ℝ} {d A₀ B₀ : ℕ} (hL : 4 / 3 < L) (hlogX : Real.log X ≤ L)
    (hX_gt : L ^ (4 * A) < X) (hd1 : 1 ≤ d) (hd_le : (d : ℝ) ≤ L ^ (2 * A))
    (hA₀ : 1 ≤ A₀) (hB₀ : B₀ ≤ ⌊X / (d : ℝ)⌋₊)
    (hsum : (1 / (32 * L ^ 3)) * (X / (d : ℝ)) ≤
      ‖∑ k ∈ Finset.Icc A₀ B₀, CircleMethod.stdExp (((d * k : ℕ) : ℝ) ^ m * θ)‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ L ^ (20 * B_W + 2 * m * A) ∧
      Real.distInt (θ * (q : ℝ)) ≤ L ^ (20 * B_W + 2 * m * A + 22 * m) * (X ^ m)⁻¹ := by
  have hL1 : 1 ≤ L := by linarith
  have hX_pos : 0 < X := lt_trans (by positivity) hX_gt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hXd_gt : L ^ (2 * A) < X / (d : ℝ) := by
    rw [lt_div_iff₀ hd_pos]
    calc L ^ (2 * A) * (d : ℝ) ≤ L ^ (2 * A) * L ^ (2 * A) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = L ^ (4 * A) := by rw [← pow_add]; congr 1; omega
      _ < X := hX_gt
  set N_d : ℕ := ⌊X / (d : ℝ)⌋₊
  have hL2A_gt : (256 : ℝ) < L ^ (2 * A - 3) :=
    (by norm_num : (256 : ℝ) < (4 / 3) ^ 20).trans_le
      ((pow_le_pow_left₀ (by norm_num) hL.le 20).trans (pow_le_pow_right₀ hL1 (by omega)))
  have hXd_ge4 : (4 : ℝ) < X / (d : ℝ) :=
    (by norm_num : (4 : ℝ) < 256).trans
      ((hL2A_gt.le.trans (pow_le_pow_right₀ hL1 (by omega : 2 * A - 3 ≤ 2 * A))).trans_lt hXd_gt)
  have hNd_le : (N_d : ℝ) ≤ X / (d : ℝ) := Nat.floor_le (by positivity)
  have hNd_ge_half : X / (2 * (d : ℝ)) ≤ (N_d : ℝ) := by
    have hlt := Nat.lt_floor_add_one (X / (d : ℝ))
    have hhalf : X / (2 * (d : ℝ)) ≤ X / (d : ℝ) - 1 := by
      rw [show X / (2 * (d : ℝ)) = (X / (d : ℝ)) / 2 by ring]; linarith
    linarith
  have hNd_ge2 : (2 : ℝ) ≤ N_d := by
    have : (2 : ℝ) < X / (2 * (d : ℝ)) := by
      rw [show X / (2 * (d : ℝ)) = (X / (d : ℝ)) / 2 by ring]; linarith
    linarith
  have hNd_pos : (0 : ℝ) < N_d := by linarith
  set η_I : ℝ := 1 / (32 * L ^ 3)
  have hη_pos : 0 < η_I := by dsimp [η_I]; positivity
  have hη_lt : η_I < 1 / 2 := by
    dsimp [η_I]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [one_le_pow₀ hL1 (n := 3)]
  have hηNd_ge4 : 4 ≤ η_I * (N_d : ℝ) := by
    have h1 : L ^ (2 * A) / 2 ≤ (N_d : ℝ) :=
      (by rw [show X / (2 * (d : ℝ)) = (X / (d : ℝ)) / 2 by ring]; linarith :
        L ^ (2 * A) / 2 ≤ X / (2 * (d : ℝ))).trans hNd_ge_half
    have h2 : (256 : ℝ) * L ^ 3 ≤ L ^ (2 * A) := by
      calc (256 : ℝ) * L ^ 3 ≤ L ^ (2 * A - 3) * L ^ 3 :=
            mul_le_mul_of_nonneg_right hL2A_gt.le (by positivity)
        _ = L ^ (2 * A) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    dsimp [η_I]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hsum' : η_I * (N_d : ℝ) ≤
      ‖∑ k ∈ Finset.Icc A₀ B₀, CircleMethod.stdExp (((d : ℝ) ^ m * θ) * (k : ℝ) ^ m)‖ := by
    refine (mul_le_mul_of_nonneg_left hNd_le hη_pos.le).trans (hsum.trans_eq ?_)
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; push_cast; rw [mul_pow]; ring
  obtain ⟨q₀, hq₀1, hq₀_le, hq₀_dist⟩ :=
    exists_nat_approx_of_Icc_weylSum hweyl hA₀ hB₀ hη_pos hη_lt hηNd_ge4 hsum'
  have hL64 : (64 : ℝ) ≤ L ^ 16 :=
    (by norm_num : (64 : ℝ) ≤ (4 / 3) ^ 16).trans (pow_le_pow_left₀ (by norm_num) hL.le 16)
  have hlogNd : Real.log (N_d : ℝ) ≤ L :=
    (Real.log_le_log hNd_pos
      (hNd_le.trans (div_le_self hX_pos.le (by exact_mod_cast hd1)))).trans hlogX
  have hratio_le : 2 * Real.log (N_d : ℝ) / η_I ≤ L ^ 20 := by
    rw [show 2 * Real.log (N_d : ℝ) / η_I = 64 * Real.log (N_d : ℝ) * L ^ 3 by
      dsimp [η_I]; field_simp [show L ≠ 0 by positivity]; ring]
    calc 64 * Real.log (N_d : ℝ) * L ^ 3 ≤ L ^ 16 * L * L ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hL64 hlogNd (Real.log_nonneg (by linarith)) (by positivity))
            (by positivity)
      _ = L ^ 20 := by ring
  have h2_div_η : 2 / η_I ≤ L ^ 19 := by
    rw [show 2 / η_I = 64 * L ^ 3 by dsimp [η_I]; field_simp [show L ≠ 0 by positivity]; ring]
    exact (mul_le_mul_of_nonneg_right hL64 (by positivity)).trans_eq (by ring)
  have hp1 : (2 * Real.log (N_d : ℝ) / η_I) ^ B_W ≤ L ^ (20 * B_W) :=
    (pow_le_pow_left₀
      (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by linarith))) hη_pos.le)
      hratio_le B_W).trans_eq (pow_mul L 20 B_W).symm
  set q : ℕ := q₀ * d ^ m
  have hq1 : 1 ≤ q := Nat.mul_pos hq₀1 (Nat.pow_pos hd1)
  have hdm_le : (d : ℝ) ^ m ≤ L ^ (2 * m * A) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le m).trans_eq
      (by rw [← pow_mul]; congr 1; ring)
  have hq_bound : (q : ℝ) ≤ L ^ (20 * B_W + 2 * m * A) := by
    dsimp [q]; push_cast
    exact (mul_le_mul (hq₀_le.trans hp1) hdm_le (by positivity) (by positivity)).trans_eq
      (pow_add _ _ _).symm
  have hNd_inv_m : ((N_d : ℝ) ^ m)⁻¹ ≤ (2 : ℝ) ^ m * (d : ℝ) ^ m * (X ^ m)⁻¹ := by
    have hX_le : X ≤ 2 * (d : ℝ) * (N_d : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hNd_ge_half; linarith
    have hXm : X ^ m ≤ (2 : ℝ) ^ m * (d : ℝ) ^ m * (N_d : ℝ) ^ m :=
      (pow_le_pow_left₀ hX_pos.le hX_le m).trans_eq (by rw [mul_pow, mul_pow])
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = X ^ m * (X ^ m)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ ((2 : ℝ) ^ m * (d : ℝ) ^ m * (N_d : ℝ) ^ m) * (X ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right hXm (by positivity)
      _ = (2 : ℝ) ^ m * (d : ℝ) ^ m * (X ^ m)⁻¹ * (N_d : ℝ) ^ m := by ring
  have h2m_le : (2 : ℝ) ^ m ≤ L ^ (3 * m) :=
    (pow_le_pow_left₀ zero_le_two
      ((by norm_num : (2 : ℝ) ≤ (4 / 3) ^ 3).trans (pow_le_pow_left₀ (by norm_num) hL.le 3))
      m).trans_eq (pow_mul L 3 m).symm
  have hp2 : (2 / η_I) ^ m ≤ L ^ (19 * m) :=
    (pow_le_pow_left₀ (by positivity) h2_div_η m).trans_eq (pow_mul L 19 m).symm
  refine ⟨q, hq1, hq_bound, ?_⟩
  rw [show θ * (q : ℝ) = (q₀ : ℝ) * ((d : ℝ) ^ m * θ) by dsimp [q]; push_cast; ring]
  calc Real.distInt ((q₀ : ℝ) * ((d : ℝ) ^ m * θ))
      ≤ L ^ (20 * B_W) * L ^ (19 * m) * ((2 : ℝ) ^ m * (d : ℝ) ^ m * (X ^ m)⁻¹) :=
        hq₀_dist.trans (mul_le_mul (mul_le_mul hp1 hp2 (by positivity) (by positivity))
          hNd_inv_m (by positivity) (by positivity))
    _ ≤ L ^ (20 * B_W) * L ^ (19 * m) * (L ^ (3 * m) * L ^ (2 * m * A) * (X ^ m)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul h2m_le hdm_le (by positivity) (by positivity)) (by positivity))
          (by positivity)
    _ = L ^ (20 * B_W + 2 * m * A + 22 * m) * (X ^ m)⁻¹ := by
        rw [show L ^ (20 * B_W) * L ^ (19 * m) * (L ^ (3 * m) * L ^ (2 * m * A) * (X ^ m)⁻¹) =
          (L ^ (20 * B_W) * L ^ (2 * m * A) * L ^ (19 * m) * L ^ (3 * m)) * (X ^ m)⁻¹ by ring,
          ← pow_add, ← pow_add, ← pow_add]
        congr 2; omega

lemma norm_vaughanSumZero_lt {A : ℕ} {X ε L : ℝ} (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ = 1) (hA : 10 ≤ A) (hε0 : 0 < ε) (hL : 4 / 3 < L)
    (hlogX : Real.log X ≤ L) (hinv : ε⁻¹ ≤ 2 * L) (hX_gt : L ^ (4 * A) < X) :
    ‖ArithmeticFunction.vaughanSumZero (L ^ A) X f‖ < (ε / 4) * X := by
  have hL1 : 1 ≤ L := by linarith
  have hX_pos : 0 < X := lt_trans (by positivity) hX_gt
  have hU_lt_X : L ^ A < X := (pow_le_pow_right₀ hL1 (by omega : A ≤ 4 * A)).trans_lt hX_gt
  rw [ArithmeticFunction.vaughanSumZero_eq_sum_mul, min_eq_right hU_lt_X.le]
  have htri : ‖∑ n ∈ Finset.Icc 1 ⌊L ^ A⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ ≤
      ∑ n ∈ Finset.Icc 1 ⌊L ^ A⌋₊, ArithmeticFunction.vonMangoldt n :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
      rw [norm_mul, hf, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
  have hLA_log : ∑ n ∈ Finset.Icc 1 ⌊L ^ A⌋₊, ArithmeticFunction.vonMangoldt n ≤ L ^ (A + 1) := by
    refine (ArithmeticFunction.sum_Icc_vonMangoldt_le (one_le_pow₀ hL1)).trans ?_
    have hlogU : Real.log (L ^ A) ≤ L :=
      (Real.log_le_log (by positivity) hU_lt_X.le).trans hlogX
    exact (mul_le_mul_of_nonneg_left hlogU (by positivity)).trans_eq (pow_succ L A).symm
  have h8 : (8 : ℝ) < L ^ (3 * A - 2) :=
    (by norm_num : (8 : ℝ) < (4 / 3) ^ 10).trans_le
      ((pow_le_pow_left₀ (by norm_num) hL.le 10).trans (pow_le_pow_right₀ hL1 (by omega)))
  have hLA_lt : 8 * L * L ^ (A + 1) < X := by
    calc 8 * L * L ^ (A + 1) < L ^ (3 * A - 2) * L * L ^ (A + 1) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h8 (by positivity)) (by positivity)
      _ = L ^ (4 * A) := by
          rw [show L ^ (3 * A - 2) * L * L ^ (A + 1) =
            L ^ (3 * A - 2) * L ^ 1 * L ^ (A + 1) by ring, ← pow_add, ← pow_add]
          congr 1; omega
      _ < X := hX_gt
  have hX8L : X / (8 * L) ≤ (ε / 4) * X := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 2 * L * ε := (inv_le_iff_one_le_mul₀ hε0).mp hinv
    nlinarith
  have hdiv : L ^ (A + 1) < X / (8 * L) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  exact (htri.trans hLA_log).trans_lt (hdiv.trans_le hX8L)

private lemma sum_Icc_inv_le_three_L {M : ℕ} {X L : ℝ} (hM1 : 1 ≤ M) (hMX : (M : ℝ) ≤ X)
    (h1logX : 1 + Real.log X ≤ 3 * L) : ∑ d ∈ Finset.Icc 1 M, (1 / (d : ℝ)) ≤ 3 * L := by
  have h0 := Nat.sum_Icc_card_divisors_pow_div_le hM1 0
  simp only [pow_zero, pow_one] at h0
  exact h0.trans ((by linarith [Real.log_le_log (Nat.cast_pos.mpr hM1) hMX] :
    Real.log (M : ℝ) + 1 ≤ 1 + Real.log X).trans h1logX)

private lemma three_div_32_lt_eps_quarter {X ε L : ℝ} (hX_pos : 0 < X) (hε0 : 0 < ε)
    (hL_pos : 0 < L) (hinv : ε⁻¹ ≤ 2 * L) : (3 / 32) * (X / L) < (ε / 4) * X := by
  have hX8L : X / (8 * L) ≤ (ε / 4) * X := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(inv_le_iff_one_le_mul₀ hε0).mp hinv]
  exact ((by rw [show X / (8 * L) = (1 / 8) * (X / L) by ring]
             exact mul_lt_mul_of_pos_right (by norm_num) (by positivity) :
    (3 / 32) * (X / L) < X / (8 * L))).trans_le hX8L

lemma exists_of_vaughanSumTypeIOne {m B_W A : ℕ} (hA_ge : 36 ≤ A)
    (hweyl : ∀ {N : ℕ} {ε θ : ℝ}, 2 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (Real.log (N : ℝ) / ε) ^ B_W ∧
        Real.distInt ((q : ℝ) * θ) ≤ (Real.log (N : ℝ) / ε) ^ B_W * ((N : ℝ) ^ m)⁻¹)
    {X ε θ L : ℝ} (hε0 : 0 < ε) (hL : 4 / 3 < L) (hlogX : Real.log X ≤ L)
    (hinv : ε⁻¹ ≤ 2 * L) (h1logX : 1 + Real.log X ≤ 3 * L) (hX_gt : L ^ (4 * A) < X)
    (hS : (ε / 4) * X ≤ ‖ArithmeticFunction.vaughanSumTypeIOne (L ^ A) (L ^ A) X
      (fun n ↦ CircleMethod.stdExp ((n : ℝ) ^ m * θ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ L ^ (20 * B_W + 2 * m * A) ∧
      Real.distInt (θ * (q : ℝ)) ≤ L ^ (20 * B_W + 2 * m * A + 22 * m) * (X ^ m)⁻¹ := by
  have hL1 : 1 ≤ L := by linarith
  have hX_pos : 0 < X := lt_trans (by positivity) hX_gt
  rw [ArithmeticFunction.vaughanSumTypeIOne_eq_sum_mul,
    show L ^ A * L ^ A = L ^ (2 * A) by rw [← pow_add, two_mul]] at hS
  set M_I : ℕ := ⌊L ^ (2 * A)⌋₊
  have hM_I1 : 1 ≤ M_I := Nat.floor_pos.mpr (one_le_pow₀ hL1)
  have hM_I_le_X : (M_I : ℝ) ≤ X :=
    (Nat.floor_le (by positivity)).trans ((pow_le_pow_right₀ hL1 (by omega)).trans hX_gt.le)
  have hex_d : ∃ d ∈ Finset.Icc 1 M_I, (1 / (32 * L ^ 3)) * (X / (d : ℝ)) ≤
      ‖∑ k ∈ Finset.Icc 1 ⌊X / (d : ℝ)⌋₊, CircleMethod.stdExp (((d * k : ℕ) : ℝ) ^ m * θ)‖ := by
    by_contra! hsmall
    have htri : ‖∑ d ∈ Finset.Icc 1 M_I, (ArithmeticFunction.vaughanWeightA (L ^ A) (L ^ A) d : ℂ) *
        ∑ k ∈ Finset.Icc 1 ⌊X / (d : ℝ)⌋₊, CircleMethod.stdExp (((d * k : ℕ) : ℝ) ^ m * θ)‖ ≤
        ∑ d ∈ Finset.Icc 1 M_I, L * ((1 / (32 * L ^ 3)) * (X / (d : ℝ))) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdX : (d : ℝ) ≤ X :=
        (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ M_I).trans hM_I_le_X
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((ArithmeticFunction.abs_vaughanWeightA_le_log _ _ hd1).trans
        ((Real.log_le_log (Nat.cast_pos.mpr hd1) hdX).trans hlogX))
        (hsmall d hd).le (norm_nonneg _) (by positivity)
    have hsum_ub : ∑ d ∈ Finset.Icc 1 M_I, L * ((1 / (32 * L ^ 3)) * (X / (d : ℝ))) ≤
        (3 / 32) * (X / L) := by
      rw [show ∑ d ∈ Finset.Icc 1 M_I, L * ((1 / (32 * L ^ 3)) * (X / (d : ℝ))) =
          (X / (32 * L ^ 2)) * ∑ d ∈ Finset.Icc 1 M_I, (1 / (d : ℝ)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          field_simp [show L ≠ 0 by positivity]]
      exact (mul_le_mul_of_nonneg_left (sum_Icc_inv_le_three_L hM_I1 hM_I_le_X h1logX)
        (by positivity)).trans_eq (by field_simp [show L ≠ 0 by positivity])
    linarith [hS.trans (htri.trans hsum_ub),
      three_div_32_lt_eps_quarter hX_pos hε0 (by positivity) hinv]
  obtain ⟨d, hd_mem, hd_sum⟩ := hex_d
  exact exists_nat_approx_of_typeI_subinterval hA_ge hweyl hL hlogX hX_gt
    (Finset.mem_Icc.mp hd_mem).1 ((by exact_mod_cast (Finset.mem_Icc.mp hd_mem).2 :
      (d : ℝ) ≤ M_I).trans (Nat.floor_le (by positivity))) le_rfl le_rfl hd_sum

lemma exists_of_vaughanSumTypeITwo {m B_W A : ℕ} (hA_ge : 36 ≤ A)
    (hweyl : ∀ {N : ℕ} {ε θ : ℝ}, 2 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (Real.log (N : ℝ) / ε) ^ B_W ∧
        Real.distInt ((q : ℝ) * θ) ≤ (Real.log (N : ℝ) / ε) ^ B_W * ((N : ℝ) ^ m)⁻¹)
    {X ε θ L : ℝ} (hε0 : 0 < ε) (hL : 4 / 3 < L) (hlogX : Real.log X ≤ L)
    (hinv : ε⁻¹ ≤ 2 * L) (h1logX : 1 + Real.log X ≤ 3 * L) (hX_gt : L ^ (4 * A) < X)
    (hS : (ε / 4) * X ≤ ‖ArithmeticFunction.vaughanSumTypeITwo (L ^ A) X
      (fun n ↦ CircleMethod.stdExp ((n : ℝ) ^ m * θ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ L ^ (20 * B_W + 2 * m * A) ∧
      Real.distInt (θ * (q : ℝ)) ≤ L ^ (20 * B_W + 2 * m * A + 22 * m) * (X ^ m)⁻¹ := by
  have hL1 : 1 ≤ L := by linarith
  have hX_pos : 0 < X := lt_trans (by positivity) hX_gt
  rw [ArithmeticFunction.vaughanSumTypeITwo_eq_sum_mul] at hS
  set M_V : ℕ := ⌊L ^ A⌋₊
  have hM_V1 : 1 ≤ M_V := Nat.floor_pos.mpr (one_le_pow₀ hL1)
  have hM_V_le_2A : (M_V : ℝ) ≤ L ^ (2 * A) :=
    (Nat.floor_le (by positivity)).trans (pow_le_pow_right₀ hL1 (by omega))
  have hM_V_le_X : (M_V : ℝ) ≤ X :=
    hM_V_le_2A.trans ((pow_le_pow_right₀ hL1 (by omega)).trans hX_gt.le)
  have hex_d : ∃ d ∈ Finset.Icc 1 M_V, (1 / (32 * L ^ 2)) * (X / (d : ℝ)) ≤
      ‖∑ k ∈ Finset.Icc 1 ⌊X / (d : ℝ)⌋₊,
        (Real.log (k : ℝ) : ℂ) * CircleMethod.stdExp (((d * k : ℕ) : ℝ) ^ m * θ)‖ := by
    by_contra! hsmall
    have htri : ‖∑ d ∈ Finset.Icc 1 M_V, (ArithmeticFunction.moebius d : ℂ) *
        ∑ k ∈ Finset.Icc 1 ⌊X / (d : ℝ)⌋₊,
          (Real.log (k : ℝ) : ℂ) * CircleMethod.stdExp (((d * k : ℕ) : ℝ) ^ m * θ)‖ ≤
        ∑ d ∈ Finset.Icc 1 M_V, (1 / (32 * L ^ 2)) * (X / (d : ℝ)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
      rw [norm_mul, Complex.norm_intCast]
      have hmu : ‖(ArithmeticFunction.moebius d : ℝ)‖ ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
      exact (mul_le_of_le_one_left (norm_nonneg _) hmu).trans (hsmall d hd).le
    have hsum_ub : ∑ d ∈ Finset.Icc 1 M_V, (1 / (32 * L ^ 2)) * (X / (d : ℝ)) ≤
        (3 / 32) * (X / L) := by
      rw [show ∑ d ∈ Finset.Icc 1 M_V, (1 / (32 * L ^ 2)) * (X / (d : ℝ)) =
          (X / (32 * L ^ 2)) * ∑ d ∈ Finset.Icc 1 M_V, (1 / (d : ℝ)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact (mul_le_mul_of_nonneg_left (sum_Icc_inv_le_three_L hM_V1 hM_V_le_X h1logX)
        (by positivity)).trans_eq (by field_simp [show L ≠ 0 by positivity])
    linarith [hS.trans (htri.trans hsum_ub),
      three_div_32_lt_eps_quarter hX_pos hε0 (by positivity) hinv]
  obtain ⟨d, hd_mem, hd_sum⟩ := hex_d
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem).1
  have hd_le : (d : ℝ) ≤ L ^ (2 * A) :=
    (by exact_mod_cast (Finset.mem_Icc.mp hd_mem).2 : (d : ℝ) ≤ M_V).trans hM_V_le_2A
  have hXd_gt1 : 1 ≤ ⌊X / (d : ℝ)⌋₊ := Nat.floor_pos.mpr
    ((le_div_iff₀ (Nat.cast_pos.mpr hd1)).mpr
      ((one_mul _).trans_le (hd_le.trans ((pow_le_pow_right₀ hL1 (by omega)).trans hX_gt.le))))
  obtain ⟨A₀, hA₀1, hA₀_le, hab_le⟩ := norm_sum_Icc_log_mul_le_exists_Icc (N := ⌊X / (d : ℝ)⌋₊)
    (fun k ↦ CircleMethod.stdExp (((d * k : ℕ) : ℝ) ^ m * θ))
  rw [max_eq_right hXd_gt1] at hA₀_le hab_le
  have hlog_le : Real.log (⌊X / (d : ℝ)⌋₊ : ℝ) ≤ L :=
    (Real.log_le_log (Nat.cast_pos.mpr hXd_gt1) ((Nat.floor_le (by positivity)).trans
      (div_le_self hX_pos.le (by exact_mod_cast hd1)))).trans hlogX
  have hcomb := hd_sum.trans (hab_le.trans (mul_le_mul_of_nonneg_right hlog_le (norm_nonneg _)))
  have hrew : (1 / (32 * L ^ 2)) * (X / (d : ℝ)) = L * ((1 / (32 * L ^ 3)) * (X / (d : ℝ))) := by
    field_simp [show L ≠ 0 by positivity]
  exact exists_nat_approx_of_typeI_subinterval hA_ge hweyl hL hlogX hX_gt hd1 hd_le hA₀1 le_rfl
    (le_of_mul_le_mul_left (hrew ▸ hcomb) (by positivity : 0 < L))

end Papers.arxiv_2511_09365
