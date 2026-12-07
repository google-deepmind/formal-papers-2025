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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2511_09365.DiophantineBasic

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Int.Basic

/-!
# Auxiliary Estimates for Diophantine Almost Primes

This module collects the short-interval prime density bounds, the $k = 1$ Diophantine estimate,
the log-product bounds for $Q = k^k \prod_i \log M_i$, the descending rearrangement and even/odd
splitting lemmas, and the pigeonhole short-interval Weyl reduction used in
`AlmostPrimeDiophantine`, all under standard Lean axioms.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 3
(`\label{sec3}`, lines 400--450):
* Helper estimates supporting `\label{bilinear-standard}` and `\label{lem:crit-estimate}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Integer-Exponent and Real-Power Helpers -/

/-- Ceiling-exponent wrapper for the log-free one-dimensional Weyl approximation lemma. -/
theorem exists_nat_approx_logFree_weyl_two_side (j : ℕ) {C₀ : ℝ}
    (hweyl₀ : ∀ {N : ℕ} {ε θ : ℝ}, 1 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ j)‖ →
      (N : ℝ) ≤ ε ^ (-C₀) ∨
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ε ^ (-C₀) ∧
          Real.distInt ((q : ℝ) * θ) ≤ ε ^ (-C₀) * (N : ℝ) ^ (-(j : ℝ))) :
    ∀ {N : ℕ} {ε θ : ℝ}, 1 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ j)‖ →
      (N : ℝ) ≤ (ε⁻¹) ^ ⌈C₀⌉₊ ∨
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (ε⁻¹) ^ ⌈C₀⌉₊ ∧
          Real.distInt ((q : ℝ) * θ) ≤ (ε⁻¹) ^ ⌈C₀⌉₊ * ((N : ℝ) ^ j)⁻¹ := by
  intro N ε θ hN hε0 hε hsum
  have hinv2 : 2 < ε⁻¹ := (lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith)
  have hup : ε ^ (-C₀) ≤ (ε⁻¹) ^ ⌈C₀⌉₊ := by
    rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C₀)).trans_eq
      (Real.rpow_natCast _ _)
  rcases hweyl₀ hN hε0 hε hsum with hN_small | ⟨q, hq1, hq_le, hq_dist⟩
  · exact Or.inl (hN_small.trans hup)
  · refine Or.inr ⟨q, hq1, hq_le.trans hup, ?_⟩
    rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast] at hq_dist
    exact hq_dist.trans (mul_le_mul_of_nonneg_right hup (by positivity))

/-- Monotonicity of `x ^ n ≤ x ^ L` for `1 ≤ x` and `(n : ℝ) ≤ L`. -/
theorem real_pow_le_rpow_nat {x : ℝ} {n : ℕ} {L : ℝ} (hx : 1 ≤ x) (hn : (n : ℝ) ≤ L) :
    x ^ n ≤ x ^ L := by
  rw [← Real.rpow_natCast x n]
  exact Real.rpow_le_rpow_of_exponent_le hx hn

private lemma one_add_inv_four_mul_pow_lt_two (k : ℕ) (hk : 1 ≤ k) :
    (1 + 1 / (4 * (k : ℝ))) ^ k < 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : (1 + 1 / (4 * (k : ℝ))) ^ k ≤ (Real.exp (1 / (4 * (k : ℝ)))) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (4 * (k : ℝ)))]) k
  have h2 : (Real.exp (1 / (4 * (k : ℝ)))) ^ k = Real.exp (1 / 4 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hk_pos.ne']
  have hexp4 : Real.exp (1 / 4 : ℝ) < 2 := by
    have hlt : (Real.exp (1 / 4 : ℝ)) ^ 4 < (2 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
      linarith [Real.exp_one_lt_d9]
    by_contra! hge
    linarith [pow_le_pow_left₀ (by norm_num) hge 4]
  exact (h1.trans_eq h2).trans_lt hexp4

/-! ### 2. Prime Products, Coprimality, and Almost-Prime Uniform Averages -/

private lemma prime_dvd_finset_prod_exists {ι : Type*} {s : Finset ι}
    {f : ι → ℕ} {p : ℕ} (hp : p.Prime) (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd h hp.not_dvd_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha] at h
      rcases hp.dvd_mul.mp h with hpa | hps
      · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
      · obtain ⟨i, his, hpi⟩ := ih hps
        exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩

/-- Coprimality of `q` with a finite product when `q` is coprime to every factor. -/
theorem coprime_finset_prod_of_forall {ι : Type*} {s : Finset ι} {q : ℕ} {f : ι → ℕ}
    (h : ∀ i ∈ s, Nat.Coprime q (f i)) : Nat.Coprime q (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul_right
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma prime_piFinset_pow_inj {k j : ℕ} (hj : 1 ≤ j) {mcP : Fin k → Finset ℕ}
    (hpr : ∀ i, ∀ p ∈ mcP i, p.Prime)
    (hdisj : Pairwise (fun i₁ i₂ ↦ Disjoint (mcP i₁) (mcP i₂))) :
    Set.InjOn (fun p : Fin k → ℕ ↦ ∏ i, ((p i : ℤ) ^ j))
      (Fintype.piFinset mcP : Set (Fin k → ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hp₁_mem : ∀ i, p₁ i ∈ mcP i := Fintype.mem_piFinset.mp hp₁
  have hp₂_mem : ∀ i, p₂ i ∈ mcP i := Fintype.mem_piFinset.mp hp₂
  have hnat : ∏ i, p₁ i ^ j = ∏ i, p₂ i ^ j := by
    apply Int.ofNat.inj
    change ((∏ i, p₁ i ^ j : ℕ) : ℤ) = ((∏ i, p₂ i ^ j : ℕ) : ℤ)
    push_cast
    exact heq
  funext i
  have hpi : (p₁ i).Prime := hpr i (p₁ i) (hp₁_mem i)
  have hdvd : p₁ i ∣ ∏ r, p₂ r ^ j := by
    rw [← hnat]
    exact (dvd_pow_self _ (by omega : j ≠ 0)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  obtain ⟨r, _, hpr_r⟩ := prime_dvd_finset_prod_exists hpi hdvd
  have hdiv_r : p₁ i ∣ p₂ r := hpi.dvd_of_dvd_pow hpr_r
  have hpeq : p₁ i = p₂ r :=
    (Nat.dvd_prime_two_le (hpr r (p₂ r) (hp₂_mem r)) hpi.two_le).mp hdiv_r
  have hri : r = i := by
    by_contra hne
    have hdisj_ir := hdisj (Ne.symm hne)
    exact (Finset.disjoint_left.mp hdisj_ir) (hp₁_mem i) (hpeq ▸ hp₂_mem r)
  exact hri ▸ hpeq

private lemma prod_piFinset_sub_inj {k : ℕ} {I : Finset (Fin k)} {mcP : Fin k → Finset ℕ}
    (hpr : ∀ i, ∀ p ∈ mcP i, p.Prime)
    (hdisj : Pairwise (fun i₁ i₂ ↦ Disjoint (mcP i₁) (mcP i₂))) :
    Set.InjOn (fun p : ↥I → ℕ ↦ ∏ i : ↥I, p i)
      (Fintype.piFinset (fun i : ↥I ↦ mcP i.1) : Set (↥I → ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hp₁_mem : ∀ i : ↥I, p₁ i ∈ mcP i.1 := Fintype.mem_piFinset.mp hp₁
  have hp₂_mem : ∀ i : ↥I, p₂ i ∈ mcP i.1 := Fintype.mem_piFinset.mp hp₂
  funext i
  have hpi : (p₁ i).Prime := hpr i.1 (p₁ i) (hp₁_mem i)
  have hdvd : p₁ i ∣ ∏ r : ↥I, p₂ r := by
    dsimp only at heq
    rw [← heq]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨r, _, hdiv_r⟩ := prime_dvd_finset_prod_exists hpi hdvd
  have hpeq : p₁ i = p₂ r :=
    (Nat.dvd_prime_two_le (hpr r.1 (p₂ r) (hp₂_mem r)) hpi.two_le).mp hdiv_r
  have hri : r = i := by
    by_contra hne
    have hval_ne : i.1 ≠ r.1 := fun h ↦ hne (Subtype.ext h.symm)
    exact (Finset.disjoint_left.mp (hdisj hval_ne)) (hp₁_mem i) (hpeq ▸ hp₂_mem r)
  exact hri ▸ hpeq

/-- Rewriting a uniform exponential average over almost-prime powers as a tuple average over
`Fintype.piFinset mcP` when the prime sets `mcP i` are pairwise disjoint. -/
theorem unifAvg_almostPrimePow_eq {k j : ℕ} (hj : 1 ≤ j) {mcP : Fin k → Finset ℕ}
    (hpr : ∀ i, ∀ p ∈ mcP i, p.Prime)
    (hdisj : Pairwise (fun i₁ i₂ ↦ Disjoint (mcP i₁) (mcP i₂))) (θ : ℝ) :
    let S : Finset ℤ := (Fintype.piFinset mcP).image (fun p ↦ ∏ i, ((p i : ℤ) ^ j))
    unifAvg S (fun s ↦ CircleMethod.stdExp (θ * (s : ℝ))) =
      unifAvg (Fintype.piFinset mcP)
        (fun p ↦ CircleMethod.stdExp (θ * ∏ i, (p i : ℝ) ^ j)) := by
  intro S
  have hinj := prime_piFinset_pow_inj hj hpr hdisj
  rw [unifAvg_def, unifAvg_def, Finset.card_image_of_injOn hinj,
    Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h)]
  congr 1
  refine Finset.sum_congr rfl fun (p : Fin k → ℕ) _ ↦ ?_
  have hcast : ((∏ i : Fin k, ((p i : ℤ) ^ j) : ℤ) : ℝ) = ∏ i : Fin k, (p i : ℝ) ^ j := by
    push_cast; rfl
  rw [hcast]

/-! ### 3. Parameter Bounds for `Q` and Short-Interval Prime Density -/

/-- Lower bound `1.05 < k^k ∏ log M_i` for `k = 1, M_0 ≥ 3` or `k ≥ 2, M_i ≥ 2`. -/
theorem Q_gt_105 {k : ℕ} (hk : 1 ≤ k) (M : Fin k → ℕ)
    (hcase : (k = 1 ∧ 3 ≤ M ⟨0, by omega⟩) ∨ (2 ≤ k ∧ ∀ i, 2 ≤ M i)) :
    (105 / 100 : ℝ) < (k : ℝ) ^ k * ∏ i, Real.log (M i : ℝ) := by
  rcases hcase with ⟨hk1, hM3⟩ | ⟨hk2, hM2⟩
  · subst hk1
    have hexp_lt3 : Real.exp (105 / 100 : ℝ) < 3 := by
      have hexp05 : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
        have h1 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
        rw [Real.exp_neg] at h1
        have hinv := (inv_le_inv₀ (by positivity) (by norm_num)).mpr h1
        rw [inv_inv] at hinv
        exact hinv.trans_eq (by norm_num)
      rw [show (105 / 100 : ℝ) = 1 + 1 / 20 by norm_num, Real.exp_add]
      have hmul : Real.exp 1 * Real.exp (1 / 20 : ℝ) < 2.7182818286 * (20 / 19) := by
        calc Real.exp 1 * Real.exp (1 / 20 : ℝ)
            < 2.7182818286 * Real.exp (1 / 20 : ℝ) :=
              mul_lt_mul_of_pos_right Real.exp_one_lt_d9 (Real.exp_pos _)
          _ ≤ 2.7182818286 * (20 / 19) := mul_le_mul_of_nonneg_left hexp05 (by norm_num)
      linarith
    have hlog3 : (105 / 100 : ℝ) < Real.log (3 : ℝ) := by
      rw [← Real.log_exp (105 / 100 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt3
    rw [Fin.prod_univ_one, Nat.cast_one, one_pow, one_mul]
    exact hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hM3))
  · have hQ_eq : (k : ℝ) ^ k * ∏ i, Real.log (M i : ℝ) =
        ∏ i : Fin k, ((k : ℝ) * Real.log (M i : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfac : ∀ i : Fin k, (105 / 100 : ℝ) < (k : ℝ) * Real.log (M i : ℝ) := fun i ↦ by
      have hlogM : (0.6931471803 : ℝ) < Real.log (M i : ℝ) :=
        Real.log_two_gt_d9.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hM2 i))
      have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      nlinarith
    rw [hQ_eq]
    have hpow : (105 / 100 : ℝ) ^ k < ∏ i : Fin k, ((k : ℝ) * Real.log (M i : ℝ)) := by
      let i0 : Fin k := ⟨0, by omega⟩
      have hrest : (105 / 100 : ℝ) ^ (k - 1) ≤
          ∏ i ∈ Finset.univ.erase i0, ((k : ℝ) * Real.log (M i : ℝ)) := by
        have hcard : (Finset.univ.erase i0 : Finset (Fin k)).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        calc (105 / 100 : ℝ) ^ (k - 1)
            = ∏ _i ∈ Finset.univ.erase i0, (105 / 100 : ℝ) := by
              rw [Finset.prod_const, hcard]
          _ ≤ ∏ i ∈ Finset.univ.erase i0, ((k : ℝ) * Real.log (M i : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ (hfac i).le
      have hsplit : ∏ i : Fin k, ((k : ℝ) * Real.log (M i : ℝ)) =
          ((k : ℝ) * Real.log (M i0 : ℝ)) *
            ∏ i ∈ Finset.univ.erase i0, ((k : ℝ) * Real.log (M i : ℝ)) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)).symm
      have hpow_split : (105 / 100 : ℝ) ^ k =
          (105 / 100 : ℝ) * (105 / 100 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
      rw [hsplit, hpow_split]
      calc (105 / 100 : ℝ) * (105 / 100 : ℝ) ^ (k - 1)
          < ((k : ℝ) * Real.log (M i0 : ℝ)) * (105 / 100 : ℝ) ^ (k - 1) :=
            mul_lt_mul_of_pos_right (hfac i0) (by positivity)
        _ ≤ ((k : ℝ) * Real.log (M i0 : ℝ)) *
              ∏ i ∈ Finset.univ.erase i0, ((k : ℝ) * Real.log (M i : ℝ)) :=
            mul_le_mul_of_nonneg_left hrest (by positivity)
    have h105_pow : (105 / 100 : ℝ) ≤ (105 / 100 : ℝ) ^ k :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (by norm_num) hk)
    exact h105_pow.trans_lt hpow

private lemma pow_twenty_mul_ge_two_pow (t : ℕ) : (2 : ℝ) ^ t ≤ (105 / 100 : ℝ) ^ (20 * t) := by
  have h20 : (2 : ℝ) ≤ (105 / 100 : ℝ) ^ 20 := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 20) 20
    rw [show (1 : ℝ) + 1 / 20 = 105 / 100 by norm_num] at hb
    linarith
  rw [pow_mul]
  exact pow_le_pow_left₀ zero_le_two h20 t

private lemma card_filter_prime_Ico_ge {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hpnt : ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ C₂ * x / (Real.log x) ^ 2)
    {M : ℕ} {η : ℝ} (hM4 : 4 ≤ M) (hη0 : 0 < η) (hη : η ≤ 1 / 4)
    (hlog_cond : 64 * C₂ / η ≤ (Real.log (M : ℝ)) ^ 2)
    (hroot_cond : (128 / η) ^ 4 ≤ (M : ℝ)) :
    η * (M : ℝ) / (4 * Real.log (M : ℝ)) ≤
      (((Finset.Ico M ⌈(1 + η) * (M : ℝ)⌉₊).filter Nat.Prime).card : ℝ) := by
  set mcP := (Finset.Ico M ⌈(1 + η) * (M : ℝ)⌉₊).filter Nat.Prime
  set B_hi : ℕ := ⌈(1 + η) * (M : ℝ)⌉₊
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_lt_hi : M < B_hi := by
    have hlt : (M : ℝ) < (1 + η) * (M : ℝ) := by nlinarith
    exact_mod_cast hlt.trans_le (Nat.le_ceil _)
  set B : ℕ := B_hi - 1
  have hMB : M ≤ B := by omega
  have hB3 : 3 ≤ B := by omega
  have hB_lt : (B : ℝ) < (1 + η) * (M : ℝ) := Nat.lt_ceil.mp (by omega : B < B_hi)
  have hB_le_2M : (B : ℝ) ≤ 2 * (M : ℝ) := by nlinarith
  have hdiff_ge : η * (M : ℝ) ≤ (B : ℝ) - ((M - 1 : ℕ) : ℝ) := by
    have h1 : (1 + η) * (M : ℝ) ≤ (B_hi : ℝ) := Nat.le_ceil _
    have h2 : (B_hi : ℝ) = (B : ℝ) + 1 := by exact_mod_cast (by omega : B_hi = B + 1)
    have h3 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
    linarith
  have hIco_eq : Finset.Ico M B_hi = Finset.Icc M B := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have htheta_eq : Chebyshev.theta (B : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ) =
      ∑ p ∈ mcP, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      Nat.floor_natCast]
    have hsplit : (Finset.Icc 0 B).filter Nat.Prime =
        (Finset.Icc 0 (M - 1)).filter Nat.Prime ∪ (Finset.Icc M B).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨hp1, hp2⟩
        rcases le_or_gt M p with hMp | hMp
        · exact Or.inr ⟨⟨hMp, hp1.2⟩, hp2⟩
        · exact Or.inl ⟨⟨hp1.1, by omega⟩, hp2⟩
      · intro h
        rcases h with ⟨⟨h1, h2⟩, hp2⟩ | ⟨⟨h1, h2⟩, hp2⟩ <;> exact ⟨⟨by omega, by omega⟩, hp2⟩
    have hdisj : Disjoint ((Finset.Icc 0 (M - 1)).filter Nat.Prime)
        ((Finset.Icc M B).filter Nat.Prime) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    simp only [mcP, ← hIco_eq, B_hi]
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
  have hsum_ub : ∑ p ∈ mcP, Real.log (p : ℝ) ≤ (mcP.card : ℝ) * (2 * Real.log (M : ℝ)) := by
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hp_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hp_le_M2 : (p : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hp_le_B : (p : ℝ) ≤ (B : ℝ) := by
        change M ≤ p ∧ p < B_hi at hp_Ico
        exact_mod_cast (by omega : p ≤ B)
      have h2M_M2 : 2 * (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      exact hp_le_B.trans (hB_le_2M.trans h2M_M2)
    exact (Real.log_le_log hp_pos hp_le_M2).trans_eq (Real.log_pow _ 2)
  have hM_le_Mm1_sq : (M : ℝ) ≤ ((M - 1 : ℕ) : ℝ) ^ 2 := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    rw [hcast]
    nlinarith
  have hlog_Mm1 : Real.log (M : ℝ) / 2 ≤ Real.log ((M - 1 : ℕ) : ℝ) := by
    have h1 := Real.log_le_log hM_pos hM_le_Mm1_sq
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  have hlog_B : Real.log (M : ℝ) / 2 ≤ Real.log (B : ℝ) :=
    hlog_Mm1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < M - 1))
      (by exact_mod_cast (by omega : M - 1 ≤ B)))
  have hpsi_B_err :
      |Chebyshev.psi (B : ℝ) - (B : ℝ)| ≤ 8 * C₂ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
    have hpnt_B := hpnt (B : ℝ) (by exact_mod_cast hB3)
    have hsq : (Real.log (M : ℝ)) ^ 2 / 4 ≤ (Real.log (B : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlog_B 2
      linarith
    calc |Chebyshev.psi (B : ℝ) - (B : ℝ)|
        ≤ C₂ * (B : ℝ) / (Real.log (B : ℝ)) ^ 2 := hpnt_B
      _ ≤ C₂ * (2 * (M : ℝ)) / ((Real.log (M : ℝ)) ^ 2 / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hB_le_2M hC₂.le)
            (by positivity) hsq
      _ = 8 * C₂ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by ring
  have hpsi_M_err : |Chebyshev.psi ((M - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ)| ≤
      8 * C₂ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
    have hpnt_M := hpnt ((M - 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 3 ≤ M - 1))
    have hMm1_le : ((M - 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M - 1 ≤ 2 * M)
    have hsq : (Real.log (M : ℝ)) ^ 2 / 4 ≤ (Real.log ((M - 1 : ℕ) : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlog_Mm1 2
      linarith
    calc |Chebyshev.psi ((M - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ)|
        ≤ C₂ * ((M - 1 : ℕ) : ℝ) / (Real.log ((M - 1 : ℕ) : ℝ)) ^ 2 := hpnt_M
      _ ≤ C₂ * (2 * (M : ℝ)) / ((Real.log (M : ℝ)) ^ 2 / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hMm1_le hC₂.le)
            (by positivity) hsq
      _ = 8 * C₂ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by ring
  have hpnt_quarter : 16 * C₂ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 ≤ η * (M : ℝ) / 4 := by
    rw [div_le_div_iff₀ (pow_pos hlogM_pos 2) (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_right hlog_cond (mul_nonneg hη0.le hM_pos.le)
    have h2 : (64 * C₂ / η) * (η * (M : ℝ)) = 64 * C₂ * (M : ℝ) := by
      field_simp [hη0.ne']
    linarith
  have hdiff_psi_theta : Chebyshev.psi (B : ℝ) - Chebyshev.theta (B : ℝ) ≤ η * (M : ℝ) / 4 := by
    have h1 := Chebyshev.psi_sub_theta_le (x := (B : ℝ)) (by exact_mod_cast (by omega : 1 ≤ B))
    set u : ℝ := Real.sqrt (Real.sqrt (M : ℝ))
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu_sq : u ^ 2 = Real.sqrt (M : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hu4 : u ^ 4 = (M : ℝ) := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu_sq, Real.sq_sqrt hM_pos.le]
    have hu_ge : 128 / η ≤ u := by
      by_contra! hlt
      have hp4 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num : 4 ≠ 0)
      rw [hu4] at hp4
      linarith
    have hlogM_le_4u : Real.log (M : ℝ) ≤ 4 * u := by
      rw [← hu4, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hu_pos).trans (by linarith))
        (by norm_num)
    have hlogB_le_2M : Real.log (B : ℝ) ≤ 2 * Real.log (M : ℝ) := by
      have hB_le_M2 : (B : ℝ) ≤ (M : ℝ) ^ 2 := hB_le_2M.trans (by nlinarith)
      exact (Real.log_le_log (by positivity) hB_le_M2).trans_eq (Real.log_pow _ 2)
    have hsqrtB : Real.sqrt (B : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
      calc Real.sqrt (B : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) := Real.sqrt_le_sqrt hB_le_2M
        _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := Real.sqrt_mul zero_le_two _
        _ ≤ 2 * Real.sqrt (M : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
              (Real.sqrt_nonneg _)
    have h28 : 128 ≤ η * u := by
      have := mul_le_mul_of_nonneg_left hu_ge hη0.le
      rwa [mul_div_cancel₀ _ hη0.ne'] at this
    have hB_ge1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
    calc Chebyshev.psi (B : ℝ) - Chebyshev.theta (B : ℝ)
        ≤ 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) := h1
      _ ≤ 2 * (2 * Real.sqrt (M : ℝ)) * (2 * Real.log (M : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrtB zero_le_two) hlogB_le_2M
            (Real.log_nonneg hB_ge1) (by positivity)
      _ = 8 * u ^ 2 * Real.log (M : ℝ) := by rw [← hu_sq]; ring
      _ ≤ 8 * u ^ 2 * (4 * u) := mul_le_mul_of_nonneg_left hlogM_le_4u (by positivity)
      _ = (1 / 4 : ℝ) * 128 * u ^ 3 := by ring
      _ ≤ (1 / 4 : ℝ) * (η * u) * u ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h28 (by norm_num)) (by positivity)
      _ = η * (M : ℝ) / 4 := by rw [← hu4]; ring
  have htheta_lb : η * (M : ℝ) / 2 ≤
      Chebyshev.theta (B : ℝ) - Chebyshev.theta ((M - 1 : ℕ) : ℝ) := by
    have h1 := (abs_le.mp hpsi_B_err).1
    have h2 := (abs_le.mp hpsi_M_err).2
    have h3 := Chebyshev.theta_le_psi ((M - 1 : ℕ) : ℝ)
    have h4 : 2 * (8 * C₂ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2) =
        16 * C₂ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by ring
    linarith only [h1, h2, h3, h4, hdiff_ge, hpnt_quarter, hdiff_psi_theta]
  have hcomb : η * (M : ℝ) / 2 ≤ (mcP.card : ℝ) * (2 * Real.log (M : ℝ)) :=
    htheta_lb.trans (htheta_eq ▸ hsum_ub)
  rw [div_le_iff₀ (by positivity : 0 < 4 * Real.log (M : ℝ))]
  linarith

private lemma nat_le_pow_nineteen_tenths {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ≤ (19 / 10 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hstep : ((m + 1 : ℕ) : ℝ) ≤ (19 / 10 : ℝ) * (m : ℝ) := by push_cast; linarith
      calc ((m + 1 : ℕ) : ℝ) ≤ (19 / 10 : ℝ) * (m : ℝ) := hstep
        _ ≤ (19 / 10 : ℝ) * (19 / 10 : ℝ) ^ m := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (19 / 10 : ℝ) ^ (m + 1) := (pow_succ' _ _).symm

/-- For `k ≥ 2` and `M_i ≥ 2`, `Q := k^k ∏ log M_i` satisfies `1.05 < Q`, `k ≤ Q^2`, and
`k^k ≤ Q^3`. -/
theorem crit_k_ge_two_Q_bounds {k : ℕ} (hk : 2 ≤ k) (M : Fin k → ℕ) (hM2 : ∀ i, 2 ≤ M i) :
    let Q : ℝ := (k : ℝ) ^ k * ∏ i, Real.log (M i : ℝ)
    (105 / 100 : ℝ) < Q ∧ (k : ℝ) ≤ Q ^ 2 ∧ (k : ℝ) ^ k ≤ Q ^ 3 := by
  intro Q
  have hk_pos : 0 < k := by omega
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ_gt : (105 / 100 : ℝ) < Q := Q_gt_105 hk_pos M (Or.inr ⟨hk, hM2⟩)
  have hQ_gt1 : 1 < Q := by linarith only [hQ_gt]
  have hQ_pos : 0 < Q := by linarith only [hQ_gt1]
  have hk_pow_le_Q : ((k : ℝ) * (69 / 100 : ℝ)) ^ k ≤ Q := by
    have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have h1 : (69 / 100 : ℝ) ^ k ≤ ∏ i, Real.log (M i : ℝ) := by
      calc (69 / 100 : ℝ) ^ k = ∏ _i : Fin k, (69 / 100 : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i, Real.log (M i : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
            fun i _ ↦ hlog2.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hM2 i))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg k) k)
  have hk_le_Q2 : (k : ℝ) ≤ Q ^ 2 := by
    have h138 : (138 / 100 : ℝ) ^ k ≤ Q :=
      (pow_le_pow_left₀ (by norm_num) (by nlinarith) k).trans hk_pow_le_Q
    have hk_le_19 : (k : ℝ) ≤ (19 / 10 : ℝ) ^ k := nat_le_pow_nineteen_tenths hk
    have h19_le : (19 / 10 : ℝ) ^ k ≤ ((138 / 100 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    exact hk_le_19.trans (h19_le.trans (pow_le_pow_left₀ (by positivity) h138 2))
  have hk_pow_k_le_Q3 : (k : ℝ) ^ k ≤ Q ^ 3 := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have h1 : (1386 / 1000 : ℝ) ≤ 2 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hm0 : (2 : ℝ) ≤ (M ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hM2 ⟨0, by omega⟩
      have hm1 : (2 : ℝ) ≤ (M ⟨1, by omega⟩ : ℝ) := by exact_mod_cast hM2 ⟨1, by omega⟩
      have h2' : (1386 / 1000 : ℝ) ≤ 2 * Real.log (M ⟨0, by omega⟩ : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hm0) zero_le_two)
      have h3 : (1386 / 1000 : ℝ) ≤ 2 * Real.log (M ⟨1, by omega⟩ : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hm1) zero_le_two)
      have hQ2 : Q = (2 * Real.log (M ⟨0, by omega⟩ : ℝ)) *
          (2 * Real.log (M ⟨1, by omega⟩ : ℝ)) := by
        dsimp [Q]; rw [Fin.prod_univ_two]; ring
      have hQ_ge : (192 / 100 : ℝ) ≤ Q := by nlinarith
      have hQ3_ge : (192 / 100 : ℝ) ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ (by norm_num) hQ_ge 3
      norm_num at hQ3_ge ⊢
      linarith
    · have h1 : (k : ℝ) ^ k ≤ (2 : ℝ) ^ k * Q := by
        have hdiv : (k : ℝ) ^ k = (2 : ℝ) ^ k * ((k : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by
          rw [← mul_pow, ← mul_pow]; ring
        have hlog : (1 / 2 : ℝ) ^ k ≤ ∏ i, Real.log (M i : ℝ) := by
          calc (1 / 2 : ℝ) ^ k = ∏ _i : Fin k, (1 / 2 : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ i, Real.log (M i : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
                fun i _ ↦ (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
                  (Real.log_le_log zero_lt_two (by exact_mod_cast hM2 i))
        rw [hdiv]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity))
          (by positivity)
      have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have h3_le : (2 : ℝ) ^ k ≤ ((k : ℝ) * (69 / 100 : ℝ)) ^ k :=
        pow_le_pow_left₀ zero_le_two (by linarith) k
      have h2pow_le : (2 : ℝ) ^ k ≤ Q ^ 2 := (h3_le.trans hk_pow_le_Q).trans (by
        simpa using pow_le_pow_right₀ hQ_gt1.le (by norm_num : 1 ≤ 2))
      exact (h1.trans (mul_le_mul_of_nonneg_right h2pow_le hQ_pos.le)).trans_eq (by ring)
  exact ⟨hQ_gt, hk_le_Q2, hk_pow_k_le_Q3⟩

/-- Prime count lower bound in `[M_i, (1 + η_i) M_i)` for `k ≥ 2` when `M_i > Q^{L₂}`. -/
theorem crit_k_ge_two_prime_density {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hpnt : ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ C₂ * x / (Real.log x) ^ 2)
    {k L₂ : ℕ} (hk : 2 ≤ k) (hL₂ : max (20 * (Nat.ceil (1024 * C₂) + 4100)) 10 ≤ L₂)
    (M : Fin k → ℕ) (η : Fin k → ℝ)
    (hη : ∀ i, 1 / (8 * (k : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (k : ℝ)))
    (hM2 : ∀ i, 2 ≤ M i)
    (hQ_lt : ∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ (L₂ : ℝ) < (M i : ℝ)) :
    ∀ i, η i * (M i : ℝ) / (4 * Real.log (M i : ℝ)) ≤
      (((Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime).card : ℝ) := by
  set N₀ : ℕ := Nat.ceil (1024 * C₂) + 4100
  set Q : ℝ := (k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)
  obtain ⟨hQ_gt, hk_le_Q2, hk_pow_k_le_Q3⟩ := crit_k_ge_two_Q_bounds hk M hM2
  have hQ_gt1 : 1 < Q := by linarith only [hQ_gt]
  have hQ_pos : 0 < Q := by linarith only [hQ_gt1]
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  intro i
  have h2M : (2 : ℝ) ^ N₀ < (M i : ℝ) := by
    have h1 : (105 / 100 : ℝ) ^ (20 * N₀) ≤ Q ^ (L₂ : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) hQ_gt.le _).trans
        (real_pow_le_rpow_nat hQ_gt1.le (by exact_mod_cast le_trans (le_max_left _ _) hL₂))
    exact ((pow_twenty_mul_ge_two_pow N₀).trans h1).trans_lt (hQ_lt i)
  have hMi_ge : N₀ ≤ M i := by
    have h3 : (N₀ : ℝ) < (2 : ℝ) ^ N₀ := by
      exact_mod_cast (Nat.lt_two_pow_self : N₀ < 2 ^ N₀)
    exact_mod_cast (h3.trans h2M).le
  have hMi4 : 4 ≤ M i := by dsimp [N₀] at hMi_ge; omega
  have hηi_lo := (hη i).1
  have hηi_hi := (hη i).2
  have hηi_pos : 0 < η i := lt_of_lt_of_le (by positivity) hηi_lo
  have hηi_le4 : η i ≤ 1 / 4 := hηi_hi.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk_ge2])
  have hlog2 : (N₀ : ℝ) * (1 / 2 : ℝ) ≤ Real.log (M i : ℝ) := by
    have hlog_pow := Real.log_le_log (by positivity) h2M.le
    rw [Real.log_pow] at hlog_pow
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hN₀_gt : 1024 * C₂ + 2 ≤ (N₀ : ℝ) := by
    dsimp [N₀]; have := Nat.le_ceil (1024 * C₂); push_cast; linarith
  have hM_gt_k : (k : ℝ) ≤ Real.log (M i : ℝ) := by
    have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ_gt1
    have hlogM_Q : (L₂ : ℝ) * Real.log Q ≤ Real.log (M i : ℝ) := by
      have hlt := Real.log_lt_log (by positivity) (hQ_lt i)
      rw [Real.log_rpow hQ_pos] at hlt
      exact hlt.le
    have hL2_6 : (6 : ℝ) ≤ (L₂ : ℝ) := by
      have : 10 ≤ L₂ := le_trans (le_max_right _ _) hL₂
      exact_mod_cast (by omega : 6 ≤ L₂)
    have hlogQ_k : (k : ℝ) ≤ 6 * Real.log Q := by
      have h1 := Real.log_le_log (by positivity : 0 < (k : ℝ) ^ k) hk_pow_k_le_Q3
      rw [Real.log_pow, Real.log_pow] at h1
      norm_num at h1
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
        (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
          (Real.log_le_log zero_lt_two hk_ge2)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hlog_cond : 64 * C₂ / η i ≤ (Real.log (M i : ℝ)) ^ 2 := by
    have h64 : 64 * C₂ / η i ≤ 512 * C₂ * (k : ℝ) := by
      rw [div_le_iff₀ hηi_pos]
      have := mul_le_mul_of_nonneg_left hηi_lo (by positivity : 0 ≤ 512 * C₂ * (k : ℝ))
      have heq : 512 * C₂ * (k : ℝ) * (1 / (8 * (k : ℝ))) = 64 * C₂ := by
        field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
      linarith
    have h512 : 512 * C₂ ≤ Real.log (M i : ℝ) := by linarith
    nlinarith
  have hroot_cond : (128 / η i) ^ 4 ≤ (M i : ℝ) := by
    have h128 : 128 / η i ≤ 1024 * (k : ℝ) := by
      rw [div_le_iff₀ hηi_pos]
      have := mul_le_mul_of_nonneg_left hηi_lo (by positivity : 0 ≤ 1024 * (k : ℝ))
      have heq : 1024 * (k : ℝ) * (1 / (8 * (k : ℝ))) = 128 := by
        field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
      linarith
    have hpow4 : (128 / η i) ^ 4 ≤ (1024 : ℝ) ^ 4 * (k : ℝ) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) h128 4).trans_eq (mul_pow _ _ _)
    have h800 : (1024 : ℝ) ^ 4 ≤ Q ^ 800 := by
      rw [show (1024 : ℝ) ^ 4 = (2 : ℝ) ^ 40 by norm_num]
      exact (pow_twenty_mul_ge_two_pow 40).trans (pow_le_pow_left₀ (by norm_num) hQ_gt.le _)
    have hk4 : (k : ℝ) ^ 4 ≤ Q ^ 8 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_Q2 4).trans_eq (by ring)
    have h808 : (1024 : ℝ) ^ 4 * (k : ℝ) ^ 4 ≤ Q ^ 808 :=
      (mul_le_mul h800 hk4 (by positivity) (by positivity)).trans_eq (by ring)
    have hL808 : 808 ≤ L₂ := by
      have : 20 * N₀ ≤ L₂ := le_trans (le_max_left _ _) hL₂
      dsimp [N₀] at this; omega
    exact (hpow4.trans h808).trans
      ((real_pow_le_rpow_nat hQ_gt1.le (by exact_mod_cast hL808)).trans (hQ_lt i).le)
  exact card_filter_prime_Ico_ge hC₂ hpnt hMi4 hηi_pos hηi_le4 hlog_cond hroot_cond

/-! ### 4. The `k = 1` Case (`M_0 ≥ 3`) -/

/-- Critical Diophantine estimate in the case `k = 1` with `M_0 ≥ 3`. -/
theorem crit_k_one_large (j : ℕ) (hj : 1 ≤ j) {C₂ C_W2 : ℝ} (hC₂ : 0 < C₂)
    (hpnt : ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ C₂ * x / (Real.log x) ^ 2)
    (hweyl2 : ∀ {X δ η θ : ℝ}, 2 ≤ X → 0 < δ → δ < 1 / 2 → 0 < η → η < 1 / 2 →
      δ * η * X / Real.log X ≤
        ‖∑ p ∈ (Finset.Ico ⌈X⌉₊ ⌈(1 + η) * X⌉₊).filter Nat.Prime,
          CircleMethod.stdExp ((p : ℝ) ^ j * θ)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (η * δ) ^ (-C_W2) ∧
        Real.distInt (θ * (q : ℝ)) ≤ (η * δ) ^ (-C_W2) * (X ^ j)⁻¹) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ j ≤ L₁ ∧ ∀ (M : Fin 1 → ℕ) (η : Fin 1 → ℝ),
      (∀ i, 1 / (8 * (1 : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (1 : ℝ))) →
      3 ≤ M ⟨0, by omega⟩ →
      ((1 : ℝ) ^ 1 * ∏ i, Real.log (M i : ℝ)) ^ (L₁ : ℝ) < (M ⟨0, by omega⟩ : ℝ) →
      let mcP : Fin 1 → Finset ℕ := fun i ↦
        (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime
      let S : Finset ℤ :=
        (Fintype.piFinset mcP).image (fun p ↦ ∏ i, ((p i : ℤ) ^ j))
      IsDiophantine (L₁ : ℝ) (1 : ℝ) ((∏ i, (M i : ℝ)) ^ j) S := by
  let B_W2 : ℕ := ⌈C_W2⌉₊
  let N₀ : ℕ := Nat.ceil (1024 * C₂) + 4100
  let L₁ : ℕ := max j (max (20 * N₀) (6 * B_W2 + 1))
  refine ⟨L₁, by omega, le_max_left _ _, fun M η hη hM3 hQ_lt ↦ ?_⟩
  intro mcP S
  set M₀ : ℕ := M 0
  set η₀ : ℝ := η 0
  have hη_lo : (1 / 8 : ℝ) ≤ η₀ := by simpa [η₀] using (hη 0).1
  have hη_hi : η₀ ≤ 1 / 4 := by simpa [η₀] using (hη 0).2
  have hQ_gt : (105 / 100 : ℝ) < (1 : ℝ) ^ 1 * ∏ i, Real.log (M i : ℝ) := by
    simpa using Q_gt_105 le_rfl M (Or.inl ⟨rfl, hM3⟩)
  have hQ_eq : (1 : ℝ) ^ 1 * ∏ i, Real.log (M i : ℝ) = Real.log (M₀ : ℝ) := by
    simp [M₀]
  have hM₀_gt_105 : (105 / 100 : ℝ) ^ (20 * N₀) < (M₀ : ℝ) := by
    have h1 : (105 / 100 : ℝ) ^ (20 * N₀) ≤ (Real.log (M₀ : ℝ)) ^ (20 * N₀) :=
      pow_le_pow_left₀ (by norm_num) (hQ_eq ▸ hQ_gt).le _
    have h2 : (Real.log (M₀ : ℝ)) ^ (20 * N₀) ≤ (Real.log (M₀ : ℝ)) ^ (L₁ : ℝ) :=
      real_pow_le_rpow_nat (by linarith only [hQ_eq ▸ hQ_gt])
        (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
    exact (h1.trans h2).trans_lt (hQ_eq ▸ hQ_lt)
  have hM₀_gt_2N₀ : (2 : ℝ) ^ N₀ < (M₀ : ℝ) :=
    (pow_twenty_mul_ge_two_pow N₀).trans_lt hM₀_gt_105
  have hM₀_ge_N₀ : N₀ ≤ M₀ := by
    have h1 : (N₀ : ℝ) < (2 : ℝ) ^ N₀ := by
      exact_mod_cast (Nat.lt_two_pow_self : N₀ < 2 ^ N₀)
    exact_mod_cast (h1.trans hM₀_gt_2N₀).le
  have hM₀_ge4 : 4 ≤ M₀ := by dsimp [N₀] at hM₀_ge_N₀; omega
  have hlog_M₀ : 64 * C₂ / η₀ ≤ (Real.log (M₀ : ℝ)) ^ 2 := by
    have hlog_ge_one : (1 : ℝ) ≤ Real.log (M₀ : ℝ) := by linarith only [hQ_eq ▸ hQ_gt]
    have h64 : 64 * C₂ / η₀ ≤ 512 * C₂ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hlog2 : (N₀ : ℝ) * (1 / 2 : ℝ) ≤ Real.log (M₀ : ℝ) := by
      have h2N : (2 : ℝ) ^ N₀ ≤ (M₀ : ℝ) := hM₀_gt_2N₀.le
      have h3 := Real.log_le_log (by positivity) h2N
      rw [Real.log_pow] at h3
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
    have hN₀_512 : 1024 * C₂ + 2 ≤ (N₀ : ℝ) := by
      dsimp [N₀]
      have hc := Nat.le_ceil (1024 * C₂)
      push_cast; linarith
    have hlin : 512 * C₂ ≤ Real.log (M₀ : ℝ) := by linarith
    nlinarith
  have hroot_M₀ : (128 / η₀) ^ 4 ≤ (M₀ : ℝ) := by
    have h128 : 128 / η₀ ≤ 1024 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : (128 / η₀) ^ 4 ≤ (1024 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h128 4
    have hN4 : (1024 : ℝ) ^ 4 ≤ (2 : ℝ) ^ N₀ := by
      have h210 : (1024 : ℝ) ^ 4 = (2 : ℝ) ^ 40 := by norm_num
      rw [h210]
      exact pow_le_pow_right₀ one_le_two (by dsimp [N₀]; omega)
    exact (h4.trans hN4).trans hM₀_gt_2N₀.le
  have hmcP_card :
      η₀ * (M₀ : ℝ) / (4 * Real.log (M₀ : ℝ)) ≤ ((mcP 0).card : ℝ) :=
    card_filter_prime_Ico_ge hC₂ hpnt hM₀_ge4 (by linarith) hη_hi hlog_M₀ hroot_M₀
  have hmcP_ne : (mcP 0).Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    have hpos : 0 < η₀ * (M₀ : ℝ) / (4 * Real.log (M₀ : ℝ)) :=
      div_pos (mul_pos (by linarith) (by positivity))
        (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < M₀))))
    exact hpos.trans_le hmcP_card
  rw [isDiophantine_iff]
  intro δ hδ0 hδ θ havg
  have hpr : ∀ i, ∀ p ∈ mcP i, p.Prime := fun i p hp ↦ (Finset.mem_filter.mp hp).2
  have hdisj : Pairwise (fun i₁ i₂ : Fin 1 ↦ Disjoint (mcP i₁) (mcP i₂)) :=
    fun i₁ i₂ hne ↦ absurd (Fin.ext (by omega)) hne
  have havg_eq := unifAvg_almostPrimePow_eq hj hpr hdisj θ
  dsimp [S] at havg_eq
  rw [havg_eq, unifAvg_def, norm_mul, norm_inv, Complex.norm_natCast] at havg
  have hsum_mcP :
      ∑ p ∈ Fintype.piFinset mcP, CircleMethod.stdExp (θ * ∏ i, (p i : ℝ) ^ j) =
        ∑ p ∈ mcP 0, CircleMethod.stdExp ((p : ℝ) ^ j * θ) := by
    refine Finset.sum_bij (fun p _ ↦ p 0)
      (fun p hp ↦ Fintype.mem_piFinset.mp hp 0)
      (fun p₁ _ p₂ _ heq ↦ funext fun i ↦ by fin_cases i; exact heq)
      (fun n hn ↦ ⟨fun _ ↦ n, Fintype.mem_piFinset.mpr fun i ↦ by fin_cases i; exact hn, rfl⟩)
      (fun p _ ↦ by rw [Fin.prod_univ_one, mul_comm θ])
  have hcard_pi : (Fintype.piFinset mcP).card = (mcP 0).card := by
    rw [Fintype.card_piFinset, Fin.prod_univ_one]
  rw [hcard_pi, hsum_mcP, ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr hmcP_ne.card_pos)] at havg
  have hweyl_in : (δ / 4) * η₀ * (M₀ : ℝ) / Real.log (M₀ : ℝ) ≤
      ‖∑ p ∈ (Finset.Ico ⌈(M₀ : ℝ)⌉₊ ⌈(1 + η₀) * (M₀ : ℝ)⌉₊).filter Nat.Prime,
        CircleMethod.stdExp ((p : ℝ) ^ j * θ)‖ := by
    rw [Nat.ceil_natCast]
    have h1 : (δ / 4) * η₀ * (M₀ : ℝ) / Real.log (M₀ : ℝ) =
        δ * (η₀ * (M₀ : ℝ) / (4 * Real.log (M₀ : ℝ))) := by ring
    exact h1.trans_le ((mul_le_mul_of_nonneg_left hmcP_card hδ0.le).trans havg)
  obtain ⟨q, hq1, hq_le, hq_dist⟩ :=
    hweyl2 (by exact_mod_cast (by omega : 2 ≤ M₀)) (by positivity) (by linarith)
      (by linarith) (by linarith) hweyl_in
  have hinv_le : (η₀ * (δ / 4)) ^ (-C_W2) ≤ ((1 : ℝ) / δ) ^ (L₁ : ℝ) := by
    have hpos : 0 < η₀ * (δ / 4) := by positivity
    rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, one_div]
    have h2 : (2 : ℝ) < δ⁻¹ := (lt_inv_comm₀ zero_lt_two hδ0).mpr (by linarith)
    have hinv_base : (η₀ * (δ / 4))⁻¹ ≤ (δ⁻¹) ^ 6 := by
      have h32 : (32 : ℝ) ≤ (δ⁻¹) ^ 5 :=
        (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ zero_le_two h2.le 5)
      have h1 : (η₀ * (δ / 4))⁻¹ ≤ 32 * δ⁻¹ := by
        rw [← one_div, div_le_iff₀ hpos]
        calc (1 : ℝ) = 8 * (1 / 8) := by norm_num
          _ ≤ 8 * η₀ := by linarith
          _ = 32 * δ⁻¹ * (η₀ * (δ / 4)) := by field_simp [hδ0.ne']; ring
      exact h1.trans ((mul_le_mul_of_nonneg_right h32 (inv_nonneg.mpr hδ0.le)).trans_eq
        (by ring))
    have hge1 : 1 ≤ (η₀ * (δ / 4))⁻¹ := by
      rw [← one_div, one_le_div hpos]; nlinarith
    have h1 : ((η₀ * (δ / 4))⁻¹) ^ C_W2 ≤ ((δ⁻¹) ^ 6) ^ B_W2 :=
      ((Real.rpow_le_rpow_of_exponent_le hge1 (Nat.le_ceil C_W2)).trans_eq
        (Real.rpow_natCast _ B_W2)).trans (pow_le_pow_left₀ (by positivity) hinv_base B_W2)
    have h2' : ((δ⁻¹) ^ 6) ^ B_W2 ≤ (δ⁻¹) ^ (L₁ : ℝ) := by
      rw [← pow_mul]
      exact real_pow_le_rpow_nat (by linarith only [h2])
        (by exact_mod_cast (le_trans (by omega : 6 * B_W2 ≤ 6 * B_W2 + 1)
          (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact h1.trans h2'
  refine ⟨q, hq1, hq_le.trans hinv_le, ?_⟩
  rw [Fin.prod_univ_one, mul_comm (q : ℝ) θ]
  refine hq_dist.trans ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hinv_le (by positivity)

/-! ### 5. Descending Sort, Even/Odd Splitting, and Tail Pigeonhole Reduction -/

/-- Sorting `M` in descending order when the intervals `[M_i, (1 + η_i) M_i)` are pairwise
disjoint produces a strictly decreasing sequence. -/
theorem strictAnti_sortDesc_of_disjoint_Ico {k : ℕ} (M : Fin k → ℕ) (η : Fin k → ℝ)
    (hM2 : ∀ i, 2 ≤ M i) (hη : ∀ i, 0 < η i)
    (hdisj : Pairwise (fun i₁ i₂ ↦
      Disjoint (Set.Ico (M i₁ : ℝ) ((1 + η i₁) * (M i₁ : ℝ)))
        (Set.Ico (M i₂ : ℝ) ((1 + η i₂) * (M i₂ : ℝ))))) :
    ∃ σ : Equiv.Perm (Fin k),
      StrictAnti (M ∘ σ) ∧
      (∀ {i₁ i₂ : Fin k}, i₁ < i₂ →
        (1 + η (σ i₂)) * (M (σ i₂) : ℝ) ≤ (M (σ i₁) : ℝ)) := by
  let σ : Equiv.Perm (Fin k) := Tuple.sortDesc M
  have hM_inj : Function.Injective M := by
    intro i₁ i₂ heq
    by_contra hne
    have hM1_pos : (0 : ℝ) < M i₁ := by exact_mod_cast (by have := hM2 i₁; omega : 0 < M i₁)
    have hmem1 : (M i₁ : ℝ) ∈ Set.Ico (M i₁ : ℝ) ((1 + η i₁) * (M i₁ : ℝ)) :=
      ⟨le_rfl, by nlinarith [hη i₁]⟩
    have hmem2 : (M i₁ : ℝ) ∈ Set.Ico (M i₂ : ℝ) ((1 + η i₂) * (M i₂ : ℝ)) := by
      rw [← heq]
      exact ⟨le_rfl, by nlinarith [hη i₂]⟩
    exact Set.disjoint_left.mp (hdisj hne) hmem1 hmem2
  have hanti : StrictAnti (M ∘ σ) :=
    (Tuple.antitone_sortDesc M).strictAnti_of_injective (hM_inj.comp σ.injective)
  refine ⟨σ, hanti, fun {i₁ i₂} hij ↦ ?_⟩
  by_contra! hlt
  have hM_lt : (M (σ i₂) : ℝ) < (M (σ i₁) : ℝ) := by exact_mod_cast hanti hij
  have hM1_pos : (0 : ℝ) < M (σ i₁) := by
    exact_mod_cast (by have := hM2 (σ i₁); omega : 0 < M (σ i₁))
  have hmem1 : (M (σ i₁) : ℝ) ∈ Set.Ico (M (σ i₁) : ℝ) ((1 + η (σ i₁)) * (M (σ i₁) : ℝ)) :=
    ⟨le_rfl, by nlinarith [hη (σ i₁)]⟩
  have hmem2 : (M (σ i₁) : ℝ) ∈ Set.Ico (M (σ i₂) : ℝ) ((1 + η (σ i₂)) * (M (σ i₂) : ℝ)) :=
    ⟨hM_lt.le, hlt⟩
  exact Set.disjoint_left.mp (hdisj (σ.injective.ne hij.ne)) hmem1 hmem2

/-- Even/odd partition properties for an antitone tuple `M : Fin k → ℕ` (`k ≥ 2`) with pairwise
disjoint prime intervals `[M_i, (1 + η_i) M_i)`. -/
theorem even_odd_split_props {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (M : Fin k → ℕ) (η : Fin k → ℝ) (hM2 : ∀ i, 2 ≤ M i) (hM_anti : Antitone M)
    (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / (4 * (k : ℝ)))
    (hdisj : Pairwise (fun i₁ i₂ ↦
      Disjoint (Set.Ico (M i₁ : ℝ) ((1 + η i₁) * (M i₁ : ℝ)))
        (Set.Ico (M i₂ : ℝ) ((1 + η i₂) * (M i₂ : ℝ)))))
    (hne : ∀ i, ((Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime).Nonempty) :
    let mcP : Fin k → Finset ℕ := fun i ↦
      (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime
    let I_even : Finset (Fin k) := Finset.univ.filter (fun i ↦ i.val % 2 = 1)
    let I_odd : Finset (Fin k) := Finset.univ.filter (fun i ↦ i.val % 2 = 0)
    let N₁ : ℕ := 2 * ∏ i ∈ I_even, M i
    let N₂ : ℕ := 2 * ∏ i ∈ I_odd, M i
    let S₁ : Finset ℕ :=
      (Fintype.piFinset (fun i : ↥I_even ↦ mcP i.1)).image (fun p ↦ ∏ i : ↥I_even, p i)
    let S₂ : Finset ℕ :=
      (Fintype.piFinset (fun i : ↥I_odd ↦ mcP i.1)).image (fun p ↦ ∏ i : ↥I_odd, p i)
    let S : Finset ℤ := (Fintype.piFinset mcP).image (fun p ↦ ∏ i, ((p i : ℤ) ^ j))
    1 ≤ N₁ ∧ 1 ≤ N₂ ∧ N₁ ≤ N₂ ∧
      M ⟨1, hk⟩ < N₁ ∧
      ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), M i ≤ N₁ ^ 2 ∧
      N₁ * N₂ = 4 * ∏ i, M i ∧
      S₁.Nonempty ∧ S₂.Nonempty ∧
      S₁ ⊆ intervalIcc N₁ ∧ S₂ ⊆ intervalIcc N₂ ∧
      S₁.card = ∏ i ∈ I_even, (mcP i).card ∧
      S₂.card = ∏ i ∈ I_odd, (mcP i).card ∧
      S₁.card * S₂.card = ∏ i, (mcP i).card ∧
      (∀ θ : ℝ, unifAvg S (fun s ↦ CircleMethod.stdExp (θ * (s : ℝ))) =
        unifAvg (S₁ ×ˢ S₂) (fun s ↦ CircleMethod.stdExp (θ * (s.1 : ℝ) ^ j * (s.2 : ℝ) ^ j))) :=
    by
  intro mcP I_even I_odd N₁ N₂ S₁ S₂ S
  have : NeZero k := ⟨by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hpr : ∀ i, ∀ p ∈ mcP i, p.Prime := fun i p hp ↦ (Finset.mem_filter.mp hp).2
  have hdisj_mcP : Pairwise (fun i₁ i₂ ↦ Disjoint (mcP i₁) (mcP i₂)) := by
    intro i₁ i₂ hne12
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
    have hp_ico1 : (p : ℝ) ∈ Set.Ico (M i₁ : ℝ) ((1 + η i₁) * (M i₁ : ℝ)) :=
      ⟨by exact_mod_cast h1.1, Nat.lt_ceil.mp h1.2⟩
    have hp_ico2 : (p : ℝ) ∈ Set.Ico (M i₂ : ℝ) ((1 + η i₂) * (M i₂ : ℝ)) :=
      ⟨by exact_mod_cast h2.1, Nat.lt_ceil.mp h2.2⟩
    exact Set.disjoint_left.mp (hdisj hne12) hp_ico1 hp_ico2
  have hM1 : ∀ i, 1 ≤ M i := fun i ↦ by have := hM2 i; omega
  have hN₁_pos : 1 ≤ N₁ := by
    dsimp [N₁]
    have : 1 ≤ ∏ i ∈ I_even, M i := Finset.one_le_prod fun i _ ↦ hM1 i
    omega
  have hN₂_pos : 1 ≤ N₂ := by
    dsimp [N₂]
    have : 1 ≤ ∏ i ∈ I_odd, M i := Finset.one_le_prod fun i _ ↦ hM1 i
    omega
  have hpart_disj : Disjoint I_even I_odd := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [I_even, I_odd, Finset.mem_filter] at h1 h2
    omega
  have hpart_union : I_even ∪ I_odd = Finset.univ := by
    ext i
    simp only [I_even, I_odd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hN₁_le_N₂ : N₁ ≤ N₂ := by
    let g : Fin k → Fin k := fun i ↦ ⟨i.val - 1, by omega⟩
    have hg_maps : ∀ i ∈ I_even, g i ∈ I_odd := fun i hi ↦ by
      have hi1 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g]; omega⟩
    have hg_inj : Set.InjOn g (I_even : Set (Fin k)) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    have hg_le : ∀ i ∈ I_even, M i ≤ M (g i) := fun i hi ↦ by
      have hi1 := (Finset.mem_filter.mp hi).2
      exact hM_anti (show g i ≤ i from Fin.le_def.mpr (by dsimp [g]; omega))
    have hprod_le : ∏ i ∈ I_even, M i ≤ ∏ i ∈ I_odd, M i := by
      calc ∏ i ∈ I_even, M i
          ≤ ∏ i ∈ I_even, M (g i) := Finset.prod_le_prod hg_le
        _ = ∏ r ∈ I_even.image g, M r := (Finset.prod_image hg_inj).symm
        _ ≤ ∏ r ∈ I_odd, M r :=
            Finset.prod_le_prod_of_subset_of_one_le
              (Finset.image_subset_iff.mpr hg_maps) (fun r _ _ ↦ hM1 r)
    dsimp [N₁, N₂]; omega
  have h1_mem_even : (⟨1, hk⟩ : Fin k) ∈ I_even :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hM1_lt_N₁ : M ⟨1, hk⟩ < N₁ := by
    have hle : M ⟨1, hk⟩ ≤ ∏ i ∈ I_even, M i :=
      Finset.single_le_prod (fun i _ ↦ hM1 i) h1_mem_even
    have hpos : 0 < ∏ i ∈ I_even, M i := Finset.prod_pos fun i _ ↦ hM1 i
    dsimp [N₁]; omega
  have htail_sq : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), M i ≤ N₁ ^ 2 := by
    change ∏ i ∈ Finset.univ.erase (0 : Fin k), M i ≤ N₁ ^ 2
    have h0_nmem_even : (0 : Fin k) ∉ I_even := by
      simp [I_even]
    have herase_eq : Finset.univ.erase (0 : Fin k) = I_even ∪ I_odd.erase 0 := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        I_even, I_odd, Finset.mem_filter, true_and]
      constructor
      · intro hne
        have hval : i.val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        by_cases h1 : i.val % 2 = 1
        · exact Or.inl h1
        · exact Or.inr ⟨hne, by omega⟩
      · rintro (h1 | ⟨hne, _⟩)
        · intro heq; rw [heq] at h1; simp at h1
        · exact hne
    have hdisj_er : Disjoint I_even (I_odd.erase 0) :=
      hpart_disj.mono_right (Finset.erase_subset 0 I_odd)
    let g : Fin k → Fin k := fun i ↦ ⟨i.val - 1, by omega⟩
    have hg_maps : ∀ i ∈ I_odd.erase 0, g i ∈ I_even := fun i hi ↦ by
      obtain ⟨hne0, hi_odd⟩ := Finset.mem_erase.mp hi
      have hi0 := (Finset.mem_filter.mp hi_odd).2
      have hval : i.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g]; omega⟩
    have hg_inj : Set.InjOn g (I_odd.erase 0 : Set (Fin k)) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have hne1 : i₁.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
      have hne2 : i₂.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    have hg_le : ∀ i ∈ I_odd.erase 0, M i ≤ M (g i) := fun i hi ↦ by
      have hne0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      exact hM_anti (show g i ≤ i from Fin.le_def.mpr (by dsimp [g]; omega))
    have hodd_le : ∏ i ∈ I_odd.erase 0, M i ≤ ∏ i ∈ I_even, M i := by
      calc ∏ i ∈ I_odd.erase 0, M i
          ≤ ∏ i ∈ I_odd.erase 0, M (g i) := Finset.prod_le_prod hg_le
        _ = ∏ r ∈ (I_odd.erase 0).image g, M r := (Finset.prod_image hg_inj).symm
        _ ≤ ∏ r ∈ I_even, M r :=
            Finset.prod_le_prod_of_subset_of_one_le
              (Finset.image_subset_iff.mpr hg_maps) (fun r _ _ ↦ hM1 r)
    have hprod_eq : ∏ i ∈ Finset.univ.erase (0 : Fin k), M i =
        (∏ i ∈ I_even, M i) * ∏ i ∈ I_odd.erase 0, M i := by
      rw [herase_eq, Finset.prod_union hdisj_er]
    have hsq1 : (∏ i ∈ I_even, M i) * ∏ i ∈ I_odd.erase 0, M i ≤ (∏ i ∈ I_even, M i) ^ 2 := by
      calc (∏ i ∈ I_even, M i) * ∏ i ∈ I_odd.erase 0, M i
          ≤ (∏ i ∈ I_even, M i) * ∏ i ∈ I_even, M i := Nat.mul_le_mul_left _ hodd_le
        _ = (∏ i ∈ I_even, M i) ^ 2 := (sq _).symm
    have hsq2 : (∏ i ∈ I_even, M i) ^ 2 ≤ N₁ ^ 2 := by
      dsimp [N₁]; nlinarith
    exact (hprod_eq ▸ hsq1).trans hsq2
  have hN₁₂_eq : N₁ * N₂ = 4 * ∏ i, M i := by
    have hprod_all : (∏ i ∈ I_even, M i) * ∏ i ∈ I_odd, M i = ∏ i, M i := by
      rw [← Finset.prod_union hpart_disj, hpart_union]
    dsimp [N₁, N₂]; linarith
  have hsub_props : ∀ (I : Finset (Fin k)),
      let SI : Finset ℕ :=
        (Fintype.piFinset (fun i : ↥I ↦ mcP i.1)).image (fun p ↦ ∏ i : ↥I, p i)
      SI.Nonempty ∧ SI ⊆ intervalIcc (2 * ∏ i ∈ I, M i) ∧
        SI.card = ∏ i ∈ I, (mcP i).card := by
    intro I SI
    have hpi_ne : (Fintype.piFinset (fun i : ↥I ↦ mcP i.1)).Nonempty := by
      choose f hf using fun i ↦ hne i
      exact ⟨fun i ↦ f i.1, Fintype.mem_piFinset.mpr fun i ↦ hf i.1⟩
    have hSI_ne : SI.Nonempty := hpi_ne.image _
    have hSI_sub : SI ⊆ intervalIcc (2 * ∏ i ∈ I, M i) := by
      intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      rw [Fintype.mem_piFinset] at hp
      rw [mem_intervalIcc]
      refine ⟨Finset.one_le_prod fun i _ ↦ by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hp i)).1).1
        have := hM2 i.1; omega, ?_⟩
      have hreal_lt : ((∏ i : ↥I, p i : ℕ) : ℝ) < ((2 * ∏ i ∈ I, M i : ℕ) : ℝ) := by
        have hfac : ∀ i : ↥I, (p i : ℝ) < (1 + 1 / (4 * (k : ℝ))) * (M i.1 : ℝ) := fun i ↦ by
          have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp (hp i)).1
          have hlt := Nat.lt_ceil.mp hmem.2
          have hMi_pos : (0 : ℝ) < M i.1 := by exact_mod_cast hM1 i.1
          have hi_hi := (hη i.1).2
          nlinarith
        have hprod_lt : ∏ i : ↥I, (p i : ℝ) ≤
            (1 + 1 / (4 * (k : ℝ))) ^ I.card * ∏ i : ↥I, (M i.1 : ℝ) := by
          have h1 : ∏ i : ↥I, (p i : ℝ) ≤
              ∏ i : ↥I, ((1 + 1 / (4 * (k : ℝ))) * (M i.1 : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ (hfac i).le)
          refine h1.trans_eq ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        have hpow_lt : (1 + 1 / (4 * (k : ℝ))) ^ I.card < 2 := by
          have hcard_le : I.card ≤ k := by
            simpa using Finset.card_le_univ I
          exact (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hcard_le).trans_lt
            (one_add_inv_four_mul_pow_lt_two k hk1)
        have hprod_pos : 0 < ∏ i : ↥I, (M i.1 : ℝ) :=
          Finset.prod_pos fun i _ ↦ by exact_mod_cast hM1 i.1
        have hlt_real := hprod_lt.trans_lt (mul_lt_mul_of_pos_right hpow_lt hprod_pos)
        have hcast1 : ((∏ i : ↥I, p i : ℕ) : ℝ) = ∏ i : ↥I, (p i : ℝ) := by push_cast; rfl
        have hcast2 : ((2 * ∏ i ∈ I, M i : ℕ) : ℝ) = 2 * ∏ i : ↥I, (M i.1 : ℝ) := by
          push_cast; rw [Finset.prod_coe_sort I (fun i ↦ (M i : ℝ))]
        rw [hcast1, hcast2]
        exact hlt_real
      have hnat_lt : ∏ i : ↥I, p i < 2 * ∏ i ∈ I, M i := by exact_mod_cast hreal_lt
      exact hnat_lt.le
    have hcard : SI.card = ∏ i ∈ I, (mcP i).card := by
      rw [Finset.card_image_of_injOn (prod_piFinset_sub_inj hpr hdisj_mcP),
        Fintype.card_piFinset, Finset.prod_coe_sort I (fun i ↦ (mcP i).card)]
    exact ⟨hSI_ne, hSI_sub, hcard⟩
  obtain ⟨hS₁_ne, hS₁_sub, hS₁_card⟩ := hsub_props I_even
  obtain ⟨hS₂_ne, hS₂_sub, hS₂_card⟩ := hsub_props I_odd
  have hS₁₂_card : S₁.card * S₂.card = ∏ i, (mcP i).card := by
    rw [hS₁_card, hS₂_card, ← Finset.prod_union hpart_disj, hpart_union]
  refine ⟨hN₁_pos, hN₂_pos, hN₁_le_N₂, hM1_lt_N₁, htail_sq, hN₁₂_eq,
    hS₁_ne, hS₂_ne, hS₁_sub, hS₂_sub, hS₁_card, hS₂_card, hS₁₂_card, fun θ ↦ ?_⟩
  rw [unifAvg_almostPrimePow_eq hj hpr hdisj_mcP θ, unifAvg_def, unifAvg_def]
  have hcard_eq : (Fintype.piFinset mcP).card = (S₁ ×ˢ S₂).card := by
    rw [Fintype.card_piFinset, Finset.card_product, hS₁₂_card]
  let φ : (Fin k → ℕ) → ℕ × ℕ := fun p ↦ (∏ i : ↥I_even, p i.1, ∏ i : ↥I_odd, p i.1)
  have hsum_eq :
      ∑ p ∈ Fintype.piFinset mcP, CircleMethod.stdExp (θ * ∏ i, (p i : ℝ) ^ j) =
        ∑ s ∈ S₁ ×ˢ S₂, CircleMethod.stdExp (θ * (s.1 : ℝ) ^ j * (s.2 : ℝ) ^ j) := by
    refine Finset.sum_bij (fun p _ ↦ φ p) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun s hs ↦ ?_) (fun p _ ↦ ?_)
    · rw [Fintype.mem_piFinset] at hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨fun i ↦ p i.1, Fintype.mem_piFinset.mpr fun i ↦ hp i.1, rfl⟩,
         Finset.mem_image.mpr ⟨fun i ↦ p i.1, Fintype.mem_piFinset.mpr fun i ↦ hp i.1, rfl⟩⟩
    · have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      rw [Fintype.mem_piFinset] at hp₁ hp₂
      have hev : (fun i : ↥I_even ↦ p₁ i.1) = (fun i : ↥I_even ↦ p₂ i.1) :=
        prod_piFinset_sub_inj hpr hdisj_mcP
          (Fintype.mem_piFinset.mpr fun i ↦ hp₁ i.1)
          (Fintype.mem_piFinset.mpr fun i ↦ hp₂ i.1) h1
      have hod : (fun i : ↥I_odd ↦ p₁ i.1) = (fun i : ↥I_odd ↦ p₂ i.1) :=
        prod_piFinset_sub_inj hpr hdisj_mcP
          (Fintype.mem_piFinset.mpr fun i ↦ hp₁ i.1)
          (Fintype.mem_piFinset.mpr fun i ↦ hp₂ i.1) h2
      funext i
      by_cases hi : i ∈ I_even
      · exact congrFun hev ⟨i, hi⟩
      · have hi_odd : i ∈ I_odd := by
          have := hpart_union ▸ Finset.mem_univ i
          exact (Finset.mem_union.mp this).resolve_left hi
        exact congrFun hod ⟨i, hi_odd⟩
    · obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hs
      rw [Finset.mem_image] at hs1 hs2
      obtain ⟨q₁, hq₁, hq₁_eq⟩ := hs1
      obtain ⟨q₂, hq₂, hq₂_eq⟩ := hs2
      rw [Fintype.mem_piFinset] at hq₁ hq₂
      let q : Fin k → ℕ := fun i ↦
        if hi : i ∈ I_even then q₁ ⟨i, hi⟩
        else q₂ ⟨i, ((Finset.mem_union.mp (hpart_union ▸ Finset.mem_univ i)).resolve_left hi)⟩
      refine ⟨q, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
      · by_cases hi : i ∈ I_even
        · simpa [q, hi] using hq₁ ⟨i, hi⟩
        · simpa [q, hi] using hq₂ ⟨i, _⟩
      · dsimp [φ]
        apply Prod.ext
        · rw [← hq₁_eq]
          change (∏ i : ↥I_even, q i.1) = ∏ i : ↥I_even, q₁ i
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [q, i.2]
        · rw [← hq₂_eq]
          change (∏ i : ↥I_odd, q i.1) = ∏ i : ↥I_odd, q₂ i
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hni : i.1 ∉ I_even := Finset.disjoint_right.mp hpart_disj i.2
          simp [q, hni]
    · have hprod_split : ∏ i : Fin k, (p i : ℝ) ^ j =
          ((φ p).1 : ℝ) ^ j * ((φ p).2 : ℝ) ^ j := by
        have h1 : ∏ i : Fin k, (p i : ℝ) ^ j =
            (∏ i ∈ I_even, (p i : ℝ) ^ j) * ∏ i ∈ I_odd, (p i : ℝ) ^ j := by
          rw [← Finset.prod_union hpart_disj, hpart_union]
        have h2 : ∏ i ∈ I_even, (p i : ℝ) ^ j = ((φ p).1 : ℝ) ^ j := by
          dsimp [φ]; push_cast
          rw [Finset.prod_attach I_even (fun i ↦ (p i : ℝ)), Finset.prod_pow]
        have h3 : ∏ i ∈ I_odd, (p i : ℝ) ^ j = ((φ p).2 : ℝ) ^ j := by
          dsimp [φ]; push_cast
          rw [Finset.prod_attach I_odd (fun i ↦ (p i : ℝ)), Finset.prod_pow]
        rw [h1, h2, h3]
      rw [hprod_split, mul_assoc]
  rw [hcard_eq, hsum_eq]

/-- Pigeonhole reduction to the largest prime interval `mcP 0` together with an application of
`log_free_weyl_two`. -/
theorem pigeonhole_tail_weyl_two {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (M : Fin k → ℕ) (η : Fin k → ℝ) (hM2 : ∀ i, 2 ≤ M i)
    (hη : ∀ i, 1 / (8 * (k : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (k : ℝ)))
    (hcard : ∀ i, η i * (M i : ℝ) / (4 * Real.log (M i : ℝ)) ≤
      (((Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime).card : ℝ))
    (hdisj : Pairwise (fun i₁ i₂ ↦
      Disjoint (Set.Ico (M i₁ : ℝ) ((1 + η i₁) * (M i₁ : ℝ)))
        (Set.Ico (M i₂ : ℝ) ((1 + η i₂) * (M i₂ : ℝ)))))
    {C_W2 : ℝ}
    (hweyl2 : ∀ {X δ' η' θ' : ℝ}, 2 ≤ X → 0 < δ' → δ' < 1 / 2 → 0 < η' → η' < 1 / 2 →
      δ' * η' * X / Real.log X ≤
        ‖∑ p ∈ (Finset.Ico ⌈X⌉₊ ⌈(1 + η') * X⌉₊).filter Nat.Prime,
          CircleMethod.stdExp ((p : ℝ) ^ j * θ')‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (η' * δ') ^ (-C_W2) ∧
        Real.distInt (θ' * (q : ℝ)) ≤ (η' * δ') ^ (-C_W2) * (X ^ j)⁻¹)
    {δ θ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (havg : δ ≤ ‖unifAvg ((Fintype.piFinset (fun i ↦
      (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime)).image
        (fun p ↦ ∏ i, ((p i : ℤ) ^ j)))
      (fun s ↦ CircleMethod.stdExp (θ * (s : ℝ)))‖) :
    ∃ (t q₀ : ℕ),
      1 ≤ t ∧
      (∏ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (M r : ℝ)) ^ j ≤ (t : ℝ) ∧
      (t : ℝ) ≤ (2 : ℝ) ^ j *
        (∏ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (M r : ℝ)) ^ j ∧
      (∀ q : ℕ, 1 ≤ q →
        (∀ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), q < M r) → Nat.Coprime q t) ∧
      1 ≤ q₀ ∧
      (q₀ : ℝ) ≤ ((k : ℝ) / δ) ^ (4 * ⌈C_W2⌉₊) ∧
      Real.distInt ((q₀ : ℝ) * (t : ℝ) * θ) ≤
        ((k : ℝ) / δ) ^ (4 * ⌈C_W2⌉₊) * ((M ⟨0, by omega⟩ : ℝ) ^ j)⁻¹ := by
  classical
  have : NeZero k := ⟨by omega⟩
  change ∃ (t q₀ : ℕ),
    1 ≤ t ∧
    (∏ r ∈ Finset.univ.erase (0 : Fin k), (M r : ℝ)) ^ j ≤ (t : ℝ) ∧
    (t : ℝ) ≤ (2 : ℝ) ^ j * (∏ r ∈ Finset.univ.erase (0 : Fin k), (M r : ℝ)) ^ j ∧
    (∀ q : ℕ, 1 ≤ q → (∀ r ∈ Finset.univ.erase (0 : Fin k), q < M r) → Nat.Coprime q t) ∧
    1 ≤ q₀ ∧
    (q₀ : ℝ) ≤ ((k : ℝ) / δ) ^ (4 * ⌈C_W2⌉₊) ∧
    Real.distInt ((q₀ : ℝ) * (t : ℝ) * θ) ≤
      ((k : ℝ) / δ) ^ (4 * ⌈C_W2⌉₊) * ((M 0 : ℝ) ^ j)⁻¹
  let mcP : Fin k → Finset ℕ := fun i ↦
    (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime
  have hpr : ∀ i, ∀ p ∈ mcP i, p.Prime := fun i p hp ↦ (Finset.mem_filter.mp hp).2
  have hdisj_mcP : Pairwise (fun i₁ i₂ ↦ Disjoint (mcP i₁) (mcP i₂)) := by
    intro i₁ i₂ hne12
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
    exact Set.disjoint_left.mp (hdisj hne12)
      ⟨by exact_mod_cast h1.1, Nat.lt_ceil.mp h1.2⟩
      ⟨by exact_mod_cast h2.1, Nat.lt_ceil.mp h2.2⟩
  have hne : ∀ i, (mcP i).Nonempty := fun i ↦ by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    have hη_pos : 0 < η i := lt_of_lt_of_le (by positivity) (hη i).1
    have hM_gt1 : (1 : ℝ) < M i := by exact_mod_cast (by have := hM2 i; omega : 1 < M i)
    have hpos : 0 < η i * (M i : ℝ) / (4 * Real.log (M i : ℝ)) :=
      div_pos (mul_pos hη_pos (by positivity)) (mul_pos (by norm_num) (Real.log_pos hM_gt1))
    exact hpos.trans_le (hcard i)
  let I_tail : Finset (Fin k) := Finset.univ.erase (0 : Fin k)
  let mcP_tail : ↥I_tail → Finset ℕ := fun r ↦ mcP r.1
  have htail_ne : (Fintype.piFinset mcP_tail).Nonempty := by
    choose f hf using fun i ↦ hne i
    exact ⟨fun r ↦ f r.1, Fintype.mem_piFinset.mpr fun r ↦ hf r.1⟩
  have havg_eq := unifAvg_almostPrimePow_eq hj hpr hdisj_mcP θ
  rw [havg_eq, unifAvg_def, norm_mul, norm_inv, Complex.norm_natCast] at havg
  let ψ : (↥I_tail → ℕ) × ℕ → Fin k → ℕ := fun q i ↦
    if hi : i = 0 then q.2 else q.1 ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
  have hsum_split :
      ∑ p ∈ Fintype.piFinset mcP, CircleMethod.stdExp (θ * ∏ i, (p i : ℝ) ^ j) =
        ∑ ps ∈ Fintype.piFinset mcP_tail,
          ∑ p₀ ∈ mcP 0,
            CircleMethod.stdExp ((p₀ : ℝ) ^ j * (θ * ((∏ r : ↥I_tail, ps r ^ j : ℕ) : ℝ))) := by
    conv_rhs => rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun q _ ↦ ψ q) (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_)
      (fun p hp ↦ ?_) (fun q _ ↦ ?_)
    · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      rw [Fintype.mem_piFinset] at hq1
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i = 0
      · subst hi; simpa [ψ] using hq2
      · simpa [ψ, hi] using hq1 ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    · apply Prod.ext
      · funext r
        have hne0 : r.1 ≠ 0 := (Finset.mem_erase.mp r.2).1
        have hr := congrFun heq r.1
        simpa [ψ, hne0] using hr
      · have h0 := congrFun heq 0; simpa [ψ] using h0
    · rw [Fintype.mem_piFinset] at hp
      refine ⟨(fun r ↦ p r.1, p 0), Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun r ↦ hp r.1, hp 0⟩, ?_⟩
      funext i
      by_cases hi : i = 0
      · subst hi; simp [ψ]
      · simp [ψ, hi]
    · have hprod : ∏ i : Fin k, (ψ q i : ℝ) ^ j =
          (q.2 : ℝ) ^ j * ((∏ r : ↥I_tail, q.1 r ^ j : ℕ) : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ (ψ q i : ℝ) ^ j)
          (Finset.mem_univ 0)]
        have h0 : (ψ q 0 : ℝ) ^ j = (q.2 : ℝ) ^ j := by simp [ψ]
        have htail : ∏ i ∈ I_tail, (ψ q i : ℝ) ^ j =
            ((∏ r : ↥I_tail, q.1 r ^ j : ℕ) : ℝ) := by
          rw [← Finset.prod_coe_sort I_tail (fun i ↦ (ψ q i : ℝ) ^ j)]
          push_cast
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hne0 : r.1 ≠ 0 := (Finset.mem_erase.mp r.2).1
          simp [ψ, hne0]
        rw [h0, htail]
      rw [hprod]
      congr 1; ring
  have hcard_split :
      (Fintype.piFinset mcP).card = (Fintype.piFinset mcP_tail).card * (mcP 0).card := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (mcP i).card) (Finset.mem_univ 0),
      Finset.prod_coe_sort I_tail (fun i ↦ (mcP i).card), mul_comm]
  rw [hcard_split, hsum_split, ← div_eq_inv_mul,
    le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos htail_ne.card_pos (hne 0).card_pos))] at havg
  let G : (↥I_tail → ℕ) → ℝ := fun ps ↦
    ‖∑ p₀ ∈ mcP 0,
      CircleMethod.stdExp ((p₀ : ℝ) ^ j * (θ * ((∏ r : ↥I_tail, ps r ^ j : ℕ) : ℝ)))‖
  have htri : δ * ((Fintype.piFinset mcP_tail).card : ℝ) * ((mcP 0).card : ℝ) ≤
      ∑ ps ∈ Fintype.piFinset mcP_tail, G ps := by
    have hmul : δ * (((Fintype.piFinset mcP_tail).card * (mcP 0).card : ℕ) : ℝ) =
        δ * ((Fintype.piFinset mcP_tail).card : ℝ) * ((mcP 0).card : ℝ) := by
      push_cast; ring
    exact (hmul ▸ havg).trans (norm_sum_le _ _)
  obtain ⟨ps, hps_mem, hps_max⟩ :=
    Finset.exists_max_image (Fintype.piFinset mcP_tail) G htail_ne
  have hps_lb : δ * ((mcP 0).card : ℝ) ≤ G ps := by
    have hsum_le : ∑ ps' ∈ Fintype.piFinset mcP_tail, G ps' ≤
        ((Fintype.piFinset mcP_tail).card : ℝ) * G ps :=
      (Finset.sum_le_sum hps_max).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard_tail_pos : (0 : ℝ) < (Fintype.piFinset mcP_tail).card :=
      Nat.cast_pos.mpr htail_ne.card_pos
    have hcomb := htri.trans hsum_le
    exact le_of_mul_le_mul_left (by linarith) hcard_tail_pos
  let t : ℕ := ∏ r : ↥I_tail, ps r ^ j
  rw [Fintype.mem_piFinset] at hps_mem
  have ht1 : 1 ≤ t := Finset.one_le_prod fun r _ ↦
    Nat.one_le_pow j _ (by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hps_mem r)).1).1
                           have := hM2 r.1; omega)
  have ht_lo : (∏ r ∈ I_tail, (M r : ℝ)) ^ j ≤ (t : ℝ) := by
    have h1 : ∏ r ∈ I_tail, M r ≤ ∏ r : ↥I_tail, ps r := by
      rw [← Finset.prod_coe_sort I_tail M]
      exact Finset.prod_le_prod fun r _ ↦
        (Finset.mem_Ico.mp (Finset.mem_filter.mp (hps_mem r)).1).1
    have h2 : (∏ r ∈ I_tail, M r) ^ j ≤ (∏ r : ↥I_tail, ps r) ^ j := Nat.pow_le_pow_left h1 j
    have h3 : (∏ r : ↥I_tail, ps r) ^ j = t := by dsimp [t]; rw [Finset.prod_pow]
    exact_mod_cast (h2.trans_eq h3)
  have ht_hi : (t : ℝ) ≤ (2 : ℝ) ^ j * (∏ r ∈ I_tail, (M r : ℝ)) ^ j := by
    have hfac : ∀ r : ↥I_tail, (ps r : ℝ) ≤ (1 + 1 / (4 * (k : ℝ))) * (M r.1 : ℝ) := fun r ↦ by
      have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp (hps_mem r)).1
      have hlt := Nat.lt_ceil.mp hmem.2
      have hr_hi := (hη r.1).2
      have hMr_pos : (0 : ℝ) < M r.1 := by exact_mod_cast (by have := hM2 r.1; omega : 0 < M r.1)
      nlinarith
    have hprod_le : ∏ r : ↥I_tail, (ps r : ℝ) ≤
        (1 + 1 / (4 * (k : ℝ))) ^ I_tail.card * ∏ r ∈ I_tail, (M r : ℝ) := by
      calc ∏ r : ↥I_tail, (ps r : ℝ)
          ≤ ∏ r : ↥I_tail, ((1 + 1 / (4 * (k : ℝ))) * (M r.1 : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun r _ ↦ hfac r)
        _ = (1 + 1 / (4 * (k : ℝ))) ^ I_tail.card * ∏ r ∈ I_tail, (M r : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
              Finset.prod_coe_sort I_tail (fun r ↦ (M r : ℝ))]
    have hpow_lt : (1 + 1 / (4 * (k : ℝ))) ^ I_tail.card < 2 := by
      have hcard_le : I_tail.card ≤ k := by simpa using Finset.card_le_univ I_tail
      exact (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hcard_le).trans_lt
        (one_add_inv_four_mul_pow_lt_two k (by omega))
    have hprod_pos : 0 < ∏ r ∈ I_tail, (M r : ℝ) :=
      Finset.prod_pos fun r _ ↦ by exact_mod_cast (by have := hM2 r; omega : 0 < M r)
    have hbase : ∏ r : ↥I_tail, (ps r : ℝ) ≤ 2 * ∏ r ∈ I_tail, (M r : ℝ) :=
      hprod_le.trans (mul_le_mul_of_nonneg_right hpow_lt.le hprod_pos.le)
    have ht_eq : (t : ℝ) = (∏ r : ↥I_tail, (ps r : ℝ)) ^ j := by
      dsimp [t]; push_cast; rw [Finset.prod_pow]
    rw [ht_eq]
    exact (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hbase j).trans_eq
      (mul_pow _ _ _)
  have hcop_t : ∀ q : ℕ, 1 ≤ q → (∀ r ∈ I_tail, q < M r) → Nat.Coprime q t :=
      fun q hq1 hq ↦ by
    dsimp [t]
    refine coprime_finset_prod_of_forall fun r _ ↦ ?_
    have hpr_r : (ps r).Prime := (Finset.mem_filter.mp (hps_mem r)).2
    have hMr_le : M r.1 ≤ ps r := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hps_mem r)).1).1
    have hq_lt : q < ps r := (hq r.1 r.2).trans_le hMr_le
    have hndvd : ¬ ps r ∣ q := fun hdvd ↦ hq_lt.not_ge (Nat.le_of_dvd (by omega) hdvd)
    exact ((hpr_r.coprime_iff_not_dvd.mpr hndvd).symm).pow_right j
  have hη0_lo := (hη 0).1
  have hη0_hi := (hη 0).2
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hη0_pos : 0 < η 0 := lt_of_lt_of_le (by positivity) hη0_lo
  have hη0_lt : η 0 < 1 / 2 := hη0_hi.trans_lt (by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hweyl_in : (δ / 4) * η 0 * (M 0 : ℝ) / Real.log (M 0 : ℝ) ≤
      ‖∑ p ∈ (Finset.Ico ⌈(M 0 : ℝ)⌉₊ ⌈(1 + η 0) * (M 0 : ℝ)⌉₊).filter Nat.Prime,
        CircleMethod.stdExp ((p : ℝ) ^ j * (θ * (t : ℝ)))‖ := by
    rw [Nat.ceil_natCast]
    have h1 : (δ / 4) * η 0 * (M 0 : ℝ) / Real.log (M 0 : ℝ) =
        δ * (η 0 * (M 0 : ℝ) / (4 * Real.log (M 0 : ℝ))) := by ring
    exact h1.trans_le ((mul_le_mul_of_nonneg_left (hcard 0) hδ0.le).trans hps_lb)
  obtain ⟨q₀, hq₀1, hq₀_le, hq₀_dist⟩ :=
    hweyl2 (by exact_mod_cast hM2 0) (by positivity) (by linarith) hη0_pos hη0_lt hweyl_in
  have hinv_le : (η 0 * (δ / 4)) ^ (-C_W2) ≤ ((k : ℝ) / δ) ^ (4 * ⌈C_W2⌉₊) := by
    have hpos : 0 < η 0 * (δ / 4) := by positivity
    rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]
    have h4 : (4 : ℝ) < (k : ℝ) / δ := by
      rw [lt_div_iff₀ hδ0]; nlinarith
    have hinv_base : (η 0 * (δ / 4))⁻¹ ≤ ((k : ℝ) / δ) ^ 4 := by
      have h32 : (32 : ℝ) ≤ ((k : ℝ) / δ) ^ 3 :=
        (by norm_num : (32 : ℝ) ≤ 4 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h4.le 3)
      have h1 : (η 0 * (δ / 4))⁻¹ ≤ 32 * ((k : ℝ) / δ) := by
        rw [← one_div, div_le_iff₀ hpos]
        calc (1 : ℝ) = 8 * (k : ℝ) * (1 / (8 * (k : ℝ))) := by
              field_simp [(by positivity : (k : ℝ) ≠ 0)]
          _ ≤ 8 * (k : ℝ) * η 0 := mul_le_mul_of_nonneg_left hη0_lo (by positivity)
          _ = 32 * ((k : ℝ) / δ) * (η 0 * (δ / 4)) := by
              field_simp [hδ0.ne']; ring
      exact h1.trans ((mul_le_mul_of_nonneg_right h32 (by positivity)).trans_eq (by ring))
    have hge1 : 1 ≤ (η 0 * (δ / 4))⁻¹ := by
      rw [← one_div, one_le_div hpos]
      have hη0_le : η 0 ≤ 1 := hη0_lt.le.trans (by norm_num)
      nlinarith
    exact ((Real.rpow_le_rpow_of_exponent_le hge1 (Nat.le_ceil C_W2)).trans_eq
      (Real.rpow_natCast _ ⌈C_W2⌉₊)).trans
      ((pow_le_pow_left₀ (by positivity) hinv_base ⌈C_W2⌉₊).trans_eq (by rw [← pow_mul]))
  refine ⟨t, q₀, ht1, ht_lo, ht_hi, hcop_t, hq₀1, hq₀_le.trans hinv_le, ?_⟩
  rw [show (q₀ : ℝ) * (t : ℝ) * θ = θ * (t : ℝ) * (q₀ : ℝ) by ring]
  exact hq₀_dist.trans (mul_le_mul_of_nonneg_right hinv_le (by positivity))

end Papers.arxiv_2511_09365
