module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Honghu Liu, Zi Wang, "Note on
   a theorem of Birch--Erdős and m-ary partitions", arXiv:2503.11676v3,
   https://arxiv.org/abs/2503.11676. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11676.Completeness

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Representations by Large Terms of the Form $p^\alpha q^\beta$

This module proves Lemma 2.1 (`\label{lemma}`, citing Theorem 1.1 of W.-X. Yu, *On the
representations of an exponential type sequences*, Publ. Math. Debrecen **104** (2024), 253–261)
used in Section 2 of Ding, Liu, and Wang, *Note on a theorem of Birch--Erdős and $m$-ary
partitions* (`arXiv:2503.11676v3`): for coprime integers $p, q > 1$ and any $\varepsilon > 0$,
there exists $c > 0$ such that every sufficiently large integer $n$ can be represented as a sum
of distinct integers $p^\alpha q^\beta$ ($\alpha, \beta \in \mathbb{N}$), each strictly greater
than $c n / (\log n)^{1 + \varepsilon}$.

## Main declarations

* `Papers.«arxiv-2503.11676».lemma2_1`: for coprime $p, q > 1$ and $\varepsilon > 0$, there exists
  $c > 0$ and $N_0 \in \mathbb{N}$ such that every $n \ge N_0$ has a representation in
  `expRepSet p q n` with all summands $> c n / (\log n)^{1 + \varepsilon}$.

## Source correspondence

* `\label{lemma}` (Section 2): `lemma2_1`.
-/

public section

namespace Papers.arxiv_2503_11676

open scoped BigOperators

/-! ### 1. Forward Digit Clearing Modulo $p^A$ with Shifted $q$-Exponents -/

private lemma exists_forward_digit_clear {p q : ℕ} (hp : 1 < p) (hcop : Nat.Coprime p q)
    (kSeq : ℕ → ℕ) (A n : ℕ) :
    let φ_p := Nat.totient p
    ∃ S : Finset (ℕ × ℕ),
      S ⊆ (Finset.range A).biUnion
        (fun a ↦ (Finset.range (p - 1)).image (fun j ↦ (a, (kSeq a + j) * φ_p))) ∧
      S.card ≤ A * (p - 1) ∧
      (∑ ab ∈ S, evalPair p q ab) ≡ n [MOD p ^ A] := by
  classical
  intro φ_p
  have hφ_p : 1 ≤ φ_p := Nat.totient_pos.mpr (by omega)
  have hq_φp : q ^ φ_p ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop.symm
  induction A with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simp, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ A ih =>
    obtain ⟨S_A, hS_sub, hS_card, hS_mod⟩ := ih
    let D_A : ℕ := ∑ ab ∈ S_A, evalPair p q ab
    let M_big : ℕ := n + D_A * p ^ (A + 1)
    have hpow1 : 1 ≤ p ^ (A + 1) := Nat.one_le_pow _ _ (by omega)
    have hD_le_big : D_A ≤ M_big := by dsimp only [M_big]; nlinarith
    have hdvd : p ^ A ∣ M_big - D_A := by
      have hbig_mod : n ≡ M_big [MOD p ^ A] := by
        dsimp only [M_big]
        rw [pow_succ, ← mul_assoc, mul_comm D_A (p ^ A), mul_assoc, add_comm n _]
        exact Nat.ModEq.modulus_mul_add.symm
      exact (Nat.modEq_iff_dvd' hD_le_big).mp (hS_mod.trans hbig_mod)
    let q_A : ℕ := (M_big - D_A) / p ^ A
    have hq_eq : D_A + p ^ A * q_A = M_big := by
      have := Nat.mul_div_cancel' hdvd
      dsimp only [q_A]; omega
    let r_A : ℕ := q_A % p
    have hr_A : r_A < p := Nat.mod_lt q_A (by omega)
    let T_A : Finset (ℕ × ℕ) :=
      (Finset.range r_A).image (fun j ↦ (A, (kSeq A + j) * φ_p))
    have hdisj : Disjoint S_A T_A := by
      rw [Finset.disjoint_left]
      intro ab h1 h2
      rcases Finset.mem_biUnion.mp (hS_sub h1) with ⟨a, ha, hab_a⟩
      rcases Finset.mem_image.mp hab_a with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hab_A⟩
      have hEqA : a = A := congrArg Prod.fst hab_A.symm
      have ha_lt : a < A := Finset.mem_range.mp ha
      omega
    have hinjT : Set.InjOn (fun j ↦ (A, (kSeq A + j) * φ_p)) (Finset.range r_A) := by
      intro j₁ _ j₂ _ h
      dsimp only at h
      have hsnd := congrArg Prod.snd h
      dsimp only at hsnd
      have hadd := Nat.eq_of_mul_eq_mul_right hφ_p hsnd
      omega
    refine ⟨S_A ∪ T_A, Finset.union_subset ?_ ?_, ?_, ?_⟩
    · intro ab hab
      rcases Finset.mem_biUnion.mp (hS_sub hab) with ⟨a, ha, hab_a⟩
      exact Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp ha)), hab_a⟩
    · intro ab hab
      rcases Finset.mem_image.mp hab with ⟨j, hj, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_range.mpr (Nat.lt_succ_self A), ?_⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj; omega), rfl⟩
    · have hT_card : T_A.card ≤ p - 1 := by
        calc T_A.card ≤ (Finset.range r_A).card := Finset.card_image_le
          _ = r_A := Finset.card_range r_A
          _ ≤ p - 1 := by omega
      calc (S_A ∪ T_A).card ≤ S_A.card + T_A.card := Finset.card_union_le _ _
        _ ≤ A * (p - 1) + (p - 1) := Nat.add_le_add hS_card hT_card
        _ = (A + 1) * (p - 1) := by ring
    · have hsumT : ∑ ab ∈ T_A, evalPair p q ab =
          p ^ A * ∑ j ∈ Finset.range r_A, q ^ ((kSeq A + j) * φ_p) := by
        dsimp only [T_A]
        rw [Finset.sum_image hinjT, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      rw [Finset.sum_union hdisj, hsumT]
      have hs_mod : (∑ j ∈ Finset.range r_A, q ^ ((kSeq A + j) * φ_p)) ≡ q_A [MOD p] := by
        have h1 := modEq_sum_const (Finset.range r_A) (fun j ↦ q ^ ((kSeq A + j) * φ_p)) 1 p
          fun j _ ↦ modEq_pow_mul_one q (kSeq A + j) hq_φp
        have h2 : (Finset.range r_A).card * 1 = r_A := by simp
        rw [h2] at h1
        exact h1.trans (Nat.mod_modEq q_A p)
      have hmul_mod : p ^ A * (∑ j ∈ Finset.range r_A, q ^ ((kSeq A + j) * φ_p)) ≡
          p ^ A * q_A [MOD p ^ (A + 1)] := by
        rw [pow_succ]
        exact hs_mod.mul_left' (p ^ A)
      have hadd_mod := hmul_mod.add_left D_A
      change D_A + p ^ A * ∑ j ∈ Finset.range r_A, q ^ ((kSeq A + j) * φ_p) ≡
        D_A + p ^ A * q_A [MOD p ^ (A + 1)] at hadd_mod
      rw [hq_eq] at hadd_mod
      have hM_mod : M_big ≡ n [MOD p ^ (A + 1)] := by
        dsimp only [M_big]
        rw [add_comm n _, mul_comm D_A _]
        exact Nat.ModEq.modulus_mul_add
      exact hadd_mod.trans hM_mod

/-! ### 2. Exponent Threshold Selection and Asymptotic Bounds -/

private lemma exists_pow_step_gt {base mult : ℕ} (hbase : 1 < base) (hmult : 1 ≤ mult)
    {L : ℝ} (hmult_le : (mult : ℝ) ≤ L) :
    ∃ k : ℕ, 1 ≤ k ∧ L < ((mult * base ^ k : ℕ) : ℝ) ∧
      ((mult * base ^ k : ℕ) : ℝ) ≤ (base : ℝ) * L := by
  classical
  let N_top : ℕ := ⌊L⌋₊ + 1
  have hL_nn : 0 ≤ L := (Nat.cast_nonneg mult).trans hmult_le
  have hL_lt_top : L < (N_top : ℝ) := by
    dsimp only [N_top]; push_cast; exact Nat.lt_floor_add_one L
  let S : Finset ℕ :=
    (Finset.range (N_top + 1)).filter (fun k ↦ ((mult * base ^ k : ℕ) : ℝ) ≤ L)
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos N_top), by simpa using hmult_le⟩
  let k₀ : ℕ := S.max' ⟨0, h0_mem⟩
  have hk₀_mem : k₀ ∈ Finset.range (N_top + 1) ∧ ((mult * base ^ k₀ : ℕ) : ℝ) ≤ L :=
    Finset.mem_filter.mp (S.max'_mem ⟨0, h0_mem⟩)
  have hk₀_lt : k₀ < N_top := by
    have hk₀_le : k₀ < N_top + 1 := Finset.mem_range.mp hk₀_mem.1
    by_contra hge
    have hk₀_eq : k₀ = N_top := by omega
    rw [hk₀_eq] at hk₀_mem
    have hpow_gt : N_top < mult * base ^ N_top :=
      (Nat.lt_pow_self hbase).trans_le (Nat.le_mul_of_pos_left _ hmult)
    have hcast_gt : (N_top : ℝ) < ((mult * base ^ N_top : ℕ) : ℝ) := by exact_mod_cast hpow_gt
    linarith [hk₀_mem.2]
  refine ⟨k₀ + 1, by omega, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hk1_mem : k₀ + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have := Finset.le_max' S (k₀ + 1) hk1_mem
    omega
  · have hcast : ((mult * base ^ (k₀ + 1) : ℕ) : ℝ) =
        (base : ℝ) * ((mult * base ^ k₀ : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hk₀_mem.2 (Nat.cast_nonneg base)

private lemma exists_large_term_threshold {p : ℕ} (hp : 1 < p) {ε : ℝ} (hε : 0 < ε)
    (Q_max N_birch : ℕ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      let L : ℝ := (n : ℝ) / (Real.log (n : ℝ)) ^ (1 + ε)
      1 ≤ L ∧ L < (n : ℝ) ∧
      ((Real.log (n : ℝ) / Real.log (p : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) * L ≤
        (n : ℝ) / 2 ∧
      2 * (p : ℝ) * (N_birch : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 + ε) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  let r : ℝ := 1 / (1 + ε)
  have hr_pos : 0 < r := by positivity
  have h_little : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ r‖ :=
    (isLittleO_log_rpow_atTop hr_pos).bound zero_lt_one
  let C_const : ℝ :=
    2 * ((1 / Real.log (p : ℝ) + 1) * ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) + 1)
  have hC_ge1 : 1 ≤ C_const := by
    have : 0 ≤ (1 / Real.log (p : ℝ) + 1) * ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) := by positivity
    dsimp only [C_const]; linarith
  let M_log : ℝ :=
    max 2 (max (C_const ^ (1 / ε)) (2 * (p : ℝ) * (N_birch : ℝ)))
  have h_log_big : ∀ᶠ x : ℝ in Filter.atTop, M_log ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop M_log)
  have h_nat : ∀ᶠ n : ℕ in Filter.atTop,
      3 ≤ n ∧ ‖Real.log (n : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ r‖ ∧ M_log ≤ Real.log (n : ℝ) := by
    refine (Filter.eventually_ge_atTop 3).and ?_
    exact tendsto_natCast_atTop_atTop.eventually (h_little.and h_log_big)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h_nat
  refine ⟨max 3 N₀, le_max_left _ _, fun n hn ↦ ?_⟩
  obtain ⟨hn3, h_rpow_n, hM_le_log⟩ := hN₀ n ((le_max_right 3 N₀).trans hn)
  intro L
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : 2 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hM_le_log
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
  have hrpow_pos : 0 < (Real.log (n : ℝ)) ^ (1 + ε) := Real.rpow_pos_of_pos hlog_pos _
  have h1_lt_rpow : 1 < (Real.log (n : ℝ)) ^ (1 + ε) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have h_rpow_le_n : (Real.log (n : ℝ)) ^ (1 + ε) ≤ (n : ℝ) := by
    have hlog_le_r : Real.log (n : ℝ) ≤ (n : ℝ) ^ r := by
      rw [Real.norm_of_nonneg hlog_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le r), one_mul] at h_rpow_n
      exact h_rpow_n
    calc (Real.log (n : ℝ)) ^ (1 + ε)
        ≤ ((n : ℝ) ^ r) ^ (1 + ε) := Real.rpow_le_rpow hlog_pos.le hlog_le_r (by positivity)
      _ = (n : ℝ) ^ (r * (1 + ε)) := (Real.rpow_mul hn_pos.le r (1 + ε)).symm
      _ = (n : ℝ) ^ (1 : ℝ) := by
          dsimp only [r]; rw [one_div_mul_cancel (by positivity)]
      _ = (n : ℝ) := Real.rpow_one (n : ℝ)
  have hL_ge1 : 1 ≤ L := (one_le_div hrpow_pos).mpr h_rpow_le_n
  have hL_lt_n : L < (n : ℝ) := div_lt_self hn_pos h1_lt_rpow
  have hC_le_eps : C_const ≤ (Real.log (n : ℝ)) ^ ε := by
    have h1 : C_const ^ (1 / ε) ≤ Real.log (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le_log
    calc C_const = C_const ^ (1 : ℝ) := (Real.rpow_one C_const).symm
      _ = C_const ^ ((1 / ε) * ε) := by rw [one_div_mul_cancel hε.ne']
      _ = (C_const ^ (1 / ε)) ^ ε := Real.rpow_mul (by linarith) (1 / ε) ε
      _ ≤ (Real.log (n : ℝ)) ^ ε := Real.rpow_le_rpow (by positivity) h1 hε.le
  have hC_log_le : C_const * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 + ε) := by
    rw [Real.rpow_add hlog_pos, Real.rpow_one, mul_comm (Real.log (n : ℝ))]
    exact mul_le_mul_of_nonneg_right hC_le_eps hlog_pos.le
  have h_sum_bnd :
      ((Real.log (n : ℝ) / Real.log (p : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) * L ≤
        (n : ℝ) / 2 := by
    let A_coef : ℝ := (1 / Real.log (p : ℝ) + 1) * ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ)
    have hnum_le :
        ((Real.log (n : ℝ) / Real.log (p : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) ≤
          A_coef * Real.log (n : ℝ) := by
      have h1 : Real.log (n : ℝ) / Real.log (p : ℝ) + 1 ≤
          (1 / Real.log (p : ℝ) + 1) * Real.log (n : ℝ) := by
        rw [add_mul, one_div_mul_eq_div, one_mul]
        linarith
      have h2 : 0 ≤ ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) := by positivity
      calc ((Real.log (n : ℝ) / Real.log (p : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ)
          = (Real.log (n : ℝ) / Real.log (p : ℝ) + 1) * (((p - 1 : ℕ) : ℝ) * (Q_max : ℝ)) := by
              ring
        _ ≤ ((1 / Real.log (p : ℝ) + 1) * Real.log (n : ℝ)) *
              (((p - 1 : ℕ) : ℝ) * (Q_max : ℝ)) := mul_le_mul_of_nonneg_right h1 h2
        _ = A_coef * Real.log (n : ℝ) := by dsimp only [A_coef]; ring
    have h2A : 2 * (A_coef * Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ (1 + ε) := by
      have hAC : 2 * A_coef ≤ C_const := by dsimp only [C_const, A_coef]; linarith
      calc 2 * (A_coef * Real.log (n : ℝ))
          = (2 * A_coef) * Real.log (n : ℝ) := by ring
        _ ≤ C_const * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hAC hlog_pos.le
        _ ≤ (Real.log (n : ℝ)) ^ (1 + ε) := hC_log_le
    dsimp only [L]
    rw [← mul_div_assoc, div_le_iff₀ hrpow_pos]
    calc ((Real.log (n : ℝ) / Real.log (p : ℝ)) + 1) * ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) * (n : ℝ)
        ≤ (A_coef * Real.log (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hnum_le hn_pos.le
      _ = ((n : ℝ) / 2) * (2 * (A_coef * Real.log (n : ℝ))) := by ring
      _ ≤ ((n : ℝ) / 2) * (Real.log (n : ℝ)) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left h2A (by positivity)
  have h_birch_bnd : 2 * (p : ℝ) * (N_birch : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 + ε) := by
    have h1 : 2 * (p : ℝ) * (N_birch : ℝ) ≤ Real.log (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hM_le_log
    calc 2 * (p : ℝ) * (N_birch : ℝ)
        ≤ Real.log (n : ℝ) := h1
      _ = (Real.log (n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Real.log (n : ℝ)) ^ (1 + ε) :=
            Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
  exact ⟨hL_ge1, hL_lt_n, h_sum_bnd, h_birch_bnd⟩

private lemma exists_bounded_digit_clear {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hcop : Nat.Coprime p q) {u : ℕ} (hu_ge1 : 1 ≤ u) {L : ℝ} (hL_nn : 0 ≤ L)
    (hu_prev_le : ((p ^ (u - 1) : ℕ) : ℝ) ≤ L) (n : ℕ) :
    let Q_max : ℕ := q ^ ((p - 1) * Nat.totient p)
    ∃ S_dig : Finset (ℕ × ℕ),
      (∀ ab ∈ S_dig, ab.1 < u) ∧
      S_dig.card ≤ u * (p - 1) ∧
      (∑ ab ∈ S_dig, evalPair p q ab) ≡ n [MOD p ^ u] ∧
      ∀ ab ∈ S_dig, L < ((evalPair p q ab : ℕ) : ℝ) ∧
        ((evalPair p q ab : ℕ) : ℝ) ≤ (Q_max : ℝ) * L := by
  classical
  intro Q_max
  let φ_p : ℕ := Nat.totient p
  have hφ_p : 1 ≤ φ_p := Nat.totient_pos.mpr (by omega)
  have hqφ_gt1 : 1 < q ^ φ_p := Nat.one_lt_pow (by omega : φ_p ≠ 0) hq
  have hk_ex : ∀ a : ℕ, ∃ k : ℕ,
      a < u → L < ((p ^ a * q ^ (k * φ_p) : ℕ) : ℝ) ∧
        ((p ^ a * q ^ (k * φ_p) : ℕ) : ℝ) ≤ ((q ^ φ_p : ℕ) : ℝ) * L := by
    intro a
    by_cases ha : a < u
    · have hpa_le : ((p ^ a : ℕ) : ℝ) ≤ L := by
        have hle_nat : p ^ a ≤ p ^ (u - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega : a ≤ u - 1)
        exact (by exact_mod_cast hle_nat : ((p ^ a : ℕ) : ℝ) ≤ ((p ^ (u - 1) : ℕ) : ℝ)).trans
          hu_prev_le
      obtain ⟨k, _, hk_gt, hk_le⟩ :=
        exists_pow_step_gt hqφ_gt1 (Nat.one_le_pow a p (by omega)) hpa_le
      rw [← pow_mul, mul_comm φ_p k] at hk_gt hk_le
      exact ⟨k, fun _ ↦ ⟨hk_gt, hk_le⟩⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose kSeq hkSeq using hk_ex
  obtain ⟨S_dig, hS_sub, hS_card, hS_mod⟩ := exists_forward_digit_clear hp hcop kSeq u n
  refine ⟨S_dig, ?_, hS_card, hS_mod, ?_⟩
  · intro ab hab
    rcases Finset.mem_biUnion.mp (hS_sub hab) with ⟨a, ha, hab_a⟩
    rcases Finset.mem_image.mp hab_a with ⟨_, _, rfl⟩
    exact Finset.mem_range.mp ha
  · intro ab hab
    rcases Finset.mem_biUnion.mp (hS_sub hab) with ⟨a, ha, hab_a⟩
    rcases Finset.mem_image.mp hab_a with ⟨j, hj, rfl⟩
    have ha_lt : a < u := Finset.mem_range.mp ha
    have hj_lt : j < p - 1 := Finset.mem_range.mp hj
    obtain ⟨hk_gt, hk_le⟩ := hkSeq a ha_lt
    refine ⟨?_, ?_⟩
    · have hle_nat : p ^ a * q ^ (kSeq a * φ_p) ≤ evalPair p q (a, (kSeq a + j) * φ_p) := by
        rw [evalPair_apply]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      exact hk_gt.trans_le (by exact_mod_cast hle_nat)
    · have heq_nat : evalPair p q (a, (kSeq a + j) * φ_p) =
          (p ^ a * q ^ (kSeq a * φ_p)) * q ^ (j * φ_p) := by
        rw [evalPair_apply, add_mul, pow_add, mul_assoc]
      have hq_le : q ^ (j * φ_p) * q ^ φ_p ≤ Q_max := by
        rw [← pow_add]
        refine Nat.pow_le_pow_right (by omega) ?_
        have hj_le : j + 1 ≤ p - 1 := by omega
        calc j * φ_p + φ_p = (j + 1) * φ_p := by ring
          _ ≤ (p - 1) * φ_p := Nat.mul_le_mul_right _ hj_le
      calc ((evalPair p q (a, (kSeq a + j) * φ_p) : ℕ) : ℝ)
          = ((p ^ a * q ^ (kSeq a * φ_p) : ℕ) : ℝ) * ((q ^ (j * φ_p) : ℕ) : ℝ) := by
              rw [heq_nat]; push_cast; rfl
        _ ≤ (((q ^ φ_p : ℕ) : ℝ) * L) * ((q ^ (j * φ_p) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = (((q ^ (j * φ_p) * q ^ φ_p : ℕ) : ℝ)) * L := by push_cast; ring
        _ ≤ (Q_max : ℝ) * L :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le) hL_nn

/-! ### 3. Proof of Lemma 2.1 -/

/-- For coprime integers `p, q > 1` and any `ε > 0`, there exist `c > 0` and `N₀ : ℕ` such that
every `n ≥ N₀` can be represented as a sum of distinct integers `p ^ α * q ^ β`, all strictly
greater than `c * n / (log n) ^ (1 + ε)`. -/
theorem lemma2_1 {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ F : Finset ℕ, F ∈ expRepSet p q n ∧
        ∀ x ∈ F, c * (n : ℝ) / (Real.log (n : ℝ)) ^ (1 + ε) < (x : ℝ) := by
  classical
  obtain ⟨N_birch, hbirch⟩ := birch_theorem hp hq hcop
  let Q_max : ℕ := q ^ ((p - 1) * Nat.totient p)
  obtain ⟨N₀, hN₀_ge3, hthresh⟩ := exists_large_term_threshold hp hε Q_max N_birch
  refine ⟨1, zero_lt_one, N₀, fun n hn ↦ ?_⟩
  obtain ⟨hL_ge1, hL_lt_n, h_sum_bnd, h_birch_bnd⟩ := hthresh n hn
  let L : ℝ := (n : ℝ) / (Real.log (n : ℝ)) ^ (1 + ε)
  have hL_nn : 0 ≤ L := by linarith
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  obtain ⟨u, hu_ge1, hpu_gt, hpu_le⟩ :=
    exists_pow_step_gt hp (by decide : 1 ≤ 1) (by simpa using hL_ge1 : ((1 : ℕ) : ℝ) ≤ L)
  simp only [one_mul] at hpu_gt hpu_le
  have hu_prev_le : ((p ^ (u - 1) : ℕ) : ℝ) ≤ L := by
    have hpow : p ^ u = p * p ^ (u - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hu_ge1, pow_succ']
    have hcast : ((p ^ u : ℕ) : ℝ) = (p : ℝ) * ((p ^ (u - 1) : ℕ) : ℝ) := by
      rw [hpow]; push_cast; rfl
    rw [hcast] at hpu_le
    exact le_of_mul_le_mul_left hpu_le (by positivity)
  have hu_log_le : (u : ℝ) ≤ Real.log (n : ℝ) / Real.log (p : ℝ) + 1 := by
    have hlt_n : ((p ^ (u - 1) : ℕ) : ℝ) < (n : ℝ) := hu_prev_le.trans_lt hL_lt_n
    have hlog_le : Real.log ((p : ℝ) ^ (u - 1)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast at hlt_n; exact hlt_n.le)
    rw [Real.log_pow] at hlog_le
    have hdiv : ((u - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log (p : ℝ) :=
      (le_div_iff₀ hlogp).mpr hlog_le
    rw [Nat.cast_sub hu_ge1, Nat.cast_one] at hdiv
    linarith
  obtain ⟨S_dig, hS_fst, hS_card, hS_mod, hS_term⟩ :=
    exists_bounded_digit_clear hp hq hcop hu_ge1 hL_nn hu_prev_le n
  let D : ℕ := ∑ ab ∈ S_dig, evalPair p q ab
  have hD_real_le : (D : ℝ) ≤ (n : ℝ) / 2 := by
    have hQL_nn : 0 ≤ (Q_max : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL_nn
    calc (D : ℝ) = ∑ ab ∈ S_dig, ((evalPair p q ab : ℕ) : ℝ) := by dsimp [D]; push_cast; rfl
      _ ≤ ∑ _ ∈ S_dig, (Q_max : ℝ) * L := Finset.sum_le_sum fun ab hab ↦ (hS_term ab hab).2
      _ = (S_dig.card : ℝ) * ((Q_max : ℝ) * L) := by simp
      _ ≤ ((u * (p - 1) : ℕ) : ℝ) * ((Q_max : ℝ) * L) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) hQL_nn
      _ = (u : ℝ) * (((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) * L) := by push_cast; ring
      _ ≤ (Real.log (n : ℝ) / Real.log (p : ℝ) + 1) *
            (((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) * L) :=
            mul_le_mul_of_nonneg_right hu_log_le (by positivity)
      _ = ((Real.log (n : ℝ) / Real.log (p : ℝ)) + 1) *
            ((p - 1 : ℕ) : ℝ) * (Q_max : ℝ) * L := by ring
      _ ≤ (n : ℝ) / 2 := h_sum_bnd
  have hD_le_n : D ≤ n := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (D : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hdvd : p ^ u ∣ n - D := (Nat.modEq_iff_dvd' hD_le_n).mp hS_mod
  let m : ℕ := (n - D) / p ^ u
  have hm_mul : p ^ u * m = n - D := Nat.mul_div_cancel' hdvd
  have hm_ge_birch : N_birch ≤ m := by
    have hsub_ge : (n : ℝ) / 2 ≤ ((n - D : ℕ) : ℝ) := by
      rw [Nat.cast_sub hD_le_n]; linarith
    have hlog_pos : 0 < (Real.log (n : ℝ)) ^ (1 + ε) := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (hN₀_ge3.trans hn)
      exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
    have hL_mul : (Real.log (n : ℝ)) ^ (1 + ε) * L = (n : ℝ) :=
      mul_div_cancel₀ _ hlog_pos.ne'
    have hbirch_mul : 2 * (p : ℝ) * L * (N_birch : ℝ) ≤ (n : ℝ) := by
      calc 2 * (p : ℝ) * L * (N_birch : ℝ)
          = (2 * (p : ℝ) * (N_birch : ℝ)) * L := by ring
        _ ≤ (Real.log (n : ℝ)) ^ (1 + ε) * L :=
              mul_le_mul_of_nonneg_right h_birch_bnd hL_nn
        _ = (n : ℝ) := hL_mul
    have hpu_pos : (0 : ℝ) < ((p ^ u : ℕ) : ℝ) := by positivity
    have hmul_le : ((p ^ u : ℕ) : ℝ) * (N_birch : ℝ) ≤ ((p ^ u : ℕ) : ℝ) * (m : ℝ) := by
      calc ((p ^ u : ℕ) : ℝ) * (N_birch : ℝ)
          ≤ ((p : ℝ) * L) * (N_birch : ℝ) :=
              mul_le_mul_of_nonneg_right hpu_le (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) / 2 := by linarith
        _ ≤ ((n - D : ℕ) : ℝ) := hsub_ge
        _ = ((p ^ u * m : ℕ) : ℝ) := by rw [hm_mul]
        _ = ((p ^ u : ℕ) : ℝ) * (m : ℝ) := by push_cast; rfl
    exact_mod_cast le_of_mul_le_mul_left hmul_le hpu_pos
  obtain ⟨F_m, hF_m⟩ :=
    (one_le_expRepCount_iff (by omega) (by omega)).mp (hbirch m hm_ge_birch)
  obtain ⟨hF_m_mem, hF_m_sum⟩ := mem_expRepSet_iff.mp hF_m
  let F_dig : Finset ℕ := S_dig.image (evalPair p q)
  let F_top : Finset ℕ := F_m.image (p ^ u * ·)
  have hdisj : Disjoint F_dig F_top := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨ab, hab, rfl⟩
    have ha_lt : ab.1 < u := hS_fst ab hab
    rcases Finset.mem_image.mp hx2 with ⟨y, hy, hy_eq⟩
    obtain ⟨α, β, rfl⟩ := hF_m_mem y hy
    have heq_pow : p ^ (u + α) * q ^ β = p ^ ab.1 * q ^ ab.2 := by
      rw [pow_add, mul_assoc]
      simpa [evalPair_apply] using hy_eq
    have ha_eq := (expPair_inj hp hq hcop heq_pow).1
    omega
  refine ⟨F_dig ∪ F_top, ?_, ?_⟩
  · rw [mem_expRepSet_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (mem_expRepSet_iff.mp (subsetSum_mem_expRepSet hp hq hcop S_dig)).1 x hx
      · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        obtain ⟨α, β, rfl⟩ := hF_m_mem y hy
        rw [← mul_assoc, ← pow_add]
        exact pow_mul_pow_mem_expPairSet p q (u + α) β
    · have hp_pos : 0 < p ^ u := Nat.pow_pos (by omega)
      have hinj_mul : Set.InjOn (p ^ u * ·) F_m := fun x _ y _ h ↦
        Nat.eq_of_mul_eq_mul_left hp_pos h
      have hsum_dig : F_dig.sum id = D :=
        (mem_expRepSet_iff.mp (subsetSum_mem_expRepSet hp hq hcop S_dig)).2
      have hsum_top : F_top.sum id = p ^ u * m := by
        dsimp only [F_top]
        rw [Finset.sum_image hinj_mul]
        simp only [id_eq]
        rw [← Finset.mul_sum]
        simpa using congrArg (p ^ u * ·) hF_m_sum
      rw [Finset.sum_union hdisj, hsum_dig, hsum_top, hm_mul]
      omega
  · intro x hx
    rw [one_mul]
    change L < (x : ℝ)
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨ab, hab, rfl⟩
      exact (hS_term ab hab).1
    · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hy_pos : 1 ≤ y := pos_of_mem_expPairSet (by omega) (by omega) (hF_m_mem y hy)
      have hle_nat : p ^ u ≤ p ^ u * y := Nat.le_mul_of_pos_right _ hy_pos
      exact hpu_gt.trans_le (by exact_mod_cast hle_nat)

end Papers.arxiv_2503_11676
