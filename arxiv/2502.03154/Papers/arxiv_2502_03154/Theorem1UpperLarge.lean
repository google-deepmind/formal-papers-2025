module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03154.Theorem1UpperAux

import Papers.arxiv_2502_03154.SeriesAux

/-!
# Large-Growth Cases of the Single-Sequence Upper Bound

This module proves the two cases of the upper bound lemma in Section 3 of *Infinite products with
algebraic numbers* by Simon Kristensen and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`) in
which `x_n ≥ 2 ^ n` eventually, verified under standard Lean axioms:

- `Papers.arxiv_2502_03154.upper_bound_caseA`: `u_n = log_2(x_n) / E_n` is unbounded above.
- `Papers.arxiv_2502_03154.upper_bound_caseB`: `u_n` is bounded above and does not converge,
  handled via the weighted Cesàro recurrence
  `S_{N+1} - S_N = (D_N / (D_N + 1)) (u_{N+1} - S_N)`.

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 3):
  Cases 1 and 2 in the proof of Lemma 16 (`lem:upper bound 1`, lines 445–851).
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set
open scoped Topology

/-- Case A of the upper bound lemma: `x_n ≥ 2 ^ n` eventually (giving the exponential tail bound)
and `u_n = log_2(x_n) / E_n` is unbounded above. -/
theorem upper_bound_caseA {D : ℕ} (hD : 1 ≤ D) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {α : ℕ → ℂ} (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n))
    {x b : ℕ → ℝ} (hx1 : ∀ n, 1 ≤ n → 1 ≤ x n)
    {N_base : ℕ}
    (htail : ∀ N : ℕ, N_base ≤ N →
      ∑' k : ℕ, b (N + k + 1) / x (N + k + 1) ≤
        (2 : ℝ) ^ (2 * (Real.logb 2 (x (N + 1))) ^ a) / x (N + 1))
    (hunb : ∀ B : ℝ, ∃ n : ℕ, 1 ≤ n ∧ B < Real.logb 2 (x n) / (towerExp α D n : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ N : ℕ, max M N_base ≤ N ∧ 1 ≤ N ∧
      ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
        (∑' k : ℕ, b (N + k + 1) / x (N + k + 1)) < δ := by
  let u : ℕ → ℝ := fun n ↦ Real.logb 2 (x n) / (towerExp α D n : ℝ)
  have hlim_top : Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun y hy ↦ ?_
    cases y with
    | top => exact absurd rfl hy.ne
    | bot => exact bot_lt_iff_ne_bot.mpr (by
        intro hbot
        have hlt : Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop < (0 : EReal) := by
          rw [hbot]; exact EReal.bot_lt_coe 0
        have hev := Filter.eventually_lt_of_limsup_lt hlt
        obtain ⟨K, hK⟩ := eventually_atTop.mp hev
        have huK : (0 : ℝ) ≤ u (max K 1) := by
          dsimp only [u]
          exact div_nonneg (Real.logb_nonneg one_lt_two (hx1 _ (le_max_right _ _)))
            (Nat.cast_nonneg _)
        have hltK : (u (max K 1) : EReal) < (0 : EReal) := hK (max K 1) (le_max_left _ _)
        exact (EReal.coe_lt_coe_iff.mp hltK).not_ge huK)
    | coe r =>
      have hfreq : ∃ᶠ n in atTop, ((r + 1 : ℝ) : EReal) ≤ (u n : EReal) := by
        rw [Filter.frequently_atTop]
        intro K
        set B : ℝ := max (r + 1)
          ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ u)
        obtain ⟨n, hn1, hBn⟩ := hunb B
        have hnK : K ≤ n := by
          by_contra! hlt
          have hmem : n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
          have hle := (Finset.le_sup' u hmem).trans (le_max_right (r + 1) _)
          linarith
        exact ⟨n, hnK, EReal.coe_le_coe_iff.mpr ((le_max_left _ _).trans hBn.le)⟩
      have hle := Filter.le_limsup_of_frequently_le hfreq
      exact (EReal.coe_lt_coe_iff.mpr (by linarith : r < r + 1)).trans_le hle
  obtain ⟨n₁, hn₁1, hun₁⟩ := hunb 1
  obtain ⟨N_p1, -, hN_p1⟩ := eventually_poly_le_rpow_two_pow (sub_pos.mpr ha1) 8
  obtain ⟨N_p2, -, hN_p2⟩ :=
    eventually_poly_le_rpow_two_pow zero_lt_one (2 * (|Real.logb 2 δ| + 1))
  set M_req : ℕ := max (max M N_base) (max n₁ (max N_p1 N_p2))
  have hinf := infinite_jump_one_add_inv_sq hlim_top
  obtain ⟨N, ⟨hN1, hjump⟩, hNM⟩ := (Set.infinite_iff_exists_gt.mp hinf) M_req
  have hN_ge_base : N_base ≤ N := ((le_max_right M N_base).trans (le_max_left _ _)).trans hNM.le
  have hN_ge_M : max M N_base ≤ N := (le_max_left _ _).trans hNM.le
  have hN_ge_n₁ : n₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hNM.le
  have hN_ge_p1 : N_p1 ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hNM.le
  have hN_ge_p2 : N_p2 ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hNM.le
  refine ⟨N, hN_ge_M, hN1, ?_⟩
  let hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩
  set M_N : ℝ := (Finset.Icc 1 N).sup' hne u
  have hMN_ge1 : 1 ≤ M_N :=
    hun₁.le.trans (Finset.le_sup' u (Finset.mem_Icc.mpr ⟨hn₁1, hN_ge_n₁⟩))
  have huN1_gt : M_N < u (N + 1) := by
    have hfac : 1 ≤ 1 + 1 / (N : ℝ) ^ 2 := le_add_of_nonneg_right (by positivity)
    calc M_N ≤ (1 + 1 / (N : ℝ) ^ 2) * M_N := le_mul_of_one_le_left (by linarith) hfac
      _ < u (N + 1) := hjump
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 + 1 := by positivity
  have hMN_lt : M_N ≤ ((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 + 1)) * u (N + 1) := by
    have hfac : 1 + 1 / (N : ℝ) ^ 2 = ((N : ℝ) ^ 2 + 1) / (N : ℝ) ^ 2 := by
      field_simp [hN2_pos.ne']
    rw [hfac] at hjump
    have hmul : ((N : ℝ) ^ 2 + 1) * M_N < (N : ℝ) ^ 2 * u (N + 1) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hN2_pos] at hjump
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hN21_pos]
    linarith
  have hE_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < (towerExp α D n : ℝ) := by
    have : 1 ≤ towerExp α D n :=
      (Nat.one_le_pow _ _ zero_lt_two).trans (two_pow_le_towerExp hD hα hn)
    exact_mod_cast this
  have hsum_log : ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) ≤ (towerWeight α D N : ℝ) * M_N := by
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
        Real.logb 2 (x n) ≤ ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * M_N := by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hEn : (0 : ℝ) < (towerExp α D n : ℝ) := hE_pos n hn1
      have hlog_eq : Real.logb 2 (x n) = (towerExp α D n : ℝ) * u n := by
        dsimp only [u]; field_simp [hEn.ne']
      have hDpow : (1 : ℝ) ≤ (D ^ (N - n) : ℕ) := by exact_mod_cast Nat.one_le_pow (N - n) D hD
      rw [hlog_eq, Nat.cast_mul]
      calc (towerExp α D n : ℝ) * u n ≤ (towerExp α D n : ℝ) * M_N :=
            mul_le_mul_of_nonneg_left (Finset.le_sup' u hn) hEn.le
        _ ≤ ((D ^ (N - n) : ℕ) : ℝ) * (towerExp α D n : ℝ) * M_N :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hEn.le hDpow) (by linarith)
    calc ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)
        ≤ ∑ n ∈ Finset.Icc 1 N, ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * M_N :=
          Finset.sum_le_sum hterm
      _ = ((∑ n ∈ Finset.Icc 1 N, D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * M_N := by
          rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (towerWeight α D N : ℝ) * M_N := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast sum_towerExp_le_towerWeight α D N
  have hE_succ : (towerExp α D (N + 1) : ℝ) =
      ((D * seqAbsDeg α N : ℕ) : ℝ) * (towerWeight α D N : ℝ) := by
    exact_mod_cast (towerExp_succ_eq_and_towerWeight_succ α D hN1).1
  set L : ℝ := Real.logb 2 (x (N + 1))
  have hL_eq : L = (towerExp α D (N + 1) : ℝ) * u (N + 1) := by
    dsimp only [L, u]
    have hE1 := hE_pos (N + 1) (by omega)
    field_simp [hE1.ne']
  have hL_ge_2pow : (2 : ℝ) ^ (N - 1) ≤ L := by
    have hE_ge : (2 : ℝ) ^ (N - 1) ≤ (towerExp α D (N + 1) : ℝ) := by
      have h1 : 2 ^ (N - 1) ≤ 2 ^ N := Nat.pow_le_pow_right zero_lt_two (Nat.sub_le N 1)
      have h2 : 2 ^ N ≤ towerExp α D (N + 1) := by
        simpa using two_pow_le_towerExp hD hα (show 1 ≤ N + 1 by omega)
      exact_mod_cast h1.trans h2
    rw [hL_eq]
    exact hE_ge.trans (le_mul_of_one_le_right (by positivity) (hMN_ge1.trans huN1_gt.le))
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge_2pow
  have hgap : (1 / ((N : ℝ) ^ 2 + 1)) * L ≤
      L - ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) := by
    have hprod_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) ≤
        ((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 + 1)) * L := by
      calc ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)
          ≤ ((D * seqAbsDeg α N : ℕ) : ℝ) * ((towerWeight α D N : ℝ) * M_N) :=
            mul_le_mul_of_nonneg_left hsum_log (Nat.cast_nonneg _)
        _ = (towerExp α D (N + 1) : ℝ) * M_N := by rw [← mul_assoc, ← hE_succ]
        _ ≤ (towerExp α D (N + 1) : ℝ) * (((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 + 1)) * u (N + 1)) :=
            mul_le_mul_of_nonneg_left hMN_lt (Nat.cast_nonneg _)
        _ = ((N : ℝ) ^ 2 / ((N : ℝ) ^ 2 + 1)) * L := by rw [hL_eq]; ring
    have hsplit_one : (1 : ℝ) - (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 + 1) = 1 / ((N : ℝ) ^ 2 + 1) := by
      field_simp [hN21_pos.ne']; ring
    nlinarith
  have hterm2 : 2 * L ^ a ≤ (1 / (4 * ((N : ℝ) ^ 2 + 1))) * L := by
    have hpow : 8 * ((N : ℝ) ^ 2 + 1) ≤ L ^ (1 - a) := by
      have h1 : 8 * ((N : ℝ) ^ 2 + 1) ≤ 8 * ((N : ℝ) ^ 2 + 1) ^ 2 := by nlinarith
      exact h1.trans ((hN_p1 N hN_ge_p1).trans
        (rpow_le_rpow (by positivity) hL_ge_2pow (sub_pos.mpr ha1).le))
    have hmul : 8 * ((N : ℝ) ^ 2 + 1) * L ^ a ≤ L := by
      calc 8 * ((N : ℝ) ^ 2 + 1) * L ^ a ≤ L ^ (1 - a) * L ^ a :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = L := by rw [← rpow_add hL_pos, sub_add_cancel, rpow_one]
    have : 0 < 4 * ((N : ℝ) ^ 2 + 1) := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ this]
    linarith
  have hterm1 : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a ≤
      (1 / (4 * ((N : ℝ) ^ 2 + 1))) * L := by
    set V : ℝ := (towerExp α D N : ℝ) * u (N + 1)
    have hV_ge : (2 : ℝ) ^ (N - 1) ≤ V := by
      have hE_ge : (2 : ℝ) ^ (N - 1) ≤ (towerExp α D N : ℝ) := by
        exact_mod_cast two_pow_le_towerExp hD hα hN1
      exact hE_ge.trans (le_mul_of_one_le_right (by positivity) (hMN_ge1.trans huN1_gt.le))
    have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_ge
    have hlogN_le : Real.logb 2 (x N) ≤ V := by
      have hEN := hE_pos N hN1
      have hlog_eq : Real.logb 2 (x N) = (towerExp α D N : ℝ) * u N := by
        dsimp only [u]; field_simp [hEN.ne']
      rw [hlog_eq]
      have huN_le : u N ≤ u (N + 1) :=
        (Finset.le_sup' u (Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩)).trans huN1_gt.le
      exact mul_le_mul_of_nonneg_left huN_le hEN.le
    have hpow : 4 * ((N : ℝ) ^ 2 + 1) * (N : ℝ) ^ 2 ≤ V ^ (1 - a) := by
      have h1 : 4 * ((N : ℝ) ^ 2 + 1) * (N : ℝ) ^ 2 ≤ 8 * ((N : ℝ) ^ 2 + 1) ^ 2 := by nlinarith
      exact h1.trans ((hN_p1 N hN_ge_p1).trans
        (rpow_le_rpow (by positivity) hV_ge (sub_pos.mpr ha1).le))
    have hNV : (N : ℝ) ^ 2 * V ^ a ≤ (1 / (4 * ((N : ℝ) ^ 2 + 1))) * V := by
      have hmul : 4 * ((N : ℝ) ^ 2 + 1) * ((N : ℝ) ^ 2 * V ^ a) ≤ V := by
        calc 4 * ((N : ℝ) ^ 2 + 1) * ((N : ℝ) ^ 2 * V ^ a)
            = (4 * ((N : ℝ) ^ 2 + 1) * (N : ℝ) ^ 2) * V ^ a := by ring
          _ ≤ V ^ (1 - a) * V ^ a := mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = V := by rw [← rpow_add hV_pos, sub_add_cancel, rpow_one]
      have : 0 < 4 * ((N : ℝ) ^ 2 + 1) := by positivity
      rw [one_div_mul_eq_div, le_div_iff₀ this]
      linarith
    have hDD_V_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * V ≤ L := by
      rw [hL_eq]
      have hE_le : ((D * seqAbsDeg α N * towerExp α D N : ℕ) : ℝ) ≤
          (towerExp α D (N + 1) : ℝ) := by
        exact_mod_cast mul_seqAbsDeg_mul_towerExp_le_succ (α := α) (D := D) hN1
      rw [Nat.cast_mul] at hE_le
      calc ((D * seqAbsDeg α N : ℕ) : ℝ) * V
          = (((D * seqAbsDeg α N : ℕ) : ℝ) * (towerExp α D N : ℝ)) * u (N + 1) := by ring
        _ ≤ (towerExp α D (N + 1) : ℝ) * u (N + 1) :=
            mul_le_mul_of_nonneg_right hE_le (by linarith)
    calc ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a
        ≤ ((D * seqAbsDeg α N : ℕ) : ℝ) * ((N : ℝ) ^ 2 * V ^ a) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Nat.cast_nonneg _)
          exact rpow_le_rpow (Real.logb_nonneg one_lt_two (hx1 N hN1)) hlogN_le ha0.le
      _ ≤ ((D * seqAbsDeg α N : ℕ) : ℝ) * ((1 / (4 * ((N : ℝ) ^ 2 + 1))) * V) :=
          mul_le_mul_of_nonneg_left hNV (Nat.cast_nonneg _)
      _ = (1 / (4 * ((N : ℝ) ^ 2 + 1))) * (((D * seqAbsDeg α N : ℕ) : ℝ) * V) := by ring
      _ ≤ (1 / (4 * ((N : ℝ) ^ 2 + 1))) * L :=
          mul_le_mul_of_nonneg_left hDD_V_le (by positivity)
  set Expo : ℝ := ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a +
      ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) +
      2 * L ^ a - L
  have hExpo_lt : Expo < Real.logb 2 δ := by
    have h1 : Expo ≤ -(1 / (2 * ((N : ℝ) ^ 2 + 1))) * L := by
      dsimp only [Expo]
      have : (1 / ((N : ℝ) ^ 2 + 1)) * L - (1 / (4 * ((N : ℝ) ^ 2 + 1))) * L -
          (1 / (4 * ((N : ℝ) ^ 2 + 1))) * L = (1 / (2 * ((N : ℝ) ^ 2 + 1))) * L := by
        field_simp [hN21_pos.ne']; ring
      linarith
    have h2 : |Real.logb 2 δ| + 1 ≤ (1 / (2 * ((N : ℝ) ^ 2 + 1))) * L := by
      have hp2 := hN_p2 N hN_ge_p2
      rw [rpow_one] at hp2
      have hsq : ((N : ℝ) ^ 2 + 1) ≤ ((N : ℝ) ^ 2 + 1) ^ 2 := by nlinarith
      have hmul : 2 * (|Real.logb 2 δ| + 1) * ((N : ℝ) ^ 2 + 1) ≤ L := by
        calc 2 * (|Real.logb 2 δ| + 1) * ((N : ℝ) ^ 2 + 1)
            ≤ 2 * (|Real.logb 2 δ| + 1) * ((N : ℝ) ^ 2 + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ ≤ (2 : ℝ) ^ (N - 1) := hp2
          _ ≤ L := hL_ge_2pow
      have hpos : 0 < 2 * ((N : ℝ) ^ 2 + 1) := by positivity
      rw [one_div_mul_eq_div, le_div_iff₀ hpos]
      linarith
    have habs : -|Real.logb 2 δ| ≤ Real.logb 2 δ := neg_abs_le _
    linarith
  have hxN1_pos : 0 < x (N + 1) := zero_lt_one.trans_le (hx1 (N + 1) (by omega))
  have hprod_eq : ∏ n ∈ Finset.Icc 1 N, x n =
      (2 : ℝ) ^ (∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)) :=
    prod_Icc_eq_two_rpow_sum_logb fun n hn ↦ zero_lt_one.trans_le (hx1 n (Finset.mem_Icc.mp hn).1)
  have hQ_eq : ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
        ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
      ((2 : ℝ) ^ (2 * L ^ a) / x (N + 1)) = (2 : ℝ) ^ Expo := by
    rw [hprod_eq, ← rpow_add zero_lt_two, ← rpow_natCast, ← rpow_mul zero_le_two,
      show (2 : ℝ) ^ (2 * L ^ a) / x (N + 1) = (2 : ℝ) ^ (2 * L ^ a - L) by
        rw [rpow_sub zero_lt_two, rpow_logb zero_lt_two one_lt_two.ne' hxN1_pos],
      ← rpow_add zero_lt_two]
    congr 1; dsimp only [Expo]; ring
  calc ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
        (∑' k : ℕ, b (N + k + 1) / x (N + k + 1))
      ≤ ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
        ((2 : ℝ) ^ (2 * L ^ a) / x (N + 1)) := by
          refine mul_le_mul_of_nonneg_left (htail N hN_ge_base) (pow_nonneg (mul_nonneg ?_ ?_) _)
          · positivity
          · exact Finset.prod_nonneg fun n hn ↦ zero_le_one.trans (hx1 n (Finset.mem_Icc.mp hn).1)
    _ = (2 : ℝ) ^ Expo := hQ_eq
    _ < (2 : ℝ) ^ Real.logb 2 δ := rpow_lt_rpow_of_exponent_lt one_lt_two hExpo_lt
    _ = δ := rpow_logb zero_lt_two one_lt_two.ne' hδ

private noncomputable def cesaroS (α : ℕ → ℂ) (D : ℕ) (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * u n) /
    (towerWeight α D N : ℝ)

private lemma cesaroS_step {D : ℕ} (hD : 1 ≤ D) {α : ℕ → ℂ}
    (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n)) (u : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    cesaroS α D u (N + 1) = (1 / ((seqAbsDeg α N : ℝ) + 1)) * cesaroS α D u N +
      ((seqAbsDeg α N : ℝ) / ((seqAbsDeg α N : ℝ) + 1)) * u (N + 1) := by
  have hWN_pos : (0 : ℝ) < (towerWeight α D N : ℝ) := by
    have : 1 ≤ towerWeight α D N :=
      (Nat.one_le_pow _ _ zero_lt_two).trans (two_pow_le_towerWeight hD hα hN)
    exact_mod_cast this
  have hE_eq : (towerExp α D (N + 1) : ℝ) =
      (D : ℝ) * (seqAbsDeg α N : ℝ) * (towerWeight α D N : ℝ) := by
    exact_mod_cast (towerExp_succ_eq_and_towerWeight_succ α D hN).1
  have hW_eq : (towerWeight α D (N + 1) : ℝ) =
      (D : ℝ) * ((seqAbsDeg α N : ℝ) + 1) * (towerWeight α D N : ℝ) := by
    exact_mod_cast (towerWeight_succ_eq :
      towerWeight α D (N + 1) = D * (seqAbsDeg α N + 1) * towerWeight α D N)
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
  have hsum_split : ∑ n ∈ Finset.Icc 1 (N + 1),
        ((D ^ (N + 1 - n) * towerExp α D n : ℕ) : ℝ) * u n =
      (D : ℝ) * (∑ n ∈ Finset.Icc 1 N,
        ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * u n) +
      (towerExp α D (N + 1) : ℝ) * u (N + 1) := by
    rw [hIcc, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, one_mul, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [show N + 1 - n = (N - n) + 1 by omega, pow_succ']
    push_cast; ring
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDN1_pos : (0 : ℝ) < (seqAbsDeg α N : ℝ) + 1 := by positivity
  dsimp only [cesaroS]
  rw [hsum_split, hE_eq, hW_eq]
  field_simp [hD_pos.ne', hDN1_pos.ne', hWN_pos.ne']
where
  towerWeight_succ_eq : towerWeight α D (N + 1) = D * (seqAbsDeg α N + 1) * towerWeight α D N :=
    (towerExp_succ_eq_and_towerWeight_succ α D hN).2

private lemma cesaroS_upper {D : ℕ} (hD : 1 ≤ D) {α : ℕ → ℂ}
    (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n)) {u : ℕ → ℝ} {B L₂ η : ℝ}
    (hB1 : 1 ≤ B) (hB : ∀ n : ℕ, 1 ≤ n → u n ≤ B) (hL₂_nn : 0 ≤ L₂) (hη : 0 < η)
    {N₁' : ℕ} (hN₁'1 : 1 ≤ N₁') (hN₁' : ∀ n ≥ N₁', u n < L₂ + η)
    {N : ℕ} (hN : N₁' + Nat.ceil (B / η) + 1 ≤ N) :
    cesaroS α D u N ≤ L₂ + 2 * η := by
  have hN1 : 1 ≤ N := by omega
  have hN1N : N₁' ≤ N := by omega
  have hIcc_split : Finset.Icc 1 N = Finset.Icc 1 N₁' ∪ Finset.Icc (N₁' + 1) N := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N₁') (Finset.Icc (N₁' + 1) N) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1 hj2; omega
  have hWN_pos : (0 : ℝ) < (towerWeight α D N : ℝ) := by
    have : 1 ≤ towerWeight α D N :=
      (Nat.one_le_pow _ _ zero_lt_two).trans (two_pow_le_towerWeight hD hα hN1)
    exact_mod_cast this
  have hpart1 : ∑ n ∈ Finset.Icc 1 N₁',
      ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * u n ≤
      B * ((D ^ (N - N₁') * towerWeight α D N₁' : ℕ) : ℝ) := by
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N₁') :
        ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * u n ≤
          B * ((D ^ (N - N₁') * (D ^ (N₁' - n) * towerExp α D n) : ℕ) : ℝ) := by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn2 : n ≤ N₁' := (Finset.mem_Icc.mp hn).2
      have hpow : D ^ (N - n) = D ^ (N - N₁') * D ^ (N₁' - n) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB n hn1) (Nat.cast_nonneg _)
    calc ∑ n ∈ Finset.Icc 1 N₁', ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * u n
        ≤ ∑ n ∈ Finset.Icc 1 N₁',
            B * ((D ^ (N - N₁') * (D ^ (N₁' - n) * towerExp α D n) : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = B * ((D ^ (N - N₁') *
            ∑ n ∈ Finset.Icc 1 N₁', D ^ (N₁' - n) * towerExp α D n : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast [Finset.mul_sum]; rfl
      _ ≤ B * ((D ^ (N - N₁') * towerWeight α D N₁' : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact_mod_cast Nat.mul_le_mul_left _ (sum_towerExp_le_towerWeight α D N₁')
  have hpart2 : ∑ n ∈ Finset.Icc (N₁' + 1) N,
      ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * u n ≤
      (L₂ + η) * (towerWeight α D N : ℝ) := by
    calc ∑ n ∈ Finset.Icc (N₁' + 1) N, ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * u n
        ≤ ∑ n ∈ Finset.Icc (N₁' + 1) N,
            ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * (L₂ + η) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (hN₁' n (by have := (Finset.mem_Icc.mp hn).1; omega)).le (Nat.cast_nonneg _)
      _ = ((∑ n ∈ Finset.Icc (N₁' + 1) N, D ^ (N - n) * towerExp α D n : ℕ) : ℝ) *
            (L₂ + η) := by
          rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (towerWeight α D N : ℝ) * (L₂ + η) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have hsub : Finset.Icc (N₁' + 1) N ⊆ Finset.Icc 1 N :=
            Finset.Icc_subset_Icc_left (by omega)
          have hle : ∑ n ∈ Finset.Icc (N₁' + 1) N, D ^ (N - n) * towerExp α D n ≤
              towerWeight α D N :=
            (Finset.sum_le_sum_of_subset hsub).trans (sum_towerExp_le_towerWeight α D N)
          exact_mod_cast hle
      _ = (L₂ + η) * (towerWeight α D N : ℝ) := mul_comm _ _
  have hW_big : (2 : ℝ) ^ (N - N₁') * ((D ^ (N - N₁') * towerWeight α D N₁' : ℕ) : ℝ) ≤
      (towerWeight α D N : ℝ) := by
    have h := two_mul_D_pow_mul_towerWeight_le (D := D) hα hN₁'1 hN1N
    rw [mul_pow, mul_assoc] at h
    exact_mod_cast h
  have h2_ge : B / η ≤ (2 : ℝ) ^ (N - N₁') := by
    have h1 : B / η ≤ ((N - N₁' : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (B / η) ≤ N - N₁' by omega))
    have h2 : (N - N₁' : ℕ) ≤ 2 ^ (N - N₁') := Nat.le_of_lt Nat.lt_two_pow_self
    exact h1.trans (by exact_mod_cast h2)
  have hratio : B * ((D ^ (N - N₁') * towerWeight α D N₁' : ℕ) : ℝ) /
      (towerWeight α D N : ℝ) ≤ η := by
    rw [div_le_iff₀ hWN_pos]
    have hBη : B ≤ η * (2 : ℝ) ^ (N - N₁') := by
      have := (div_le_iff₀ hη).mp h2_ge; linarith
    calc B * ((D ^ (N - N₁') * towerWeight α D N₁' : ℕ) : ℝ)
        ≤ (η * (2 : ℝ) ^ (N - N₁')) * ((D ^ (N - N₁') * towerWeight α D N₁' : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hBη (Nat.cast_nonneg _)
      _ = η * ((2 : ℝ) ^ (N - N₁') *
            ((D ^ (N - N₁') * towerWeight α D N₁' : ℕ) : ℝ)) := by ring
      _ ≤ η * (towerWeight α D N : ℝ) := mul_le_mul_of_nonneg_left hW_big hη.le
  dsimp only [cesaroS]
  rw [hIcc_split, Finset.sum_union hdisj, add_div]
  have h2 : (∑ n ∈ Finset.Icc (N₁' + 1) N,
        ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * u n) / (towerWeight α D N : ℝ) ≤ L₂ + η :=
    (div_le_iff₀ hWN_pos).mpr hpart2
  have h1 : (∑ n ∈ Finset.Icc 1 N₁',
        ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * u n) / (towerWeight α D N : ℝ) ≤ η :=
    (div_le_div_of_nonneg_right hpart1 hWN_pos.le).trans hratio
  linarith

private lemma caseB_exists_jump {D : ℕ} (hD : 1 ≤ D) {α : ℕ → ℂ}
    (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n)) {u : ℕ → ℝ} {L₁ L₂ : ℝ} (hL₁₂ : L₁ < L₂)
    (hfreq_L₁ : ∃ᶠ n in atTop, u n < L₁ + (L₂ - L₁) / 16)
    (hfreq_L₂ : ∃ᶠ n in atTop, L₂ - (L₂ - L₁) / 16 < u n)
    {N₂ M_req : ℕ} (hM_N₂ : N₂ ≤ M_req)
    (hM_ceil : Nat.ceil (2 / ((L₂ - L₁) / 16)) + 1 ≤ M_req)
    (hS_upper : ∀ N ≥ N₂, cesaroS α D u N ≤ L₂ + 2 * ((L₂ - L₁) / 16)) :
    ∃ N ≥ M_req, 1 / ((N + 1 : ℕ) : ℝ) ^ 2 < u (N + 1) - cesaroS α D u N := by
  set η : ℝ := (L₂ - L₁) / 16
  have hη : 0 < η := by dsimp only [η]; linarith
  by_contra! hno
  obtain ⟨k₂, hk₂_ge, huk₂⟩ := Filter.frequently_atTop.mp hfreq_L₁ (M_req + 1)
  have hk₂_sub : M_req ≤ k₂ - 1 := by omega
  have hSk₂_prev : cesaroS α D u (k₂ - 1) ≤ L₂ + 2 * η := hS_upper (k₂ - 1) (hM_N₂.trans hk₂_sub)
  have hk₂_1 : 1 ≤ k₂ - 1 := by omega
  have hSk₂ : cesaroS α D u k₂ ≤ (L₁ + L₂) / 2 + 3 * η / 2 := by
    have hstep := cesaroS_step hD hα u hk₂_1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k₂)] at hstep
    set lam : ℝ := (seqAbsDeg α (k₂ - 1) : ℝ) / ((seqAbsDeg α (k₂ - 1) : ℝ) + 1)
    have hDN1 : (1 : ℝ) ≤ (seqAbsDeg α (k₂ - 1) : ℝ) := by
      exact_mod_cast one_le_seqAbsDeg hα (k₂ - 1)
    have hlam_ge : 1 / 2 ≤ lam := by
      dsimp only [lam]; rw [le_div_iff₀ (by linarith)]; linarith
    have hlam_lt : lam < 1 := by
      dsimp only [lam]; rw [div_lt_one (by linarith)]; linarith
    have h1mlam : 1 / ((seqAbsDeg α (k₂ - 1) : ℝ) + 1) = 1 - lam := by
      dsimp only [lam]; field_simp [(by linarith : (seqAbsDeg α (k₂ - 1) : ℝ) + 1 ≠ 0)]; ring
    rw [h1mlam] at hstep
    by_cases hcmp : u k₂ ≤ cesaroS α D u (k₂ - 1)
    · nlinarith
    · nlinarith
  obtain ⟨k₁, hk₁_ge, huk₁⟩ := Filter.frequently_atTop.mp hfreq_L₂ (k₂ + 1)
  have htele : ∀ m : ℕ, k₂ ≤ m →
      cesaroS α D u m ≤ cesaroS α D u k₂ + (1 / (k₂ : ℝ) - 1 / (m : ℝ)) := by
    intro m hm
    induction hm with
    | refl => linarith
    | @step j hj ih =>
      have hjM : M_req ≤ j := (Nat.le_succ M_req).trans (hk₂_ge.trans hj)
      have hj1 : 1 ≤ j := (Nat.succ_pos M_req).trans_le (hk₂_ge.trans hj)
      have hstep := cesaroS_step hD hα u hj1
      set lam : ℝ := (seqAbsDeg α j : ℝ) / ((seqAbsDeg α j : ℝ) + 1)
      have hlam0 : 0 < lam := by
        have : (1 : ℝ) ≤ (seqAbsDeg α j : ℝ) := by exact_mod_cast one_le_seqAbsDeg hα j
        dsimp only [lam]; positivity
      have hlam1 : lam ≤ 1 := by
        dsimp only [lam]; rw [div_le_one (by positivity)]; linarith
      have hdiff : cesaroS α D u (j + 1) - cesaroS α D u j =
          lam * (u (j + 1) - cesaroS α D u j) := by
        have h1mlam : 1 / ((seqAbsDeg α j : ℝ) + 1) = 1 - lam := by
          dsimp only [lam]; field_simp [(by positivity : (seqAbsDeg α j : ℝ) + 1 ≠ 0)]; ring
        rw [hstep, h1mlam]; ring
      have hinc : cesaroS α D u (j + 1) - cesaroS α D u j ≤ 1 / ((j + 1 : ℕ) : ℝ) ^ 2 := by
        rw [hdiff]
        by_cases hpos : 0 ≤ u (j + 1) - cesaroS α D u j
        · exact (mul_le_of_le_one_left hpos hlam1).trans (hno j hjM)
        · have hle0 : lam * (u (j + 1) - cesaroS α D u j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hlam0.le (by linarith)
          exact hle0.trans (by positivity)
      have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hinv : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
        have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hsub : 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
          field_simp [hjR.ne']; ring
        rw [hsub]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
  have hSk₁_prev : cesaroS α D u (k₁ - 1) ≤ cesaroS α D u k₂ + 1 / (k₂ : ℝ) := by
    have h1 := htele (k₁ - 1) (by omega)
    have h2 : (0 : ℝ) ≤ 1 / ((k₁ - 1 : ℕ) : ℝ) := by positivity
    linarith
  have hk₂_big : 2 / η ≤ (k₂ : ℝ) := by
    have h1 : Nat.ceil (2 / η) ≤ k₂ := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hinv_k₂ : 1 / (k₂ : ℝ) ≤ η / 2 := by
    have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
    rw [div_le_iff₀ hk₂_pos]
    have := (div_le_iff₀ hη).mp hk₂_big
    linarith
  have hno_k₁ := hno (k₁ - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k₁)] at hno_k₁
  have hinv_k₁ : 1 / (k₁ : ℝ) ^ 2 ≤ 1 / (k₂ : ℝ) := by
    have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
    have hle : (k₂ : ℝ) ≤ (k₁ : ℝ) ^ 2 := by
      have h1 : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : k₂ ≤ k₁)
      have h2 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₁)
      nlinarith
    exact one_div_le_one_div_of_le hk₂_pos hle
  have hcontra : u k₁ - cesaroS α D u (k₁ - 1) > η := by dsimp only [η] at *; linarith
  linarith

/-- Case B of the upper bound lemma: `x_n ≥ 2 ^ n` eventually and `u_n = log_2(x_n) / E_n` is
bounded above but does not converge. -/
theorem upper_bound_caseB {D : ℕ} (hD : 1 ≤ D) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {α : ℕ → ℂ} (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n))
    {x b : ℕ → ℝ} (hx1 : ∀ n, 1 ≤ n → 1 ≤ x n)
    {N_base : ℕ} (hN_base1 : 2 ≤ N_base)
    (htail : ∀ N : ℕ, N_base ≤ N →
      ∑' k : ℕ, b (N + k + 1) / x (N + k + 1) ≤
        (2 : ℝ) ^ (2 * (Real.logb 2 (x (N + 1))) ^ a) / x (N + 1))
    {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ n : ℕ, 1 ≤ n → Real.logb 2 (x n) / (towerExp α D n : ℝ) ≤ B)
    (hdiv_u : ¬ ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ Real.logb 2 (x n) / (towerExp α D n : ℝ)) atTop (𝓝 L))
    {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ N : ℕ, max M N_base ≤ N ∧ 1 ≤ N ∧
      ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
        (∑' k : ℕ, b (N + k + 1) / x (N + k + 1)) < δ := by
  let u : ℕ → ℝ := fun n ↦ Real.logb 2 (x n) / (towerExp α D n : ℝ)
  have hu0 (n : ℕ) (hn : 1 ≤ n) : 0 ≤ u n :=
    div_nonneg (Real.logb_nonneg one_lt_two (hx1 n hn)) (Nat.cast_nonneg _)
  have hbu : IsBoundedUnder (· ≤ ·) atTop u := ⟨B, eventually_atTop.mpr ⟨1, hB⟩⟩
  have hbl : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, eventually_atTop.mpr ⟨1, hu0⟩⟩
  have hcu : IsCoboundedUnder (· ≤ ·) atTop u := hbl.isCoboundedUnder_le
  have hcl : IsCoboundedUnder (· ≥ ·) atTop u := hbu.isCoboundedUnder_ge
  set L₁ : ℝ := Filter.liminf u atTop
  set L₂ : ℝ := Filter.limsup u atTop
  have hL₁0 : 0 ≤ L₁ := Filter.le_liminf_of_le hcl (eventually_atTop.mpr ⟨1, hu0⟩)
  have hL₁₂_le : L₁ ≤ L₂ := Filter.liminf_le_limsup hbu hbl
  have hL₁₂ : L₁ < L₂ := lt_of_le_of_ne hL₁₂_le fun heq ↦
    hdiv_u ⟨L₁, tendsto_of_le_liminf_of_limsup_le le_rfl heq.ge hbu hbl⟩
  set η : ℝ := (L₂ - L₁) / 16
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨N₁, hN₁_raw⟩ := eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt (by linarith : L₂ < L₂ + η) hbu)
  set N₁' : ℕ := max N₁ 1
  have hN₁'1 : 1 ≤ N₁' := le_max_right _ _
  have hN₁' : ∀ n ≥ N₁', u n < L₂ + η := fun n hn ↦ hN₁_raw n ((le_max_left _ _).trans hn)
  have hfreq_L₁ : ∃ᶠ n in atTop, u n < L₁ + η :=
    Filter.frequently_lt_of_liminf_lt hcl (by linarith : L₁ < L₁ + η)
  have hfreq_L₂ : ∃ᶠ n in atTop, L₂ - η < u n :=
    Filter.frequently_lt_of_lt_limsup hcu (by linarith : L₂ - η < L₂)
  set N₂ : ℕ := N₁' + Nat.ceil (B / η) + 1
  have hS_upper (N : ℕ) (hN : N₂ ≤ N) : cesaroS α D u N ≤ L₂ + 2 * η :=
    cesaroS_upper hD hα hB1 hB (hL₁0.trans hL₁₂_le) hη hN₁'1 hN₁' hN
  obtain ⟨N_p1, -, hN_p1⟩ := eventually_poly_le_rpow_two_pow (sub_pos.mpr ha1) (32 * B ^ a)
  obtain ⟨N_p2, -, hN_p2⟩ :=
    eventually_poly_le_rpow_two_pow zero_lt_one (8 * (|Real.logb 2 δ| + 1))
  set M_req : ℕ := max (max M N_base) (max N₂ (max (Nat.ceil (2 / η) + 1) (max N_p1 N_p2)))
  obtain ⟨N, hNM_req, hjump⟩ := caseB_exists_jump hD hα hL₁₂ hfreq_L₁ hfreq_L₂
    (N₂ := N₂) (M_req := M_req)
    ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hS_upper
  have hN_ge_M : max M N_base ≤ N := by omega
  have hN_ge_base : N_base ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_ge_p1 : N_p1 ≤ N := by omega
  have hN_ge_p2 : N_p2 ≤ N := by omega
  refine ⟨N, hN_ge_M, hN1, ?_⟩
  have hWN_pos : (0 : ℝ) < (towerWeight α D N : ℝ) := by
    have : 1 ≤ towerWeight α D N :=
      (Nat.one_le_pow _ _ zero_lt_two).trans (two_pow_le_towerWeight hD hα hN1)
    exact_mod_cast this
  have hE_succ : (towerExp α D (N + 1) : ℝ) =
      ((D * seqAbsDeg α N : ℕ) : ℝ) * (towerWeight α D N : ℝ) := by
    exact_mod_cast (towerExp_succ_eq_and_towerWeight_succ α D hN1).1
  have hE_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < (towerExp α D n : ℝ) := by
    have : 1 ≤ towerExp α D n :=
      (Nat.one_le_pow _ _ zero_lt_two).trans (two_pow_le_towerExp hD hα hn)
    exact_mod_cast this
  have hsum_le_S : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) ≤
      (towerExp α D (N + 1) : ℝ) * cesaroS α D u N := by
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) ≤
        (towerWeight α D N : ℝ) * cesaroS α D u N := by
      dsimp only [cesaroS]
      rw [mul_div_cancel₀ _ hWN_pos.ne']
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hEn := hE_pos n hn1
      have hlog_eq : Real.logb 2 (x n) = (towerExp α D n : ℝ) * u n := by
        dsimp only [u]; field_simp [hEn.ne']
      have hDpow : (1 : ℝ) ≤ (D ^ (N - n) : ℕ) := by exact_mod_cast Nat.one_le_pow (N - n) D hD
      rw [hlog_eq, Nat.cast_mul, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hEn.le (hu0 n hn1)) hDpow
    calc ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)
        ≤ ((D * seqAbsDeg α N : ℕ) : ℝ) * ((towerWeight α D N : ℝ) * cesaroS α D u N) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = (towerExp α D (N + 1) : ℝ) * cesaroS α D u N := by rw [← mul_assoc, ← hE_succ]
  set L : ℝ := Real.logb 2 (x (N + 1))
  have hL_eq : L = (towerExp α D (N + 1) : ℝ) * u (N + 1) := by
    dsimp only [L, u]; have := hE_pos (N + 1) (by omega); field_simp [this.ne']
  have hgap : (towerExp α D (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤
      L - ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) := by
    have h1 : (towerExp α D (N + 1) : ℝ) * (1 / ((N + 1 : ℕ) : ℝ) ^ 2) ≤
        (towerExp α D (N + 1) : ℝ) * (u (N + 1) - cesaroS α D u N) :=
      mul_le_mul_of_nonneg_left hjump.le (Nat.cast_nonneg _)
    rw [mul_one_div, mul_sub, ← hL_eq] at h1
    linarith
  have hE1_ge : (2 : ℝ) ^ (N - 1) ≤ (towerExp α D (N + 1) : ℝ) := by
    have h1 : 2 ^ (N - 1) ≤ 2 ^ N := Nat.pow_le_pow_right zero_lt_two (Nat.sub_le N 1)
    have h2 : 2 ^ N ≤ towerExp α D (N + 1) := by
      simpa using two_pow_le_towerExp hD hα (show 1 ≤ N + 1 by omega)
    exact_mod_cast h1.trans h2
  have hEN_ge : (2 : ℝ) ^ (N - 1) ≤ (towerExp α D N : ℝ) := by
    exact_mod_cast two_pow_le_towerExp hD hα hN1
  have hN1sq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((N : ℝ) ^ 2 + 1) := by
    have : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [this]; nlinarith
  have hterm2 : 2 * L ^ a ≤ (towerExp α D (N + 1) : ℝ) / (4 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    have hL_le : L ≤ B * (towerExp α D (N + 1) : ℝ) := by
      rw [hL_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB (N + 1) (by omega)) (Nat.cast_nonneg _)
    have hpow : 8 * B ^ a * ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (towerExp α D (N + 1) : ℝ) ^ (1 - a) := by
      have h1 : 8 * B ^ a * ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (32 * B ^ a) * ((N : ℝ) ^ 2 + 1) ^ 2 := by
        have hsq : ((N : ℝ) ^ 2 + 1) ≤ ((N : ℝ) ^ 2 + 1) ^ 2 := by nlinarith
        have hBa : 0 ≤ B ^ a := by positivity
        nlinarith
      exact h1.trans ((hN_p1 N hN_ge_p1).trans
        (rpow_le_rpow (by positivity) hE1_ge (sub_pos.mpr ha1).le))
    have hE1_pos := hE_pos (N + 1) (by omega)
    have hmul : 4 * ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * L ^ a) ≤ (towerExp α D (N + 1) : ℝ) := by
      calc 4 * ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * L ^ a)
          ≤ 4 * ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * (B * (towerExp α D (N + 1) : ℝ)) ^ a) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (rpow_le_rpow (Real.logb_nonneg one_lt_two (hx1 _ (by omega))) hL_le ha0.le)
                zero_le_two)
              (by positivity)
        _ = (8 * B ^ a * ((N + 1 : ℕ) : ℝ) ^ 2) * (towerExp α D (N + 1) : ℝ) ^ a := by
            rw [mul_rpow (by linarith) hE1_pos.le]; ring
        _ ≤ (towerExp α D (N + 1) : ℝ) ^ (1 - a) * (towerExp α D (N + 1) : ℝ) ^ a :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (towerExp α D (N + 1) : ℝ) := by rw [← rpow_add hE1_pos, sub_add_cancel, rpow_one]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hterm1 : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a ≤
      (towerExp α D (N + 1) : ℝ) / (4 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    have hEN_pos := hE_pos N hN1
    have hlogN_le : Real.logb 2 (x N) ≤ B * (towerExp α D N : ℝ) := by
      have hlog_eq : Real.logb 2 (x N) = (towerExp α D N : ℝ) * u N := by
        dsimp only [u]; field_simp [hEN_pos.ne']
      rw [hlog_eq, mul_comm]; exact mul_le_mul_of_nonneg_right (hB N hN1) hEN_pos.le
    have hpow : 4 * B ^ a * ((N + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
        (towerExp α D N : ℝ) ^ (1 - a) := by
      have h1 : 4 * B ^ a * ((N + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
          (32 * B ^ a) * ((N : ℝ) ^ 2 + 1) ^ 2 := by
        have hBa : 0 ≤ B ^ a := by positivity
        have hpoly : 4 * ((N + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ 32 * ((N : ℝ) ^ 2 + 1) ^ 2 := by
          nlinarith [hN1sq, sq_nonneg (N : ℝ)]
        have hmul_ba := mul_le_mul_of_nonneg_left hpoly hBa
        linarith
      exact h1.trans ((hN_p1 N hN_ge_p1).trans
        (rpow_le_rpow (by positivity) hEN_ge (sub_pos.mpr ha1).le))
    have hE_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * (towerExp α D N : ℝ) ≤
        (towerExp α D (N + 1) : ℝ) := by
      exact_mod_cast mul_seqAbsDeg_mul_towerExp_le_succ (α := α) (D := D) hN1
    have hmul : 4 * ((N + 1 : ℕ) : ℝ) ^ 2 *
        (((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) ≤
        (towerExp α D (N + 1) : ℝ) := by
      calc 4 * ((N + 1 : ℕ) : ℝ) ^ 2 *
            (((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a)
          ≤ 4 * ((N + 1 : ℕ) : ℝ) ^ 2 *
            (((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (B * (towerExp α D N : ℝ)) ^ a) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (rpow_le_rpow (Real.logb_nonneg one_lt_two (hx1 N hN1)) hlogN_le ha0.le)
                (by positivity))
              (by positivity)
        _ = ((D * seqAbsDeg α N : ℕ) : ℝ) *
            ((4 * B ^ a * ((N + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2) * (towerExp α D N : ℝ) ^ a) := by
            rw [mul_rpow (by linarith) hEN_pos.le]; ring
        _ ≤ ((D * seqAbsDeg α N : ℕ) : ℝ) *
            ((towerExp α D N : ℝ) ^ (1 - a) * (towerExp α D N : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity))
              (Nat.cast_nonneg _)
        _ = ((D * seqAbsDeg α N : ℕ) : ℝ) * (towerExp α D N : ℝ) := by
            rw [← rpow_add hEN_pos, sub_add_cancel, rpow_one]
        _ ≤ (towerExp α D (N + 1) : ℝ) := hE_le
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  set Expo : ℝ := ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a +
      ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) +
      2 * L ^ a - L
  have hExpo_lt : Expo < Real.logb 2 δ := by
    have h1 : Expo ≤ -((towerExp α D (N + 1) : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2)) := by
      dsimp only [Expo]
      have hdiv_id : (towerExp α D (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 -
          (towerExp α D (N + 1) : ℝ) / (4 * ((N + 1 : ℕ) : ℝ) ^ 2) -
          (towerExp α D (N + 1) : ℝ) / (4 * ((N + 1 : ℕ) : ℝ) ^ 2) =
          (towerExp α D (N + 1) : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
        field_simp; ring
      linarith
    have h2 : |Real.logb 2 δ| + 1 ≤
        (towerExp α D (N + 1) : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
      have hp2 := hN_p2 N hN_ge_p2
      rw [rpow_one] at hp2
      have hsq : 2 * ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 8 * ((N : ℝ) ^ 2 + 1) ^ 2 := by
        nlinarith [hN1sq]
      have hmul : (|Real.logb 2 δ| + 1) * (2 * ((N + 1 : ℕ) : ℝ) ^ 2) ≤
          (towerExp α D (N + 1) : ℝ) := by
        calc (|Real.logb 2 δ| + 1) * (2 * ((N + 1 : ℕ) : ℝ) ^ 2)
            ≤ (|Real.logb 2 δ| + 1) * (8 * ((N : ℝ) ^ 2 + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 8 * (|Real.logb 2 δ| + 1) * ((N : ℝ) ^ 2 + 1) ^ 2 := by ring
          _ ≤ (2 : ℝ) ^ (N - 1) := hp2
          _ ≤ (towerExp α D (N + 1) : ℝ) := hE1_ge
      exact (le_div_iff₀ (by positivity)).mpr hmul
    have habs : -|Real.logb 2 δ| ≤ Real.logb 2 δ := neg_abs_le _
    linarith
  have hxN1_pos : 0 < x (N + 1) := zero_lt_one.trans_le (hx1 (N + 1) (by omega))
  have hprod_eq : ∏ n ∈ Finset.Icc 1 N, x n =
      (2 : ℝ) ^ (∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)) :=
    prod_Icc_eq_two_rpow_sum_logb fun n hn ↦ zero_lt_one.trans_le (hx1 n (Finset.mem_Icc.mp hn).1)
  have hQ_eq : ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
        ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
      ((2 : ℝ) ^ (2 * L ^ a) / x (N + 1)) = (2 : ℝ) ^ Expo := by
    rw [hprod_eq, ← rpow_add zero_lt_two, ← rpow_natCast, ← rpow_mul zero_le_two,
      show (2 : ℝ) ^ (2 * L ^ a) / x (N + 1) = (2 : ℝ) ^ (2 * L ^ a - L) by
        rw [rpow_sub zero_lt_two, rpow_logb zero_lt_two one_lt_two.ne' hxN1_pos],
      ← rpow_add zero_lt_two]
    congr 1; dsimp only [Expo]; ring
  calc ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
        (∑' k : ℕ, b (N + k + 1) / x (N + k + 1))
      ≤ ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
        ((2 : ℝ) ^ (2 * L ^ a) / x (N + 1)) := by
          refine mul_le_mul_of_nonneg_left (htail N hN_ge_base) (pow_nonneg (mul_nonneg ?_ ?_) _)
          · positivity
          · exact Finset.prod_nonneg fun n hn ↦ zero_le_one.trans (hx1 n (Finset.mem_Icc.mp hn).1)
    _ = (2 : ℝ) ^ Expo := hQ_eq
    _ < (2 : ℝ) ^ Real.logb 2 δ := rpow_lt_rpow_of_exponent_lt one_lt_two hExpo_lt
    _ = δ := rpow_logb zero_lt_two one_lt_two.ne' hδ

end Papers.arxiv_2502_03154
