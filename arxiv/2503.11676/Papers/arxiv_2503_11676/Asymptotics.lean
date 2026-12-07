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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2503_11676.LargeTerms
public import Papers.arxiv_2503_11676.LatticeCount

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Asymptotic Formula for $f_{p,q}(n)$ and Corollaries 1–3

This module formalizes Theorem 1 and Corollaries 1–3 (Sections 1 and 2) of Ding, Liu, and Wang,
*Note on a theorem of Birch--Erdős and $m$-ary partitions* (`arXiv:2503.11676v3`):

* **Theorem 1** (`\label{thm1}`): for coprime integers $p, q > 1$,
  $$f_{p,q}(n) = 2^{\frac{(\log n)^2}{2 \log p \log q} \big(1 + O(\log \log n / \log n)\big)}.$$
* **Corollary 1** (`\label{cor1}`): for coprime integers $q > p > 1$,
  $$\log f_{p,q}(n) \sim \frac{\log 2 (\log n)^2}{2 \log p \log q} \quad \text{as } n \to \infty.$$
* **Corollary 2** (`\label{cor2}`): for integers $q_2 > q_1 > p > 1$ with
  $\gcd(p, q_1) = \gcd(p, q_2) = 1$, $\lim_{n \to \infty} f_{p,q_2}(n) / f_{p,q_1}(n) = 0$ and
  $f_{p,q_1}(n) > f_{p,q_2}(n)$ for all sufficiently large $n$.
* **Corollary 3** (`\label{cor3}`): for coprime integers $q > p > 1$,
  $f_{p,q}(n + 1) > f_{p,q}(n)$ for infinitely many $n$.

## Main declarations

* `Papers.«arxiv-2503.11676».theorem1_bounds`, `Papers.«arxiv-2503.11676».theorem1`
* `Papers.«arxiv-2503.11676».corollary1_tendsto`, `Papers.«arxiv-2503.11676».corollary1`
* `Papers.«arxiv-2503.11676».corollary2`
* `Papers.«arxiv-2503.11676».corollary3`

## Source correspondence

* `\label{thm1}` (Section 1 & Section 2 proof): `theorem1_bounds`, `theorem1`.
* `\label{cor1}`: `corollary1`, `corollary1_tendsto`.
* `\label{cor2}`: `corollary2`.
* `\label{cor3}`: `corollary3`.
-/

public section

namespace Papers.arxiv_2503_11676

open scoped Asymptotics BigOperators

/-! ### 1. Analytic Logarithm Helpers -/

private lemma exp_one_lt_295 : Real.exp 1 < (2.95 : ℝ) := by
  have h1 : (6 : ℝ) / 7 ≤ Real.exp (-(1 / 7 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 7 : ℝ))]
  have hprod : Real.exp (1 / 7 : ℝ) * Real.exp (-(1 / 7 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (1 / 7 : ℝ) ≤ 7 / 6 := by
    nlinarith [Real.exp_pos (1 / 7 : ℝ)]
  have hpow7 : Real.exp 1 = (Real.exp (1 / 7 : ℝ)) ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hle : (Real.exp (1 / 7 : ℝ)) ^ 7 ≤ (7 / 6 : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 7
  linarith [show ((7 : ℝ) / 6) ^ 7 < 2.95 by norm_num]

private lemma log_gt_one_of_ge_three {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (3 : ℝ) := lt_trans exp_one_lt_295 (by norm_num)
  have hle : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le hexp hle
  simpa using Real.log_lt_log (Real.exp_pos 1) hlt

private lemma one_le_log_log_of_ge_26 {n : ℕ} (hn : 26 ≤ n) :
    1 ≤ Real.log (Real.log (n : ℝ)) := by
  have hexp1 : Real.exp 1 < (2.95 : ℝ) := exp_one_lt_295
  have hexp3 : Real.exp 3 < (26 : ℝ) := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpow : (Real.exp 1) ^ 3 < (2.95 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
    linarith [show (2.95 : ℝ) ^ 3 < 26 by norm_num]
  have hlt_n : Real.exp 3 < (n : ℝ) := lt_of_lt_of_le hexp3 (by exact_mod_cast hn)
  have hlog3 : (3 : ℝ) < Real.log (n : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos 3) hlt_n
  have hexp_lt : Real.exp 1 < Real.log (n : ℝ) := lt_trans (by linarith) hlog3
  have hll : 1 < Real.log (Real.log (n : ℝ)) := by
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  exact hll.le

private lemma tendsto_log_log_div_log_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h1.comp hlog

private lemma tendsto_log_nat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma log_nat_pos {m : ℕ} (hm : 1 < m) : 0 < Real.log (m : ℝ) :=
  Real.log_pos (by exact_mod_cast hm)

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

/-! ### 2. Log-Asymptotic Bounds for $f_{p,q}(n)$ -/

/-- Explicit two-sided log-asymptotic bounds for $f_{p,q}(n)$: for coprime integers $p, q > 1$,
there exist $C > 0$ and $N_0 \ge 3$ such that for all $n \ge N_0$,
$$2^{\frac{(\log n)^2}{2 \log p \log q} (1 - C \frac{\log \log n}{\log n})}
  \le f_{p,q}(n) \le
  2^{\frac{(\log n)^2}{2 \log p \log q} (1 + C \frac{\log \log n}{\log n})}.$$ -/
theorem theorem1_bounds {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (2 : ℝ) ^
          (((Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))) *
            (1 - C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))) ≤
        (expRepCount p q n : ℝ) ∧
      (expRepCount p q n : ℝ) ≤
        (2 : ℝ) ^
          (((Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))) *
            (1 + C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hdenom : 0 < 2 * Real.log (p : ℝ) * Real.log (q : ℝ) := by positivity
  obtain ⟨C₁, hC₁_pos, hcard_ub⟩ := card_expPairBoundFinset_approx hp hq
  obtain ⟨C₂, hC₂_pos, N₂, hN₂_3, hcard_lb⟩ := card_truncExpPairFinset_approx hp hq
  obtain ⟨N₃, hN₃_3, hsum_bd⟩ := truncExpPairFinset_subset_sum_bound hp hq
  obtain ⟨c_yu, hc_yu_pos, N_yu, h_yu⟩ :=
    lemma2_1 hp hq hcop (ε := (1 : ℝ) / 2) (by norm_num)
  have hrpow_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2))
        Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp tendsto_log_nat_atTop
  obtain ⟨N₄, hN₄⟩ :=
    (hrpow_atTop.eventually_gt_atTop (2 / c_yu)).exists_forall_of_atTop
  let C_raw : ℝ := max C₁ C₂
  have hC_raw_pos : 0 < C_raw := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  let C : ℝ := (2 * Real.log (p : ℝ) * Real.log (q : ℝ)) * C_raw
  have hC_pos : 0 < C := by positivity
  let N₀ : ℕ := max 26 (max N₂ (max N₃ (max N₄ (2 * N_yu + 6))))
  refine ⟨C, hC_pos, N₀, by omega, fun n hn ↦ ?_⟩
  have hn26 : 26 ≤ n := (le_max_left _ _).trans hn
  have hn_rest1 : max N₂ (max N₃ (max N₄ (2 * N_yu + 6))) ≤ n := (le_max_right _ _).trans hn
  have hnN₂ : N₂ ≤ n := (le_max_left _ _).trans hn_rest1
  have hn_rest2 : max N₃ (max N₄ (2 * N_yu + 6)) ≤ n := (le_max_right _ _).trans hn_rest1
  have hnN₃ : N₃ ≤ n := (le_max_left _ _).trans hn_rest2
  have hn_rest3 : max N₄ (2 * N_yu + 6) ≤ n := (le_max_right _ _).trans hn_rest2
  have hnN₄ : N₄ ≤ n := (le_max_left _ _).trans hn_rest3
  have hn_yu2 : 2 * N_yu + 6 ≤ n := (le_max_right _ _).trans hn_rest3
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := log_gt_one_of_ge_three (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlogn_gt1
  have hll_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := one_le_log_log_of_ge_26 hn26
  let mainExp : ℝ := (Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))
  have hprod_eq :
      mainExp * (C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) =
        C_raw * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    dsimp [mainExp, C]
    have hne1 : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
    have hne2 : 2 * Real.log (p : ℝ) * Real.log (q : ℝ) ≠ 0 := hdenom.ne'
    field_simp [hne1, hne2]
  constructor
  · have hcompl : ∀ S ∈ (truncExpPairFinset p q n).powerset, ∃ D : Finset ℕ,
        (∀ x ∈ D, x ∈ expPairSet p q ∧ truncExpBound n < x) ∧
        (∑ ab ∈ S, p ^ ab.1 * q ^ ab.2) + D.sum id = n := by
      intro S hS
      obtain ⟨hS_le_half, hrem_gt_half⟩ := hsum_bd n hnN₃ S hS
      let n_tilde : ℕ := n - ∑ ab ∈ S, p ^ ab.1 * q ^ ab.2
      have hnt_ge_yu : N_yu ≤ n_tilde := by
        have h1 : (N_yu : ℝ) < (n_tilde : ℝ) := by
          have : (2 * N_yu + 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_yu2
          linarith
        exact Nat.le_of_lt_succ (by exact_mod_cast (by linarith : (N_yu : ℝ) < (n_tilde : ℝ) + 1))
      obtain ⟨D, hD_rep, hD_gt⟩ := h_yu n_tilde hnt_ge_yu
      refine ⟨D, fun x hx ↦ ⟨hD_rep.1 x hx, ?_⟩, ?_⟩
      · have hx_gt := hD_gt x hx
        have hnt_le_n : (n_tilde : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.sub_le n _
        have hnt_gt_e : 1 < Real.log (n_tilde : ℝ) := by
          have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
          have hnt3 : (3 : ℝ) < (n_tilde : ℝ) := by linarith
          have hexp : Real.exp 1 < (n_tilde : ℝ) :=
            lt_trans (lt_trans exp_one_lt_295 (by norm_num)) hnt3
          simpa using Real.log_lt_log (Real.exp_pos 1) hexp
        have hlog_le : Real.log (n_tilde : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by linarith [Real.exp_pos 1,
            show (0 : ℝ) < n_tilde by linarith]) hnt_le_n
        have hrpow_le :
            (Real.log (n_tilde : ℝ)) ^ ((1 : ℝ) + 1 / 2) ≤
              (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
          rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
          exact Real.rpow_le_rpow (by linarith) hlog_le (by norm_num)
        have h52 := hN₄ n hnN₄
        have hc_div :
            (n : ℝ) / (Real.log (n : ℝ)) ^ 4 <
              c_yu * ((n : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
          have hr32_pos : 0 < (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_pos_of_pos hlogn_pos _
          have hr4_pos : 0 < (Real.log (n : ℝ)) ^ 4 := by positivity
          rw [div_lt_div_iff₀ hr4_pos hr32_pos]
          have hrpow_prod :
              (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) =
                (Real.log (n : ℝ)) ^ 4 / (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
            have hadd : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) *
                (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) = (Real.log (n : ℝ)) ^ (4 : ℝ) := by
              rw [← Real.rpow_add hlogn_pos]
              norm_num
            have hr4_eq : (Real.log (n : ℝ)) ^ (4 : ℝ) = (Real.log (n : ℝ)) ^ (4 : ℕ) :=
              Real.rpow_natCast _ 4
            rw [hr4_eq] at hadd
            have hr52_pos : 0 < (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) :=
              Real.rpow_pos_of_pos hlogn_pos _
            exact eq_div_of_mul_eq hr52_pos.ne' hadd
          have hc_mul : 2 < c_yu * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) := by
            have := (div_lt_iff₀' hc_yu_pos).mp h52
            linarith
          have hn_pos : (0 : ℝ) < n := by positivity
          rw [hrpow_prod]
          have hr52_pos : 0 < (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) :=
            Real.rpow_pos_of_pos hlogn_pos _
          have h1 : (n : ℝ) * 2 < (n : ℝ) * (c_yu * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2)) :=
            mul_lt_mul_of_pos_left hc_mul hn_pos
          have h2 : (n : ℝ) * ((Real.log (n : ℝ)) ^ 4 / (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2)) <
              c_yu * ((n : ℝ) / 2) * (Real.log (n : ℝ)) ^ 4 := by
            have := mul_lt_mul_of_pos_right h1 (div_pos hr4_pos hr52_pos)
            field_simp [hr52_pos.ne'] at this ⊢
            linarith
          exact h2
        have hstep2 :
            c_yu * ((n : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤
              c_yu * (n_tilde : ℝ) / (Real.log (n_tilde : ℝ)) ^ ((1 : ℝ) + 1 / 2) := by
          have hr_nt_pos : 0 < (Real.log (n_tilde : ℝ)) ^ ((1 : ℝ) + 1 / 2) :=
            Real.rpow_pos_of_pos (lt_trans zero_lt_one hnt_gt_e) _
          have hnum : c_yu * ((n : ℝ) / 2) ≤ c_yu * (n_tilde : ℝ) :=
            mul_le_mul_of_nonneg_left hrem_gt_half.le hc_yu_pos.le
          gcongr
        have htrunc_le : (truncExpBound n : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 :=
          truncExpBound_le (by omega)
        have hlt_R : (truncExpBound n : ℝ) < (x : ℝ) :=
          lt_of_le_of_lt htrunc_le ((lt_of_lt_of_le hc_div hstep2).trans hx_gt)
        exact_mod_cast hlt_R
      · rw [hD_rep.2]
        have hle : (∑ ab ∈ S, p ^ ab.1 * q ^ ab.2) ≤ n :=
          hS_le_half.trans (Nat.div_le_self n 2)
        exact Nat.add_sub_cancel' hle
    have hpow_lb : 2 ^ (truncExpPairFinset p q n).card ≤ expRepCount p q n :=
      two_pow_card_le_expRepCount_of_disjoint_completion hp hq hcop
        (truncExpPairFinset p q n)
        (fun ab hab ↦ pow_mul_pow_le_truncExpBound_of_mem hp hq hab)
        hcompl
    have hpow_lb_R :
        (2 : ℝ) ^ (((truncExpPairFinset p q n).card : ℝ)) ≤ (expRepCount p q n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow_lb
    have hcard_est := hcard_lb n hnN₂
    have hcard_ge :
        mainExp - C_raw * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
          ((truncExpPairFinset p q n).card : ℝ) := by
      have h1 := (abs_le.mp hcard_est).1
      have hC_le : C₂ ≤ C_raw := le_max_right _ _
      have hnn : 0 ≤ Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
        mul_nonneg hlogn_pos.le (by linarith)
      have hmul : C₂ * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
          C_raw * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hC_le hnn
      dsimp [mainExp]
      linarith
    have hexp_eq :
        mainExp * (1 - C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) =
          mainExp - C_raw * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      rw [mul_sub, mul_one, hprod_eq]
    rw [hexp_eq]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard_ge).trans hpow_lb_R
  · have hpow_ub : expRepCount p q n ≤ 2 ^ (expPairBoundFinset p q n).card :=
      expRepCount_le_two_pow_card hp hq
    have hpow_ub_R :
        (expRepCount p q n : ℝ) ≤ (2 : ℝ) ^ (((expPairBoundFinset p q n).card : ℝ)) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow_ub
    have hcard_est := hcard_ub n (by omega)
    have hcard_le :
        ((expPairBoundFinset p q n).card : ℝ) ≤
          mainExp + C_raw * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      have h1 := (abs_le.mp hcard_est).2
      have hC_le : C₁ ≤ C_raw := le_max_left _ _
      have hmul1 : C₁ * Real.log (n : ℝ) ≤ C_raw * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hC_le hlogn_pos.le
      have hmul2 : C_raw * Real.log (n : ℝ) ≤
          C_raw * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlogn_pos.le hll_ge1) hC_raw_pos.le
      dsimp [mainExp]
      linarith
    have hexp_eq :
        mainExp * (1 + C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) =
          mainExp + C_raw * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      rw [mul_add, mul_one, hprod_eq]
    rw [hexp_eq]
    exact hpow_ub_R.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard_le)

/-- Log-asymptotic formula for $f_{p,q}(n)$: for coprime integers $p, q > 1$,
$$f_{p,q}(n) = 2^{\frac{(\log n)^2}{2 \log p \log q} \big(1 + O(\log \log n / \log n)\big)}.$$ -/
theorem theorem1 {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q) :
    ∃ g : ℕ → ℝ,
      g =O[Filter.atTop] (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (expRepCount p q n : ℝ) =
          (2 : ℝ) ^
            (((Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))) * (1 + g n)) := by
  obtain ⟨C, hC_pos, N₁, hN₁_3, hbounds⟩ := theorem1_bounds hp hq hcop
  obtain ⟨N₂, hbirch⟩ := birch_theorem hp hq hcop
  have hlogp : 0 < Real.log (p : ℝ) := log_nat_pos hp
  have hlogq : 0 < Real.log (q : ℝ) := log_nat_pos hq
  have hlog2 : 0 < Real.log 2 := log_two_pos
  let M : ℕ → ℝ :=
    fun n ↦ (Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))
  let g : ℕ → ℝ :=
    fun n ↦ (Real.log (expRepCount p q n : ℝ) / Real.log 2) / M n - 1
  refine ⟨g, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.eventually_atTop.mpr ⟨max 26 (max N₁ N₂), fun n hn ↦ ?_⟩⟩
    have hn26 : 26 ≤ n := (le_max_left _ _).trans hn
    have hn_rest : max N₁ N₂ ≤ n := (le_max_right _ _).trans hn
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn_rest
    have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn_rest
    obtain ⟨hlb, hub⟩ := hbounds n hn1
    have hf_pos : (0 : ℝ) < expRepCount p q n := by
      exact_mod_cast hbirch n hn2
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      lt_trans zero_lt_one (log_gt_one_of_ge_three (by omega))
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
      lt_of_lt_of_le zero_lt_one (one_le_log_log_of_ge_26 hn26)
    have hM_pos : 0 < M n := by
      dsimp [M]; positivity
    have hlog_lb :
        M n * (1 - C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) * Real.log 2 ≤
          Real.log (expRepCount p q n : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hlb
      simpa [Real.log_rpow (by norm_num : (0 : ℝ) < 2), M] using h1
    have hlog_ub :
        Real.log (expRepCount p q n : ℝ) ≤
          M n * (1 + C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) * Real.log 2 := by
      have h1 := Real.log_le_log hf_pos hub
      simpa [Real.log_rpow (by norm_num : (0 : ℝ) < 2), M] using h1
    have hg_lb : -C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤ g n := by
      dsimp [g]
      have hdiv1 : M n * (1 - C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ≤
          Real.log (expRepCount p q n : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr hlog_lb
      have hdiv2 : 1 - C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
          (Real.log (expRepCount p q n : ℝ) / Real.log 2) / M n :=
        (le_div_iff₀' hM_pos).mpr hdiv1
      linarith
    have hg_ub : g n ≤ C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
      dsimp [g]
      have hdiv1 : Real.log (expRepCount p q n : ℝ) / Real.log 2 ≤
          M n * (1 + C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) :=
        (div_le_iff₀ hlog2).mpr hlog_ub
      have hdiv2 : (Real.log (expRepCount p q n : ℝ) / Real.log 2) / M n ≤
          1 + C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) :=
        (div_le_iff₀' hM_pos).mpr hdiv1
      linarith
    have hratio_pos : 0 ≤ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) :=
      div_nonneg hll_pos.le hlogn_pos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hratio_pos, abs_le]
    exact ⟨by linarith, hg_ub⟩
  · refine Filter.eventually_atTop.mpr ⟨max 3 N₂, fun n hn ↦ ?_⟩
    have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
    have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
    have hf_pos : (0 : ℝ) < expRepCount p q n := by
      exact_mod_cast hbirch n hn2
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (log_gt_one_of_ge_three hn3)
    have hM_ne : M n ≠ 0 := by
      dsimp [M]; positivity
    have hexp_simpl : M n * (1 + g n) = Real.log (expRepCount p q n : ℝ) / Real.log 2 := by
      dsimp [g]
      field_simp [hM_ne]
      ring
    change (expRepCount p q n : ℝ) = (2 : ℝ) ^ (M n * (1 + g n))
    rw [hexp_simpl, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log hf_pos]

/-! ### 3. Asymptotic Consequences -/

/-- Ratio-limit form of the logarithmic asymptotic for $f_{p,q}(n)$: for coprime integers
$q > p > 1$,
$$\lim_{n \to \infty} \frac{\log f_{p,q}(n)}
  {\frac{\log 2 (\log n)^2}{2 \log p \log q}} = 1.$$ -/
theorem corollary1_tendsto {p q : ℕ} (hp : 1 < p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (expRepCount p q n : ℝ) /
          (Real.log 2 * (Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))))
      Filter.atTop (nhds 1) := by
  have hq : 1 < q := lt_trans hp hpq
  obtain ⟨g, hg_bigO, hg_eq⟩ := theorem1 hp hq hcop
  rw [Asymptotics.isBigO_iff] at hg_bigO
  obtain ⟨C, hC⟩ := hg_bigO
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' hC ?_
    have h0 := tendsto_log_log_div_log_zero.norm.const_mul C
    simpa using h0
  have h1g : Filter.Tendsto (fun n : ℕ ↦ 1 + g n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hg_zero
  refine h1g.congr' ?_
  have hlogp : 0 < Real.log (p : ℝ) := log_nat_pos hp
  have hlogq : 0 < Real.log (q : ℝ) := log_nat_pos hq
  have hlog2 : 0 < Real.log 2 := log_two_pos
  filter_upwards [hg_eq, Filter.eventually_ge_atTop 3] with n hn_eq hn3
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (log_gt_one_of_ge_three hn3)
  rw [hn_eq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hne1 : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
  have hne2 : Real.log (p : ℝ) ≠ 0 := hlogp.ne'
  have hne3 : Real.log (q : ℝ) ≠ 0 := hlogq.ne'
  have hne4 : Real.log 2 ≠ 0 := hlog2.ne'
  field_simp [hne1, hne2, hne3, hne4]

/-- Logarithmic asymptotic equivalence for $f_{p,q}(n)$: for coprime integers $q > p > 1$,
$$\log f_{p,q}(n) \sim \frac{\log 2 (\log n)^2}{2 \log p \log q} \quad \text{as } n \to \infty.$$ -/
theorem corollary1 {p q : ℕ} (hp : 1 < p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    (fun n : ℕ ↦ Real.log (expRepCount p q n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        Real.log 2 * (Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))) := by
  have hq : 1 < q := lt_trans hp hpq
  have hlogp : 0 < Real.log (p : ℝ) := log_nat_pos hp
  have hlogq : 0 < Real.log (q : ℝ) := log_nat_pos hq
  have hlog2 : 0 < Real.log 2 := log_two_pos
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr (corollary1_tendsto hp hpq hcop)
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn3
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (log_gt_one_of_ge_three hn3)
  positivity

/-- For integers $q_2 > q_1 > p > 1$ with $\gcd(p, q_1) = \gcd(p, q_2) = 1$,
$$\lim_{n \to \infty} \frac{f_{p,q_2}(n)}{f_{p,q_1}(n)} = 0,$$
and in particular $f_{p,q_1}(n) > f_{p,q_2}(n)$ for all sufficiently large $n$. -/
theorem corollary2 {p q₁ q₂ : ℕ} (hp : 1 < p) (hpq₁ : p < q₁) (hq₁₂ : q₁ < q₂)
    (hcop₁ : Nat.Coprime p q₁) (hcop₂ : Nat.Coprime p q₂) :
    Filter.Tendsto
      (fun n : ℕ ↦ (expRepCount p q₂ n : ℝ) / (expRepCount p q₁ n : ℝ))
      Filter.atTop (nhds 0) ∧
    ∀ᶠ n : ℕ in Filter.atTop, expRepCount p q₂ n < expRepCount p q₁ n := by
  have hq₁ : 1 < q₁ := lt_trans hp hpq₁
  have hpq₂ : p < q₂ := lt_trans hpq₁ hq₁₂
  have hq₂ : 1 < q₂ := lt_trans hp hpq₂
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hq₁R : (1 : ℝ) < q₁ := by exact_mod_cast hq₁
  have hq₁₂R : (q₁ : ℝ) < q₂ := by exact_mod_cast hq₁₂
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  have hlogq₁ : 0 < Real.log (q₁ : ℝ) := Real.log_pos hq₁R
  have hlogq₁₂ : Real.log (q₁ : ℝ) < Real.log (q₂ : ℝ) :=
    Real.log_lt_log (by positivity) hq₁₂R
  have hlogq₂ : 0 < Real.log (q₂ : ℝ) := lt_trans hlogq₁ hlogq₁₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := Real.log 2 / (2 * Real.log (p : ℝ) * Real.log (q₁ : ℝ))
  let c₂ : ℝ := Real.log 2 / (2 * Real.log (p : ℝ) * Real.log (q₂ : ℝ))
  have hc₂_lt_c₁ : c₂ < c₁ := by
    dsimp [c₁, c₂]
    exact div_lt_div_of_pos_left hlog2 (by positivity)
      (mul_lt_mul_of_pos_left hlogq₁₂ (by positivity))
  have hlim1 := corollary1_tendsto hp hpq₁ hcop₁
  have hlim2 := corollary1_tendsto hp hpq₂ hcop₂
  let δ : ℝ := (c₁ - c₂) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop,
      (c₁ - δ) * (Real.log (n : ℝ)) ^ 2 < Real.log (expRepCount p q₁ n : ℝ) := by
    have hgt : 1 - δ / c₁ < 1 := by linarith [div_pos hδ_pos hc₁_pos]
    filter_upwards [hlim1.eventually (lt_mem_nhds hgt), Filter.eventually_ge_atTop 3]
      with n hn hn3
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (log_gt_one_of_ge_three hn3)
    have hden_pos : 0 < Real.log 2 * (Real.log (n : ℝ)) ^ 2 /
        (2 * Real.log (p : ℝ) * Real.log (q₁ : ℝ)) := by positivity
    have hmul := (lt_div_iff₀ hden_pos).mp hn
    have heq : (1 - δ / c₁) *
        (Real.log 2 * (Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q₁ : ℝ))) =
        (c₁ - δ) * (Real.log (n : ℝ)) ^ 2 := by
      dsimp [c₁]
      field_simp [hlog2.ne', hlogp.ne', hlogq₁.ne']
    linarith
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (expRepCount p q₂ n : ℝ) < (c₂ + δ) * (Real.log (n : ℝ)) ^ 2 := by
    have hlt : (1 : ℝ) < 1 + δ / c₂ := by linarith [div_pos hδ_pos hc₂_pos]
    filter_upwards [hlim2.eventually (gt_mem_nhds hlt), Filter.eventually_ge_atTop 3]
      with n hn hn3
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (log_gt_one_of_ge_three hn3)
    have hden_pos : 0 < Real.log 2 * (Real.log (n : ℝ)) ^ 2 /
        (2 * Real.log (p : ℝ) * Real.log (q₂ : ℝ)) := by positivity
    have hmul := (div_lt_iff₀ hden_pos).mp hn
    have heq : (1 + δ / c₂) *
        (Real.log 2 * (Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q₂ : ℝ))) =
        (c₂ + δ) * (Real.log (n : ℝ)) ^ 2 := by
      dsimp [c₂]
      field_simp [hlog2.ne', hlogp.ne', hlogq₂.ne']
    linarith
  obtain ⟨N_b1, hb1⟩ := birch_theorem hp hq₁ hcop₁
  obtain ⟨N_b2, hb2⟩ := birch_theorem hp hq₂ hcop₂
  have htend_zero : Filter.Tendsto
      (fun n : ℕ ↦ (expRepCount p q₂ n : ℝ) / (expRepCount p q₁ n : ℝ))
      Filter.atTop (nhds 0) := by
    have hexp_zero : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-δ * (Real.log (n : ℝ)) ^ 2)) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hsq : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2)
          Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_nat_atTop
      exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -δ < 0) hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
    · filter_upwards with n
      positivity
    · filter_upwards [hev1, hev2, Filter.eventually_ge_atTop (max N_b1 N_b2)] with n h1 h2 hn_b
      have hf1_pos : (0 : ℝ) < expRepCount p q₁ n := by
        exact_mod_cast hb1 n ((le_max_left _ _).trans hn_b)
      have hf2_pos : (0 : ℝ) < expRepCount p q₂ n := by
        exact_mod_cast hb2 n ((le_max_right _ _).trans hn_b)
      have hdiff : Real.log (expRepCount p q₂ n : ℝ) - Real.log (expRepCount p q₁ n : ℝ) ≤
          -δ * (Real.log (n : ℝ)) ^ 2 := by
        have hc_eq : (c₂ + δ) - (c₁ - δ) = -δ := by dsimp [δ]; ring
        nlinarith
      have hquot : (expRepCount p q₂ n : ℝ) / (expRepCount p q₁ n : ℝ) =
          Real.exp (Real.log (expRepCount p q₂ n : ℝ) - Real.log (expRepCount p q₁ n : ℝ)) := by
        rw [Real.exp_sub, Real.exp_log hf2_pos, Real.exp_log hf1_pos]
      rw [hquot]
      exact Real.exp_le_exp.mpr hdiff
  refine ⟨htend_zero, ?_⟩
  filter_upwards [htend_zero.eventually (gt_mem_nhds zero_lt_one),
      Filter.eventually_ge_atTop N_b1] with n hlt1 hn_b1
  have hf1_pos : (0 : ℝ) < expRepCount p q₁ n := by
    exact_mod_cast hb1 n hn_b1
  have hlt_R : (expRepCount p q₂ n : ℝ) < (expRepCount p q₁ n : ℝ) := by
    have := (div_lt_one hf1_pos).mp hlt1
    exact this
  exact_mod_cast hlt_R

/-- For coprime integers $q > p > 1$,
$$f_{p,q}(n + 1) > f_{p,q}(n)$$
holds for infinitely many $n$. -/
theorem corollary3 {p q : ℕ} (hp : 1 < p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    {n : ℕ | expRepCount p q n < expRepCount p q (n + 1)}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ n ∈ hfin.toFinset, n < B := by
    refine ⟨hfin.toFinset.sup id + 1, fun n hn ↦ ?_⟩
    have hle : id n ≤ hfin.toFinset.sup id := Finset.le_sup hn
    simp only [id_eq] at hle
    omega
  have hnoninc : ∀ n : ℕ, B ≤ n → expRepCount p q (n + 1) ≤ expRepCount p q n := by
    intro n hn
    by_contra hgt
    push Not at hgt
    have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hgt
    have := hB n hmem
    omega
  have hbdd : ∀ k : ℕ, expRepCount p q (B + k) ≤ expRepCount p q B := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc]
      exact (hnoninc (B + k) (Nat.le_add_right B k)).trans ih
  have hq : 1 < q := lt_trans hp hpq
  have hlogp : 0 < Real.log (p : ℝ) := log_nat_pos hp
  have hlogq : 0 < Real.log (q : ℝ) := log_nat_pos hq
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hlim := corollary1_tendsto hp hpq hcop
  have hgt_half := hlim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  have hsq_atTop : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 2) *
        (Real.log 2 * (Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))))
      Filter.atTop Filter.atTop := by
    have hsq : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2)
        Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_nat_atTop
    have hc_pos : 0 < (1 / 2) * (Real.log 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))) := by
      positivity
    refine (Filter.Tendsto.const_mul_atTop hc_pos hsq).congr' ?_
    filter_upwards with n
    ring
  let M_ub : ℝ := Real.log ((expRepCount p q B + 1 : ℕ) : ℝ)
  have hev_all :=
    (hgt_half.and (hsq_atTop.eventually_gt_atTop M_ub)).and
      (Filter.eventually_ge_atTop (max 3 B))
  obtain ⟨n, ⟨⟨hn_rat, hn_big⟩, hn_ge⟩⟩ := hev_all.exists
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn_ge
  have hnB : B ≤ n := (le_max_right _ _).trans hn_ge
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (log_gt_one_of_ge_three hn3)
  have hden_pos : 0 < Real.log 2 * (Real.log (n : ℝ)) ^ 2 /
      (2 * Real.log (p : ℝ) * Real.log (q : ℝ)) := by positivity
  have hlog_gt : (1 / 2) *
      (Real.log 2 * (Real.log (n : ℝ)) ^ 2 / (2 * Real.log (p : ℝ) * Real.log (q : ℝ))) <
      Real.log (expRepCount p q n : ℝ) :=
    (lt_div_iff₀ hden_pos).mp hn_rat
  have hfn_le : expRepCount p q n ≤ expRepCount p q B := by
    have heq : B + (n - B) = n := Nat.add_sub_cancel' hnB
    simpa [heq] using hbdd (n - B)
  have hlog_le : Real.log (expRepCount p q n : ℝ) ≤ M_ub := by
    rcases eq_or_ne (expRepCount p q n) 0 with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (Nat.le_add_left 1 _))
    · have hposR : (0 : ℝ) < expRepCount p q n := by
        exact_mod_cast Nat.pos_of_ne_zero hpos
      exact Real.log_le_log hposR (by exact_mod_cast (hfn_le.trans (Nat.le_succ _)))
  linarith

end Papers.arxiv_2503_11676
