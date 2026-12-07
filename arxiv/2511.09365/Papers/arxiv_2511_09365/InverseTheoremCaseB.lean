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

public import Papers.arxiv_2511_09365.InverseTheoremCaseBSteps1to6

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Papers.arxiv_2511_09365.AlmostPrimeDiophantine
import Papers.arxiv_2511_09365.Diophantine
import Papers.arxiv_2511_09365.U1NormComparisons

/-!
# Case B Reduction to a Local Logarithmic $U^1$-Norm

This module completes the analysis of Case `\label{eq304b}` in Section 5.2 of Green and Sawhney
(`arXiv:2511.09365v2`, lines 707–732), combining Steps 1–6 (`InverseTheoremCaseBSteps1to6`) with
Steps 7–11: subdyadic localization of $\mathcal{P}'$, symmetry reduction to $Y_1 \ge Y_2$,
pigeonholing in $p_2'$, residue splitting modulo $\lambda Q!$, the critical almost-prime
$p_1^{\prime 2}$ Diophantine estimate (`crit_estimate_of_disjoint_eta 2`), one-step concatenation
(`input_concat`), pigeonholing a common progression step $q$, and lifting to
$\|f_1\|_{U^1_{\log}[N; \lambda V, H]} \ge \delta^{O(1)}$ (`u1LogNorm_le_of_dvd`).

## Main declarations

* `case_eq304b_implies_u1LogNorm`: proves that the `\label{eq304b}` periodic-majorant lower bound
  implies a large local logarithmic $U^1$-norm $\delta^{C_{\mathrm{pow}}} \le
  \|f_1\|_{U^1_{\log}[N; \lambda V, H]}$ with $V = \lfloor \delta^{-C_{\mathrm{out}}} \rfloor!$
  under standard Lean axioms.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5.2:
* Lines 681–732 (`\label{eq304b}` through end of proof of `\label{main-sec3}`):
  `case_eq304b_implies_u1LogNorm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Basic Subdyadic Interval and Averaging Helpers -/

private lemma exists_mem_ge_unifAvg {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {g : α → ℝ} {c : ℝ} (hc : c ≤ (unifAvg S (fun x ↦ (g x : ℂ))).re) :
    ∃ x ∈ S, c ≤ g x := by
  rw [unifAvg_ofReal, Complex.ofReal_re] at hc
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsum : c * (S.card : ℝ) ≤ ∑ x ∈ S, g x := by
    calc c * (S.card : ℝ)
        ≤ ((S.card : ℝ)⁻¹ * ∑ x ∈ S, g x) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hc hS_pos.le
      _ = ∑ x ∈ S, g x := by field_simp [hS_pos.ne']
  by_contra! hlt
  have hstrict : ∑ x ∈ S, g x < ∑ _x ∈ S, c :=
    Finset.sum_lt_sum (fun x hx ↦ (hlt x hx).le)
      ⟨hS.choose, hS.choose_spec, hlt _ hS.choose_spec⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hstrict
  linarith only [hsum, hstrict]

private lemma caseB_four_mul_a_le_b {k : ℕ} {δ P'₁ : ℝ} {a b : Fin k → ℕ}
    (_hkδ16 : (16 : ℝ) ≤ (k : ℝ) * δ ^ (-(41 / 10 : ℝ)))
    (hP'₁_ee : Real.exp (Real.exp 1) ≤ P'₁) (ha_lo : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ))
    (hloglog : ∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
      Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ))) :
    ∀ ℓ, 4 * a ℓ ≤ b ℓ := fun ℓ ↦ by
  have ha_ee : Real.exp (Real.exp 1) ≤ (a ℓ : ℝ) := hP'₁_ee.trans (ha_lo ℓ)
  have hloga : Real.exp 1 ≤ Real.log (a ℓ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) ha_ee
    rwa [Real.log_exp] at h
  have hlogloga : 1 ≤ Real.log (Real.log (a ℓ : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hloga
    rwa [Real.log_exp] at h
  have hloglogb : 2 ≤ Real.log (Real.log (b ℓ : ℝ)) := by linarith [hloglog ℓ]
  have hb3 : 3 ≤ b ℓ := by
    by_contra! hlt
    interval_cases hb : b ℓ
    · norm_num at hloglogb
    · norm_num at hloglogb
    · have h2 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
      have h3 := Real.log_nonpos (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) h2.le
      push_cast at hloglogb
      linarith
  have hlogb_pos : 0 < Real.log (b ℓ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < b ℓ))
  have hlogb_ge : Real.exp 1 * Real.log (a ℓ : ℝ) ≤ Real.log (b ℓ : ℝ) := by
    have h1 := Real.exp_le_exp.mpr
      (by linarith [hloglog ℓ] :
        Real.log (Real.log (a ℓ : ℝ)) + 1 ≤ Real.log (Real.log (b ℓ : ℝ)))
    rw [Real.exp_add, Real.exp_log (by linarith [Real.exp_pos 1]), Real.exp_log hlogb_pos] at h1
    linarith
  have hexp1_ge2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_sq : Real.log ((a ℓ : ℝ) ^ 2) ≤ Real.log (b ℓ : ℝ) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    nlinarith [Real.exp_pos 1]
  have ha4 : 4 ≤ a ℓ := by
    have h4_lt : (4 : ℝ) < Real.exp (Real.exp 1) := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
        have h := pow_le_pow_left₀ (by norm_num) h2_le_e 2
        rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
      exact h4_le.trans_lt (Real.exp_lt_exp.mpr (by linarith [Real.exp_one_gt_d9]))
    exact_mod_cast (h4_lt.le.trans ha_ee)
  have ha2_le_b : a ℓ * a ℓ ≤ b ℓ := by
    have h := Real.exp_le_exp.mpr hlog_sq
    have ha_pos : (0 : ℝ) < a ℓ := by exact_mod_cast (by omega : 0 < a ℓ)
    rw [Real.exp_log (pow_pos ha_pos 2),
      Real.exp_log (by exact_mod_cast (by omega : 0 < b ℓ)), sq] at h
    exact_mod_cast h
  exact (Nat.mul_le_mul_right (a ℓ) ha4).trans ha2_le_b

/-! ### 2. Step 7–8: Subdyadic Localization, Swap Symmetry, and Pigeonholing in $p_2'$ -/

private noncomputable def caseBJClean (N T_step lam Q : ℕ) (f₁ : ℤ → ℂ) (p₁ p₂ : ℕ) : ℂ :=
  logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step) (fun t ↦
    f₁ ((n : ℤ) + (lam : ℤ) * (t.1 : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)) *
      starRingEnd ℂ
        (f₁ ((n : ℤ) + (lam : ℤ) * (t.2 : ℤ) * (Q.factorial : ℤ) *
          ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))))

private lemma caseBJClean_eq_sq (N T_step lam Q : ℕ) (f₁ : ℤ → ℂ) (p₁ p₂ : ℕ) :
    caseBJClean N T_step lam Q f₁ p₁ p₂ =
      logAvg (intervalIcc N) (fun n ↦
        ((‖unifAvg (intervalIcc T_step) (fun t ↦
          f₁ ((n : ℤ) + (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) *
            ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))‖ ^ 2 : ℝ) : ℂ)) := by
  dsimp [caseBJClean]
  refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
  exact (unifAvg_sq_eq_prod (intervalIcc T_step) (fun t ↦
    f₁ ((n : ℤ) + (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) *
      ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)))).symm

private lemma caseBJClean_re_nonneg (N T_step lam Q : ℕ) (f₁ : ℤ → ℂ) (p₁ p₂ : ℕ) :
    0 ≤ (caseBJClean N T_step lam Q f₁ p₁ p₂).re := by
  rw [caseBJClean_eq_sq]
  exact logAvg_ofReal_re_nonneg _ _ fun _ _ ↦ sq_nonneg _

private lemma caseBJClean_eq_ofReal_re (N T_step lam Q : ℕ) (f₁ : ℤ → ℂ) (p₁ p₂ : ℕ) :
    caseBJClean N T_step lam Q f₁ p₁ p₂ =
      (((caseBJClean N T_step lam Q f₁ p₁ p₂).re : ℝ) : ℂ) := by
  rw [caseBJClean_eq_sq, logAvg_ofReal, Complex.ofReal_re]

private lemma caseBJClean_swap_bound {C_sh δ P'₂ : ℝ} {N lam Q T_step : ℕ}
    {f₁ : ℤ → ℂ} (hC_sh : 0 < C_sh) (hδ0 : 0 < δ) (hN2 : 2 ≤ N)
    (hf₁ : IsOneBounded f₁)
    (hlog_shift : ∀ {N : ℕ}, 2 ≤ N → ∀ {f : ℤ → ℂ}, IsOneBounded f → ∀ {h : ℤ}, h ≠ 0 →
      ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
          logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖ ≤
        C_sh * (1 + Real.log (h.natAbs : ℝ)) / Real.log (N : ℝ))
    (hswap_bd : C_sh * (1 + Real.log (((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4)) /
      Real.log (N : ℝ) ≤ δ ^ 5)
    {p₁ p₂ : ℕ} (hp₁ : (p₁ : ℝ) < P'₂ ^ 2) (hp₂ : (p₂ : ℝ) < P'₂ ^ 2) :
    |(caseBJClean N T_step lam Q f₁ p₁ p₂).re - (caseBJClean N T_step lam Q f₁ p₂ p₁).re| ≤
      δ ^ 5 := by
  let S_sh : ℤ :=
    (lam : ℤ) * ((T_step + 1 : ℕ) : ℤ) * (Q.factorial : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2)
  let G : ℤ → ℂ := fun m ↦
    ((‖unifAvg (intervalIcc T_step) (fun t ↦
      f₁ (m + (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) *
        ((p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2)))‖ ^ 2 : ℝ) : ℂ)
  have hG : IsOneBounded G := fun m ↦ by
    dsimp [G]
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖unifAvg (intervalIcc T_step) (fun t ↦
        f₁ (m + (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) *
          ((p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2)))‖ ≤ 1 :=
      norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ hf₁ _
    nlinarith [norm_nonneg (unifAvg (intervalIcc T_step) (fun t ↦
      f₁ (m + (lam : ℤ) * (t : ℤ) * (Q.factorial : ℤ) * ((p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2))))]
  have hJ21 : caseBJClean N T_step lam Q f₁ p₂ p₁ =
      logAvg (intervalIcc N) (fun n ↦ G (n : ℤ)) :=
    caseBJClean_eq_sq N T_step lam Q f₁ p₂ p₁
  have hJ12 : caseBJClean N T_step lam Q f₁ p₁ p₂ =
      logAvg (intervalIcc N) (fun n ↦ G ((n : ℤ) + S_sh)) := by
    rw [caseBJClean_eq_sq]
    refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
    dsimp [G]
    refine congrArg (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) (congrArg norm ?_)
    rw [← unifAvg_intervalIcc_rev T_step]
    rw [unifAvg_def, unifAvg_def]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ congrArg f₁ ?_
    have ht_le : t ≤ T_step + 1 := by
      have := (mem_intervalIcc.mp ht).2; omega
    rw [Nat.cast_sub ht_le]
    dsimp [S_sh]
    ring
  by_cases hS0 : S_sh = 0
  · rw [hJ12, hJ21, hS0]
    simp only [add_zero, sub_self, abs_zero]
    positivity
  have hsh := hlog_shift hN2 hG hS0
  rw [← hJ21, ← hJ12] at hsh
  have hnorm_re :
      |(caseBJClean N T_step lam Q f₁ p₁ p₂).re - (caseBJClean N T_step lam Q f₁ p₂ p₁).re| ≤
        ‖caseBJClean N T_step lam Q f₁ p₂ p₁ - caseBJClean N T_step lam Q f₁ p₁ p₂‖ := by
    rw [abs_sub_comm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hdiff_nat : (((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2).natAbs : ℝ) ≤ P'₂ ^ 4 := by
    have hcast : ((((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2).natAbs : ℝ)) =
        |(p₁ : ℝ) ^ 2 - (p₂ : ℝ) ^ 2| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast; rfl
    have hp1_sq : (p₁ : ℝ) ^ 2 ≤ P'₂ ^ 4 := by
      have : (p₁ : ℝ) ^ 2 ≤ (P'₂ ^ 2) ^ 2 := by gcongr
      linarith only [this]
    have hp2_sq : (p₂ : ℝ) ^ 2 ≤ P'₂ ^ 4 := by
      have : (p₂ : ℝ) ^ 2 ≤ (P'₂ ^ 2) ^ 2 := by gcongr
      linarith only [this]
    rw [hcast, abs_le]
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (p₁ : ℝ), sq_nonneg (p₂ : ℝ)]
  have hS_le : (S_sh.natAbs : ℝ) ≤
      ((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4 := by
    have hcast : S_sh =
        ((lam * (T_step + 1) * Q.factorial : ℕ) : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2) := by
      rfl
    rw [hcast, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
    gcongr
  have hS_pos : (0 : ℝ) < S_sh.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hS0)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hbd : C_sh * (1 + Real.log (S_sh.natAbs : ℝ)) / Real.log (N : ℝ) ≤
      C_sh * (1 + Real.log (((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4)) /
        Real.log (N : ℝ) := by
    have hlog_le := Real.log_le_log hS_pos hS_le
    gcongr
  exact hnorm_re.trans (hsh.trans (hbd.trans hswap_bd))

private lemma caseB_step7to8_subdyadic {C_sh δ P'₁ P'₂ : ℝ} {N k lam Q T_step : ℕ}
    {a b : Fin k → ℕ} {f₁ : ℤ → ℂ} (hC_sh : 0 < C_sh) (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hk : 1 ≤ k) (hN2 : 2 ≤ N) (hP'₁_ee : Real.exp (Real.exp 1) ≤ P'₁)
    (ha_lo : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ)) (hP'₂ : ∀ ℓ, (b ℓ : ℝ) < P'₂)
    (hloglog : ∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
      Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ)))
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))))
    (h64k2 : (64 : ℝ) * (k : ℝ) ^ 2 ≤ P'₁)
    (hkδ16 : (16 : ℝ) ≤ (k : ℝ) * δ ^ (-(41 / 10 : ℝ)))
    (hmcP'_ne : (almostPrimeSet a b).Nonempty)
    (hlog_shift : ∀ {N : ℕ}, 2 ≤ N → ∀ {f : ℤ → ℂ}, IsOneBounded f → ∀ {h : ℤ}, h ≠ 0 →
      ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
          logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖ ≤
        C_sh * (1 + Real.log (h.natAbs : ℝ)) / Real.log (N : ℝ))
    (hswap_bd : C_sh * (1 + Real.log (((lam * (T_step + 1) * Q.factorial : ℕ) : ℝ) * P'₂ ^ 4)) /
      Real.log (N : ℝ) ≤ δ ^ 5)
    (hf₁ : IsOneBounded f₁)
    (hstep6 : 8 * δ ^ (5 : ℕ) ≤
      (logAvg (almostPrimeSet a b) (fun p₁ ↦ logAvg (almostPrimeSet a b) (fun p₂ ↦
        caseBJClean N T_step lam Q f₁ p₁ p₂))).re) :
    ∃ (j_good : Fin k → ℕ) (p₂₀ : ℕ),
      (∀ ℓ, j_good ℓ < subdyadicSteps k (a ℓ) (b ℓ)) ∧
      (almostPrimeSubblock a b j_good).Nonempty ∧
      (almostPrimeSubblock a b j_good ⊆
        dyadicInterval (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ))) ∧
      Pairwise (fun ℓ₁ ℓ₂ ↦
        Disjoint
          (Set.Ico (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j_good ℓ₁) : ℝ)
            ((1 + subdyadicEta k (a ℓ₁) (b ℓ₁) (j_good ℓ₁)) *
              (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j_good ℓ₁) : ℝ)))
          (Set.Ico (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j_good ℓ₂) : ℝ)
            ((1 + subdyadicEta k (a ℓ₂) (b ℓ₂) (j_good ℓ₂)) *
              (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j_good ℓ₂) : ℝ)))) ∧
      P'₁ ≤ ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ) ∧
      ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ) ≤ P'₂ ^ 2 ∧
      (p₂₀ : ℝ) < 2 * (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ)) ∧
      δ ^ (5 : ℕ) ≤
        (unifAvg (almostPrimeSubblock a b j_good) (fun p₁ ↦
          caseBJClean N T_step lam Q f₁ p₁ p₂₀)).re := by
  have ha64 : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ := fun ℓ ↦ by
    exact_mod_cast (h64k2.trans (ha_lo ℓ))
  have hab4 : ∀ ℓ, 4 * a ℓ ≤ b ℓ :=
    caseB_four_mul_a_le_b hkδ16 hP'₁_ee ha_lo hloglog
  have hprod_b : ∏ ℓ : Fin k, (b ℓ : ℝ) < P'₂ ^ 2 :=
    prod_b_lt_sq_of_disjoint_loglog hk hδ0 hδ hdisj (fun ℓ ↦ hP'₁_ee.trans (ha_lo ℓ)) hP'₂ hloglog
  have hP'₁_ge1 : 1 ≤ P'₁ := (Real.one_le_exp (Real.exp_pos 1).le).trans hP'₁_ee
  let Φ : ℕ → ℕ → ℝ := fun p₁ p₂ ↦ (caseBJClean N T_step lam Q f₁ p₁ p₂).re
  have hΦ_nn : ∀ p₁ p₂, 0 ≤ Φ p₁ p₂ := caseBJClean_re_nonneg N T_step lam Q f₁
  have hstep6' : 8 * δ ^ (5 : ℕ) ≤
      (logAvg (almostPrimeSet a b) (fun p₁ ↦
        logAvg (almostPrimeSet a b) (fun p₂ ↦ (Φ p₁ p₂ : ℂ)))).re := by
    refine hstep6.trans_eq (congrArg Complex.re (congrArg (logAvg (almostPrimeSet a b))
      (funext fun p₁ ↦ congrArg (logAvg (almostPrimeSet a b))
        (funext fun p₂ ↦ caseBJClean_eq_ofReal_re N T_step lam Q f₁ p₁ p₂))))
  obtain ⟨j₁, j₂, hj₁, hj₂, hne₁, hne₂, hdy₁, hdy₂, hdisj₁, hdisj₂, hsub⟩ :=
    exists_subdyadic_almostPrime_pair hk ha64 hab4 hdisj hmcP'_ne hΦ_nn
  have h2δ5 : 2 * δ ^ (5 : ℕ) ≤
      (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
        unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦
          caseBJClean N T_step lam Q f₁ p₁ p₂))).re := by
    have hmul : 2 * δ ^ (5 : ℕ) ≤ (1 / 4 : ℝ) * (8 * δ ^ (5 : ℕ)) := by linarith
    have hrew : (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
          unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦ (Φ p₁ p₂ : ℂ)))).re =
        (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
          unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦
            caseBJClean N T_step lam Q f₁ p₁ p₂))).re :=
      congrArg Complex.re (congrArg (unifAvg (almostPrimeSubblock a b j₁)) (funext fun p₁ ↦
        congrArg (unifAvg (almostPrimeSubblock a b j₂))
          (funext fun p₂ ↦ (caseBJClean_eq_ofReal_re N T_step lam Q f₁ p₁ p₂).symm)))
    exact hmul.trans (((mul_le_mul_of_nonneg_left hstep6' (by norm_num)).trans hsub).trans_eq hrew)
  let Y₁ : ℝ := ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j₁ ℓ) : ℝ)
  let Y₂ : ℝ := ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j₂ ℓ) : ℝ)
  have hY_bds : ∀ j : Fin k → ℕ, (∀ ℓ, j ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
      P'₁ ≤ ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) ∧
        ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) ≤ P'₂ ^ 2 := fun j hj ↦ by
    have hpts : ∀ ℓ, a ℓ ≤ subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) ∧
        subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) ≤ b ℓ := fun ℓ ↦
      caseB_subdyadic_interval_bounds hk (ha64 ℓ) (hab4 ℓ) (hj ℓ)
    have hlo : P'₁ ≤ ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) := by
      calc P'₁ ≤ P'₁ ^ k := le_self_pow₀ hP'₁_ge1 (by omega)
        _ = ∏ _ℓ : Fin k, P'₁ := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by linarith only [hP'₁_ge1]) fun ℓ _ ↦
              (ha_lo ℓ).trans (by exact_mod_cast (hpts ℓ).1)
    have hhi : ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) ≤ P'₂ ^ 2 :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦
        (by exact_mod_cast (hpts ℓ).2 :
          (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) ≤ (b ℓ : ℝ))).trans hprod_b.le
    exact ⟨hlo, hhi⟩
  have hsub_to_P2 : ∀ j : Fin k → ℕ, (∀ ℓ, j ℓ < subdyadicSteps k (a ℓ) (b ℓ)) →
      ∀ p ∈ almostPrimeSubblock a b j, (p : ℝ) < P'₂ ^ 2 := fun j hj p hp ↦ by
    have hunion := (subdyadic_tuple_props hk ha64 hab4 hdisj).2.1
    have hp_mem : p ∈ almostPrimeSet a b := by
      rw [hunion, Finset.mem_biUnion]
      exact ⟨j, Fintype.mem_piFinset.mpr fun ℓ ↦ Finset.mem_range.mpr (hj ℓ), hp⟩
    exact (almostPrimeSet_mem_bounds hk ha_lo hprod_b hP'₁_ge1 hp_mem).2.1
  have hunif_re_eq : ∀ (S : Finset ℕ) (g : ℕ → ℂ),
      (∀ x, g x = ((g x).re : ℂ)) →
      unifAvg S g = (((unifAvg S g).re : ℝ) : ℂ) := fun S g hg ↦ by
    have h1 : g = fun x ↦ ((g x).re : ℂ) := funext hg
    rw [h1, unifAvg_ofReal, Complex.ofReal_re]
  rcases le_or_gt Y₂ Y₁ with hY | hY
  · let G₂ : ℕ → ℝ := fun p₂ ↦
      (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₁ p₂)).re
    have havg_G₂ : 2 * δ ^ (5 : ℕ) ≤
        (unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦ (G₂ p₂ : ℂ))).re := by
      refine h2δ5.trans_eq ?_
      rw [unifAvg_comm]
      refine congrArg Complex.re (congrArg (unifAvg (almostPrimeSubblock a b j₂))
        (funext fun p₂ ↦ ?_))
      exact hunif_re_eq _ _ fun p₁ ↦ caseBJClean_eq_ofReal_re N T_step lam Q f₁ p₁ p₂
    obtain ⟨p₂₀, hp₂₀, hG₂⟩ := exists_mem_ge_unifAvg hne₂ havg_G₂
    have hp₂₀_lt : (p₂₀ : ℝ) < 2 * Y₁ :=
      (mem_dyadicInterval.mp (hdy₂ hp₂₀)).2.trans_le (by linarith)
    have hY₁_bd := hY_bds j₁ hj₁
    exact ⟨j₁, p₂₀, hj₁, hne₁, hdy₁, hdisj₁, hY₁_bd.1, hY₁_bd.2, hp₂₀_lt,
      by linarith [hG₂, show (0 : ℝ) ≤ δ ^ (5 : ℕ) by positivity]⟩
  · let G₁ : ℕ → ℝ := fun p₂ ↦
      (unifAvg (almostPrimeSubblock a b j₂) (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₁ p₂)).re
    have hswap_pt : ∀ p₁ ∈ almostPrimeSubblock a b j₁, ∀ p₂ ∈ almostPrimeSubblock a b j₂,
        (caseBJClean N T_step lam Q f₁ p₁ p₂).re ≤
          (caseBJClean N T_step lam Q f₁ p₂ p₁).re + δ ^ (5 : ℕ) := fun p₁ hp₁ p₂ hp₂ ↦ by
      have hb := caseBJClean_swap_bound hC_sh hδ0 hN2 hf₁ hlog_shift hswap_bd
        (hsub_to_P2 j₁ hj₁ p₁ hp₁) (hsub_to_P2 j₂ hj₂ p₂ hp₂)
      have := (abs_le.mp hb).2
      linarith
    have hswap_in : ∀ p₂ ∈ almostPrimeSubblock a b j₁,
        (unifAvg (almostPrimeSubblock a b j₂) (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁)).re ≤
          G₁ p₂ + δ ^ (5 : ℕ) := fun p₂ hp₂ ↦ by
      have hrew1 := hunif_re_eq (almostPrimeSubblock a b j₂)
        (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁)
        fun p₁ ↦ caseBJClean_eq_ofReal_re N T_step lam Q f₁ p₂ p₁
      have hrew2 := hunif_re_eq (almostPrimeSubblock a b j₂)
        (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₁ p₂)
        fun p₁ ↦ caseBJClean_eq_ofReal_re N T_step lam Q f₁ p₁ p₂
      have hc1 : (unifAvg (almostPrimeSubblock a b j₂)
          (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁)).re =
          ((almostPrimeSubblock a b j₂).card : ℝ)⁻¹ * ∑ p₁ ∈ almostPrimeSubblock a b j₂,
            (caseBJClean N T_step lam Q f₁ p₂ p₁).re := by
        have hin : (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁) =
            fun p₁ ↦ ((caseBJClean N T_step lam Q f₁ p₂ p₁).re : ℂ) :=
          funext fun p₁ ↦ caseBJClean_eq_ofReal_re N T_step lam Q f₁ p₂ p₁
        rw [hin, unifAvg_ofReal, Complex.ofReal_re]
      have hc2 : G₁ p₂ =
          ((almostPrimeSubblock a b j₂).card : ℝ)⁻¹ * ∑ p₁ ∈ almostPrimeSubblock a b j₂,
            (caseBJClean N T_step lam Q f₁ p₁ p₂).re := by
        dsimp [G₁]
        have hin : (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₁ p₂) =
            fun p₁ ↦ ((caseBJClean N T_step lam Q f₁ p₁ p₂).re : ℂ) :=
          funext fun p₁ ↦ caseBJClean_eq_ofReal_re N T_step lam Q f₁ p₁ p₂
        rw [hin, unifAvg_ofReal, Complex.ofReal_re]
      rw [hc1, hc2]
      have hcard_pos : (0 : ℝ) < (almostPrimeSubblock a b j₂).card := Nat.cast_pos.mpr hne₂.card_pos
      calc ((almostPrimeSubblock a b j₂).card : ℝ)⁻¹ * ∑ p₁ ∈ almostPrimeSubblock a b j₂,
            (caseBJClean N T_step lam Q f₁ p₂ p₁).re
          ≤ ((almostPrimeSubblock a b j₂).card : ℝ)⁻¹ * ∑ p₁ ∈ almostPrimeSubblock a b j₂,
              ((caseBJClean N T_step lam Q f₁ p₁ p₂).re + δ ^ (5 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun p₁ hp₁ ↦ hswap_pt p₂ hp₂ p₁ hp₁)
              (inv_nonneg.mpr hcard_pos.le)
        _ = ((almostPrimeSubblock a b j₂).card : ℝ)⁻¹ * ∑ p₁ ∈ almostPrimeSubblock a b j₂,
              (caseBJClean N T_step lam Q f₁ p₁ p₂).re + δ ^ (5 : ℕ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc,
              inv_mul_cancel₀ hcard_pos.ne', one_mul]
    have havg_G₁ : δ ^ (5 : ℕ) ≤
        (unifAvg (almostPrimeSubblock a b j₁) (fun p₂ ↦ (G₁ p₂ : ℂ))).re := by
      have h1 : (unifAvg (almostPrimeSubblock a b j₁) (fun p₂ ↦
          unifAvg (almostPrimeSubblock a b j₂) (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁))).re =
          ((almostPrimeSubblock a b j₁).card : ℝ)⁻¹ * ∑ p₂ ∈ almostPrimeSubblock a b j₁,
            (unifAvg (almostPrimeSubblock a b j₂)
              (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁)).re := by
        have hin : (fun p₂ ↦ unifAvg (almostPrimeSubblock a b j₂)
              (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁)) =
            fun p₂ ↦ (((unifAvg (almostPrimeSubblock a b j₂)
              (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁)).re : ℝ) : ℂ) :=
          funext fun p₂ ↦ hunif_re_eq _ _ fun p₁ ↦
            caseBJClean_eq_ofReal_re N T_step lam Q f₁ p₂ p₁
        rw [hin, unifAvg_ofReal, Complex.ofReal_re]
      have h2 : (unifAvg (almostPrimeSubblock a b j₁) (fun p₂ ↦ (G₁ p₂ : ℂ))).re =
          ((almostPrimeSubblock a b j₁).card : ℝ)⁻¹ *
            ∑ p₂ ∈ almostPrimeSubblock a b j₁, G₁ p₂ := by
        rw [unifAvg_ofReal, Complex.ofReal_re]
      have hcard_pos : (0 : ℝ) < (almostPrimeSubblock a b j₁).card := Nat.cast_pos.mpr hne₁.card_pos
      have hle : (unifAvg (almostPrimeSubblock a b j₁) (fun p₂ ↦
          unifAvg (almostPrimeSubblock a b j₂)
            (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁))).re ≤
          (unifAvg (almostPrimeSubblock a b j₁) (fun p₂ ↦ (G₁ p₂ : ℂ))).re + δ ^ (5 : ℕ) := by
        rw [h1, h2]
        calc ((almostPrimeSubblock a b j₁).card : ℝ)⁻¹ * ∑ p₂ ∈ almostPrimeSubblock a b j₁,
              (unifAvg (almostPrimeSubblock a b j₂)
                (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₂ p₁)).re
            ≤ ((almostPrimeSubblock a b j₁).card : ℝ)⁻¹ * ∑ p₂ ∈ almostPrimeSubblock a b j₁,
                (G₁ p₂ + δ ^ (5 : ℕ)) := by
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun p₂ hp₂ ↦ hswap_in p₂ hp₂) (inv_nonneg.mpr hcard_pos.le)
          _ = ((almostPrimeSubblock a b j₁).card : ℝ)⁻¹ *
                ∑ p₂ ∈ almostPrimeSubblock a b j₁, G₁ p₂ + δ ^ (5 : ℕ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc,
                inv_mul_cancel₀ hcard_pos.ne', one_mul]
      linarith only [h2δ5, hle]
    obtain ⟨p₂₀, hp₂₀, hG₁⟩ := exists_mem_ge_unifAvg hne₁ havg_G₁
    have hp₂₀_lt : (p₂₀ : ℝ) < 2 * Y₂ := (mem_dyadicInterval.mp (hdy₁ hp₂₀)).2.trans (by linarith)
    have hY₂_bd := hY_bds j₂ hj₂
    exact ⟨j₂, p₂₀, hj₂, hne₂, hdy₂, hdisj₂, hY₂_bd.1, hY₂_bd.2, hp₂₀_lt, hG₁⟩

/-! ### 3. Step 9–11: Diophantine Concatenation, Residue Pigeonhole, and $U^1_{\log}$-Lift -/

private lemma caseB_step9to10_u1 {δ L₂ C_res δ_ic P'₁ P'₂ : ℝ} {N k lam Q T_step H_mid : ℕ}
    {a b j_good : Fin k → ℕ} {p₂₀ : ℕ} {f₁ : ℤ → ℂ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hk : 1 ≤ k) (hN2 : 2 ≤ N)
    (hlam1 : 1 ≤ lam) (hQ1 : 1 ≤ Q.factorial) (hT1 : 1 ≤ T_step) (hHmid1 : 1 ≤ H_mid)
    (hP'₁_ge1 : 1 ≤ P'₁) (ha_lo : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ)) (hP'₂ : ∀ ℓ, (b ℓ : ℝ) < P'₂)
    (ha64 : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ) (hab4 : ∀ ℓ, 4 * a ℓ ≤ b ℓ)
    (hj_good : ∀ ℓ, j_good ℓ < subdyadicSteps k (a ℓ) (b ℓ))
    (hdy_good : almostPrimeSubblock a b j_good ⊆
      dyadicInterval (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ)))
    (hdisj_good : Pairwise (fun ℓ₁ ℓ₂ ↦
      Disjoint
        (Set.Ico (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j_good ℓ₁) : ℝ)
          ((1 + subdyadicEta k (a ℓ₁) (b ℓ₁) (j_good ℓ₁)) *
            (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j_good ℓ₁) : ℝ)))
        (Set.Ico (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j_good ℓ₂) : ℝ)
          ((1 + subdyadicEta k (a ℓ₂) (b ℓ₂) (j_good ℓ₂)) *
            (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j_good ℓ₂) : ℝ)))))
    (hY_lo : P'₁ ≤ ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ))
    (hp₂₀_lt : (p₂₀ : ℝ) < 2 * ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ))
    (hL₂ : 1 ≤ L₂)
    (hcrit : ∀ {k : ℕ}, 1 ≤ k → ∀ (M : Fin k → ℕ) (η : Fin k → ℝ),
      (∀ i, 1 / (8 * (k : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (k : ℝ))) →
      Pairwise (fun i₁ i₂ ↦
        Disjoint (Set.Ico (M i₁ : ℝ) ((1 + η i₁) * (M i₁ : ℝ)))
          (Set.Ico (M i₂ : ℝ) ((1 + η i₂) * (M i₂ : ℝ)))) →
      (∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₂ < (M i : ℝ)) →
      IsDiophantine L₂ (k : ℝ) ((∏ i, (M i : ℝ)) ^ (2 : ℕ))
        ((Fintype.piFinset fun i ↦
          (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime).image
            fun p ↦ ∏ i, ((p i : ℤ) ^ (2 : ℕ))))
    (hM_dioph : ∀ M : Fin k → ℕ, (∀ r, P'₁ ≤ (M r : ℝ) ∧ (M r : ℝ) < P'₂) →
      ∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₂ < (M i : ℝ))
    (hres : ∀ {N q : ℕ}, 2 ≤ N → 1 ≤ q → ∀ {f : ℤ → ℂ}, IsOneBounded f →
      ‖unifAvg (Finset.range q) (fun a ↦
          logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * (n : ℤ) + (a : ℤ)))) -
          logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ ≤
        C_res * (1 + Real.log (q : ℝ)) / Real.log (N : ℝ))
    (hδ6_ic : δ ^ 6 / 2 ≤ δ_ic)
    (hic : ∀ {δ L L' D : ℝ} {N T H : ℕ} {S : Finset ℤ} {f : ℤ → ℂ},
      0 < δ → δ ≤ δ_ic → 1 ≤ L → 1 ≤ L' → 1 ≤ D → 2 ≤ N → 1 ≤ T → 1 ≤ H →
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
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (L' / δ) ^ (8 * L) ∧ (δ / L') ^ (25 * L) ≤ u1LogNorm N q H f)
    (hres5_bd : C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤
      δ ^ 5 / 2)
    (hY_props :
      ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤
        (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ)) ^ 2 ∧
      ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ (T_step : ℝ) ∧
      Real.log ((T_step : ℝ) * (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ)) ^ 2) /
        Real.log (N : ℝ) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) ∧
      (H_mid : ℝ) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) *
        ((T_step : ℝ) * (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ) : ℝ)) ^ 2))
    (hrpow_8 : ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ≤ δ ^ (-(136 * L₂)))
    (hrpow_50_inv : δ ^ (850 * L₂) ≤ ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂))
    (hresE_bd : C_res * (1 + Real.log (((lam * Q.factorial : ℕ) : ℝ))) / Real.log (N : ℝ) ≤
      (1 / 2 : ℝ) * δ ^ (7 + 986 * L₂))
    (hf₁ : IsOneBounded f₁)
    (hstep8 : δ ^ (5 : ℕ) ≤
      (unifAvg (almostPrimeSubblock a b j_good) (fun p₁ ↦
        caseBJClean N T_step lam Q f₁ p₁ p₂₀)).re) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ∧
      δ ^ (4 + 493 * L₂) ≤ u1LogNorm N (lam * (Q.factorial * q)) H_mid f₁ := by
  let M : Fin k → ℕ := fun ℓ ↦ subdyadicPoint k (a ℓ) (b ℓ) (j_good ℓ)
  let η : Fin k → ℝ := fun ℓ ↦ subdyadicEta k (a ℓ) (b ℓ) (j_good ℓ)
  let Y : ℝ := ∏ ℓ, (M ℓ : ℝ)
  have hY_ge1 : 1 ≤ Y := hP'₁_ge1.trans hY_lo
  have hD_ge1 : 1 ≤ Y ^ 2 := one_le_pow₀ hY_ge1
  have hM_range : ∀ ℓ, P'₁ ≤ (M ℓ : ℝ) ∧ (M ℓ : ℝ) < P'₂ := fun ℓ ↦ by
    have hpts := caseB_subdyadic_interval_bounds hk (ha64 ℓ) (hab4 ℓ) (hj_good ℓ)
    exact ⟨(ha_lo ℓ).trans (by exact_mod_cast hpts.1),
      (by exact_mod_cast hpts.2 : (M ℓ : ℝ) ≤ (b ℓ : ℝ)).trans_lt (hP'₂ ℓ)⟩
  have hη : ∀ ℓ, 1 / (8 * (k : ℝ)) ≤ η ℓ ∧ η ℓ ≤ 1 / (4 * (k : ℝ)) := fun ℓ ↦
    (subdyadic_interval_props hk (ha64 ℓ) (hab4 ℓ)).2.2.2.2.1 (j_good ℓ) (hj_good ℓ)
  have hS_dioph_base := hcrit hk M η hη hdisj_good (hM_dioph M hM_range)
  let mcP_coord : Fin k → Finset ℕ := fun ℓ ↦
    (Finset.Ico (M ℓ) ⌈(1 + η ℓ) * (M ℓ : ℝ)⌉₊).filter Nat.Prime
  have hmcP_eq : ∀ ℓ, mcP_coord ℓ = subdyadicPrimeBlock k (a ℓ) (b ℓ) (j_good ℓ) := fun ℓ ↦ by
    have hceil :=
      (subdyadic_interval_props hk (ha64 ℓ) (hab4 ℓ)).2.2.2.2.2.1 (j_good ℓ) (hj_good ℓ)
    dsimp [mcP_coord, M, η]
    rw [hceil, subdyadicPrimeBlock_def]
  let S : Finset ℤ := (Fintype.piFinset mcP_coord).image (fun p ↦ ∏ i, ((p i : ℤ) ^ (2 : ℕ)))
  let S' : Finset ℤ := S.image (· - (p₂₀ : ℤ) ^ 2)
  have hS'_dioph : IsDiophantine L₂ (k : ℝ) (Y ^ 2) S' := by
    have hD_eq : (∏ i, (M i : ℝ)) ^ (2 : ℕ) = Y ^ 2 := by simp [Y]
    rw [← hD_eq]
    exact hS_dioph_base.image_sub_const ((p₂₀ : ℤ) ^ 2)
  let φ : ℕ → ℤ := fun p₁ ↦ (p₁ : ℤ) ^ 2 - (p₂₀ : ℤ) ^ 2
  have hS'_eq : S' = (almostPrimeSubblock a b j_good).image φ := by
    ext s
    simp only [S', S, almostPrimeSubblock_def, Finset.mem_image, Fintype.mem_piFinset, φ]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨∏ i, p i, ⟨p, fun ℓ ↦ ?_, rfl⟩, ?_⟩
      · rw [← hmcP_eq ℓ]; exact hp ℓ
      · rw [Finset.prod_pow, Nat.cast_prod]
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨∏ i, ((p i : ℤ) ^ (2 : ℕ)), ⟨p, fun ℓ ↦ ?_, rfl⟩, ?_⟩
      · rw [hmcP_eq ℓ]; exact hp ℓ
      · rw [Finset.prod_pow, Nat.cast_prod]
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hsq : (x : ℤ) ^ 2 = (y : ℤ) ^ 2 := by dsimp [φ] at hxy; linarith
    have hmul : ((x : ℤ) - (y : ℤ)) * ((x : ℤ) + (y : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Int.ofNat.inj (sub_eq_zero.mp h1)
    · omega
  have hunif_S' : ∀ g : ℤ → ℂ,
      unifAvg S' g = unifAvg (almostPrimeSubblock a b j_good) (fun p₁ ↦ g (φ p₁)) := fun g ↦ by
    rw [hS'_eq, unifAvg_def, unifAvg_def, Finset.card_image_of_injective _ hφ_inj,
      Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h)]
  have hS'_diam : ∀ s ∈ S', |(s : ℝ)| ≤ 4 * (Y ^ 2) := fun s hs ↦ by
    rw [hS'_eq, Finset.mem_image] at hs
    obtain ⟨p₁, hp₁, rfl⟩ := hs
    have hp₁_mem := mem_dyadicInterval.mp (hdy_good hp₁)
    have hp₁_sq : (p₁ : ℝ) ^ 2 ≤ 4 * Y ^ 2 := by nlinarith [hp₁_mem.1, hp₁_mem.2]
    have hp₂₀_sq : (p₂₀ : ℝ) ^ 2 ≤ 4 * Y ^ 2 := by
      nlinarith [hp₂₀_lt, (Nat.cast_nonneg p₂₀ : (0 : ℝ) ≤ p₂₀)]
    dsimp [φ]
    push_cast
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (p₁ : ℝ), sq_nonneg (p₂₀ : ℝ)]
  let q_mod : ℕ := lam * Q.factorial
  have hq_mod1 : 1 ≤ q_mod := Nat.mul_pos hlam1 hQ1
  let G : ℤ → ℂ := fun m ↦
    unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step) (fun t ↦
      unifAvg S' (fun s ↦
        f₁ (m + (q_mod : ℤ) * ((t.1 : ℤ) * s)) *
          starRingEnd ℂ (f₁ (m + (q_mod : ℤ) * ((t.2 : ℤ) * s)))))
  have hG_bd : IsOneBounded G := fun m ↦
    norm_unifAvg_le _ _ zero_le_one fun _ _ ↦
      norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ norm_mul_conj_le_one (hf₁ _) (hf₁ _)
  have hG_real : ∀ m : ℤ, G m = (((G m).re : ℝ) : ℂ) := fun m ↦ by
    have hswap : G m = unifAvg S' (fun s ↦
        ((‖unifAvg (intervalIcc T_step) (fun t ↦
          f₁ (m + (q_mod : ℤ) * ((t : ℤ) * s)))‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp [G]
      rw [unifAvg_comm]
      refine congrArg (unifAvg S') (funext fun s ↦ ?_)
      exact (unifAvg_sq_eq_prod (intervalIcc T_step) (fun t ↦
        f₁ (m + (q_mod : ℤ) * ((t : ℤ) * s)))).symm
    rw [hswap, unifAvg_ofReal, Complex.ofReal_re]
  have hG_step8 : δ ^ (5 : ℕ) ≤ (logAvg (intervalIcc N) (fun n ↦ G (n : ℤ))).re := by
    refine hstep8.trans_eq (congrArg Complex.re ?_)
    have h1 : unifAvg (almostPrimeSubblock a b j_good)
          (fun p₁ ↦ caseBJClean N T_step lam Q f₁ p₁ p₂₀) =
        unifAvg S' (fun s ↦ logAvg (intervalIcc N) (fun n ↦
          unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step) (fun t ↦
            f₁ ((n : ℤ) + (q_mod : ℤ) * ((t.1 : ℤ) * s)) *
              starRingEnd ℂ (f₁ ((n : ℤ) + (q_mod : ℤ) * ((t.2 : ℤ) * s)))))) := by
      rw [hunif_S']
      refine congrArg (unifAvg (almostPrimeSubblock a b j_good)) (funext fun p₁ ↦ ?_)
      refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦
        congrArg (unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step)) (funext fun t ↦ ?_))
      dsimp [q_mod, φ]
      refine congrArg₂ (· * starRingEnd ℂ ·) (congrArg f₁ ?_) (congrArg f₁ ?_) <;> ring
    rw [h1, unifAvg_logAvg_comm]
    refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
    exact (unifAvg_comm _ _ _).symm
  let g_res : ℕ → ℝ := fun a ↦
    (logAvg (intervalIcc N) (fun n ↦ G ((q_mod : ℤ) * (n : ℤ) + (a : ℤ)))).re
  have hg_res_cast : ∀ a : ℕ,
      logAvg (intervalIcc N) (fun n ↦ G ((q_mod : ℤ) * (n : ℤ) + (a : ℤ))) = (g_res a : ℂ) :=
    fun a ↦ by
      dsimp [g_res]
      have hin : (fun n : ℕ ↦ G ((q_mod : ℤ) * (n : ℤ) + (a : ℤ))) =
          fun n : ℕ ↦ ((G ((q_mod : ℤ) * (n : ℤ) + (a : ℤ))).re : ℂ) :=
        funext fun n ↦ hG_real _
      rw [hin, logAvg_ofReal, Complex.ofReal_re]
  have hg_res_le1 : ∀ a : ℕ, g_res a ≤ 1 := fun a ↦ by
    dsimp [g_res]
    refine (Complex.re_le_norm _).trans ?_
    exact norm_logAvg_le _ (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one fun _ _ ↦ hG_bd _
  have hres_diff :
      |(unifAvg (Finset.range q_mod) (fun a ↦ (g_res a : ℂ))).re -
          (logAvg (intervalIcc N) (fun n ↦ G (n : ℤ))).re| ≤ δ ^ (5 : ℕ) / 2 := by
    have hsplit := hres hN2 hq_mod1 hG_bd
    have hrew :
        (fun a : ℕ ↦ logAvg (intervalIcc N) (fun n ↦ G ((q_mod : ℤ) * (n : ℤ) + (a : ℤ)))) =
          fun a : ℕ ↦ (g_res a : ℂ) := funext hg_res_cast
    rw [hrew] at hsplit
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hsplit.trans (by simpa [q_mod] using hres5_bd))
  have havg_res5 : δ ^ (5 : ℕ) / 2 ≤
      (unifAvg (Finset.range q_mod) (fun a ↦ (g_res a : ℂ))).re := by
    have := (abs_le.mp hres_diff).1
    linarith only [hG_step8, this]
  have havg_res6 : δ ^ (6 : ℕ) ≤
      (unifAvg (Finset.range q_mod) (fun a ↦ (g_res a : ℂ))).re := by
    have h65 : δ ^ (6 : ℕ) ≤ δ ^ (5 : ℕ) / 2 := by
      have h5nn : 0 ≤ δ ^ (5 : ℕ) := by positivity
      rw [pow_succ']
      nlinarith only [hδ, h5nn]
    exact h65.trans havg_res5
  let A_good : Finset ℕ := (Finset.range q_mod).filter fun a ↦ δ ^ (6 : ℕ) / 2 ≤ g_res a
  have hAgood_card : (δ ^ (6 : ℕ) / 2) * (q_mod : ℝ) ≤ (A_good.card : ℝ) :=
    exists_good_residue_set hq_mod1 (fun a _ ↦ hg_res_le1 a) (by positivity) havg_res6
  have hAgood_ne : A_good.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (A_good.card : ℝ) :=
      lt_of_lt_of_le (by have hq_pos : (0 : ℝ) < q_mod := Nat.cast_pos.mpr hq_mod1; positivity)
        hAgood_card
    exact_mod_cast hpos
  let f₁_a : ℕ → ℤ → ℂ := fun a m ↦ f₁ ((q_mod : ℤ) * m + (a : ℤ))
  have h_each : ∀ a ∈ A_good, ∃ q : ℕ, 1 ≤ q ∧
      (q : ℝ) ≤ ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) ∧
      ((δ ^ 6 / 2) / (k : ℝ)) ^ (25 * L₂) ≤ u1LogNorm N q H_mid (f₁_a a) := fun a ha ↦ by
    have ha_mem := (Finset.mem_filter.mp ha).2
    have hf₁_a : IsOneBounded (f₁_a a) := fun m ↦ hf₁ _
    have havg_a : δ ^ 6 / 2 ≤
        (logAvg (intervalIcc N) (fun n ↦ unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step)
          (fun p ↦ unifAvg S' (fun s ↦
            f₁_a a ((n : ℤ) + (p.1 : ℤ) * s) *
              starRingEnd ℂ (f₁_a a ((n : ℤ) + (p.2 : ℤ) * s)))))).re := by
      refine ha_mem.trans_eq (congrArg Complex.re (congrArg (logAvg (intervalIcc N))
        (funext fun n ↦ congrArg (unifAvg (intervalIcc T_step ×ˢ intervalIcc T_step))
          (funext fun p ↦ congrArg (unifAvg S') (funext fun s ↦ ?_)))))
      dsimp [f₁_a]
      refine congrArg₂ (· * starRingEnd ℂ ·) (congrArg f₁ (by ring)) (congrArg f₁ (by ring))
    exact hic (by positivity) hδ6_ic hL₂ (by exact_mod_cast hk) hD_ge1 hN2 hT1 hHmid1
      hS'_dioph hS'_diam hY_props.1 hY_props.2.1 hY_props.2.2.1 hY_props.2.2.2 hf₁_a havg_a
  let M_q : ℕ := ⌊((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂)⌋₊
  let q_fn : ℕ → ℕ := fun a ↦ if ha : a ∈ A_good then (h_each a ha).choose else 1
  have hMq1 : 1 ≤ M_q := by
    obtain ⟨a₀, ha₀⟩ := hAgood_ne
    have hspec := (h_each a₀ ha₀).choose_spec
    exact hspec.1.trans (Nat.le_floor hspec.2.1)
  have hMq_ne : (intervalIcc M_q).Nonempty := intervalIcc_nonempty_iff.mpr hMq1
  obtain ⟨q, hq_mem, hq_fib⟩ := exists_fiber_card_ge_nat hMq_ne q_fn fun a ha ↦ by
    have hspec := (h_each a ha).choose_spec
    rw [mem_intervalIcc]
    dsimp [q_fn]; split_ifs
    exact ⟨hspec.1, Nat.le_floor hspec.2.1⟩
  have hq1 : 1 ≤ q := (mem_intervalIcc.mp hq_mem).1
  have hq_le : (q : ℝ) ≤ ((k : ℝ) / (δ ^ 6 / 2)) ^ (8 * L₂) :=
    (by exact_mod_cast (mem_intervalIcc.mp hq_mem).2 : (q : ℝ) ≤ (M_q : ℝ)).trans
      (Nat.floor_le (by positivity))
  let A_q : Finset ℕ := A_good.filter fun a ↦ q_fn a = q
  have hMq_le : (M_q : ℝ) ≤ δ ^ (-(136 * L₂)) :=
    (Nat.floor_le (by positivity)).trans hrpow_8
  have hAq_card : (1 / 2 : ℝ) * δ ^ (6 + 136 * L₂) * (q_mod : ℝ) ≤ (A_q.card : ℝ) := by
    have h2 : (A_good.card : ℝ) / (M_q : ℝ) ≤ (A_q.card : ℝ) := by
      rwa [card_intervalIcc] at hq_fib
    have hpow : (δ ^ 6 / 2) * (q_mod : ℝ) / δ ^ (-(136 * L₂)) =
        (1 / 2 : ℝ) * δ ^ (6 + 136 * L₂) * (q_mod : ℝ) := by
      rw [Real.rpow_neg hδ0.le, div_inv_eq_mul, ← Real.rpow_natCast δ 6, Nat.cast_ofNat]
      have hadd : δ ^ (6 : ℝ) * δ ^ (136 * L₂) = δ ^ (6 + 136 * L₂) :=
        (Real.rpow_add hδ0 _ _).symm
      calc (δ ^ (6 : ℝ) / 2) * (q_mod : ℝ) * δ ^ (136 * L₂)
          = (1 / 2 : ℝ) * (δ ^ (6 : ℝ) * δ ^ (136 * L₂)) * (q_mod : ℝ) := by ring
        _ = (1 / 2 : ℝ) * δ ^ (6 + 136 * L₂) * (q_mod : ℝ) := by rw [hadd]
    calc (1 / 2 : ℝ) * δ ^ (6 + 136 * L₂) * (q_mod : ℝ)
        = (δ ^ 6 / 2) * (q_mod : ℝ) / δ ^ (-(136 * L₂)) := hpow.symm
      _ ≤ (A_good.card : ℝ) / (M_q : ℝ) :=
          div_le_div₀ (Nat.cast_nonneg _) hAgood_card (Nat.cast_pos.mpr hMq1) hMq_le
      _ ≤ (A_q.card : ℝ) := h2
  have hAq_sq : ∀ a ∈ A_q, δ ^ (850 * L₂) ≤ u1LogNormSq N q H_mid (f₁_a a) := fun a ha ↦ by
    have ha_good := (Finset.mem_filter.mp ha).1
    have hq_eq : q_fn a = q := (Finset.mem_filter.mp ha).2
    have hspec := (h_each a ha_good).choose_spec
    have hnorm : ((δ ^ 6 / 2) / (k : ℝ)) ^ (25 * L₂) ≤ u1LogNorm N q H_mid (f₁_a a) := by
      rw [← hq_eq]
      dsimp [q_fn]
      split_ifs
      exact hspec.2.2
    have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
    rw [u1LogNorm_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hsq
    have h50 : ((δ ^ 6 / 2) / (k : ℝ)) ^ (25 * L₂ * (2 : ℕ)) =
        ((δ ^ 6 / 2) / (k : ℝ)) ^ (50 * L₂) := by
      congr 1; push_cast; ring
    rw [h50] at hsq
    exact hrpow_50_inv.trans hsq
  have havg_u1sq : δ ^ (7 + 986 * L₂) ≤
      (unifAvg (Finset.range q_mod)
        (fun a ↦ ((u1LogNormSq N q H_mid (f₁_a a) : ℝ) : ℂ))).re := by
    have hsum_ge : (1 / 2 : ℝ) * δ ^ (6 + 986 * L₂) * (q_mod : ℝ) ≤
        ∑ a ∈ Finset.range q_mod, u1LogNormSq N q H_mid (f₁_a a) := by
      have hsub : A_q ⊆ Finset.range q_mod :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hsum_Aq : (A_q.card : ℝ) * δ ^ (850 * L₂) ≤
          ∑ a ∈ A_q, u1LogNormSq N q H_mid (f₁_a a) := by
        calc (A_q.card : ℝ) * δ ^ (850 * L₂)
            = ∑ _a ∈ A_q, δ ^ (850 * L₂) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ A_q, u1LogNormSq N q H_mid (f₁_a a) :=
              Finset.sum_le_sum fun a ha ↦ hAq_sq a ha
      have hpow_add : (1 / 2 : ℝ) * δ ^ (6 + 136 * L₂) * (q_mod : ℝ) * δ ^ (850 * L₂) =
          (1 / 2 : ℝ) * δ ^ (6 + 986 * L₂) * (q_mod : ℝ) := by
        have hadd : δ ^ (6 + 136 * L₂) * δ ^ (850 * L₂) = δ ^ (6 + 986 * L₂) := by
          rw [← Real.rpow_add hδ0]; congr 1; ring
        calc (1 / 2 : ℝ) * δ ^ (6 + 136 * L₂) * (q_mod : ℝ) * δ ^ (850 * L₂)
            = (1 / 2 : ℝ) * (δ ^ (6 + 136 * L₂) * δ ^ (850 * L₂)) * (q_mod : ℝ) := by ring
          _ = (1 / 2 : ℝ) * δ ^ (6 + 986 * L₂) * (q_mod : ℝ) := by rw [hadd]
      calc (1 / 2 : ℝ) * δ ^ (6 + 986 * L₂) * (q_mod : ℝ)
          = (1 / 2 : ℝ) * δ ^ (6 + 136 * L₂) * (q_mod : ℝ) * δ ^ (850 * L₂) := hpow_add.symm
        _ ≤ (A_q.card : ℝ) * δ ^ (850 * L₂) := by gcongr
        _ ≤ ∑ a ∈ A_q, u1LogNormSq N q H_mid (f₁_a a) := hsum_Aq
        _ ≤ ∑ a ∈ Finset.range q_mod, u1LogNormSq N q H_mid (f₁_a a) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ u1LogNormSq_nonneg _ _ _ _
    have hq_pos : (0 : ℝ) < q_mod := Nat.cast_pos.mpr hq_mod1
    rw [unifAvg_ofReal, Finset.card_range, Complex.ofReal_re]
    have h7_le : δ ^ (7 + 986 * L₂) ≤ (1 / 2 : ℝ) * δ ^ (6 + 986 * L₂) := by
      have hadd : δ ^ (7 + 986 * L₂) = δ * δ ^ (6 + 986 * L₂) := by
        conv_lhs => rw [show (7 + 986 * L₂ : ℝ) = 1 + (6 + 986 * L₂) by ring]
        rw [Real.rpow_add hδ0, Real.rpow_one]
      rw [hadd]
      nlinarith [hδ, Real.rpow_nonneg hδ0.le (6 + 986 * L₂)]
    calc δ ^ (7 + 986 * L₂) ≤ (1 / 2 : ℝ) * δ ^ (6 + 986 * L₂) := h7_le
      _ = ((1 / 2 : ℝ) * δ ^ (6 + 986 * L₂) * (q_mod : ℝ)) / (q_mod : ℝ) := by
          field_simp [hq_pos.ne']
      _ ≤ (∑ a ∈ Finset.range q_mod, u1LogNormSq N q H_mid (f₁_a a)) / (q_mod : ℝ) := by gcongr
      _ = (q_mod : ℝ)⁻¹ * ∑ a ∈ Finset.range q_mod, u1LogNormSq N q H_mid (f₁_a a) := by
          rw [div_eq_mul_inv, mul_comm]
  let g_u1 : ℤ → ℂ := fun m ↦
    unifAvg (intervalIcc H_mid ×ˢ intervalIcc H_mid) (fun h ↦
      diffOpScaled (q_mod * q) h.1 h.2 f₁ m)
  have hg_u1_bd : IsOneBounded g_u1 := fun m ↦
    norm_unifAvg_le _ _ zero_le_one fun h _ ↦ hf₁.diffOpScaled _ _ _ _
  have hg_u1_res : ∀ a : ℕ,
      logAvg (intervalIcc N) (fun n ↦ g_u1 ((q_mod : ℤ) * (n : ℤ) + (a : ℤ))) =
        ((u1LogNormSq N q H_mid (f₁_a a) : ℝ) : ℂ) := fun a ↦ by
    rw [u1LogNormSq_eq_diffOp]
    refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦
      congrArg (unifAvg (intervalIcc H_mid ×ˢ intervalIcc H_mid)) (funext fun h ↦ ?_))
    dsimp [diffOpScaled_apply, f₁_a]
    refine congrArg₂ (· * starRingEnd ℂ ·) (congrArg f₁ ?_) (congrArg f₁ ?_) <;> ring
  have hg_u1_main : logAvg (intervalIcc N) (fun n ↦ g_u1 (n : ℤ)) =
      ((u1LogNormSq N (lam * (Q.factorial * q)) H_mid f₁ : ℝ) : ℂ) := by
    rw [u1LogNormSq_eq_diffOp]
    refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦
      congrArg (unifAvg (intervalIcc H_mid ×ˢ intervalIcc H_mid)) (funext fun h ↦ ?_))
    dsimp [q_mod]
    refine congrArg₂ (· * starRingEnd ℂ ·) (congrArg f₁ ?_) (congrArg f₁ ?_) <;> ring
  have hres2 := hres hN2 hq_mod1 hg_u1_bd
  have hres2_re :
      |(unifAvg (Finset.range q_mod)
          (fun a ↦ ((u1LogNormSq N q H_mid (f₁_a a) : ℝ) : ℂ))).re -
          u1LogNormSq N (lam * (Q.factorial * q)) H_mid f₁| ≤
        (1 / 2 : ℝ) * δ ^ (7 + 986 * L₂) := by
    have hrew1 :
        (fun a : ℕ ↦ logAvg (intervalIcc N) (fun n ↦ g_u1 ((q_mod : ℤ) * (n : ℤ) + (a : ℤ)))) =
          fun a : ℕ ↦ ((u1LogNormSq N q H_mid (f₁_a a) : ℝ) : ℂ) := funext hg_u1_res
    rw [hrew1, hg_u1_main] at hres2
    rw [← Complex.ofReal_re (u1LogNormSq N (lam * (Q.factorial * q)) H_mid f₁),
      ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hres2.trans (by simpa [q_mod] using hresE_bd))
  have hu1_sq_ge : (1 / 2 : ℝ) * δ ^ (7 + 986 * L₂) ≤
      u1LogNormSq N (lam * (Q.factorial * q)) H_mid f₁ := by
    have := (abs_le.mp hres2_re).2
    linarith only [havg_u1sq, this]
  have hpow_sq : (δ ^ (4 + 493 * L₂)) ^ 2 ≤
      u1LogNormSq N (lam * (Q.factorial * q)) H_mid f₁ := by
    have hsq_eq : (δ ^ (4 + 493 * L₂)) ^ 2 = δ * δ ^ (7 + 986 * L₂) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ0.le]
      conv_rhs => arg 1; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ0]
      congr 1; norm_num; ring
    rw [hsq_eq]
    have hnn : 0 ≤ δ ^ (7 + 986 * L₂) := Real.rpow_nonneg hδ0.le _
    nlinarith only [hδ, hnn, hu1_sq_ge]
  refine ⟨q, hq1, hq_le, ?_⟩
  rw [u1LogNorm_def, ← Real.sqrt_sq (Real.rpow_nonneg hδ0.le (4 + 493 * L₂))]
  exact Real.sqrt_le_sqrt hpow_sq

private lemma caseB_step11_u1_lift {δ L₂ C_u1 : ℝ} {N lam Q H H_mid M_out q : ℕ} {f₁ : ℤ → ℂ}
    (_hδ0 : 0 < δ) (hlam1 : 1 ≤ lam) (hH1 : 1 ≤ H) (hHmid1 : 1 ≤ H_mid) (hq1 : 1 ≤ q)
    (_hC_u1 : 0 < C_u1)
    (hu1_comp : ∀ {N q qtilde H Htilde : ℕ}, 1 ≤ q → 1 ≤ qtilde → 1 ≤ H → 1 ≤ Htilde →
      q ∣ qtilde → Htilde * qtilde < H * q → (H * q : ℝ) < (N : ℝ) / 2 →
      ∀ {f : ℤ → ℂ}, IsOneBounded f →
        u1LogNorm N q H f ≤ u1LogNorm N qtilde Htilde f +
          Real.sqrt (C_u1 * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
            ((Htilde * qtilde : ℕ) : ℝ) / ((H * q : ℕ) : ℝ))))
    (hq_step11 :
      Q + q ≤ M_out ∧
      (H : ℝ) * ((lam * M_out.factorial : ℕ) : ℝ) <
        (H_mid : ℝ) * ((lam * (Q.factorial * q) : ℕ) : ℝ) ∧
      ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) < (N : ℝ) / 2 ∧
      Real.sqrt (C_u1 * (Real.log ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ) /
            Real.log (N : ℝ) +
          ((H * (lam * M_out.factorial) : ℕ) : ℝ) /
            ((H_mid * (lam * (Q.factorial * q)) : ℕ) : ℝ))) ≤
        (1 / 2 : ℝ) * δ ^ (4 + 493 * L₂))
    (hf₁ : IsOneBounded f₁)
    (hu1_mid : δ ^ (4 + 493 * L₂) ≤ u1LogNorm N (lam * (Q.factorial * q)) H_mid f₁) :
    (1 / 2 : ℝ) * δ ^ (4 + 493 * L₂) ≤ u1LogNorm N (lam * M_out.factorial) H f₁ := by
  have hdvd : lam * (Q.factorial * q) ∣ lam * M_out.factorial :=
    mul_dvd_mul_left lam (factorial_mul_dvd_factorial_add hq1 hq_step11.1)
  have hlt : H * (lam * M_out.factorial) < H_mid * (lam * (Q.factorial * q)) := by
    exact_mod_cast hq_step11.2.1
  have hq_pos : 1 ≤ lam * (Q.factorial * q) :=
    Nat.mul_pos hlam1 (Nat.mul_pos (Nat.factorial_pos Q) hq1)
  have hqt_pos : 1 ≤ lam * M_out.factorial := Nat.mul_pos hlam1 (Nat.factorial_pos M_out)
  have hN_half : (H_mid : ℝ) * ((lam * (Q.factorial * q) : ℕ) : ℝ) < (N : ℝ) / 2 := by
    rw [← Nat.cast_mul]; exact hq_step11.2.2.1
  have hcomp := hu1_comp hq_pos hqt_pos hHmid1 hH1 hdvd hlt hN_half hf₁
  linarith only [hu1_mid, hcomp, hq_step11.2.2.2]

/-! ### 4. Main Case `\label{eq304b}` Inverse Theorem Reduction -/

/-- Case `\label{eq304b}` of Section 5.2 (`arXiv:2511.09365v2`, lines 681–732): a large periodic
majorant correlation along `almostPrimeSet a b` implies a polynomial lower bound on the local
logarithmic $U^1$-norm $\Vert f_1\Vert_{U^1_{\log}[N; \lambda V, H]}$ with
$V = \lfloor \delta^{-C_{\mathrm{out}}} \rfloor!$. -/
theorem case_eq304b_implies_u1LogNorm
    (C_per B_per C_sup c_b : ℝ)
    (hC_per : 0 < C_per) (hB_per : 1 ≤ B_per) (hC_sup : 0 < C_sup) (hc_b : 0 < c_b)
    (C₂ : ℕ) (hC₂ : 1 ≤ C₂) :
    ∃ (C_out C_pow : ℕ) (δ₀ : ℝ), 1 ≤ C_out ∧ 1 ≤ C_pow ∧ 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N k lam H : ℕ} {P₁ P₂ P'₁ P'₂ X : ℝ}
        {a b : Fin k → ℕ} {lamPer : ℤ → ℝ} {f₁ : ℤ → ℂ},
        0 < δ → δ ≤ δ₀ → 1 ≤ k →
        (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        1 / δ ≤ Real.log (Real.log (N : ℝ)) →
        (k : ℝ) ≤ δ ^ (-10 : ℤ) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → P₁ < P₂ →
        P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P'₂ ^ 10 ≤ P₁ →
        1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        (∀ p : ℕ, p.Prime → p ∣ lam → (p : ℝ) < P'₁) →
        (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
        (∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
          Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ))) →
        Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
        P₁ ≤ X → X ≤ P₂ →
        1 ≤ H → (H : ℝ) ≤ P₁ ^ (1 / 8 : ℝ) →
        IsOneBounded f₁ →
        let Q : ℕ := ⌊δ ^ (-(C₂ : ℝ))⌋₊
        Function.Periodic lamPer (Q.factorial : ℤ) →
        (∀ a₀ : ℤ,
          (unifAvg (Finset.Ico a₀ (a₀ + (Q.factorial : ℤ)))
            (fun x ↦ ((|lamPer x| : ℝ) : ℂ))).re ≤
            C_per * (Real.log (Q : ℝ)) ^ B_per) →
        (unifAvg (dyadicInterval X) (fun x ↦ ((|lamPer (x : ℤ)| : ℝ) : ℂ))).re ≤
          C_per * (Real.log (Q : ℝ)) ^ B_per →
        (∀ n : ℤ, |lamPer n| ≤ C_sup * (Q : ℝ) ^ 2) →
        c_b * δ ^ 2 ≤
          ‖unifAvg (dyadicInterval X) (fun x ↦ (lamPer (x : ℤ) : ℂ) *
            logAvg (intervalIcc N) (fun n ↦ logAvg (almostPrimeSet a b) (fun p₁ ↦
              logAvg (almostPrimeSet a b) (fun p₂ ↦
                f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                  starRingEnd ℂ
                    (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))))‖ →
        δ ^ C_pow ≤ u1LogNorm N (lam * (⌊δ ^ (-(C_out : ℝ))⌋₊).factorial) H f₁ := by
  obtain ⟨C_sh, hC_sh, hlog_shift⟩ := log_avg_shift
  obtain ⟨C_frob, hC_frob, hfrob⟩ := frobenius_coin
  obtain ⟨δ_cop, hδ_cop, hcop_lem⟩ := coprimality_lem
  obtain ⟨L₂, hL₂, hcrit⟩ := crit_estimate_of_disjoint_eta 2 (by omega)
  obtain ⟨C_res, hC_res, hres⟩ := residue_split
  obtain ⟨C_u1, hC_u1, hu1_comp⟩ := u1LogNorm_le_of_dvd
  obtain ⟨δ_ic, hδ_ic, _, hic⟩ := input_concat
  obtain ⟨C_out, hCout_ge1, δ₀, hδ₀_pos, hδ₀_half, hthresh⟩ :=
    caseB_thresholds C_per B_per C_sup c_b hC_per hB_per hC_sup hc_b C₂ hC₂
      C_sh C_frob δ_cop L₂ C_res C_u1 δ_ic
      hC_sh hC_frob hδ_cop hL₂ hC_res hC_u1 hδ_ic
  let C_pow : ℕ := 5 + ⌈493 * L₂⌉₊
  refine ⟨C_out, C_pow, δ₀, hCout_ge1, by dsimp [C_pow]; omega, hδ₀_pos, hδ₀_half, ?_⟩
  intro δ N k lam H P₁ P₂ P'₁ P'₂ X a b lamPer f₁ hδ0 hδ hk hk_LL hLLN hk_δ
    hP'₁ h12 h21 hP₁P₂ hP2 hP1_p2 hlam1 hlamX hlam_prime hab_range hloglog hdisj
    hXlo hXhi hH1 hH_le hf₁ Q hper hlam_block hlam_dyad hlam_sup hcaseB
  have hδ_half : δ < 1 / 2 := hδ.trans_lt hδ₀_half
  obtain ⟨hN3, _, hP'₁_ee, hP'₁_16, _, hX_ge4, hQ2, hT1, hX'1, hHmid1, _,
    hQfac_lt, hX'_le, herr_ord, herr_log, hCper_le, hδ100_cb, hδ100_q, hδ_cop_le,
    herr_per, herr_frob, herr_sh2, h4δ5, h64k2, hkδ16, hswap_bd, hδ6_ic, hres5_bd,
    hM_dioph, hY₁_props, hrpow_8, hrpow_50_inv, hresE_bd, hq_step11⟩ :=
    hthresh hδ0 hδ hk hk_LL hLLN hk_δ hP'₁ h12 h21 hP₁P₂ hP2 hP1_p2 hlam1 hlamX
      hXlo hXhi hH1 hH_le
  let T_step : ℕ := ⌊P₁ ^ (1 / 2 : ℝ)⌋₊
  let X' : ℕ := ⌊δ ^ 5 * X / (Q.factorial : ℝ)⌋₊
  let H_mid : ℕ := ⌊P₁ ^ (1 / 4 : ℝ)⌋₊
  let M_out : ℕ := ⌊δ ^ (-(C_out : ℝ))⌋₊
  have hN2 : 2 ≤ N := by omega
  have hP'₁_ge1 : 1 ≤ P'₁ := by linarith only [hP'₁_16]
  have ha_lo : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ) := fun ℓ ↦ (hab_range ℓ).1
  have hP'₂ : ∀ ℓ, (b ℓ : ℝ) < P'₂ := fun ℓ ↦ (hab_range ℓ).2
  have ha64 : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ := fun ℓ ↦ by exact_mod_cast h64k2.trans (ha_lo ℓ)
  have hab4 : ∀ ℓ, 4 * a ℓ ≤ b ℓ := caseB_four_mul_a_le_b hkδ16 hP'₁_ee ha_lo hloglog
  have hcop_defect := hcop_lem hδ0 hδ_cop_le hk hdisj (fun ℓ ↦ hP'₁_ee.trans (ha_lo ℓ)) hloglog
  have hstep1 := caseB_step1_shift hC_sup hδ0 hδ_half hk hN2 hlam1 hP'₁_ee hP'₂ ha_lo hloglog hdisj
    hX_ge4 hQ2 hT1 hper hlam_dyad hCper_le hlam_sup hf₁ C_sh hC_sh hlog_shift herr_ord herr_log
    hcaseB
  have hstep2 := caseB_step2_cs hc_b hδ0 hδ_half hk hN2 hP'₁_ee hP'₂ ha_lo hloglog hdisj
    hlam_dyad hCper_le hδ100_cb hδ100_q hf₁ hstep1
  have hstep6 := caseB_step3to6_frob hδ0 hδ_half hk hN2 hlam1 hP'₁_ee ha_lo hP'₂ hloglog hdisj
    hlam_prime hX_ge4 (Nat.factorial_pos Q) hT1 hX'1 hQfac_lt hper hlam_block hlam_dyad hCper_le
    hδ100_q hcop_defect hX'_le herr_per C_frob C_sh hC_frob hC_sh hfrob hlog_shift herr_frob
    herr_sh2 h4δ5 hf₁ hstep2
  obtain ⟨j_good, p₂₀, hj_good, _, hdy_good, hdisj_good, hY_lo, hY_hi, hp₂₀_lt, hstep8⟩ :=
    caseB_step7to8_subdyadic hC_sh hδ0 hδ_half hk hN2 hP'₁_ee ha_lo hP'₂ hloglog hdisj
      h64k2 hkδ16 hcop_defect.1 hlog_shift hswap_bd hf₁ hstep6
  obtain ⟨q, hq1, hq_le, hstep10⟩ :=
    caseB_step9to10_u1 hδ0 hδ_half hk hN2 hlam1 (Nat.factorial_pos Q) hT1 hHmid1 hP'₁_ge1
      ha_lo hP'₂ ha64 hab4 hj_good hdy_good hdisj_good hY_lo hp₂₀_lt hL₂ hcrit hM_dioph hres
      hδ6_ic hic hres5_bd (hY₁_props _ hY_lo hY_hi) hrpow_8 hrpow_50_inv hresE_bd hf₁ hstep8
  have hstep11 := caseB_step11_u1_lift hδ0 hlam1 hH1 hHmid1 hq1 hC_u1 hu1_comp
    (hq_step11 q hq1 hq_le) hf₁ hstep10
  have hCpow_le : δ ^ C_pow ≤ (1 / 2 : ℝ) * δ ^ (4 + 493 * L₂) := by
    have hδ1 : δ ≤ 1 := hδ_half.le.trans (by norm_num)
    have hceil : (5 + 493 * L₂ : ℝ) ≤ (C_pow : ℝ) := by
      dsimp [C_pow]; push_cast; linarith [Nat.le_ceil (493 * L₂)]
    have h1 : δ ^ C_pow ≤ δ ^ (5 + 493 * L₂) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hceil
    have h2 : δ ^ (5 + 493 * L₂) = δ * δ ^ (4 + 493 * L₂) := by
      conv_lhs => rw [show (5 + 493 * L₂ : ℝ) = 1 + (4 + 493 * L₂) by ring]
      rw [Real.rpow_add hδ0, Real.rpow_one]
    have hnn : 0 ≤ δ ^ (4 + 493 * L₂) := Real.rpow_nonneg hδ0.le _
    exact h1.trans (by rw [h2]; nlinarith only [hδ_half, hnn])
  exact hCpow_le.trans hstep11

end Papers.arxiv_2511_09365
