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

public import Papers.arxiv_2511_09365.InverseTheoremAux

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Reduction Steps for the Inverse Theorem

This module formalizes the reduction steps in the proof of the inverse theorem (Section 5.2 of
Green and Sawhney, `arXiv:2511.09365v2`) under standard Lean axioms, bridging from the starting
bilinear-product correlation `\label{key-assump}` through `\label{eq304}` / `\label{eq304a}` /
`\label{eq304b}` to the localized subdyadic uniform-average form `\label{eq306e}`.

## Main declarations

* `key_assump_to_dyadic_X`: eliminates $f_2$ via logarithmic dilation invariance and localizes
  $p \in [P_1, P_2)$ to a dyadic prime slice $I_p \subseteq [X, 2X)$ (`lines 577–585`), using the
  tacit proof-implicit interval-ratio condition `(3 / 2) * P₁ ≤ P₂` from line 584.
* `dyadic_X_to_eq304a_or_eq304b`: introduces $\tilde{\Lambda}$ and $\Lambda_{\mathrm{per}}$,
  replaces $[p'_1, p'_2] \mid n$ by $p'_1 p'_2 \mid n$ via `coprimality_lem`, applies
  `logAvg_dilate`, and splits into `\label{eq304a}` or `\label{eq304b}` (`lines 585–602`).
* `eq304a_to_eq306e`: localizes `p₁', p₂'` to subdyadic blocks `almostPrimeSubblock` and localizes
  $n \in [N]$ to a uniform average on a subinterval $[a_I, b_I)$ (`lines 605–616`).

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5.2:
* Lines 577–585: `key_assump_to_dyadic_X`.
* Lines 585–602: `dyadic_X_to_eq304a_or_eq304b`.
* Lines 605–616: `eq304a_to_eq306e`.

## Formalization Notes

None. -/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Analytic Helpers -/

private lemma pow_div_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    (t / (n : ℝ)) ^ n ≤ Real.exp t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : t / (n : ℝ) ≤ 1 + t / (n : ℝ) := le_add_of_nonneg_left zero_le_one
  have h2 : 1 + t / (n : ℝ) ≤ Real.exp (t / (n : ℝ)) := by linarith [Real.add_one_le_exp (t / n)]
  calc (t / (n : ℝ)) ^ n ≤ (Real.exp (t / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) (h1.trans h2) n
    _ = Real.exp ((n : ℝ) * (t / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp t := by rw [mul_div_cancel₀ _ hn_pos.ne']

theorem log_le_nat_mul_rpow_inv {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 1 ≤ m) :
    Real.log u ≤ (m : ℝ) * u ^ ((m : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpow_pos : 0 < u ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos hu _
  have h1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hu] at h1
  have h2 : (m : ℝ)⁻¹ * Real.log u ≤ u ^ ((m : ℝ)⁻¹) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hm_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at h3

private lemma log_nat_pos_of_pos_log_log {N : ℕ} (hN : 0 < Real.log (Real.log (N : ℝ))) :
    0 < Real.log (N : ℝ) ∧ 2 ≤ N := by
  have hN2 : 2 ≤ N := by
    by_contra! hlt
    interval_cases N
    · simp at hN
    · simp at hN
  exact ⟨Real.log_pos (by exact_mod_cast (by omega : 1 < N)), hN2⟩

theorem log_div_log_le_of_exp_le {δ M : ℝ} {n : ℕ} (hδ0 : 0 < δ) (hn : 1 ≤ n)
    (hM : 0 < Real.log M) (hN : 1 / δ ≤ Real.log (Real.log M)) :
    (Real.log M) ^ (-(1 / 4 : ℝ)) ≤ ((4 * (n : ℝ)) ^ n) * δ ^ n := by
  have hlogN_ge : Real.exp (1 / δ) ≤ Real.log M :=
    (Real.exp_le_exp.mpr hN).trans_eq (Real.exp_log hM)
  have h4_le : Real.exp ((1 / 4 : ℝ) / δ) ≤ (Real.log M) ^ (1 / 4 : ℝ) := by
    calc Real.exp ((1 / 4 : ℝ) / δ) = (Real.exp (1 / δ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.exp_mul]; ring_nf
      _ ≤ (Real.log M) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Real.exp_pos _).le hlogN_ge (by norm_num)
  have hpow := pow_div_le_exp_of_nonneg (t := (1 / 4 : ℝ) / δ) (by positivity) hn
  have hcomb : ((1 / 4 : ℝ) / δ / (n : ℝ)) ^ n ≤ (Real.log M) ^ (1 / 4 : ℝ) := hpow.trans h4_le
  have hrew : ((1 / 4 : ℝ) / δ / (n : ℝ)) ^ n = (((4 * (n : ℝ)) ^ n) * δ ^ n)⁻¹ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_pow, ← inv_pow]
    congr 1
    field_simp [hδ0.ne', hn_pos.ne']
  rw [hrew] at hcomb
  calc (Real.log M) ^ (-(1 / 4 : ℝ)) = ((Real.log M) ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hM.le _
    _ ≤ (((4 * (n : ℝ)) ^ n) * δ ^ n)⁻¹⁻¹ := inv_anti₀ (by positivity) hcomb
    _ = ((4 * (n : ℝ)) ^ n) * δ ^ n := inv_inv _

private lemma exists_pnt_theta_close :
    ∃ X_pnt : ℝ, 100 ≤ X_pnt ∧ ∀ x : ℝ, X_pnt ≤ x →
      |Chebyshev.theta x - x| ≤ (1 / 32 : ℝ) * x := by
  obtain ⟨C₂, hC₂_pos, hpsi⟩ := MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 2
  let X_pnt : ℝ := max (Real.exp (8 * C₂ + 8)) ((512 : ℝ) ^ 4 + 100)
  have hX_100 : 100 ≤ X_pnt := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨X_pnt, hX_100, fun x hx ↦ ?_⟩
  have hx_3 : 3 ≤ x := by linarith
  have hx_1 : 1 ≤ x := by linarith
  have hlog_ge : 8 * C₂ + 8 ≤ Real.log x := by
    have h1 := (le_max_left (Real.exp (8 * C₂ + 8)) ((512 : ℝ) ^ 4 + 100)).trans hx
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlog_pos : 0 < Real.log x := by linarith
  have hpsi_err : |Chebyshev.psi x - x| ≤ (1 / 64 : ℝ) * x := by
    have h1 := hpsi x hx_3
    have hrpow : (Real.log x) ^ (2 : ℝ) = (Real.log x) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hrpow] at h1
    have hden : 64 * C₂ ≤ (Real.log x) ^ 2 := by nlinarith
    have hdiv : C₂ / (Real.log x) ^ 2 ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (pow_pos hlog_pos 2) (by norm_num)]
      linarith
    calc |Chebyshev.psi x - x| ≤ C₂ * x / (Real.log x) ^ 2 := h1
      _ = (C₂ / (Real.log x) ^ 2) * x := by ring
      _ ≤ (1 / 64 : ℝ) * x := mul_le_mul_of_nonneg_right hdiv (by linarith)
  have htheta_err : |Chebyshev.psi x - Chebyshev.theta x| ≤ (1 / 64 : ℝ) * x := by
    have h1 := Chebyshev.psi_sub_theta_le (x := x) hx_1
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
    let u : ℝ := Real.sqrt (Real.sqrt x)
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu_sq : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    have hu4 : u ^ 4 = x := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu_sq, Real.sq_sqrt (by linarith)]
    have hu_ge : 512 ≤ u := by
      have h512 : (512 : ℝ) ^ 4 ≤ x :=
        (by linarith : (512 : ℝ) ^ 4 ≤ (512 : ℝ) ^ 4 + 100).trans
          ((le_max_right (Real.exp (8 * C₂ + 8)) _).trans hx)
      rw [← hu4] at h512
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hu_pos.le h512
    have hlog_le : Real.log x ≤ 4 * u := by
      rw [← hu4, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)) (by norm_num)
    calc Chebyshev.psi x - Chebyshev.theta x
        ≤ 2 * Real.sqrt x * Real.log x := h1
      _ ≤ 2 * u ^ 2 * (4 * u) := by
          rw [hu_sq]; gcongr
      _ = 8 * u ^ 3 := by ring
      _ ≤ (1 / 64 : ℝ) * (u ^ 4) := by nlinarith [pow_nonneg hu_pos.le 3]
      _ = (1 / 64 : ℝ) * x := by rw [hu4]
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    rw [show Chebyshev.theta x - x =
      (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) by ring]
    exact abs_sub _ _
  linarith

private lemma sum_prime_Ico_inv_ge {X_pnt : ℝ} (hXp : 100 ≤ X_pnt)
    (htheta : ∀ x : ℝ, X_pnt ≤ x → |Chebyshev.theta x - x| ≤ (1 / 32 : ℝ) * x)
    {Y Y' : ℝ} (hY : X_pnt + 1 ≤ Y) (hlo : (4 / 3 : ℝ) * Y ≤ Y') (hhi : Y' ≤ 2 * Y) :
    (1 / 64 : ℝ) / Real.log Y ≤
      ∑ p ∈ (Finset.Ico ⌈Y⌉₊ ⌈Y'⌉₊).filter Nat.Prime, ((p : ℝ)⁻¹) := by
  let A : ℕ := ⌈Y⌉₊
  let B_hi : ℕ := ⌈Y'⌉₊
  have hY100 : 100 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hA_lt : (A : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY_pos.le
  have hA_ge1 : 1 ≤ A := Nat.ceil_pos.mpr hY_pos
  have hBhi_ge : (4 / 3 : ℝ) * Y ≤ (B_hi : ℝ) := hlo.trans (Nat.le_ceil Y')
  have hA_lt_Bhi : A < B_hi := by
    exact_mod_cast (by linarith : (A : ℝ) < (B_hi : ℝ))
  let B : ℕ := B_hi - 1
  have hAB : A ≤ B := by omega
  have hB_ge : (4 / 3 : ℝ) * Y - 1 ≤ (B : ℝ) := by
    have hcast : (B_hi : ℝ) = (B : ℝ) + 1 := by exact_mod_cast (by omega : B_hi = B + 1)
    linarith
  have hB_ge_Xp : X_pnt ≤ (B : ℝ) := by linarith
  have hAm1_ge_Xp : X_pnt ≤ ((A - 1 : ℕ) : ℝ) := by
    have h1 : Y ≤ (A : ℝ) := Nat.le_ceil Y
    have hcast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
      rw [Nat.cast_sub hA_ge1, Nat.cast_one]
    linarith
  have hAm1_le_Y : ((A - 1 : ℕ) : ℝ) ≤ Y := by
    have hcast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
      rw [Nat.cast_sub hA_ge1, Nat.cast_one]
    linarith
  have hthetaB := (abs_le.mp (htheta (B : ℝ) hB_ge_Xp)).1
  have hthetaA := (abs_le.mp (htheta ((A - 1 : ℕ) : ℝ) hAm1_ge_Xp)).2
  have htheta_diff : (1 / 8 : ℝ) * Y ≤
      Chebyshev.theta (B : ℝ) - Chebyshev.theta ((A - 1 : ℕ) : ℝ) := by
    linarith
  have hIco_eq : Finset.Ico A B_hi = Finset.Icc A B := by
    ext p; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  let S := (Finset.Ico A B_hi).filter Nat.Prime
  have htheta_sum : Chebyshev.theta (B : ℝ) - Chebyshev.theta ((A - 1 : ℕ) : ℝ) =
      ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      Nat.floor_natCast]
    have hsplit : (Finset.Icc 0 B).filter Nat.Prime =
        (Finset.Icc 0 (A - 1)).filter Nat.Prime ∪ (Finset.Icc A B).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, hpB⟩, hp⟩
        rcases le_or_gt A p with hAp | hAp
        · exact Or.inr ⟨⟨hAp, hpB⟩, hp⟩
        · exact Or.inl ⟨⟨Nat.zero_le _, by omega⟩, hp⟩
      · rintro (⟨⟨_, hpA⟩, hp⟩ | ⟨⟨hAp, hpB⟩, hp⟩)
        · exact ⟨⟨Nat.zero_le _, by omega⟩, hp⟩
        · exact ⟨⟨Nat.zero_le _, hpB⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 0 (A - 1)).filter Nat.Prime)
        ((Finset.Icc A B).filter Nat.Prime) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    simp only [S, hIco_eq]
  have hlogY_ge1 : 1 ≤ Real.log Y := by
    have : Real.exp 1 ≤ Y := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at h
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hterm : ∀ p ∈ S, Real.log (p : ℝ) / (4 * Y * Real.log Y) ≤ ((p : ℝ)⁻¹) := by
    intro p hp
    have hp_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    have hp_pr := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    have hp_lt_2Y : (p : ℝ) ≤ 2 * Y := (Nat.lt_ceil.mp hp_Ico.2).le.trans hhi
    have hlogp_le : Real.log (p : ℝ) ≤ 2 * Real.log Y := by
      have h1 := Real.log_le_log hp_pos hp_lt_2Y
      rw [Real.log_mul (by norm_num) hY_pos.ne'] at h1
      linarith [Real.log_two_lt_d9]
    have hmul : (p : ℝ) * Real.log (p : ℝ) ≤ 4 * Y * Real.log Y := by
      calc (p : ℝ) * Real.log (p : ℝ) ≤ (2 * Y) * (2 * Real.log Y) :=
            mul_le_mul hp_lt_2Y hlogp_le (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))
              (by positivity)
        _ = 4 * Y * Real.log Y := by ring
    rw [div_le_iff₀ (by positivity)]
    calc Real.log (p : ℝ) = ((p : ℝ) * Real.log (p : ℝ)) * (p : ℝ)⁻¹ := by
          field_simp [hp_pos.ne']
      _ ≤ (4 * Y * Real.log Y) * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (p : ℝ)⁻¹ * (4 * Y * Real.log Y) := by ring
  have hsum_inv : ((1 / 8 : ℝ) * Y) / (4 * Y * Real.log Y) ≤ ∑ p ∈ S, ((p : ℝ)⁻¹) := by
    calc ((1 / 8 : ℝ) * Y) / (4 * Y * Real.log Y)
        ≤ (∑ p ∈ S, Real.log (p : ℝ)) / (4 * Y * Real.log Y) := by
          rw [← htheta_sum]; exact div_le_div_of_nonneg_right htheta_diff (by positivity)
      _ = ∑ p ∈ S, Real.log (p : ℝ) / (4 * Y * Real.log Y) := Finset.sum_div _ _ _
      _ ≤ ∑ p ∈ S, ((p : ℝ)⁻¹) := Finset.sum_le_sum hterm
  have hsimp : ((1 / 8 : ℝ) * Y) / (4 * Y * Real.log Y) = (1 / 32 : ℝ) / Real.log Y := by
    field_simp [hY_pos.ne', hlogY_pos.ne']
    ring
  rw [hsimp] at hsum_inv
  have h64 : (1 / 64 : ℝ) / Real.log Y ≤ (1 / 32 : ℝ) / Real.log Y :=
    div_le_div_of_nonneg_right (by norm_num) hlogY_pos.le
  exact h64.trans hsum_inv

/-! ### 2. Averaging Calculus, Interval Partitions, and Parameter Bounds -/

theorem logAvg_comm_three (S T U : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    logAvg S (fun n ↦ logAvg T (fun p₁ ↦ logAvg U (fun p₂ ↦ f n p₁ p₂))) =
      logAvg T (fun p₁ ↦ logAvg U (fun p₂ ↦ logAvg S (fun n ↦ f n p₁ p₂))) := by
  rw [logAvg_comm S T]
  exact congrArg (logAvg T) (funext fun p₁ ↦ logAvg_comm S U _)

theorem star_logAvg (S : Finset ℕ) (f : ℕ → ℂ) :
    starRingEnd ℂ (logAvg S f) = logAvg S (fun n ↦ starRingEnd ℂ (f n)) := by
  simp only [logAvg_def, map_div₀, map_sum, map_inv₀, Complex.conj_natCast]

theorem logAvg_mul_logAvg (S T : Finset ℕ) (f g : ℕ → ℂ) :
    logAvg S f * logAvg T g = logAvg S (fun p₁ ↦ logAvg T (fun p₂ ↦ f p₁ * g p₂)) := by
  rw [mul_comm, ← logAvg_const_mul S (logAvg T g) f]
  refine congrArg (logAvg S) (funext fun p₁ ↦ ?_)
  rw [mul_comm, ← logAvg_const_mul T (f p₁) g]

theorem logAvg_ofReal_re_eq (S : Finset ℕ) (f : ℕ → ℝ) :
    (logAvg S (fun n ↦ (f n : ℂ))).re =
      (∑ n ∈ S, f n / (n : ℝ)) / (∑ n ∈ S, ((n : ℝ)⁻¹)) := by
  rw [logAvg_ofReal, Complex.ofReal_re]

private lemma logAvg_ofReal_mono (S : Finset ℕ) {f g : ℕ → ℝ}
    (hfg : ∀ n ∈ S, f n ≤ g n) :
    (logAvg S (fun n ↦ (f n : ℂ))).re ≤ (logAvg S (fun n ↦ (g n : ℂ))).re := by
  rw [logAvg_ofReal_re_eq, logAvg_ofReal_re_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n hn ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact div_le_div_of_nonneg_right (hfg n hn) (Nat.cast_nonneg n)

theorem norm_logAvg_le_re (S : Finset ℕ) (hSpos : ∀ n ∈ S, 1 ≤ n)
    {f : ℕ → ℂ} {r : ℕ → ℝ} (hr : ∀ n ∈ S, ‖f n‖ ≤ r n) :
    ‖logAvg S f‖ ≤ (logAvg S (fun n ↦ (r n : ℂ))).re := by
  by_cases hS : S = ∅
  · simp [hS]
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  let D : ℝ := ∑ n ∈ S, ((n : ℝ)⁻¹)
  have hD : 0 < D := Finset.sum_pos (fun n hn ↦ by have := hSpos n hn; positivity) hne
  have hden : ∑ n ∈ S, ((n : ℂ)⁻¹) = (D : ℂ) := by dsimp [D]; push_cast; rfl
  rw [logAvg_ofReal_re_eq, logAvg_def, hden, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hD.le]
  refine div_le_div_of_nonneg_right ?_ hD.le
  calc ‖∑ n ∈ S, f n / (n : ℂ)‖ ≤ ∑ n ∈ S, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ S, ‖f n‖ / (n : ℝ) :=
        Finset.sum_congr rfl fun n _ ↦ by rw [norm_div, Complex.norm_natCast]
    _ ≤ ∑ n ∈ S, r n / (n : ℝ) :=
        Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_right (hr n hn) (Nat.cast_nonneg n)

theorem norm_logAvg_double_re_le (S : Finset ℕ) (hSpos : ∀ p ∈ S, 1 ≤ p)
    {f : ℕ → ℕ → ℂ} {r : ℕ → ℕ → ℝ} (hr : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ‖f p₁ p₂‖ ≤ r p₁ p₂) :
    ‖logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦ f p₁ p₂))‖ ≤
      (logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦ (r p₁ p₂ : ℂ)))).re := by
  have h1 := norm_logAvg_le_re S hSpos (r := fun p₁ ↦ (logAvg S (fun p₂ ↦ (r p₁ p₂ : ℂ))).re)
    fun p₁ hp₁ ↦ norm_logAvg_le_re S hSpos fun p₂ hp₂ ↦ hr p₁ hp₁ p₂ hp₂
  refine h1.trans_eq (congrArg Complex.re (congrArg (logAvg S) (funext fun p₁ ↦ ?_)))
  rw [logAvg_ofReal, Complex.ofReal_re]

theorem unifAvg_ofReal_re_eq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (unifAvg S (fun x ↦ (f x : ℂ))).re = (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x := by
  rw [unifAvg_ofReal, Complex.ofReal_re]

theorem unifAvg_ofReal_mono {α : Type*} (S : Finset α) {f g : α → ℝ}
    (hfg : ∀ x ∈ S, f x ≤ g x) :
    (unifAvg S (fun x ↦ (f x : ℂ))).re ≤ (unifAvg S (fun x ↦ (g x : ℂ))).re := by
  simp only [unifAvg_ofReal_re_eq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfg) (by positivity)

theorem norm_unifAvg_le_re {α : Type*} (S : Finset α) {f : α → ℂ} {r : α → ℝ}
    (hr : ∀ x ∈ S, ‖f x‖ ≤ r x) :
    ‖unifAvg S f‖ ≤ (unifAvg S (fun x ↦ (r x : ℂ))).re := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero] at hS; simp [hS]
  rw [unifAvg_ofReal_re_eq, unifAvg_def, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ hr x hx)

theorem unifAvg_sum {α β : Type*} (S : Finset α) (T : Finset β) (f : β → α → ℂ) :
    unifAvg S (fun x ↦ ∑ b ∈ T, f b x) = ∑ b ∈ T, unifAvg S (fun x ↦ f b x) := by
  simp only [unifAvg_def, Finset.sum_comm (s := S) (t := T), Finset.mul_sum]

theorem unifAvg_add {α : Type*} (S : Finset α) (f g : α → ℂ) :
    unifAvg S (fun x ↦ f x + g x) = unifAvg S f + unifAvg S g := by
  simp only [unifAvg_def, Finset.sum_add_distrib, mul_add]

theorem unifAvg_diff_norm_le {S : Finset ℕ} {ψ : ℤ → ℝ} {C_ψ err : ℝ}
    {A₁ A₂ : ℕ → ℂ}
    (hψ : (unifAvg S (fun x ↦ ((|ψ (x : ℤ)| : ℝ) : ℂ))).re ≤ C_ψ)
    (herr : 0 ≤ err) (hdiff : ∀ x ∈ S, ‖A₁ x - A₂ x‖ ≤ err) :
    ‖unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * A₁ x)‖ -
      ‖unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * A₂ x)‖ ≤ C_ψ * err := by
  have hrew : unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * A₁ x) -
      unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * A₂ x) =
      unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * (A₁ x - A₂ x)) := by
    rw [unifAvg_def, unifAvg_def, unifAvg_def, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hbd : ‖unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * (A₁ x - A₂ x))‖ ≤
      (unifAvg S (fun x ↦ ((|ψ (x : ℤ)| * err : ℝ) : ℂ))).re := by
    refine norm_unifAvg_le_re S fun x hx ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hdiff x hx) (abs_nonneg _)
  have heq : (unifAvg S (fun x ↦ ((|ψ (x : ℤ)| * err : ℝ) : ℂ))).re =
      (unifAvg S (fun x ↦ ((|ψ (x : ℤ)| : ℝ) : ℂ))).re * err := by
    simp only [unifAvg_ofReal_re_eq, ← Finset.sum_mul]; ring
  have h1 : ‖unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * A₁ x) -
      unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * A₂ x)‖ ≤ C_ψ * err := by
    rw [hrew]; exact hbd.trans (heq ▸ mul_le_mul_of_nonneg_right hψ herr)
  linarith only [norm_le_norm_add_norm_sub' (unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * A₁ x))
    (unifAvg S (fun x ↦ (ψ (x : ℤ) : ℂ) * A₂ x)), h1]

theorem unifAvg_double_ofReal_sub_le {α β : Type*} {S : Finset α} {T : Finset β}
    (hS : S.Nonempty) (hT : T.Nonempty) {f g : α → β → ℝ} {E : ℝ}
    (hfg : ∀ a b, f a b - g a b ≤ E) :
    (unifAvg S (fun p₁ ↦ unifAvg T (fun p₂ ↦ (f p₁ p₂ : ℂ)))).re - E ≤
      (unifAvg S (fun p₁ ↦ unifAvg T (fun p₂ ↦ (g p₁ p₂ : ℂ)))).re := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hT_ne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  have h1 : (unifAvg S (fun p₁ ↦ unifAvg T (fun p₂ ↦ (f p₁ p₂ : ℂ)))).re ≤
      (unifAvg S (fun p₁ ↦ unifAvg T (fun p₂ ↦ ((g p₁ p₂ + E : ℝ) : ℂ)))).re := by
    simp only [unifAvg_ofReal, Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₂ _ ↦ by linarith [hfg p₁ p₂])
        (by positivity)) (by positivity)
  have h2 : (unifAvg S (fun p₁ ↦ unifAvg T (fun p₂ ↦ ((g p₁ p₂ + E : ℝ) : ℂ)))).re =
      (unifAvg S (fun p₁ ↦ unifAvg T (fun p₂ ↦ (g p₁ p₂ : ℂ)))).re + E := by
    have hT_c : ∀ p₁, (T.card : ℝ)⁻¹ * ∑ p₂ ∈ T, (g p₁ p₂ + E) =
        (T.card : ℝ)⁻¹ * ∑ p₂ ∈ T, g p₁ p₂ + E := fun p₁ ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
      congr 1; field_simp [hT_ne]
    simp only [unifAvg_ofReal, Complex.ofReal_re]
    simp_rw [hT_c]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    congr 1; field_simp [hS_ne]
  linarith [h1, h2]

theorem norm_logAvg_Icc_sub_tail_le {N N' : ℕ} (hN'N : N' < N)
    {f : ℕ → ℂ} (hf : ∀ n ∈ intervalIcc N, ‖f n‖ ≤ 1) :
    ‖logAvg (intervalIcc N) f - logAvg (Finset.Ico (N' + 1) (N + 1)) f‖ ≤
      2 * harmonicSum (N' : ℝ) / harmonicSum (N : ℝ) := by
  let I_h := intervalIcc N'
  let I_t := Finset.Ico (N' + 1) (N + 1)
  have hU : intervalIcc N = I_h ∪ I_t := by
    ext n; simp only [I_h, I_t, mem_intervalIcc, Finset.mem_union, Finset.mem_Ico]; omega
  have hD : Disjoint I_h I_t := Finset.disjoint_left.mpr fun n h1 h2 ↦ by
    simp only [I_h, I_t, mem_intervalIcc, Finset.mem_Ico] at h1 h2; omega
  have hHN_pos : 0 < harmonicSum (N : ℝ) := harmonicSum_pos (by exact_mod_cast (by omega : 1 ≤ N))
  have hHh_nn : 0 ≤ harmonicSum (N' : ℝ) := harmonicSum_nonneg _
  let H_N : ℝ := ∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹)
  have hHN_eq : H_N = harmonicSum (N : ℝ) := by
    simp only [H_N, harmonicSum_def, Nat.floor_natCast, intervalIcc_def]
  let H_h : ℝ := ∑ n ∈ I_h, ((n : ℝ)⁻¹)
  have hHh_eq : H_h = harmonicSum (N' : ℝ) := by
    simp only [H_h, I_h, harmonicSum_def, Nat.floor_natCast, intervalIcc_def]
  let H_t : ℝ := ∑ n ∈ I_t, ((n : ℝ)⁻¹)
  have hH_add : H_N = H_h + H_t := by dsimp [H_N, H_h, H_t]; rw [hU, Finset.sum_union hD]
  have hHt_pos : 0 < H_t := Finset.sum_pos
    (fun n hn ↦ by have h1 : 0 < n := (by have := (Finset.mem_Ico.mp hn).1; omega); positivity)
    ⟨N' + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hden_N : ∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹) = (H_N : ℂ) := by dsimp [H_N]; push_cast; rfl
  have hden_t : ∑ n ∈ I_t, ((n : ℂ)⁻¹) = (H_t : ℂ) := by dsimp [H_t]; push_cast; rfl
  let S_h : ℂ := ∑ n ∈ I_h, f n / (n : ℂ)
  let S_t : ℂ := ∑ n ∈ I_t, f n / (n : ℂ)
  have hS_add : ∑ n ∈ intervalIcc N, f n / (n : ℂ) = S_h + S_t := by
    dsimp [S_h, S_t]; rw [hU, Finset.sum_union hD]
  have hdiff_eq : logAvg (intervalIcc N) f - logAvg I_t f =
      S_h / (H_N : ℂ) - (S_t / (H_t : ℂ)) * ((H_h : ℂ) / (H_N : ℂ)) := by
    rw [logAvg_def, logAvg_def, hden_N, hden_t, hS_add]
    have hN0 : (H_N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hHN_eq ▸ hHN_pos).ne'
    have ht0 : (H_t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hHt_pos.ne'
    have hH_addC : (H_N : ℂ) = (H_h : ℂ) + (H_t : ℂ) := by exact_mod_cast hH_add
    field_simp [hN0, ht0]; rw [hH_addC]; ring
  have hSh_le : ‖S_h‖ ≤ H_h := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
    rw [norm_div, Complex.norm_natCast, ← one_div]
    exact div_le_div_of_nonneg_right (hf n (hU ▸ Finset.mem_union_left _ hn)) (Nat.cast_nonneg n))
  have hSt_le : ‖S_t / (H_t : ℂ)‖ ≤ 1 := by
    rw [← hden_t, ← logAvg_def]
    exact norm_logAvg_le I_t (fun n hn ↦ by have := (Finset.mem_Ico.mp hn).1; omega) _
      zero_le_one fun n hn ↦ hf n (hU ▸ Finset.mem_union_right _ hn)
  have hnorm1 : ‖S_h / (H_N : ℂ)‖ = ‖S_h‖ / H_N := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hHN_eq ▸ hHN_pos).le]
  have hnorm2 :
      ‖(S_t / (H_t : ℂ)) * ((H_h : ℂ) / (H_N : ℂ))‖ = ‖S_t / (H_t : ℂ)‖ * (H_h / H_N) := by
    rw [norm_mul, norm_div (H_h : ℂ) (H_N : ℂ), Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hHh_eq ▸ hHh_nn), Real.norm_of_nonneg (hHN_eq ▸ hHN_pos).le]
  calc ‖logAvg (intervalIcc N) f - logAvg I_t f‖
      = ‖S_h / (H_N : ℂ) - (S_t / (H_t : ℂ)) * ((H_h : ℂ) / (H_N : ℂ))‖ := by rw [hdiff_eq]
    _ ≤ ‖S_h / (H_N : ℂ)‖ + ‖(S_t / (H_t : ℂ)) * ((H_h : ℂ) / (H_N : ℂ))‖ := norm_sub_le _ _
    _ = ‖S_h‖ / H_N + ‖S_t / (H_t : ℂ)‖ * (H_h / H_N) := by rw [hnorm1, hnorm2]
    _ ≤ H_h / H_N + 1 * (H_h / H_N) := by gcongr
    _ = 2 * harmonicSum (N' : ℝ) / harmonicSum (N : ℝ) := by rw [hHh_eq, hHN_eq]; ring

theorem norm_logAvg_Ico_sub_unifAvg_Ico_le {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    {f : ℕ → ℂ} (hf : ∀ n ∈ Finset.Ico a b, ‖f n‖ ≤ 1) :
    ‖logAvg (Finset.Ico a b) f - unifAvg (Finset.Ico a b) f‖ ≤
      ((b - a : ℕ) : ℝ) / (a : ℝ) := by
  let I := Finset.Ico a b
  let m : ℕ := b - a
  have hm_eq : I.card = m := Nat.card_Ico a b
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  let D : ℝ := ∑ n ∈ I, ((n : ℝ)⁻¹)
  have hD_lo : (m : ℝ) / (b : ℝ) ≤ D := calc
    (m : ℝ) / (b : ℝ) = ∑ _n ∈ I, (b : ℝ)⁻¹ := by
        rw [Finset.sum_const, hm_eq, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ D := Finset.sum_le_sum fun n hn ↦ inv_anti₀
        (by have := (Finset.mem_Ico.mp hn).1; exact_mod_cast (by omega : 0 < n))
        (by exact_mod_cast (Finset.mem_Ico.mp hn).2.le)
  have hD_hi : D ≤ (m : ℝ) / (a : ℝ) := calc
    D ≤ ∑ _n ∈ I, (a : ℝ)⁻¹ := Finset.sum_le_sum fun n hn ↦
        inv_anti₀ ha_pos (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
    _ = (m : ℝ) / (a : ℝ) := by rw [Finset.sum_const, hm_eq, nsmul_eq_mul, div_eq_mul_inv]
  have hD_pos : 0 < D := lt_of_lt_of_le (div_pos hm_pos hb_pos) hD_lo
  have hden : ∑ n ∈ I, ((n : ℂ)⁻¹) = (D : ℂ) := by dsimp [D]; push_cast; rfl
  have hdiff : logAvg I f - unifAvg I f =
      ∑ n ∈ I, f n * ((((n : ℝ)⁻¹ / D - (m : ℝ)⁻¹ : ℝ)) : ℂ) := by
    rw [logAvg_def, unifAvg_def, hden, hm_eq]
    simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, div_eq_mul_inv,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    · refine Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
  have hpt : ∀ n ∈ I, |((n : ℝ)⁻¹ / D - (m : ℝ)⁻¹)| ≤ (a : ℝ)⁻¹ := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hb_eq : (b : ℝ) = (a : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : b = a + m)
    have hhi : (n : ℝ)⁻¹ / D - (m : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ := by
      have h1 : (n : ℝ)⁻¹ / D ≤ (a : ℝ)⁻¹ / ((m : ℝ) / (b : ℝ)) :=
        div_le_div₀ (by positivity) (inv_anti₀ ha_pos (by exact_mod_cast hn.1))
          (div_pos hm_pos hb_pos) hD_lo
      have h2 : (a : ℝ)⁻¹ / ((m : ℝ) / (b : ℝ)) - (m : ℝ)⁻¹ = (a : ℝ)⁻¹ := by
        rw [hb_eq]; field_simp [ha_pos.ne', hm_pos.ne']; ring
      linarith
    have hlo : -((a : ℝ)⁻¹) ≤ (n : ℝ)⁻¹ / D - (m : ℝ)⁻¹ := by
      have h1 : (b : ℝ)⁻¹ / ((m : ℝ) / (a : ℝ)) ≤ (n : ℝ)⁻¹ / D :=
        div_le_div₀ (by positivity) (inv_anti₀ hn_pos (by exact_mod_cast hn.2.le))
          hD_pos hD_hi
      have h2 : (b : ℝ)⁻¹ / ((m : ℝ) / (a : ℝ)) - (m : ℝ)⁻¹ = -((b : ℝ)⁻¹) := by
        rw [hb_eq]; field_simp [hm_pos.ne']; ring
      have h3 : (b : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ :=
        inv_anti₀ ha_pos (by exact_mod_cast (by omega : a ≤ b))
      linarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  calc ‖logAvg I f - unifAvg I f‖
      = ‖∑ n ∈ I, f n * ((((n : ℝ)⁻¹ / D - (m : ℝ)⁻¹ : ℝ)) : ℂ)‖ := by rw [hdiff]
    _ ≤ ∑ n ∈ I, ‖f n * ((((n : ℝ)⁻¹ / D - (m : ℝ)⁻¹ : ℝ)) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ I, (a : ℝ)⁻¹ := Finset.sum_le_sum fun n hn ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖f n‖ * |((n : ℝ)⁻¹ / D - (m : ℝ)⁻¹)|
            ≤ 1 * (a : ℝ)⁻¹ := mul_le_mul (hf n hn) (hpt n hn) (abs_nonneg _) zero_le_one
          _ = (a : ℝ)⁻¹ := one_mul _
    _ = ((b - a : ℕ) : ℝ) / (a : ℝ) := by
        rw [Finset.sum_const, hm_eq, nsmul_eq_mul, div_eq_mul_inv]

theorem card_dyadicInterval_bounds_local {X : ℝ} (hX : 2 ≤ X) :
    1 ≤ (dyadicInterval X).card ∧
      X / 2 ≤ ((dyadicInterval X).card : ℝ) ∧ ((dyadicInterval X).card : ℝ) ≤ 2 * X := by
  have hc1_lo : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hc1_hi : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc2_lo : 2 * X ≤ (⌈2 * X⌉₊ : ℝ) := Nat.le_ceil (2 * X)
  have hc2_hi : (⌈2 * X⌉₊ : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlt : ⌈X⌉₊ < ⌈2 * X⌉₊ := Nat.lt_ceil.mpr (by linarith)
  have hcard_eq : (dyadicInterval X).card = ⌈2 * X⌉₊ - ⌈X⌉₊ := by
    rw [dyadicInterval_def, Nat.card_Ico]
  have hcard_cast : ((dyadicInterval X).card : ℝ) = (⌈2 * X⌉₊ : ℝ) - (⌈X⌉₊ : ℝ) := by
    rw [hcard_eq, Nat.cast_sub hlt.le]
  refine ⟨by omega, ?_, ?_⟩ <;> linarith

theorem logAvg_biUnion_eq {β : Type*} (J : Finset β)
    (B : β → Finset ℕ) (hdisj : (J : Set β).PairwiseDisjoint B)
    (hBne : ∀ j ∈ J, (B j).Nonempty) (hBpos : ∀ j ∈ J, ∀ n ∈ B j, 1 ≤ n)
    (f : ℕ → ℂ) :
    logAvg (J.biUnion B) f =
      (((∑ j ∈ J, ∑ n ∈ B j, ((n : ℝ)⁻¹) : ℝ) : ℂ)⁻¹) *
        ∑ j ∈ J, ((∑ n ∈ B j, ((n : ℝ)⁻¹) : ℝ) : ℂ) * logAvg (B j) f := by
  classical
  let W : β → ℝ := fun j ↦ ∑ n ∈ B j, ((n : ℝ)⁻¹)
  have hW_pos : ∀ j ∈ J, 0 < W j := fun j hj ↦
    Finset.sum_pos (fun n hn ↦ by have := hBpos j hj n hn; positivity) (hBne j hj)
  have hWC : ∀ j ∈ J, ∑ n ∈ B j, ((n : ℂ)⁻¹) = (W j : ℂ) := fun j _ ↦ by
    dsimp [W]; push_cast; rfl
  have hden : ∑ n ∈ J.biUnion B, ((n : ℂ)⁻¹) = ((∑ j ∈ J, W j : ℝ) : ℂ) := by
    rw [Finset.sum_biUnion hdisj]
    have : ∑ j ∈ J, ∑ n ∈ B j, ((n : ℂ)⁻¹) = ∑ j ∈ J, (W j : ℂ) :=
      Finset.sum_congr rfl hWC
    rw [this]; push_cast; rfl
  rw [logAvg_def, hden, Finset.sum_biUnion hdisj, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [logAvg_def, hWC j hj]
  have hW0 : (W j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hW_pos j hj).ne'
  rw [mul_div_cancel₀ _ hW0]

theorem exists_mem_ge_weighted {β : Type*} (J : Finset β) (hJ : J.Nonempty)
    {w f : β → ℝ} (hw : ∀ j ∈ J, 0 < w j) {c : ℝ}
    (hc : c ≤ (∑ j ∈ J, w j * f j) / (∑ j ∈ J, w j)) :
    ∃ j ∈ J, c ≤ f j := by
  by_contra! hlt
  have hW_pos : 0 < ∑ j ∈ J, w j := Finset.sum_pos hw hJ
  have hstrict : ∑ j ∈ J, w j * f j < ∑ j ∈ J, w j * c := by
    refine Finset.sum_lt_sum (fun j hj ↦ mul_le_mul_of_nonneg_left (hlt j hj).le (hw j hj).le)
      ⟨hJ.choose, hJ.choose_spec, mul_lt_mul_of_pos_left (hlt _ hJ.choose_spec)
        (hw _ hJ.choose_spec)⟩
  rw [← Finset.sum_mul] at hstrict
  have hmul : c * ∑ j ∈ J, w j ≤ ∑ j ∈ J, w j * f j := (le_div_iff₀ hW_pos).mp hc
  linarith

private lemma exists_interval_partition_aux :
    ∀ (n : ℕ) (A B : ℝ), 0 < A → (3 / 2 : ℝ) * A ≤ B → B ≤ 2 * (3 / 2 : ℝ) ^ n * A →
      ∃ (m : ℕ) (Y : ℕ → ℝ), 1 ≤ m ∧ Y 0 = A ∧ Y m = B ∧
        ∀ j < m, (4 / 3 : ℝ) * Y j ≤ Y (j + 1) ∧ Y (j + 1) ≤ 2 * Y j
  | 0, A, B, _, hlo, hhi => by
      refine ⟨1, fun j ↦ if j = 0 then A else B, le_rfl, rfl, rfl, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      simp only [Nat.zero_add, ↓reduceIte, Nat.one_ne_zero]
      rw [pow_zero, mul_one] at hhi
      exact ⟨by linarith, hhi⟩
  | n + 1, A, B, hA, hlo, hhi => by
      by_cases hB2 : B ≤ 2 * A
      · refine ⟨1, fun j ↦ if j = 0 then A else B, le_rfl, rfl, rfl, fun j hj ↦ ?_⟩
        obtain rfl : j = 0 := by omega
        simp only [Nat.zero_add, ↓reduceIte, Nat.one_ne_zero]
        exact ⟨by linarith, hB2⟩
      · by_cases hB94 : B < (9 / 4 : ℝ) * A
        · refine ⟨2, fun j ↦ if j = 0 then A else if j = 1 then (3 / 2 : ℝ) * A else B,
            by omega, rfl, rfl, fun j hj ↦ ?_⟩
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · simp only [Nat.zero_add, ↓reduceIte, Nat.one_ne_zero]
            exact ⟨by linarith, by linarith⟩
          · simp only [Nat.reduceAdd, Nat.one_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
            exact ⟨by linarith, by linarith⟩
        · push Not at hB2 hB94
          have hA' : 0 < (3 / 2 : ℝ) * A := by positivity
          have hlo' : (3 / 2 : ℝ) * ((3 / 2 : ℝ) * A) ≤ B := by linarith
          have hhi' : B ≤ 2 * (3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ) * A) := by
            have heq : 2 * (3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ) * A) = 2 * (3 / 2 : ℝ) ^ (n + 1) * A := by
              rw [pow_succ]; ring
            linarith
          obtain ⟨m', Y', hm', hY'0, hY'm, hstep⟩ :=
            exists_interval_partition_aux n ((3 / 2 : ℝ) * A) B hA' hlo' hhi'
          refine ⟨m' + 1, fun j ↦ if j = 0 then A else Y' (j - 1), by omega, rfl, ?_,
            fun j hj ↦ ?_⟩
          · simp [hY'm]
          · rcases eq_or_ne j 0 with rfl | hj0
            · simp only [Nat.zero_add, ↓reduceIte, Nat.one_ne_zero, Nat.sub_self, hY'0]
              exact ⟨by linarith, by linarith⟩
            · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              exact hstep k (by omega)

private lemma exists_interval_partition {A B : ℝ} (hA : 0 < A) (hAB : (3 / 2 : ℝ) * A ≤ B) :
    ∃ (m : ℕ) (Y : ℕ → ℝ), 1 ≤ m ∧ Y 0 = A ∧ Y m = B ∧
      ∀ j < m, (4 / 3 : ℝ) * Y j ≤ Y (j + 1) ∧ Y (j + 1) ≤ 2 * Y j := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / (2 * A)) (by norm_num : (1 : ℝ) < 3 / 2)
  have hle : B ≤ 2 * (3 / 2 : ℝ) ^ n * A := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * A)).mp hn
    linarith
  exact exists_interval_partition_aux n A B hA hAB hle

private lemma Ico_nat_partition_of_mono :
    ∀ (m : ℕ) (t : ℕ → ℕ), (∀ j < m, t j ≤ t (j + 1)) →
      (Finset.Ico (t 0) (t m) =
        (Finset.range m).biUnion (fun j ↦ Finset.Ico (t j) (t (j + 1)))) ∧
      (Finset.range m : Set ℕ).PairwiseDisjoint (fun j ↦ Finset.Ico (t j) (t (j + 1)))
  | 0, _, _ => by simp
  | m + 1, t, hmono => by
      obtain ⟨ihU, ihD⟩ := Ico_nat_partition_of_mono m t (fun j hj ↦ hmono j (by omega))
      have hle_0m : t 0 ≤ t m := by
        clear ihU ihD
        induction m with
        | zero => exact le_rfl
        | succ k ih => exact (ih (fun j hj ↦ hmono j (by omega))).trans (hmono k (by omega))
      have hle_mm1 : t m ≤ t (m + 1) := hmono m (by omega)
      have hU : Finset.Ico (t 0) (t (m + 1)) =
          (Finset.range (m + 1)).biUnion (fun j ↦ Finset.Ico (t j) (t (j + 1))) := by
        rw [Finset.range_add_one, Finset.biUnion_insert, ← ihU]
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hle_of_le : ∀ {u v : ℕ}, u ≤ v → v ≤ m + 1 → t u ≤ t v := by
        intro u v huv hv
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
        clear huv ihU ihD hle_0m hle_mm1
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact (ih (by omega)).trans (hmono (u + d) (by omega))
      have hD : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint
          (fun j ↦ Finset.Ico (t j) (t (j + 1))) := by
        intro j₁ hj₁ j₂ hj₂ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
        rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        rw [Finset.mem_Ico] at hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hle_of_le (by omega : j₁ + 1 ≤ j₂) (by omega)
          omega
        · have := hle_of_le (by omega : j₂ + 1 ≤ j₁) (by omega)
          omega
      exact ⟨hU, hD⟩

theorem exists_Ico_len_partition {A B L : ℕ} (hL : 1 ≤ L) (hlen : L ≤ B - A) :
    ∃ (q : ℕ) (t : ℕ → ℕ), 1 ≤ q ∧ t 0 = A ∧ t q = B ∧
      (∀ r < q, A ≤ t r ∧ t (r + 1) ≤ B ∧ L ≤ t (r + 1) - t r ∧ t (r + 1) - t r < 2 * L) ∧
      Finset.Ico A B = (Finset.range q).biUnion (fun r ↦ Finset.Ico (t r) (t (r + 1))) ∧
      (Finset.range q : Set ℕ).PairwiseDisjoint (fun r ↦ Finset.Ico (t r) (t (r + 1))) := by
  let q : ℕ := (B - A) / L
  have hq1 : 1 ≤ q := Nat.div_pos hlen hL
  let t : ℕ → ℕ := fun r ↦ if r < q then A + r * L else B
  have ht0 : t 0 = A := by simp [t, show 0 < q by omega]
  have htq : t q = B := by simp [t]
  have hmod : (B - A) % L < L := Nat.mod_lt (B - A) hL
  have hdiv_add : q * L + (B - A) % L = B - A := by
    dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod (B - A) L
  have hstep : ∀ r < q, A ≤ t r ∧ t (r + 1) ≤ B ∧
      L ≤ t (r + 1) - t r ∧ t (r + 1) - t r < 2 * L := by
    intro r hr
    have htr : t r = A + r * L := by simp [t, hr]
    by_cases hlast : r + 1 < q
    · have htr1 : t (r + 1) = A + (r + 1) * L := by simp [t, hlast]
      have hrL : (r + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
      have hsub : A + (r + 1) * L - (A + r * L) = L := by
        rw [add_mul, one_mul]; omega
      rw [htr, htr1]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · have hrq : r + 1 = q := by omega
      have htr1 : t (r + 1) = B := by simp [t, hrq]
      rw [htr, htr1]
      have hrL : r * L + L = q * L := by rw [← hrq]; ring
      refine ⟨by omega, le_rfl, by omega, by omega⟩
  have hmono : ∀ r < q, t r ≤ t (r + 1) := fun r hr ↦ by
    have := (hstep r hr).2.2.1; omega
  obtain ⟨hU, hD⟩ := Ico_nat_partition_of_mono q t hmono
  rw [ht0, htq] at hU
  exact ⟨q, t, hq1, ht0, htq, hstep, hU, hD⟩

theorem inv_thm_param_bounds {δ : ℝ} {N k : ℕ} {P₁ P₂ P'₁ P'₂ : ℝ} {a b : Fin k → ℕ}
    (hδ0 : 0 < δ) (hδ_le : δ ≤ (1 / 10 : ℝ) ^ (20 : ℕ)) (hk : 1 ≤ k)
    (hk_log : (k : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hδ_log : 1 / δ ≤ Real.log (Real.log (N : ℝ)))
    (hP'₁_exp : Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁)
    (hP'₂P₁ : P'₂ < P₁) (hP₁₂ : P₁ ≤ P₂)
    (hP₂_exp : P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)))
    (hab_range : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂)
    (hab_log : ∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
      Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ))) :
    10 ^ 20 ≤ Real.log (Real.log (N : ℝ)) ∧
      16 ≤ N ∧
      1 ≤ Real.log (N : ℝ) ∧
      Real.exp (Real.exp 1) ≤ P'₁ ∧
      (∀ ℓ, 64 * k ^ 2 ≤ a ℓ ∧ 4 * a ℓ ≤ b ℓ ∧ Real.exp (Real.exp 1) ≤ (a ℓ : ℝ)) ∧
      (∀ p' ∈ almostPrimeSet a b, 1 ≤ p' ∧
        Real.log (p' : ℝ) ≤ (k : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
  have h1020 : (10 : ℝ) ^ (20 : ℕ) ≤ 1 / δ := by
    rw [one_div]; exact le_inv_of_le_inv₀ hδ0 (by simpa using hδ_le)
  have hloglogN : (10 : ℝ) ^ (20 : ℕ) ≤ Real.log (Real.log (N : ℝ)) := h1020.trans hδ_log
  obtain ⟨hlogN_pos, hN2⟩ := log_nat_pos_of_pos_log_log (by linarith)
  have hlogN_ge : Real.exp ((10 : ℝ) ^ (20 : ℕ)) ≤ Real.log (N : ℝ) :=
    (Real.exp_le_exp.mpr hloglogN).trans_eq (Real.exp_log hlogN_pos)
  have hexp_1020_gt : (10 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ (20 : ℕ))
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) + 1 by norm_num]
  have hN16 : 16 ≤ N := by
    by_contra! hlt
    have hlog16 : Real.log (N : ℝ) ≤ Real.log 15 := by
      rcases eq_or_ne N 0 with rfl | hN0
      · simp at hlogN_pos
      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))
          (by exact_mod_cast (by omega : N ≤ 15))
    have h15_lt : Real.log (15 : ℝ) < 10 := by
      have : (15 : ℝ) < Real.exp 10 := by
        have h1 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [← Real.exp_nat_mul, mul_one] at h1
        norm_num at h1
        linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
    linarith
  let u : ℝ := Real.log (Real.log (N : ℝ))
  let t : ℝ := u ^ (1 / 10 : ℝ)
  have hu_ge : (100 : ℝ) ^ (10 : ℕ) ≤ u := by
    calc (100 : ℝ) ^ (10 : ℕ) = (10 : ℝ) ^ (20 : ℕ) := by norm_num
      _ ≤ u := hloglogN
  have ht_ge : 100 ≤ t := by
    calc (100 : ℝ) = ((100 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ u ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hu_ge (by norm_num)
  have hexp_1_le_t : 1 ≤ t := by linarith
  have hexp_ee_le_P'₁ : Real.exp (Real.exp 1) ≤ P'₁ :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hexp_1_le_t)).trans hP'₁_exp
  have ht20 : t ^ (20 : ℕ) = u ^ (2 : ℕ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
    norm_num
  have hexp_t_ge : (10 : ℝ) ^ 8 * t ≤ Real.exp t := by
    have hpow := pow_div_le_exp_of_nonneg (t := t) (by linarith) (by omega : 1 ≤ 10)
    have ht10_ge : (10 : ℝ) ^ 9 ≤ (t / 10) ^ 9 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 9
    calc (10 : ℝ) ^ 8 * t = (10 : ℝ) ^ 9 * (t / 10) := by ring
      _ ≤ (t / 10) ^ 9 * (t / 10) := mul_le_mul_of_nonneg_right ht10_ge (by linarith)
      _ = (t / 10) ^ 10 := (pow_succ (t / 10) 9).symm
      _ ≤ Real.exp t := hpow
  have hexp_ee_ge : 64 * (k : ℝ) ^ 2 ≤ P'₁ := by
    have h1 : 100 * t ≤ Real.exp t / 21 := by linarith
    have h2 : (64 : ℝ) * t ^ 20 ≤ (100 * t) ^ 21 := by
      have ht1 : 1 ≤ t := by linarith
      have ht20_le : t ^ 20 ≤ t ^ 21 := pow_le_pow_right₀ ht1 (by omega)
      calc (64 : ℝ) * t ^ 20 ≤ 100 ^ 21 * t ^ 20 := by
            gcongr; norm_num
        _ ≤ 100 ^ 21 * t ^ 21 := by gcongr
        _ = (100 * t) ^ 21 := (mul_pow 100 t 21).symm
    have h3 : (Real.exp t / 21) ^ 21 ≤ Real.exp (Real.exp t) :=
      pow_div_le_exp_of_nonneg (t := Real.exp t) (Real.exp_pos t).le (by omega : 1 ≤ 21)
    have h4 : (64 : ℝ) * (k : ℝ) ^ 2 ≤ 64 * t ^ 20 := by
      rw [ht20]
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      gcongr
    exact h4.trans (h2.trans ((pow_le_pow_left₀ (by linarith) h1 21).trans (h3.trans hP'₁_exp)))
  have hδ_le_tenth : δ ≤ 1 / 10 := hδ_le.trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ 20)).trans_eq (by norm_num))
  have hδ_neg41 : (10000 : ℝ) ≤ δ ^ (-(41 / 10 : ℝ)) := by
    have h1 : (1 / 10 : ℝ) ^ (-(41 / 10 : ℝ)) ≤ δ ^ (-(41 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hδ0 hδ_le_tenth (by norm_num)
    have h2 : (10000 : ℝ) ≤ (1 / 10 : ℝ) ^ (-(41 / 10 : ℝ)) := by
      have heq : (1 / 10 : ℝ) ^ (-(41 / 10 : ℝ)) = (10 : ℝ) ^ (41 / 10 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      rw [heq, show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h2.trans h1
  have ha_props : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ ∧ 4 * a ℓ ≤ b ℓ ∧ Real.exp (Real.exp 1) ≤ (a ℓ : ℝ) := by
    intro ℓ
    have ha_ge : 64 * k ^ 2 ≤ a ℓ := by
      exact_mod_cast (hexp_ee_ge.trans (hab_range ℓ).1)
    have ha_ee : Real.exp (Real.exp 1) ≤ (a ℓ : ℝ) := hexp_ee_le_P'₁.trans (hab_range ℓ).1
    have hloga : Real.exp 1 ≤ Real.log (a ℓ : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) ha_ee; rwa [Real.log_exp] at h
    have hlogloga : 1 ≤ Real.log (Real.log (a ℓ : ℝ)) := by
      have h := Real.log_le_log (Real.exp_pos 1) hloga; rwa [Real.log_exp] at h
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiff1 : 1 ≤ (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) := by nlinarith
    have hloglogb : 2 ≤ Real.log (Real.log (b ℓ : ℝ)) := by linarith [hab_log ℓ]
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
      have h1 : Real.log (a ℓ : ℝ) * Real.exp 1 ≤ Real.log (b ℓ : ℝ) := by
        have h := Real.exp_le_exp.mpr (by linarith [hab_log ℓ] :
          Real.log (Real.log (a ℓ : ℝ)) + 1 ≤ Real.log (Real.log (b ℓ : ℝ)))
        rw [Real.exp_add, Real.exp_log (by linarith [Real.exp_pos 1]),
          Real.exp_log hlogb_pos] at h
        exact h
      linarith
    have hexp1_ge2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_sq : Real.log ((a ℓ : ℝ) ^ 2) ≤ Real.log (b ℓ : ℝ) := by
      rw [Real.log_pow, Nat.cast_ofNat]
      nlinarith [Real.exp_pos 1]
    have ha2_le_b : a ℓ * a ℓ ≤ b ℓ := by
      have h := Real.exp_le_exp.mpr hlog_sq
      have ha_pos : 0 < (a ℓ : ℝ) := by exact_mod_cast (by nlinarith : 0 < a ℓ)
      rw [Real.exp_log (pow_pos ha_pos 2),
        Real.exp_log (by exact_mod_cast (by omega : 0 < b ℓ)), sq] at h
      exact_mod_cast h
    have h4a : 4 * a ℓ ≤ b ℓ := by
      have ha4 : 4 ≤ a ℓ := by nlinarith
      exact (Nat.mul_le_mul_right (a ℓ) ha4).trans ha2_le_b
    exact ⟨ha_ge, h4a, ha_ee⟩
  have hp'_bounds : ∀ p' ∈ almostPrimeSet a b, 1 ≤ p' ∧
      Real.log (p' : ℝ) ≤ (k : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
    intro p' hp'
    obtain ⟨p, hp_mem, rfl⟩ := mem_almostPrimeSet.mp hp'
    refine ⟨Finset.prod_pos fun ℓ _ ↦ (mem_primeIntervalSet.mp (hp_mem ℓ)).2.2.pos, ?_⟩
    have hp_le_exp : ∀ ℓ, (p ℓ : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := fun ℓ ↦ by
      have hb_le := (mem_primeIntervalSet.mp (hp_mem ℓ)).2.1
      have h1 : (p ℓ : ℝ) ≤ (b ℓ : ℝ) := by exact_mod_cast hb_le
      exact h1.trans ((hab_range ℓ).2.le.trans (hP'₂P₁.le.trans (hP₁₂.trans hP₂_exp.le)))
    have hlog_each : ∀ ℓ, Real.log (p ℓ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := fun ℓ ↦ by
      have hp_pos : (0 : ℝ) < p ℓ := Nat.cast_pos.mpr (mem_primeIntervalSet.mp (hp_mem ℓ)).2.2.pos
      have h := Real.log_le_log hp_pos (hp_le_exp ℓ)
      rwa [Real.log_exp] at h
    have hp_ne : ∀ ℓ ∈ (Finset.univ : Finset (Fin k)), (p ℓ : ℝ) ≠ 0 := fun ℓ _ ↦
      Nat.cast_ne_zero.mpr (mem_primeIntervalSet.mp (hp_mem ℓ)).2.2.ne_zero
    rw [Nat.cast_prod, Real.log_prod hp_ne]
    calc ∑ ℓ : Fin k, Real.log (p ℓ : ℝ)
        ≤ ∑ _ℓ : Fin k, (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun ℓ _ ↦ hlog_each ℓ
      _ = (k : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by simp
  exact ⟨hloglogN, hN16, by linarith, hexp_ee_le_P'₁, ha_props, hp'_bounds⟩

theorem dilate_log_bound {δ c : ℝ} {N k q : ℕ} (hδ0 : 0 < δ) (hc : 0 ≤ c)
    (hlogN1 : 1 ≤ Real.log (N : ℝ)) (hδ_log : 1 / δ ≤ Real.log (Real.log (N : ℝ)))
    (hk_δ : (k : ℝ) ≤ δ ^ (-10 : ℤ))
    (hq : Real.log (q : ℝ) ≤ c * (k : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) :
    Real.log (q : ℝ) / Real.log (N : ℝ) ≤ c * (56 : ℝ) ^ (14 : ℕ) * δ ^ (4 : ℕ) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_inv : (Real.log (N : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ (56 : ℝ) ^ (14 : ℕ) * δ ^ (14 : ℕ) := by
    have h := log_div_log_le_of_exp_le (M := (N : ℝ)) (n := 14) hδ0 (by omega) hlogN_pos hδ_log
    norm_num at h ⊢
    exact h
  have hlog_34 : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / Real.log (N : ℝ) ≤
      (Real.log (N : ℝ)) ^ (-(1 / 4 : ℝ)) := by
    have hpos14 : 0 < (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlogN_pos _
    have hle12 : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlogN1 (by norm_num)
    have hmul12 : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤
        Real.log (N : ℝ) := by
      rw [← Real.rpow_add hlogN_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hlogN1
        (by norm_num : (1 / 4 : ℝ) + 1 / 2 ≤ 1)).trans_eq (Real.rpow_one _)
    rw [div_le_iff₀ hlogN_pos, Real.rpow_neg hlogN_pos.le]
    calc (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)
        = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * 1 := (mul_one _).symm
      _ = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
            (((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))⁻¹ * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
          rw [inv_mul_cancel₀ hpos14.ne']
      _ ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
            (((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))⁻¹ * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))⁻¹ *
            ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))⁻¹ * Real.log (N : ℝ) := by gcongr
  have hk_inv : (k : ℝ) * δ ^ (14 : ℕ) ≤ δ ^ (4 : ℕ) := by
    calc (k : ℝ) * δ ^ (14 : ℕ) ≤ δ ^ (-10 : ℤ) * δ ^ (14 : ℕ) := by gcongr
      _ = δ ^ (-10 : ℤ) * δ ^ (14 : ℤ) := by norm_cast
      _ = δ ^ ((-10 : ℤ) + 14) := (zpow_add₀ hδ0.ne' (-10) 14).symm
      _ = δ ^ (4 : ℕ) := by norm_num
  calc Real.log (q : ℝ) / Real.log (N : ℝ)
      ≤ (c * (k : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) / Real.log (N : ℝ) := by gcongr
    _ = c * (k : ℝ) * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / Real.log (N : ℝ)) := by ring
    _ ≤ c * (k : ℝ) * (Real.log (N : ℝ)) ^ (-(1 / 4 : ℝ)) := by gcongr
    _ ≤ c * (k : ℝ) * ((56 : ℝ) ^ (14 : ℕ) * δ ^ (14 : ℕ)) := by gcongr
    _ = c * (56 : ℝ) ^ (14 : ℕ) * ((k : ℝ) * δ ^ (14 : ℕ)) := by ring
    _ ≤ c * (56 : ℝ) ^ (14 : ℕ) * δ ^ (4 : ℕ) := by gcongr

/-! ### 3. Step 1: Eliminating $f_2$ and Localizing in $p$ (`key_assump_to_dyadic_X`) -/

/-- Step 1 of Section 5.2 (lines 577–585): eliminates $f_2$ from `\label{key-assump}` via
logarithmic dilation invariance (`logAvg_dilate`) and Cauchy--Schwarz, then partitions $[P_1, P_2]$
to find a dyadic scale $X \in [P_1, P_2]$ and prime subinterval
$I_p \subseteq ([P_1, P_2) \cap \mathbb{P}) \cap [X, 2X)$ with
$\sum_{p \in I_p} 1/p \ge \frac{1}{64 \log X}$ preserving the squared average $\ge \delta^2/2$. -/
theorem key_assump_to_dyadic_X :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N k lam : ℕ} {P₁ P₂ P'₁ P'₂ : ℝ} {a b : Fin k → ℕ} {f₁ f₂ : ℤ → ℂ},
        0 < δ → δ ≤ δ₀ → 1 ≤ k →
        (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        1 / δ ≤ Real.log (Real.log (N : ℝ)) →
        (k : ℝ) ≤ δ ^ (-10 : ℤ) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → (3 / 2 : ℝ) * P₁ ≤ P₂ →
        P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        P'₂ ^ 10 ≤ P₁ →
        1 ≤ lam → (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
        (∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂) →
        (∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
          Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ))) →
        Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
        IsOneBounded f₁ → IsOneBounded f₂ →
        δ ≤ ‖logAvg (intervalIcc N) (fun n ↦
          logAvg ((Finset.Ico ⌈P₁⌉₊ ⌈P₂⌉₊).filter Nat.Prime) (fun p ↦
            logAvg (almostPrimeSet a b) (fun p' ↦
              f₁ ((n : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ)) *
                f₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ) * (p' : ℤ)))))‖ →
        ∃ (X : ℝ) (I_p : Finset ℕ),
          P₁ ≤ X ∧ X ≤ P₂ ∧
          I_p ⊆ ((Finset.Ico ⌈P₁⌉₊ ⌈P₂⌉₊).filter Nat.Prime) ∩ dyadicInterval X ∧
          I_p.Nonempty ∧
          (1 / 64 : ℝ) / Real.log X ≤ ∑ p ∈ I_p, ((p : ℝ)⁻¹) ∧
          δ ^ 2 / 2 ≤ (logAvg I_p (fun p ↦ logAvg (intervalIcc N) (fun n ↦
            ((‖logAvg (almostPrimeSet a b) (fun p' ↦
              if p' ∣ n then
                (p' : ℂ) * f₁ (((n / p' : ℕ) : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ))
              else 0)‖ ^ 2 : ℝ) : ℂ)))).re := by
  obtain ⟨δ_cop, _, hcop_lem⟩ := coprimality_lem
  obtain ⟨C_dil, hC_dil_pos, hdil⟩ := logAvg_dilate
  obtain ⟨X_pnt, hXp_100, htheta⟩ := exists_pnt_theta_close
  let B_pnt : ℝ := Real.log (Real.log (X_pnt + 1)) + 1
  have hB_pnt_ge1 : 1 ≤ B_pnt := by
    have h1 : Real.exp 1 ≤ X_pnt + 1 := by linarith [Real.exp_one_lt_d9]
    have h2 : 1 ≤ Real.log (X_pnt + 1) := by
      have h := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at h
    dsimp [B_pnt]; linarith [Real.log_nonneg h2]
  let δ_pnt : ℝ := (B_pnt ^ (10 : ℕ))⁻¹
  obtain ⟨K₁, hK₁_pos, hK₁_eq⟩ :
      ∃ K₁ : ℝ, 0 < K₁ ∧ K₁ = C_dil * (56 : ℝ) ^ (14 : ℕ) := ⟨_, by positivity, rfl⟩
  let δ₀ : ℝ := min (min ((1 / 10 : ℝ) ^ (20 : ℕ)) δ_cop)
    (min δ_pnt (min (1 / 4 : ℝ) ((4 * K₁ + 1)⁻¹)))
  refine ⟨δ₀, by positivity,
    lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by norm_num), ?_⟩
  intro δ N k lam P₁ P₂ P'₁ P'₂ a b f₁ f₂ hδ0 hδ_le hk hk_log hδ_log hk_δ
    hP'₁_exp hP'₁₂ hP'₂P₁ hP₁₂ hP₂_exp _ _ _ hab_range hab_log hdisj hf₁ hf₂ hkey
  have hδ_20 : δ ≤ (1 / 10 : ℝ) ^ (20 : ℕ) :=
    hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_cop : δ ≤ δ_cop := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_pnt : δ ≤ δ_pnt := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_4 : δ ≤ 1 / 4 :=
    hδ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_K : δ ≤ (4 * K₁ + 1)⁻¹ :=
    hδ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have herr_small : 2 * (K₁ * δ ^ (4 : ℕ)) ≤ δ ^ 2 / 2 := by
    have hsq : δ ^ 2 ≤ δ := by nlinarith only [hδ0, hδ_4]
    have h1 : δ ≤ (4 * K₁)⁻¹ :=
      hδ_K.trans (inv_anti₀ (by linarith only [hK₁_pos]) (by linarith only [hK₁_pos]))
    have h4K : 4 * K₁ * δ ^ 2 ≤ 1 := by
      calc 4 * K₁ * δ ^ 2 ≤ 4 * K₁ * δ := by gcongr
        _ ≤ 4 * K₁ * (4 * K₁)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (by linarith only [hK₁_pos])
    calc 2 * (K₁ * δ ^ (4 : ℕ)) = (4 * K₁ * δ ^ 2) * (δ ^ 2 / 2) := by ring
      _ ≤ 1 * (δ ^ 2 / 2) := by gcongr
      _ = δ ^ 2 / 2 := one_mul _
  have hP₁_le_P₂ : P₁ ≤ P₂ := by
    linarith only [lt_of_lt_of_le (Real.exp_pos _) hP'₁_exp, hP'₁₂, hP'₂P₁, hP₁₂]
  obtain ⟨_, hN16, hlogN1, _, ha_props, hp'_bds⟩ := inv_thm_param_bounds hδ0 hδ_20 hk hk_log
    hδ_log hP'₁_exp hP'₂P₁ hP₁_le_P₂ hP₂_exp hab_range hab_log
  have hN2 : 2 ≤ N := by omega
  obtain ⟨_, _⟩ := hcop_lem hδ0 hδ_cop hk hdisj (fun ℓ ↦ (ha_props ℓ).2.2) hab_log
  have hXp_le_P'₁ : X_pnt + 1 ≤ P'₁ := by
    have hB10 : B_pnt ^ (10 : ℕ) ≤ 1 / δ := by
      rw [one_div]; exact le_inv_of_le_inv₀ hδ0 (by simpa [δ_pnt] using hδ_pnt)
    have hB_le : B_pnt ≤ (Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ) := by
      calc B_pnt = (B_pnt ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hB_pnt_ge1])]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (hB10.trans hδ_log) (by norm_num)
    have hlogX : Real.log (X_pnt + 1) ≤
        Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) := by
      have h1 : 0 < Real.log (X_pnt + 1) := Real.log_pos (by linarith only [hXp_100])
      exact (Real.exp_log h1).symm.trans_le
        (Real.exp_le_exp.mpr (by dsimp [B_pnt] at hB_le; linarith only [hB_le]))
    exact ((Real.exp_log (by linarith only [hXp_100])).symm.trans_le
      (Real.exp_le_exp.mpr hlogX)).trans hP'₁_exp
  have hP₁_Xp : X_pnt + 1 ≤ P₁ := hXp_le_P'₁.trans (hP'₁₂.trans hP'₂P₁).le
  obtain ⟨m, Y, hm1, hY0, hYm, hYstep⟩ :=
    exists_interval_partition (by linarith only [hXp_100, hP₁_Xp]) hP₁₂
  have hYpos : ∀ r ≤ m, 0 < Y r := by
    intro r; induction r with
    | zero => intro _; rw [hY0]; linarith only [hXp_100, hP₁_Xp]
    | succ r ihr => intro hr; have := (hYstep r (by omega)).1; linarith only [ihr (by omega), this]
  have hYmono : ∀ {u v : ℕ}, u ≤ v → v ≤ m → Y u ≤ Y v := by
    intro u v huv hv; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv; clear huv
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
        have := (hYstep (u + d) (by omega)).1
        rw [← add_assoc]
        exact (ih (by omega)).trans (by linarith only [hYpos (u + d) (by omega), this])
  let B : ℕ → Finset ℕ := fun j ↦ (Finset.Ico ⌈Y j⌉₊ ⌈Y (j + 1)⌉₊).filter Nat.Prime
  let mcP : Finset ℕ := (Finset.Ico ⌈P₁⌉₊ ⌈P₂⌉₊).filter Nat.Prime
  have hB_sub_dyadic : ∀ j ∈ Finset.range m, B j ⊆ dyadicInterval (Y j) := fun j hj p hp ↦ by
    rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_Ico] at hp
    exact mem_dyadicInterval.mpr ⟨Nat.ceil_le.mp hp.1.1,
      (Nat.lt_ceil.mp hp.1.2).trans_le (hYstep j hj).2⟩
  have hB_inv_ge : ∀ j ∈ Finset.range m,
      (1 / 64 : ℝ) / Real.log (Y j) ≤ ∑ p ∈ B j, ((p : ℝ)⁻¹) := fun j hj ↦
    sum_prime_Ico_inv_ge hXp_100 htheta
      (hP₁_Xp.trans (hY0 ▸ hYmono (Nat.zero_le j) (Finset.mem_range.mp hj).le))
      (hYstep j (Finset.mem_range.mp hj)).1 (hYstep j (Finset.mem_range.mp hj)).2
  have hB_ne : ∀ j ∈ Finset.range m, (B j).Nonempty := fun j hj ↦ by
    have hYj : X_pnt + 1 ≤ Y j :=
      hP₁_Xp.trans (hY0 ▸ hYmono (Nat.zero_le j) (Finset.mem_range.mp hj).le)
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hB_inv_ge j hj; rw [hemp, Finset.sum_empty] at h0
    have hpos : (0 : ℝ) < (1 / 64 : ℝ) / Real.log (Y j) :=
      div_pos (by norm_num) (Real.log_pos (by linarith only [hXp_100, hYj]))
    linarith only [h0, hpos]
  obtain ⟨hIco_U, hIco_D⟩ := Ico_nat_partition_of_mono m (fun j ↦ ⌈Y j⌉₊)
    fun j hj ↦ Nat.ceil_mono (hYmono (Nat.le_succ j) (by omega))
  rw [hY0, hYm] at hIco_U
  have hmcP_eq : mcP = (Finset.range m).biUnion B := by
    dsimp [mcP, B]; rw [hIco_U, Finset.filter_biUnion]
  have hB_disj : (Finset.range m : Set ℕ).PairwiseDisjoint B := fun _ hj₁ _ hj₂ hne ↦
    (hIco_D hj₁ hj₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hB_pos : ∀ j ∈ Finset.range m, ∀ p ∈ B j, 1 ≤ p := fun _ _ _ hp ↦
    (Finset.mem_filter.mp hp).2.pos
  have hmcP_pos : ∀ p ∈ mcP, 1 ≤ p := fun _ hp ↦ (Finset.mem_filter.mp hp).2.pos
  have hmcP_ne : mcP.Nonempty := by
    obtain ⟨p, hp⟩ := hB_ne 0 (Finset.mem_range.mpr hm1)
    exact ⟨p, hmcP_eq ▸ Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hm1, hp⟩⟩
  let mcP' := almostPrimeSet a b
  have hmcP'_pos : ∀ p' ∈ mcP', 1 ≤ p' := fun p' hp' ↦ (hp'_bds p' hp').1
  let inner : ℕ → ℕ → ℂ := fun p n ↦ logAvg mcP' (fun p' ↦
    if p' ∣ n then (p' : ℂ) * f₁ (((n / p' : ℕ) : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ)) else 0)
  let g : ℕ → ℂ := fun p ↦ logAvg mcP' (fun p' ↦ logAvg (intervalIcc N) (fun n ↦
    f₁ ((n : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ)) *
      f₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ) * (p' : ℤ))))
  let gtilde : ℕ → ℂ := fun p ↦
    logAvg (intervalIcc N) (fun n ↦ f₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ)) * inner p n)
  have hswap_key : logAvg (intervalIcc N) (fun n ↦ logAvg mcP (fun p ↦ logAvg mcP' (fun p' ↦
      f₁ ((n : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ)) *
        f₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ) * (p' : ℤ))))) = logAvg mcP g := by
    rw [logAvg_comm]
    exact congrArg (logAvg mcP) (funext fun p ↦ logAvg_comm (intervalIcc N) mcP' _)
  have hg_le1 : ∀ p ∈ mcP, ‖g p‖ ≤ 1 := fun p _ ↦ norm_logAvg_le mcP' hmcP'_pos _ zero_le_one
    fun p' _ ↦ norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _
      zero_le_one fun n _ ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hf₁ _) (hf₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hgtilde_err : ∀ p : ℕ, ‖g p - gtilde p‖ ≤ K₁ * δ ^ (4 : ℕ) := fun p ↦ by
    have hgt_rew : gtilde p = logAvg mcP' (fun p' ↦ logAvg (intervalIcc N) (fun n ↦
        if p' ∣ n then (p' : ℂ) * (f₁ (((n / p' : ℕ) : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ)) *
          f₂ ((lam : ℤ) * ((n / p' : ℕ) : ℤ) * (p : ℤ) * (p' : ℤ))) else 0)) := by
      have hcomm : gtilde p = logAvg (intervalIcc N) (fun n ↦ logAvg mcP' (fun p' ↦
          if p' ∣ n then (p' : ℂ) * (f₁ (((n / p' : ℕ) : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ)) *
            f₂ ((lam : ℤ) * ((n / p' : ℕ) : ℤ) * (p : ℤ) * (p' : ℤ))) else 0)) := by
        refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
        dsimp only [inner]; rw [← logAvg_const_mul mcP']
        refine congrArg (logAvg mcP') (funext fun p' ↦ ?_)
        by_cases hdvd : p' ∣ n
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
          have hcast : ((n / p' : ℕ) : ℤ) * (p' : ℤ) = (n : ℤ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          have harg : (lam : ℤ) * ((n / p' : ℕ) : ℤ) * (p : ℤ) * (p' : ℤ) =
              (lam : ℤ) * (n : ℤ) * (p : ℤ) := by
            calc (lam : ℤ) * ((n / p' : ℕ) : ℤ) * (p : ℤ) * (p' : ℤ)
                = (lam : ℤ) * (((n / p' : ℕ) : ℤ) * (p' : ℤ)) * (p : ℤ) := by ring
              _ = (lam : ℤ) * (n : ℤ) * (p : ℤ) := by rw [hcast]
          rw [harg]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), mul_zero]
      exact hcomm.trans (logAvg_comm (intervalIcc N) mcP' _)
    rw [hgt_rew, ← logAvg_sub mcP']
    refine norm_logAvg_le mcP' hmcP'_pos _ (by positivity) fun p' hp' ↦ ?_
    let F : ℤ → ℂ := fun m ↦
      f₁ (m + (lam : ℤ) * (p : ℤ) * (p' : ℤ)) * f₂ ((lam : ℤ) * m * (p : ℤ) * (p' : ℤ))
    have hF : IsOneBounded F := fun m ↦ by
      dsimp only [F]; rw [norm_mul]
      exact (mul_le_mul (hf₁ _) (hf₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hdil_bd := hdil hN2 (hmcP'_pos p' hp') hF
    rw [logAvg_sub (intervalIcc N)] at hdil_bd
    have hlog_rpow := dilate_log_bound (c := 1) hδ0 zero_le_one hlogN1 hδ_log hk_δ
      (by simpa using (hp'_bds p' hp').2)
    rw [one_mul] at hlog_rpow
    calc ‖logAvg (intervalIcc N) _ - logAvg (intervalIcc N) _‖
        ≤ C_dil * Real.log (p' : ℝ) / Real.log (N : ℝ) := hdil_bd
      _ = C_dil * (Real.log (p' : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ C_dil * ((56 : ℝ) ^ (14 : ℕ) * δ ^ (4 : ℕ)) := by gcongr
      _ = K₁ * δ ^ (4 : ℕ) := by rw [hK₁_eq]; ring
  have hg_sq_le : ∀ p ∈ mcP, ‖g p‖ ^ 2 ≤ ‖gtilde p‖ ^ 2 + 2 * (K₁ * δ ^ (4 : ℕ)) := fun p hp ↦ by
    have htri : ‖g p‖ ≤ ‖gtilde p‖ + K₁ * δ ^ (4 : ℕ) :=
      by linarith only [norm_le_norm_add_norm_sub' (g p) (gtilde p), hgtilde_err p]
    by_cases hcmp : ‖g p‖ ≤ ‖gtilde p‖
    · have hKδ : 0 ≤ K₁ * δ ^ (4 : ℕ) := by positivity
      nlinarith only [hcmp, norm_nonneg (g p), norm_nonneg (gtilde p), hKδ]
    · push Not at hcmp
      have h1 : ‖g p‖ - ‖gtilde p‖ ≤ K₁ * δ ^ (4 : ℕ) := by linarith only [htri]
      have h2 : ‖g p‖ + ‖gtilde p‖ ≤ 2 := by linarith only [hg_le1 p hp, hcmp]
      nlinarith only [h1, h2, hcmp, norm_nonneg (gtilde p)]
  have hgtilde_sq_le : ∀ p : ℕ, ‖gtilde p‖ ^ 2 ≤
      (logAvg (intervalIcc N) (fun n ↦ ((‖inner p n‖ ^ 2 : ℝ) : ℂ))).re := fun p ↦ by
    have hcs := norm_logAvg_mul_sq_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
      (fun n ↦ f₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ))) (fun n ↦ inner p n)
    have hf2_bd : (logAvg (intervalIcc N)
        (fun n ↦ ((‖f₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ))‖ ^ 2 : ℝ) : ℂ))).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans (norm_logAvg_le _
        (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one fun n _ ↦ ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [hf₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ)),
        norm_nonneg (f₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ)))]
    exact hcs.trans (mul_le_of_le_one_left
      (logAvg_ofReal_re_nonneg _ _ fun _ _ ↦ sq_nonneg _) hf2_bd)
  have hcs_mcP : δ ^ 2 ≤ (logAvg mcP (fun p ↦ ((‖g p‖ ^ 2 : ℝ) : ℂ))).re := by
    rw [hswap_key] at hkey
    have h1 := norm_logAvg_mul_sq_le mcP hmcP_pos g (fun _ ↦ (1 : ℂ))
    simp only [mul_one, norm_one, one_pow, Complex.ofReal_one] at h1
    rw [logAvg_const hmcP_ne hmcP_pos 1, Complex.one_re, mul_one] at h1
    exact (pow_le_pow_left₀ hδ0.le hkey 2).trans h1
  let Φ : ℕ → ℝ := fun p ↦ (logAvg (intervalIcc N) (fun n ↦ ((‖inner p n‖ ^ 2 : ℝ) : ℂ))).re
  have havg_Φ : δ ^ 2 / 2 ≤ (logAvg mcP (fun p ↦ (Φ p : ℂ))).re := by
    have h1 : (logAvg mcP (fun p ↦ ((‖g p‖ ^ 2 : ℝ) : ℂ))).re ≤
        (logAvg mcP (fun p ↦ ((Φ p + 2 * (K₁ * δ ^ (4 : ℕ)) : ℝ) : ℂ))).re :=
      logAvg_ofReal_mono mcP fun p hp ↦ (hg_sq_le p hp).trans (by gcongr; exact hgtilde_sq_le p)
    have h2 : logAvg mcP (fun p ↦ ((Φ p + 2 * (K₁ * δ ^ (4 : ℕ)) : ℝ) : ℂ)) =
        logAvg mcP (fun p ↦ (Φ p : ℂ)) + ((2 * (K₁ * δ ^ (4 : ℕ)) : ℝ) : ℂ) := by
      have hadd : (fun p : ℕ ↦ ((Φ p + 2 * (K₁ * δ ^ (4 : ℕ)) : ℝ) : ℂ)) =
          fun p ↦ (Φ p : ℂ) + ((2 * (K₁ * δ ^ (4 : ℕ)) : ℝ) : ℂ) := by ext p; push_cast; rfl
      rw [hadd, logAvg_add, logAvg_const hmcP_ne hmcP_pos]
    rw [h2, Complex.add_re, Complex.ofReal_re] at h1
    linarith only [hcs_mcP, herr_small, h1]
  have hbi : (logAvg mcP (fun p ↦ (Φ p : ℂ))).re =
      (∑ j ∈ Finset.range m, (∑ p ∈ B j, ((p : ℝ)⁻¹)) *
        (logAvg (B j) (fun p ↦ (Φ p : ℂ))).re) /
        (∑ j ∈ Finset.range m, ∑ p ∈ B j, ((p : ℝ)⁻¹)) := by
    rw [hmcP_eq, logAvg_biUnion_eq (Finset.range m) B hB_disj hB_ne hB_pos]
    have hsub_eq : ∑ j ∈ Finset.range m,
          ((∑ p ∈ B j, ((p : ℝ)⁻¹) : ℝ) : ℂ) * logAvg (B j) (fun p ↦ (Φ p : ℂ)) =
        ((∑ j ∈ Finset.range m, (∑ p ∈ B j, ((p : ℝ)⁻¹)) *
          (logAvg (B j) (fun p ↦ (Φ p : ℂ))).re : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [logAvg_ofReal, Complex.ofReal_re]
    rw [hsub_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
  rw [hbi] at havg_Φ
  obtain ⟨j₀, hj₀_mem, hj₀_ge⟩ := exists_mem_ge_weighted (Finset.range m)
    ⟨0, Finset.mem_range.mpr hm1⟩
    (fun j hj ↦ Finset.sum_pos (fun p hp ↦ by have := hB_pos j hj p hp; positivity) (hB_ne j hj))
    havg_Φ
  have hj₀_lt := Finset.mem_range.mp hj₀_mem
  have hrew_Φ : (logAvg (B j₀) (fun p ↦ (Φ p : ℂ))).re =
      (logAvg (B j₀) (fun p ↦ logAvg (intervalIcc N) (fun n ↦ ((‖inner p n‖ ^ 2 : ℝ) : ℂ)))).re :=
    congrArg Complex.re (congrArg (logAvg (B j₀)) (funext fun p ↦ by
      dsimp only [Φ]; rw [logAvg_ofReal, Complex.ofReal_re]))
  rw [hrew_Φ] at hj₀_ge
  refine ⟨Y j₀, B j₀, hY0 ▸ hYmono (Nat.zero_le j₀) hj₀_lt.le, hYm ▸ hYmono hj₀_lt.le le_rfl,
    Finset.subset_inter ((Finset.subset_biUnion_of_mem B hj₀_mem).trans hmcP_eq.symm.subset)
      (hB_sub_dyadic j₀ hj₀_mem), hB_ne j₀ hj₀_mem, hB_inv_ge j₀ hj₀_mem, hj₀_ge⟩

end Papers.arxiv_2511_09365
