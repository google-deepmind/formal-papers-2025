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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# Case B Auxiliary Estimates for the Inverse Theorem

This module provides the averaging helpers, parameter-hierarchy thresholds, almost-prime upper
bounds, factorial divisibility lemmas, and periodic block shift bounds used in the Case
`\label{eq304b}` reduction (Section 5.2, lines 681–732 of Green and Sawhney,
`arXiv:2511.09365v2`), all under standard Lean axioms.

## Main declarations

* `prod_b_lt_sq_of_disjoint_loglog`, `almostPrimeSet_mem_bounds`: product upper bound
  $\prod_\ell b_\ell < (P'_2)^2$ and elementwise bounds for `almostPrimeSet a b`.
* `factorial_mul_dvd_factorial_add`: $Q! \cdot q \mid M!$ whenever $q \ge 1$ and $Q + q \le M$.
* `unifAvg_dyadic_shift_periodic_abs_le`: $Q!$-periodic block shift bound on `dyadicInterval X`.
* `caseB_u_threshold`, `caseB_thresholds`: parameter threshold estimates for the Case
  `\label{eq304b}` reduction.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5.2:
* Lines 544–548 (`subsec41`) and lines 681–732: `caseB_thresholds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Basic Algebraic, Periodicity, and Averaging Lemmas -/

/-- Shifting a `p`-periodic function `ℤ → ℝ` by `m * p` for `m : ℕ` leaves it unchanged. -/
theorem periodic_add_nat_mul {f : ℤ → ℝ} {p : ℤ} (hf : Function.Periodic f p)
    (x : ℤ) (m : ℕ) : f (x + (m : ℤ) * p) = f x := by
  induction m with
  | zero => simp
  | succ m ih =>
      have harg : x + ((m + 1 : ℕ) : ℤ) * p = (x + (m : ℤ) * p) + p := by push_cast; ring
      rw [harg, hf, ih]

/-- Pigeonhole principle on fibers of `f : α → ℕ` mapping `s` into a nonempty finset `t`. -/
theorem exists_fiber_card_ge_nat {α : Type*} {s : Finset α} {t : Finset ℕ}
    (ht : t.Nonempty) (f : α → ℕ) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, (s.card : ℝ) / (t.card : ℝ) ≤ ((s.filter fun x ↦ f x = y).card : ℝ) := by
  classical
  have hsum : ∑ y ∈ t, (s.filter fun x ↦ f x = y).card = s.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_eq_iff.mpr hf
  by_contra! hlt
  have hsum_lt : ∑ y ∈ t, ((s.filter fun x ↦ f x = y).card : ℝ) <
      ∑ _y ∈ t, (s.card : ℝ) / (t.card : ℝ) :=
    Finset.sum_lt_sum (fun y hy ↦ (hlt y hy).le)
      ⟨ht.choose, ht.choose_spec, hlt _ ht.choose_spec⟩
  have ht_pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht.card_pos
  have hRHS : ∑ _y ∈ t, (s.card : ℝ) / (t.card : ℝ) = (s.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ ht_pos.ne']
  have hLHS : ∑ y ∈ t, ((s.filter fun x ↦ f x = y).card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- Norm of `logAvg S f` is bounded by the real `logAvg` of a pointwise norm upper bound. -/
theorem norm_logAvg_le_logAvg_ofReal {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    {f : ℕ → ℂ} {g : ℕ → ℝ} (hfg : ∀ n ∈ S, ‖f n‖ ≤ g n) :
    ‖logAvg S f‖ ≤ (logAvg S (fun n ↦ (g n : ℂ))).re := by
  by_cases hSne : S.Nonempty
  · set D : ℝ := ∑ n ∈ S, ((n : ℝ)⁻¹)
    have hD_pos : 0 < D :=
      Finset.sum_pos (fun n hn ↦ by have := hS n hn; positivity) hSne
    have hden : ∑ n ∈ S, ((n : ℂ)⁻¹) = (D : ℂ) := by dsimp [D]; push_cast; rfl
    rw [logAvg_def, hden, norm_div, Complex.norm_real, Real.norm_of_nonneg hD_pos.le,
      logAvg_ofReal, Complex.ofReal_re]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    calc ‖∑ n ∈ S, f n / (n : ℂ)‖ ≤ ∑ n ∈ S, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ S, ‖f n‖ / (n : ℝ) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [norm_div, Complex.norm_natCast]
      _ ≤ ∑ n ∈ S, g n / (n : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_right (hfg n hn) (Nat.cast_nonneg n)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp

/-- Norm of `unifAvg S f` is bounded by the real `unifAvg` of a pointwise norm upper bound. -/
theorem norm_unifAvg_le_unifAvg_ofReal {α : Type*} {S : Finset α}
    {f : α → ℂ} {g : α → ℝ} (hfg : ∀ x ∈ S, ‖f x‖ ≤ g x) :
    ‖unifAvg S f‖ ≤ (unifAvg S (fun x ↦ (g x : ℂ))).re := by
  by_cases hSne : S.Nonempty
  · rw [unifAvg_def, unifAvg_ofReal, Complex.ofReal_re, norm_mul, norm_inv,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hfg))
      (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp

/-- Cauchy--Schwarz for `logAvg` of a real-valued function: `((E^log g)^2) ≤ E^log (g^2)`. -/
theorem logAvg_ofReal_sq_le {S : Finset ℕ} (hSne : S.Nonempty) (hSpos : ∀ n ∈ S, 1 ≤ n)
    (g : ℕ → ℝ) :
    ((logAvg S (fun n ↦ (g n : ℂ))).re) ^ 2 ≤
      (logAvg S (fun n ↦ ((g n ^ 2 : ℝ) : ℂ))).re := by
  have hcs := norm_logAvg_mul_sq_le S hSpos (fun _ ↦ (1 : ℂ)) (fun n ↦ (g n : ℂ))
  have h1 : logAvg S (fun _ ↦ ((‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    simp only [norm_one, one_pow, Complex.ofReal_one]
    exact logAvg_const hSne hSpos 1
  have hnorm_lhs : ‖logAvg S (fun n ↦ (1 : ℂ) * (g n : ℂ))‖ ^ 2 =
      ((logAvg S (fun n ↦ (g n : ℂ))).re) ^ 2 := by
    simp_rw [one_mul, logAvg_ofReal, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
      sq_abs]
  have hnorm_rhs : (logAvg S (fun n ↦ ((‖(g n : ℂ)‖ ^ 2 : ℝ) : ℂ))).re =
      (logAvg S (fun n ↦ ((g n ^ 2 : ℝ) : ℂ))).re := by
    simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1, Complex.one_re, one_mul, hnorm_lhs, hnorm_rhs] at hcs
  exact hcs

/-- Expansion of `‖unifAvg S g‖^2` as a double uniform average over `S ×ˢ S`. -/
theorem unifAvg_sq_eq_prod {α : Type*} (S : Finset α) (g : α → ℂ) :
    ((‖unifAvg S g‖ ^ 2 : ℝ) : ℂ) =
      unifAvg (S ×ˢ S) (fun p ↦ g p.1 * starRingEnd ℂ (g p.2)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [unifAvg_def, Finset.card_product, Nat.cast_mul, map_mul, map_inv₀,
    Complex.conj_natCast, map_sum, Finset.sum_product, mul_inv]
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]

/-- Uniform average of a constant over a nonempty finset equals the constant. -/
theorem unifAvg_const_eq {α : Type*} {S : Finset α} (hS : S.Nonempty) (c : ℂ) :
    unifAvg S (fun _ ↦ c) = c := by
  rw [unifAvg_def, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne'), one_mul]

/-- Interchange of `unifAvg` and `logAvg`. -/
theorem unifAvg_logAvg_comm {α : Type*} (S : Finset α) (T : Finset ℕ) (g : α → ℕ → ℂ) :
    unifAvg S (fun x ↦ logAvg T (fun n ↦ g x n)) =
      logAvg T (fun n ↦ unifAvg S (fun x ↦ g x n)) :=
  (logAvg_unifAvg_comm T S (fun n x ↦ g x n)).symm

/-- Interchange of two uniform averages. -/
theorem unifAvg_comm {α β : Type*} (S : Finset α) (T : Finset β) (g : α → β → ℂ) :
    unifAvg S (fun x ↦ unifAvg T (fun y ↦ g x y)) =
      unifAvg T (fun y ↦ unifAvg S (fun x ↦ g x y)) := by
  simp only [unifAvg_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pulling a scalar into a double logarithmic average. -/
theorem logAvg_double_const_mul (S : Finset ℕ) (c : ℂ) (g : ℕ → ℕ → ℂ) :
    c * logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦ g p₁ p₂)) =
      logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦ c * g p₁ p₂)) := by
  rw [← logAvg_const_mul]
  exact congrArg (logAvg S) (funext fun p₁ ↦ (logAvg_const_mul S c (g p₁)).symm)

/-- Pulling a scalar through a triple logarithmic average. -/
theorem logAvg_triple_const_mul (S T U : Finset ℕ) (c : ℂ) (g : ℕ → ℕ → ℕ → ℂ) :
    c * logAvg S (fun n ↦ logAvg T (fun p₁ ↦ logAvg U (fun p₂ ↦ g n p₁ p₂))) =
      logAvg T (fun p₁ ↦ logAvg U (fun p₂ ↦ c * logAvg S (fun n ↦ g n p₁ p₂))) := by
  have h1 : logAvg S (fun n ↦ logAvg T (fun p₁ ↦ logAvg U (fun p₂ ↦ g n p₁ p₂))) =
      logAvg T (fun p₁ ↦ logAvg U (fun p₂ ↦ logAvg S (fun n ↦ g n p₁ p₂))) := by
    rw [logAvg_comm S T]
    exact congrArg (logAvg T) (funext fun p₁ ↦ logAvg_comm S U (fun n p₂ ↦ g n p₁ p₂))
  rw [h1, ← logAvg_const_mul]
  exact congrArg (logAvg T) (funext fun p₁ ↦ (logAvg_const_mul U c _).symm)

/-- Interchanging `unifAvg` through a double `logAvg`. -/
theorem logAvg_unifAvg_triple_comm {α : Type*} (D : Finset α) (T : Finset ℕ)
    (g : α → ℕ → ℕ → ℂ) :
    unifAvg D (fun x ↦ logAvg T (fun p₁ ↦ logAvg T (fun p₂ ↦ g x p₁ p₂))) =
      logAvg T (fun p₁ ↦ logAvg T (fun p₂ ↦ unifAvg D (fun x ↦ g x p₁ p₂))) := by
  rw [unifAvg_logAvg_comm]
  exact congrArg (logAvg T) (funext fun p₁ ↦ unifAvg_logAvg_comm D T (fun x p₂ ↦ g x p₁ p₂))

/-- Collapsing a double `logAvg` of real-valued terms to its real part. -/
theorem logAvg_double_ofReal_eq_re (S₁ S₂ : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    logAvg S₁ (fun x ↦ logAvg S₂ (fun y ↦ (f x y : ℂ))) =
      (((logAvg S₁ (fun x ↦ logAvg S₂ (fun y ↦ (f x y : ℂ)))).re : ℝ) : ℂ) := by
  have h1 : (fun x ↦ logAvg S₂ (fun y ↦ (f x y : ℂ))) =
      fun x ↦ (((logAvg S₂ (fun y ↦ (f x y : ℂ))).re : ℝ) : ℂ) :=
    funext fun x ↦ by rw [logAvg_ofReal, Complex.ofReal_re]
  rw [h1, logAvg_ofReal, Complex.ofReal_re]

/-- Non-negativity of a double `logAvg` of a non-negative real function. -/
theorem logAvg_double_re_nonneg (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    0 ≤ (logAvg S (fun x ↦ logAvg S (fun y ↦ (f x y : ℂ)))).re := by
  have hrew : logAvg S (fun x ↦ logAvg S (fun y ↦ (f x y : ℂ))) =
      logAvg S (fun x ↦ (((logAvg S (fun y ↦ (f x y : ℂ))).re : ℝ) : ℂ)) :=
    congrArg (logAvg S) (funext fun x ↦ by rw [logAvg_ofReal, Complex.ofReal_re])
  rw [hrew]
  exact logAvg_ofReal_re_nonneg S _ fun x _ ↦ logAvg_ofReal_re_nonneg S _ fun y _ ↦ hf x y

/-- Monotonicity of a double `logAvg` of real-valued functions. -/
theorem logAvg_double_re_mono (S : Finset ℕ) {f g : ℕ → ℕ → ℝ}
    (hfg : ∀ x ∈ S, ∀ y ∈ S, f x y ≤ g x y) :
    (logAvg S (fun x ↦ logAvg S (fun y ↦ (f x y : ℂ)))).re ≤
      (logAvg S (fun x ↦ logAvg S (fun y ↦ (g x y : ℂ)))).re := by
  have hsub : (logAvg S (fun x ↦ logAvg S (fun y ↦ (g x y : ℂ)))).re -
      (logAvg S (fun x ↦ logAvg S (fun y ↦ (f x y : ℂ)))).re =
      (logAvg S (fun x ↦ logAvg S (fun y ↦ ((g x y - f x y : ℝ) : ℂ)))).re := by
    rw [← Complex.sub_re, ← logAvg_sub]
    refine congrArg Complex.re (congrArg (logAvg S) (funext fun x ↦ ?_))
    rw [← logAvg_sub]
    exact congrArg (logAvg S) (funext fun y ↦ by push_cast; rfl)
  have hnn : 0 ≤ (logAvg S (fun x ↦ logAvg S (fun y ↦ ((g x y - f x y : ℝ) : ℂ)))).re := by
    have hrew : logAvg S (fun x ↦ logAvg S (fun y ↦ ((g x y - f x y : ℝ) : ℂ))) =
        logAvg S (fun x ↦ (((logAvg S (fun y ↦ ((g x y - f x y : ℝ) : ℂ))).re : ℝ) : ℂ)) :=
      congrArg (logAvg S) (funext fun x ↦ by rw [logAvg_ofReal, Complex.ofReal_re])
    rw [hrew]
    exact logAvg_ofReal_re_nonneg S _ fun x hx ↦
      logAvg_ofReal_re_nonneg S _ fun y hy ↦ sub_nonneg.mpr (hfg x hx y hy)
  linarith

/-- Reversing `intervalIcc T` via `t ↦ T + 1 - t` preserves `unifAvg`. -/
theorem unifAvg_intervalIcc_rev (T : ℕ) (g : ℕ → ℂ) :
    unifAvg (intervalIcc T) (fun t ↦ g (T + 1 - t)) = unifAvg (intervalIcc T) g := by
  rw [unifAvg_def, unifAvg_def]
  congr 1
  refine Finset.sum_bij (fun t _ ↦ T + 1 - t) (fun t ht ↦ ?_)
    (fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_intervalIcc] at ht ⊢; omega
  · rw [mem_intervalIcc] at ht₁ ht₂; omega
  · rw [mem_intervalIcc] at hu
    exact ⟨T + 1 - u, mem_intervalIcc.mpr ⟨by omega, by omega⟩, by omega⟩

/-- `Q! * q ∣ M!` whenever `1 ≤ q` and `Q + q ≤ M`. -/
theorem factorial_mul_dvd_factorial_add {Q q M : ℕ} (hq : 1 ≤ q) (hM : Q + q ≤ M) :
    Q.factorial * q ∣ M.factorial := by
  let m : ℕ := q * (Q / q + 1)
  have hm_gt : Q < m := Nat.lt_mul_div_succ Q hq
  have hm_le_M : m ≤ M := by
    have hdiv : q * (Q / q) ≤ Q := Nat.mul_div_le Q q
    dsimp [m]; rw [mul_add, mul_one]; omega
  have hQ_dvd : Q.factorial ∣ (m - 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have hq_dvd : q ∣ m := dvd_mul_right q (Q / q + 1)
  have hmul_dvd : Q.factorial * q ∣ m.factorial := by
    rw [← Nat.mul_factorial_pred (by omega : m ≠ 0), mul_comm m (m - 1).factorial]
    exact mul_dvd_mul hQ_dvd hq_dvd
  exact hmul_dvd.trans (Nat.factorial_dvd_factorial hm_le_M)

/-- Residue-class identity for `u1LogNormSq` along `a mod q_mod`. -/
theorem caseB_u1_residue_affine (N q_mod q H : ℕ) (a : ℕ) (f₁ : ℤ → ℂ) :
    u1LogNormSq N q H (fun m : ℤ ↦ f₁ ((q_mod : ℤ) * m + (a : ℤ))) =
      (logAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun h ↦
          diffOpScaled (q_mod * q) h.1 h.2 f₁ ((q_mod : ℤ) * (n : ℤ) + (a : ℤ))))).re := by
  have hcast : ((u1LogNormSq N q H (fun m : ℤ ↦ f₁ ((q_mod : ℤ) * m + (a : ℤ))) : ℝ) : ℂ) =
      logAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc H ×ˢ intervalIcc H) (fun h ↦
          diffOpScaled (q_mod * q) h.1 h.2 f₁ ((q_mod : ℤ) * (n : ℤ) + (a : ℤ)))) := by
    rw [u1LogNormSq_eq_diffOp]
    refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦
      congrArg (unifAvg (intervalIcc H ×ˢ intervalIcc H)) (funext fun h ↦ ?_))
    simp only [diffOpScaled_apply]
    refine congrArg₂ (· * starRingEnd ℂ ·)
      (congrArg f₁ (by ring))
      (congrArg f₁ (by ring))
  simpa only [Complex.ofReal_re] using congrArg Complex.re hcast

/-- Markov lower bound on the number of residues `a < q_mod` where `η / 2 ≤ g a`. -/
theorem exists_good_residue_set {q_mod : ℕ} (hq : 1 ≤ q_mod) {g : ℕ → ℝ}
    (hg1 : ∀ a ∈ Finset.range q_mod, g a ≤ 1)
    {η : ℝ} (hη0 : 0 ≤ η) (havg : η ≤ (unifAvg (Finset.range q_mod) (fun a ↦ (g a : ℂ))).re) :
    (η / 2) * (q_mod : ℝ) ≤
      (((Finset.range q_mod).filter fun a ↦ η / 2 ≤ g a).card : ℝ) := by
  classical
  let A_good := (Finset.range q_mod).filter fun a ↦ η / 2 ≤ g a
  have hq_pos : (0 : ℝ) < q_mod := Nat.cast_pos.mpr hq
  rw [unifAvg_ofReal, Finset.card_range, Complex.ofReal_re] at havg
  have hsum_ge : η * (q_mod : ℝ) ≤ ∑ a ∈ Finset.range q_mod, g a := by
    calc η * (q_mod : ℝ) ≤ ((q_mod : ℝ)⁻¹ * ∑ a ∈ Finset.range q_mod, g a) * (q_mod : ℝ) :=
          mul_le_mul_of_nonneg_right havg hq_pos.le
      _ = ∑ a ∈ Finset.range q_mod, g a := by field_simp [hq_pos.ne']
  have hsum_le : ∑ a ∈ Finset.range q_mod, g a ≤
      (A_good.card : ℝ) + (q_mod : ℝ) * (η / 2) := by
    calc ∑ a ∈ Finset.range q_mod, g a
        ≤ ∑ a ∈ Finset.range q_mod, ((if η / 2 ≤ g a then (1 : ℝ) else 0) + η / 2) :=
          Finset.sum_le_sum fun a ha ↦ by
            split_ifs with hcond
            · linarith [hg1 a ha, hη0]
            · push Not at hcond; linarith
      _ = (∑ a ∈ Finset.range q_mod, if η / 2 ≤ g a then (1 : ℝ) else 0) +
            ∑ _a ∈ Finset.range q_mod, (η / 2) := Finset.sum_add_distrib
      _ = (A_good.card : ℝ) + (q_mod : ℝ) * (η / 2) := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, A_good]
  linarith

/-- A `1`-bounded product `z * starRingEnd ℂ w` has norm at most `1`. -/
theorem norm_mul_conj_le_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z * starRingEnd ℂ w‖ ≤ 1 := by
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [norm_nonneg z, norm_nonneg w]

/-- Real part of `(c : ℂ) * z` when `z = ((z.re : ℝ) : ℂ)`. -/
theorem mul_ofReal_re_eq {c : ℝ} {z : ℂ} (hz : z = ((z.re : ℝ) : ℂ)) :
    ((c : ℂ) * z).re = c * z.re := by
  conv_lhs => rw [hz, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- A double `logAvg` of a real-embedded complex function equals its real part cast to `ℂ`. -/
theorem logAvg_double_eq_ofReal_re (S₁ S₂ : Finset ℕ) {F : ℕ → ℕ → ℂ}
    (hF : ∀ p₁ p₂, F p₁ p₂ = ((F p₁ p₂).re : ℂ)) :
    logAvg S₁ (fun p₁ ↦ logAvg S₂ (fun p₂ ↦ F p₁ p₂)) =
      (((logAvg S₁ (fun p₁ ↦ logAvg S₂ (fun p₂ ↦ F p₁ p₂))).re : ℝ) : ℂ) := by
  have h1 : logAvg S₁ (fun p₁ ↦ logAvg S₂ (fun p₂ ↦ F p₁ p₂)) =
      logAvg S₁ (fun p₁ ↦ logAvg S₂ (fun p₂ ↦ ((F p₁ p₂).re : ℂ))) :=
    congrArg (logAvg S₁) (funext fun p₁ ↦
      congrArg (logAvg S₂) (funext fun p₂ ↦ hF p₁ p₂))
  rw [h1, logAvg_double_ofReal_eq_re, Complex.ofReal_re]

/-! ### 2. Parameter Hierarchy and Almost-Prime Product Bounds -/

/-- Taylor-series bound `C * x ^ m ≤ exp x` when `0 < x` and `C * (m + 1)! ≤ x`. -/
theorem exp_poly_le_exp_of_ge {C : ℝ} {m : ℕ} {x : ℝ} (hx : 0 < x)
    (hge : C * (((m + 1).factorial : ℕ) : ℝ) ≤ x) : C * x ^ m ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le (m + 2)
  have hterm : x ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum (f := fun k : ℕ ↦ x ^ k / (k.factorial : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans hsum
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfrac : C * ((m + 1).factorial : ℝ) / x ≤ 1 := (div_le_one hx).mpr hge
  calc C * x ^ m =
        (C * ((m + 1).factorial : ℝ) / x) * (x ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          rw [pow_succ]; field_simp [hx.ne', hfac_pos.ne']
    _ ≤ 1 * Real.exp x := mul_le_mul hfrac hterm (by positivity) zero_le_one
    _ = Real.exp x := one_mul _

/-- Logarithmic growth bound `log y ≤ m * y ^ (1 / m)` for `1 ≤ y` and `1 ≤ m`. -/
theorem log_le_mul_rpow_inv {y : ℝ} (hy : 1 ≤ y) {m : ℕ} (hm : 1 ≤ m) :
    Real.log y ≤ (m : ℝ) * y ^ ((m : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hy_pos : 0 < y := by linarith
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos ((m : ℝ)⁻¹))
  rw [Real.log_rpow hy_pos] at hlog
  have hle : (m : ℝ)⁻¹ * Real.log y ≤ y ^ ((m : ℝ)⁻¹) := by linarith
  calc Real.log y = (m : ℝ) * ((m : ℝ)⁻¹ * Real.log y) := by field_simp [hm_pos.ne']
    _ ≤ (m : ℝ) * y ^ ((m : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hle hm_pos.le

/-- Any `N : ℕ` with `2 ≤ log (log N)` satisfies `3 ≤ N` and `1 < log N`. -/
theorem real_log_log_nat_ge_two {N : ℕ} (h : 2 ≤ Real.log (Real.log (N : ℝ))) :
    3 ≤ N ∧ 1 < Real.log (N : ℝ) := by
  have hN3 : 3 ≤ N := by
    by_contra! hlt
    interval_cases N
    · norm_num at h
    · norm_num at h
    · have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
      have hloglog2 := Real.log_nonpos (Real.log_nonneg (by norm_num)) hlog2_lt1.le
      norm_cast at h; linarith
  have hlogN : 1 < Real.log (N : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hlog3 : (1 : ℝ) < Real.log 3 :=
      (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) h1
    exact hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  exact ⟨hN3, hlogN⟩

/-- Factorial bound `Q! ≤ exp (Q ^ 2)` for all `Q : ℕ`. -/
theorem factorial_le_exp_sq (Q : ℕ) : (Q.factorial : ℝ) ≤ Real.exp ((Q : ℝ) ^ 2) := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ0)
  have hfac_le : (Q.factorial : ℝ) ≤ (Q : ℝ) ^ Q := by exact_mod_cast Nat.factorial_le_pow Q
  have hpow_eq : (Q : ℝ) ^ Q = Real.exp ((Q : ℝ) * Real.log (Q : ℝ)) := by
    rw [← Real.rpow_natCast (Q : ℝ) Q, Real.rpow_def_of_pos hQ_pos]; ring_nf
  have hlog_le : Real.log (Q : ℝ) ≤ (Q : ℝ) :=
    (Real.log_le_sub_one_of_pos hQ_pos).trans (by linarith)
  calc (Q.factorial : ℝ) ≤ (Q : ℝ) ^ Q := hfac_le
    _ = Real.exp ((Q : ℝ) * Real.log (Q : ℝ)) := hpow_eq
    _ ≤ Real.exp ((Q : ℝ) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

/-- Lower bound `X / 2 ≤ #(dyadicInterval X)` for `4 ≤ X`. -/
theorem card_dyadicInterval_ge_half {X : ℝ} (hX : 4 ≤ X) :
    X / 2 ≤ ((dyadicInterval X).card : ℝ) := by
  have h1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : 2 * X ≤ (⌈2 * X⌉₊ : ℝ) := Nat.le_ceil (2 * X)
  have hle : ⌈X⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_mono (by linarith)
  rw [dyadicInterval_def, Nat.card_Ico, Nat.cast_sub hle]
  linarith

/-- Under disjointness and double-logarithmic spacing `log log b_ℓ - log log a_ℓ ≥ k δ^{-4.1}`,
the product of the upper endpoints `b_ℓ < P'_2` satisfies `∏_ℓ b_ℓ < (P'_2)^2`. -/
theorem prod_b_lt_sq_of_disjoint_loglog {k : ℕ} {δ P'₂ : ℝ} {a b : Fin k → ℕ}
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hdisj : Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂)))
    (ha : ∀ ℓ, Real.exp (Real.exp 1) ≤ (a ℓ : ℝ)) (hb : ∀ ℓ, (b ℓ : ℝ) < P'₂)
    (hloglog : ∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
      Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ))) :
    ∏ ℓ : Fin k, (b ℓ : ℝ) < P'₂ ^ 2 := by
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ha_ge3 : ∀ ℓ, 3 ≤ a ℓ := fun ℓ ↦ by
    have h1 : (2 : ℝ) < Real.exp (Real.exp 1) :=
      hexp1_gt2.trans_le (by linarith [Real.add_one_le_exp (Real.exp 1)])
    exact_mod_cast h1.trans_le (ha ℓ)
  have hloga_gt1 : ∀ ℓ, 1 < Real.log (a ℓ : ℝ) := fun ℓ ↦ by
    have h := Real.log_le_log (Real.exp_pos _) (ha ℓ)
    rw [Real.log_exp] at h
    linarith [hexp1_gt2]
  have hkδ_ge16 : (16 : ℝ) ≤ (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) := by
    have h1 : (2 : ℝ) ≤ (1 / δ) := (lt_one_div (by norm_num) hδ0).mpr hδ |>.le
    have h2 : (16 : ℝ) ≤ (1 / δ) ^ (41 / 10 : ℝ) :=
      (by norm_num : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ)) ▸
        (Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 4)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    rw [one_div, Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le] at h2
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hb_ge3 : ∀ ℓ, 3 ≤ b ℓ := fun ℓ ↦ by
    have h1 : 16 < Real.log (Real.log (b ℓ : ℝ)) := by
      linarith [hloglog ℓ, Real.log_pos (hloga_gt1 ℓ)]
    by_contra! hlt
    have hle2 : b ℓ ≤ 2 := by omega
    interval_cases b ℓ
    · norm_num at h1
    · norm_num at h1
    · have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
      have hloglog2 := Real.log_nonpos (Real.log_nonneg (by norm_num)) hlog2_lt1.le
      norm_cast at h1; linarith
  have hlogb_gt1 : ∀ ℓ, 1 < Real.log (b ℓ : ℝ) := fun ℓ ↦ by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.log_exp 1).symm ▸
      Real.log_lt_log (Real.exp_pos 1) (h1.trans_le (by exact_mod_cast hb_ge3 ℓ))
  have hlog_half : ∀ ℓ, Real.log (a ℓ : ℝ) ≤ (1 / 2 : ℝ) * Real.log (b ℓ : ℝ) := fun ℓ ↦ by
    have hdiff : (16 : ℝ) ≤ Real.log (Real.log (b ℓ : ℝ) / Real.log (a ℓ : ℝ)) := by
      rw [Real.log_div (by linarith [hlogb_gt1 ℓ]) (by linarith [hloga_gt1 ℓ])]
      exact hkδ_ge16.trans (hloglog ℓ)
    have hexp_le : Real.exp 16 ≤ Real.log (b ℓ : ℝ) / Real.log (a ℓ : ℝ) :=
      (Real.exp_le_exp.mpr hdiff).trans_eq
        (Real.exp_log (div_pos (by linarith [hlogb_gt1 ℓ]) (by linarith [hloga_gt1 ℓ])))
    have h2_le_ratio : (2 : ℝ) ≤ Real.log (b ℓ : ℝ) / Real.log (a ℓ : ℝ) :=
      (hexp1_gt2.le.trans (Real.exp_le_exp.mpr (by norm_num))).trans hexp_le
    rw [le_div_iff₀ (by linarith [hloga_gt1 ℓ])] at h2_le_ratio
    linarith
  have ha_lt_b : ∀ ℓ, a ℓ < b ℓ := fun ℓ ↦ by
    have hlt : Real.log (a ℓ : ℝ) < Real.log (b ℓ : ℝ) := by linarith [hlog_half ℓ, hloga_gt1 ℓ]
    have ha_pos : (0 : ℝ) < a ℓ := by exact_mod_cast (by have := ha_ge3 ℓ; omega : 0 < a ℓ)
    have hb_pos : (0 : ℝ) < b ℓ := by exact_mod_cast (by have := hb_ge3 ℓ; omega : 0 < b ℓ)
    exact_mod_cast (Real.log_lt_log_iff ha_pos hb_pos).mp hlt
  have hsep : ∀ ℓ₁ ℓ₂ : Fin k, ℓ₁ ≠ ℓ₂ → b ℓ₁ < a ℓ₂ ∨ b ℓ₂ < a ℓ₁ := fun ℓ₁ ℓ₂ hne ↦ by
    by_contra! hnot
    let x : ℕ := max (a ℓ₁) (a ℓ₂)
    exact Set.disjoint_left.mp (hdisj hne) ⟨le_max_left _ _, max_le (ha_lt_b ℓ₁).le hnot.1⟩
      ⟨le_max_right _ _, max_le hnot.2 (ha_lt_b ℓ₂).le⟩
  have hb_inj : Function.Injective b := fun ℓ₁ ℓ₂ heq ↦ by
    by_contra hne
    rcases hsep ℓ₁ ℓ₂ hne with h1 | h2 <;> [have := ha_lt_b ℓ₂; have := ha_lt_b ℓ₁] <;> omega
  let Sb : Finset ℕ := Finset.univ.image b
  have hcard : Sb.card = k := by rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
  let e := Sb.orderEmbOfFin hcard
  have he_step : ∀ i : ℕ, (hi : i + 1 < k) →
      Real.log ((e ⟨i, by omega⟩ : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * Real.log ((e ⟨i + 1, hi⟩ : ℕ) : ℝ) := fun i hi ↦ by
    have hm1 := Finset.mem_image.mp (Finset.orderEmbOfFin_mem Sb hcard ⟨i, by omega⟩)
    have hm2 := Finset.mem_image.mp (Finset.orderEmbOfFin_mem Sb hcard ⟨i + 1, hi⟩)
    obtain ⟨ℓ₁, _, hℓ₁⟩ := hm1; obtain ⟨ℓ₂, _, hℓ₂⟩ := hm2
    have hlt_e : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hlt_b : b ℓ₁ < b ℓ₂ := by dsimp [e] at hlt_e; rwa [← hℓ₁, ← hℓ₂] at hlt_e
    have hne : ℓ₁ ≠ ℓ₂ := fun heq ↦ by subst heq; exact lt_irrefl _ hlt_b
    have hba : b ℓ₁ < a ℓ₂ := by
      rcases hsep ℓ₁ ℓ₂ hne with h1 | h2
      · exact h1
      · have := ha_lt_b ℓ₁; omega
    have hlog_lt : Real.log (b ℓ₁ : ℝ) < Real.log (a ℓ₂ : ℝ) :=
      Real.log_lt_log (by exact_mod_cast (by have := hb_ge3 ℓ₁; omega : 0 < b ℓ₁))
        (by exact_mod_cast hba)
    rw [← hℓ₁, ← hℓ₂]
    exact hlog_lt.le.trans (hlog_half ℓ₂)
  let tailLog : ℕ → ℝ := fun m ↦
    if hm : m < k then Real.log ((e ⟨k - 1 - m, by omega⟩ : ℕ) : ℝ) else 0
  have htail_bound : ∀ m < k, tailLog m ≤ (1 / 2 : ℝ) ^ m * tailLog 0 := fun m hm ↦ by
    induction m with
    | zero => simp [tailLog]
    | succ m ih =>
        have hstep := he_step (k - 1 - (m + 1)) (by omega)
        have hih := ih (by omega)
        have hm0 : tailLog (m + 1) = Real.log ((e ⟨k - 1 - (m + 1), by omega⟩ : ℕ) : ℝ) := by
          simp [tailLog, hm]
        have hm1 : tailLog m = Real.log ((e ⟨k - 1 - m, by omega⟩ : ℕ) : ℝ) := by
          simp [tailLog, show m < k by omega]
        have heq : (⟨k - 1 - (m + 1) + 1, by omega⟩ : Fin k) = ⟨k - 1 - m, by omega⟩ :=
          Fin.ext (show k - 1 - (m + 1) + 1 = k - 1 - m by omega)
        rw [hm0]
        calc Real.log ((e ⟨k - 1 - (m + 1), by omega⟩ : ℕ) : ℝ)
            ≤ (1 / 2 : ℝ) * Real.log ((e ⟨k - 1 - (m + 1) + 1, by omega⟩ : ℕ) : ℝ) := hstep
          _ = (1 / 2 : ℝ) * tailLog m := by rw [hm1, heq]
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * tailLog 0) :=
              mul_le_mul_of_nonneg_left hih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (m + 1) * tailLog 0 := by rw [pow_succ']; ring
  have hsum_eq : ∑ ℓ : Fin k, Real.log (b ℓ : ℝ) = ∑ m ∈ Finset.range k, tailLog m := by
    have h1 : ∑ ℓ : Fin k, Real.log (b ℓ : ℝ) = ∑ x ∈ Sb, Real.log (x : ℝ) := by
      dsimp [Sb]; rw [Finset.sum_image (fun _ _ _ _ hxy ↦ hb_inj hxy)]
    have h2 : ∑ x ∈ Sb, Real.log (x : ℝ) = ∑ i : Fin k, Real.log (e i : ℝ) := by
      symm
      refine Finset.sum_bij (fun i _ ↦ e i) (fun i _ ↦ Finset.orderEmbOfFin_mem Sb hcard i)
        (fun _ _ _ _ h12 ↦ e.injective h12) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin Sb hcard).symm ▸ Finset.mem_coe.mpr hx
      exact ⟨i, Finset.mem_univ i, hi⟩
    have h3 : ∑ i : Fin k, Real.log (e i : ℝ) = ∑ m ∈ Finset.range k, tailLog m := by
      rw [← Fin.sum_univ_eq_sum_range tailLog k]
      refine Finset.sum_bij (fun i _ ↦ ⟨k - 1 - i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h12 ↦ Fin.ext (by
          have hi1 := i₁.isLt; have hi2 := i₂.isLt
          have hv := congrArg Fin.val h12; dsimp at hv; omega))
        (fun m _ ↦ ⟨⟨k - 1 - m.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun i _ ↦ by
          have hk_lt : k - 1 - i.1 < k := by omega
          simp only [tailLog, hk_lt, ↓reduceDIte]
          exact congrArg (fun x : Fin k ↦ Real.log ((e x : ℕ) : ℝ))
            (Fin.ext (by have := i.isLt; dsimp; omega)))
    exact h1.trans (h2.trans h3)
  obtain ⟨ℓ₀, _, hℓ₀⟩ :=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem Sb hcard ⟨k - 1 - 0, by omega⟩)
  have htail0_eq : tailLog 0 = Real.log (b ℓ₀ : ℝ) := by
    have h0 : e ⟨k - 1 - 0, by omega⟩ = b ℓ₀ := by rw [hℓ₀]
    simp only [tailLog, show 0 < k by omega, ↓reduceDIte, h0]
  have htail0_lt : tailLog 0 < Real.log P'₂ :=
    htail0_eq ▸
      Real.log_lt_log (by exact_mod_cast (by have := hb_ge3 ℓ₀; omega : 0 < b ℓ₀)) (hb ℓ₀)
  have htail0_pos : 0 < tailLog 0 := by rw [htail0_eq]; linarith [hlogb_gt1 ℓ₀]
  have hgeom : ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ m ≤ 2 := by
    have hrec : ∀ n : ℕ, (1 / 2 : ℝ) * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m =
        1 - (1 / 2 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith [hrec k]
  have hsum_lt : ∑ ℓ : Fin k, Real.log (b ℓ : ℝ) < 2 * Real.log P'₂ := by
    rw [hsum_eq]
    calc ∑ m ∈ Finset.range k, tailLog m
        ≤ ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ m * tailLog 0 :=
          Finset.sum_le_sum fun m hm ↦ htail_bound m (Finset.mem_range.mp hm)
      _ = (∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ m) * tailLog 0 := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * tailLog 0 := mul_le_mul_of_nonneg_right hgeom htail0_pos.le
      _ < 2 * Real.log P'₂ := by linarith
  have hP2_pos : 0 < P'₂ :=
    (Nat.cast_pos.mpr (by have := hb_ge3 ⟨0, hk⟩; omega : 0 < b ⟨0, hk⟩)).trans (hb ⟨0, hk⟩)
  have hexp_eq : Real.exp (∑ ℓ : Fin k, Real.log (b ℓ : ℝ)) = ∏ ℓ : Fin k, (b ℓ : ℝ) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun ℓ _ ↦
      Real.exp_log (by exact_mod_cast (by have := hb_ge3 ℓ; omega : 0 < b ℓ))
  have hexp_rhs : Real.exp (2 * Real.log P'₂) = P'₂ ^ 2 := by
    rw [show (2 : ℝ) * Real.log P'₂ = ((2 : ℕ) : ℝ) * Real.log P'₂ by norm_num,
      Real.exp_nat_mul, Real.exp_log hP2_pos]
  rw [← hexp_eq, ← hexp_rhs]
  exact Real.exp_lt_exp.mpr hsum_lt

/-- Elementwise lower, upper, and prime-divisor bounds for `p' ∈ almostPrimeSet a b`. -/
theorem almostPrimeSet_mem_bounds {k : ℕ} {P'₁ P'₂ : ℝ} {a b : Fin k → ℕ}
    (hk : 1 ≤ k) (ha : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ))
    (hprod : ∏ ℓ : Fin k, (b ℓ : ℝ) < P'₂ ^ 2) (hP1 : 1 ≤ P'₁)
    {p' : ℕ} (hp' : p' ∈ almostPrimeSet a b) :
    P'₁ ≤ (p' : ℝ) ∧ (p' : ℝ) < P'₂ ^ 2 ∧ (∀ p : ℕ, p.Prime → p ∣ p' → P'₁ ≤ (p : ℝ)) := by
  obtain ⟨q, hq, rfl⟩ := mem_almostPrimeSet.mp hp'
  have hq_lo : ∀ ℓ, P'₁ ≤ (q ℓ : ℝ) := fun ℓ ↦
    (ha ℓ).trans (by exact_mod_cast (mem_primeIntervalSet.mp (hq ℓ)).1)
  have hq_hi : ∀ ℓ, (q ℓ : ℝ) ≤ (b ℓ : ℝ) := fun ℓ ↦ by
    exact_mod_cast (mem_primeIntervalSet.mp (hq ℓ)).2.1
  have hprod_lo : P'₁ ≤ ((∏ ℓ : Fin k, q ℓ : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    calc P'₁ ≤ P'₁ ^ k := le_self_pow₀ hP1 (by omega)
      _ = ∏ _ℓ : Fin k, P'₁ := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ ℓ : Fin k, (q ℓ : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun ℓ _ ↦ hq_lo ℓ
  have hprod_hi : ((∏ ℓ : Fin k, q ℓ : ℕ) : ℝ) < P'₂ ^ 2 := by
    rw [Nat.cast_prod]
    exact (Finset.prod_le_prod₀ (fun ℓ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ hq_hi ℓ).trans_lt hprod
  refine ⟨hprod_lo, hprod_hi, fun p hp hdvd ↦ ?_⟩
  have hp_fin : ∀ {m : ℕ} {f : Fin m → ℕ}, p ∣ ∏ ℓ, f ℓ → ∃ j, p ∣ f j := by
    intro m
    induction m with
    | zero => intro f hd; simp only [Finset.univ_eq_empty, Finset.prod_empty] at hd
              exact absurd hd hp.not_dvd_one
    | succ m ih =>
        intro f hd; rw [Fin.prod_univ_succ] at hd
        rcases hp.dvd_mul.mp hd with h0 | htail
        · exact ⟨0, h0⟩
        · obtain ⟨j, hj⟩ := ih htail; exact ⟨j.succ, hj⟩
  obtain ⟨ℓ, hℓ⟩ := hp_fin hdvd
  rw [(Nat.prime_dvd_prime_iff_eq hp (mem_primeIntervalSet.mp (hq ℓ)).2.2).mp hℓ]
  exact hq_lo ℓ

/-- Endpoint bounds `a ≤ subdyadicPoint k a b j ≤ b` for `j < subdyadicSteps k a b`. -/
theorem caseB_subdyadic_interval_bounds {k a b j : ℕ}
    (hk : 1 ≤ k) (ha : 64 * k ^ 2 ≤ a) (hab : 4 * a ≤ b) (hj : j < subdyadicSteps k a b) :
    a ≤ subdyadicPoint k a b j ∧ subdyadicPoint k a b j ≤ b := by
  obtain ⟨_, hM0, hMs, hstrict, _, _, _, _⟩ := subdyadic_interval_props hk ha hab
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · rw [hM0]
    · have hlt : subdyadicPoint k a b 0 < subdyadicPoint k a b j :=
        hstrict (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr (by omega)) (Nat.pos_of_ne_zero hj0)
      rw [hM0] at hlt; exact hlt.le
  · have hlt : subdyadicPoint k a b j < subdyadicPoint k a b (subdyadicSteps k a b) :=
      hstrict (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hj
    rw [hMs] at hlt; omega

/-- Coprimality of `p₂ ∈ almostPrimeSet a b` with `lam * Q! * p₁` when `gcd p₁ p₂ = 1`. -/
theorem coprime_almostPrime_mul_lam_fac {k lam Q : ℕ} {P'₁ P'₂ : ℝ} {a b : Fin k → ℕ}
    (hk : 1 ≤ k) (ha : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ))
    (hprod : ∏ ℓ : Fin k, (b ℓ : ℝ) < P'₂ ^ 2) (hP1 : 1 ≤ P'₁)
    (hlam_prime : ∀ p : ℕ, p.Prime → p ∣ lam → (p : ℝ) < P'₁)
    (hQfac_lt : (Q.factorial : ℝ) < P'₁)
    {p₁ p₂ : ℕ} (hp₂ : p₂ ∈ almostPrimeSet a b)
    (hgcd : Nat.gcd p₁ p₂ = 1) :
    Nat.Coprime p₂ (lam * Q.factorial * p₁) := by
  have hbd2 := (almostPrimeSet_mem_bounds hk ha hprod hP1 hp₂).2.2
  have hcop_lam : Nat.Coprime p₂ lam := Nat.coprime_of_dvd fun p hp hd2 hdlam ↦
    absurd (hlam_prime p hp hdlam) (not_lt_of_ge (hbd2 p hp hd2))
  have hcop_Q : Nat.Coprime p₂ Q.factorial := Nat.coprime_of_dvd fun p hp hd2 hdQ ↦ by
    have hp_le_Qfac : (p : ℝ) ≤ (Q.factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos Q) hdQ
    exact absurd (hp_le_Qfac.trans_lt hQfac_lt) (not_lt_of_ge (hbd2 p hp hd2))
  have hcop_p1 : Nat.Coprime p₂ p₁ := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]; exact hgcd
  exact (hcop_lam.mul_right hcop_Q).mul_right hcop_p1

/-! ### 3. Periodic Block Shift Estimate on `dyadicInterval X` -/

/-- Shifting a nonnegative `1`-bounded function weighted by a `q_fac`-periodic function on
`dyadicInterval X` incurs boundary error at most
`2 * (q_fac * h') * B_block / #(dyadicInterval X)`. -/
theorem unifAvg_dyadic_shift_periodic_abs_le {X B_block : ℝ} {q_fac : ℕ} {lamPer : ℤ → ℝ}
    {F : ℤ → ℝ} (hX : 4 ≤ X) (hq : 1 ≤ q_fac) (hper : Function.Periodic lamPer (q_fac : ℤ))
    (hblock : ∀ a₀ : ℤ,
      (unifAvg (Finset.Ico a₀ (a₀ + (q_fac : ℤ))) (fun x ↦ ((|lamPer x| : ℝ) : ℂ))).re ≤ B_block)
    (hF0 : ∀ x : ℤ, 0 ≤ F x) (hF1 : ∀ x : ℤ, F x ≤ 1) (h' : ℕ) :
    |(unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * F (h : ℤ) : ℝ) : ℂ))).re -
      (unifAvg (dyadicInterval X)
        (fun h ↦ ((|lamPer (h : ℤ)| * F ((h : ℤ) + (q_fac : ℤ) * (h' : ℤ)) : ℝ) : ℂ))).re| ≤
      2 * ((q_fac * h' : ℕ) : ℝ) * B_block / ((dyadicInterval X).card : ℝ) := by
  let A : ℕ := ⌈X⌉₊
  let B : ℕ := ⌈2 * X⌉₊
  let s : ℕ := q_fac * h'
  have hcard_pos : (0 : ℝ) < ((dyadicInterval X).card : ℝ) :=
    lt_of_lt_of_le (by linarith) (card_dyadicInterval_ge_half hX)
  let G : ℕ → ℝ := fun m ↦ |lamPer (m : ℤ)| * F (m : ℤ)
  have hG_nn : ∀ m, 0 ≤ G m := fun m ↦ mul_nonneg (abs_nonneg _) (hF0 _)
  have hG_le : ∀ m, G m ≤ |lamPer (m : ℤ)| := fun m ↦
    mul_le_of_le_one_right (abs_nonneg _) (hF1 _)
  have hrew1 :
      (unifAvg (dyadicInterval X) (fun h ↦ ((|lamPer (h : ℤ)| * F (h : ℤ) : ℝ) : ℂ))).re =
        ((dyadicInterval X).card : ℝ)⁻¹ * ∑ m ∈ Finset.Ico A B, G m := by
    rw [unifAvg_ofReal, Complex.ofReal_re]; rfl
  have hrew2 :
      (unifAvg (dyadicInterval X)
          (fun h ↦ ((|lamPer (h : ℤ)| * F ((h : ℤ) + (q_fac : ℤ) * (h' : ℤ)) : ℝ) : ℂ))).re =
        ((dyadicInterval X).card : ℝ)⁻¹ * ∑ m ∈ Finset.Ico (A + s) (B + s), G m := by
    rw [unifAvg_ofReal, Complex.ofReal_re]; congr 1
    refine Finset.sum_bij (fun h _ ↦ h + s) (fun h hh ↦ ?_)
      (fun _ _ _ _ h12 ↦ by omega) (fun m hm ↦ ?_) (fun h _ ↦ ?_)
    · rw [dyadicInterval_def, Finset.mem_Ico] at hh
      rw [Finset.mem_Ico]; exact ⟨by omega, by omega⟩
    · rw [Finset.mem_Ico] at hm
      exact ⟨m - s, by rw [dyadicInterval_def, Finset.mem_Ico]; omega, by omega⟩
    · dsimp [G, s]
      have hper' : lamPer ((h : ℤ) + (q_fac : ℤ) * (h' : ℤ)) = lamPer (h : ℤ) := by
        rw [mul_comm (q_fac : ℤ) (h' : ℤ)]; exact periodic_add_nat_mul hper (h : ℤ) h'
      rw [hper']
  have hdiff_sum :
      ∑ m ∈ Finset.Ico A B, G m - ∑ m ∈ Finset.Ico (A + s) (B + s), G m =
        ∑ m ∈ Finset.Ico A B \ Finset.Ico (A + s) (B + s), G m -
          ∑ m ∈ Finset.Ico (A + s) (B + s) \ Finset.Ico A B, G m := by
    have hs1 := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Finset.Ico A B)
      (s₂ := Finset.Ico (A + s) (B + s))) (f := G)
    have hs2 := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := Finset.Ico A B)
      (s₂ := Finset.Ico (A + s) (B + s))) (f := G)
    have he1 : Finset.Ico A B \ (Finset.Ico A B ∩ Finset.Ico (A + s) (B + s)) =
        Finset.Ico A B \ Finset.Ico (A + s) (B + s) := by ext x; simp
    have he2 : Finset.Ico (A + s) (B + s) \ (Finset.Ico A B ∩ Finset.Ico (A + s) (B + s)) =
        Finset.Ico (A + s) (B + s) \ Finset.Ico A B := by ext x; simp
    rw [he1] at hs1; rw [he2] at hs2; linarith
  have hsub1 : Finset.Ico A B \ Finset.Ico (A + s) (B + s) ⊆ Finset.Ico A (A + s) := by
    intro x hx; rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hx
    rw [Finset.mem_Ico]; exact ⟨hx.1.1, by omega⟩
  have hsub2 : Finset.Ico (A + s) (B + s) \ Finset.Ico A B ⊆ Finset.Ico B (B + s) := by
    intro x hx; rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hx
    rw [Finset.mem_Ico]; exact ⟨by omega, hx.1.2⟩
  have hinterval_bd :
      ∀ M : ℕ, ∑ m ∈ Finset.Ico M (M + s), |lamPer (m : ℤ)| ≤ (s : ℝ) * B_block := by
    intro M
    have hsplit : Finset.Ico M (M + s) = (Finset.range h').biUnion
        (fun r ↦ Finset.Ico (M + r * q_fac) (M + r * q_fac + q_fac)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]; constructor
      · rintro ⟨hm1, hm2⟩
        refine ⟨(m - M) / q_fac, Nat.div_lt_of_lt_mul (by dsimp [s] at hm2; omega),
          by have := Nat.div_mul_le_self (m - M) q_fac; omega,
          by have := Nat.div_add_mod' (m - M) q_fac; have := Nat.mod_lt (m - M) hq; omega⟩
      · rintro ⟨r, hr, hlo, hhi⟩
        have h1 : (r + 1) * q_fac ≤ h' * q_fac := Nat.mul_le_mul_right q_fac hr
        have h2 : r * q_fac + q_fac = (r + 1) * q_fac := by ring
        have h3 : h' * q_fac = s := by dsimp [s]; ring
        omega
    have hdisj_r : (Finset.range h' : Set ℕ).PairwiseDisjoint
        (fun r ↦ Finset.Ico (M + r * q_fac) (M + r * q_fac + q_fac)) := by
      intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : (r₁ + 1) * q_fac ≤ r₂ * q_fac := Nat.mul_le_mul_right q_fac hlt
        have h2 : r₁ * q_fac + q_fac = (r₁ + 1) * q_fac := by ring
        omega
      · have h1 : (r₂ + 1) * q_fac ≤ r₁ * q_fac := Nat.mul_le_mul_right q_fac hlt
        have h2 : r₂ * q_fac + q_fac = (r₂ + 1) * q_fac := by ring
        omega
    rw [hsplit, Finset.sum_biUnion hdisj_r]
    have hblock_r : ∀ r : ℕ,
        ∑ m ∈ Finset.Ico (M + r * q_fac) (M + r * q_fac + q_fac), |lamPer (m : ℤ)| ≤
          (q_fac : ℝ) * B_block := fun r ↦ by
      let a₀ : ℤ := ((M + r * q_fac : ℕ) : ℤ)
      have hsum_eq : ∑ m ∈ Finset.Ico (M + r * q_fac) (M + r * q_fac + q_fac), |lamPer (m : ℤ)| =
          ∑ x ∈ Finset.Ico a₀ (a₀ + (q_fac : ℤ)), |lamPer x| := by
        refine Finset.sum_bij (fun m _ ↦ (m : ℤ))
          (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; dsimp [a₀]; omega)
          (fun _ _ _ _ h12 ↦ Int.ofNat.inj h12) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
        rw [Finset.mem_Ico] at hx
        have hx_nn : 0 ≤ x := (Nat.cast_nonneg _ : 0 ≤ a₀).trans hx.1
        have htoNat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx_nn
        exact ⟨x.toNat, Finset.mem_Ico.mpr ⟨Int.ofNat_le.mp (by rw [htoNat]; exact hx.1),
          Int.ofNat_lt.mp (by rw [htoNat]; push_cast; exact hx.2)⟩, htoNat⟩
      have hb := hblock a₀
      rw [unifAvg_ofReal, Complex.ofReal_re, show (Finset.Ico a₀ (a₀ + (q_fac : ℤ))).card = q_fac
        by simp] at hb
      rw [hsum_eq]; exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hq)).mp hb
    calc ∑ r ∈ Finset.range h',
            ∑ m ∈ Finset.Ico (M + r * q_fac) (M + r * q_fac + q_fac), |lamPer (m : ℤ)|
        ≤ ∑ _r ∈ Finset.range h', (q_fac : ℝ) * B_block := Finset.sum_le_sum fun r _ ↦ hblock_r r
      _ = (s : ℝ) * B_block := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [s]; push_cast; ring
  have h1_le : ∑ m ∈ Finset.Ico A B \ Finset.Ico (A + s) (B + s), G m ≤ (s : ℝ) * B_block :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ hG_nn _).trans
      ((Finset.sum_le_sum fun m _ ↦ hG_le m).trans (hinterval_bd A))
  have h2_le : ∑ m ∈ Finset.Ico (A + s) (B + s) \ Finset.Ico A B, G m ≤ (s : ℝ) * B_block :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ hG_nn _).trans
      ((Finset.sum_le_sum fun m _ ↦ hG_le m).trans (hinterval_bd B))
  have h1_nn : 0 ≤ ∑ m ∈ Finset.Ico A B \ Finset.Ico (A + s) (B + s), G m :=
    Finset.sum_nonneg fun _ _ ↦ hG_nn _
  have h2_nn : 0 ≤ ∑ m ∈ Finset.Ico (A + s) (B + s) \ Finset.Ico A B, G m :=
    Finset.sum_nonneg fun _ _ ↦ hG_nn _
  rw [hrew1, hrew2, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hcard_pos.le
  rw [hdiff_sum]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]; linarith)

end Papers.arxiv_2511_09365
