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

public import Papers.arxiv_2511_09365.MultiplicativeAverages

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# Sharp Lower Bound, Iterated Average Calculus, and Scale Hierarchy

This module formalizes three foundational components of Green and Sawhney (`arXiv:2511.09365v2`)
under standard Lean axioms:
- the explicit $r$-colouring of $[N]$ for $N = (3^r + 7)/2$ avoiding monochromatic pairs
  $\{x + y, xy\}$ with $x > y > 2$ from Section 1;
- algebraic, Cauchy--Schwarz, and coordinate-splitting calculus for `iterLogAvg`;
- the parameter definitions, doubly-exponential scale hierarchy, and Mertens prime-reciprocal lower
  bounds from Section 7.1.

## Main declarations

* `exists_colouring_avoiding_sum_mul`: sharp single-exponential lower-bound construction on
  $[(3^r + 7)/2]$.
* `iterLogAvg_subinterval`, `iterLogAvg_filter_Ioc`: coordinate-restriction and last-prime peeling
  identities for `iterLogAvg`.
* `paramK`, `paramT`, `paramV`, `paramN0`, `bSet0`, `scaleH`, `primeSetP`: parameters and scales of
  Section 7.1.
* `scaleThreshold`, `exp_exp_log_log_lt_paramV_pow`, `paramV_pow_lt_scaleH_one_zero`,
  `scaleH_strictMono_right`, `scaleH_lt_succ_zero`, `scaleH_sq_lt_succ`,
  `scaleH_pow_twenty_lt_succ`, `scaleH_top_pow_four_lt_succ_zero`,
  `mul_paramV_pow_mul_scaleH_lt_succ_zero`, `scaleH_zero_sq_le_floor_rpow`,
  `scaleH_top_lt_exp_log_rpow`, `double_log_scaleH_sub_ge`, `sum_primeSetP_inv_ge`,
  `primeSetP_nonempty`: scale-hierarchy and Mertens estimates.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`):
* Section 1 (line 208): `exists_colouring_avoiding_sum_mul`.
* Section 7.1: `paramK`, `paramT`, `paramV`, `paramN0`, `bSet0`, `scaleH`, `primeSetP`, and
  the scale-hierarchy theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Section 1 Sharp Lower-Bound Colouring -/

private lemma pow_three_mod_two (i : ℕ) : 3 ^ i % 2 = 1 := by
  induction i with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

private def lowerBoundBlock (i : ℕ) : ℕ := (3 ^ i + 9) / 2

private lemma two_mul_lowerBoundBlock (i : ℕ) : 2 * lowerBoundBlock i = 3 ^ i + 9 := by
  have hmod := pow_three_mod_two i; dsimp [lowerBoundBlock]; omega

private lemma lowerBoundBlock_succ (i : ℕ) :
    lowerBoundBlock (i + 1) = 3 * (lowerBoundBlock i - 3) := by
  have h1 := two_mul_lowerBoundBlock i
  have h2 := two_mul_lowerBoundBlock (i + 1)
  have h3 : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by norm_num)
  rw [pow_succ'] at h2; omega

private lemma lowerBoundBlock_strictMono : StrictMono lowerBoundBlock :=
  strictMono_nat_of_lt_succ fun i ↦ by
    have h1 := two_mul_lowerBoundBlock i
    have h2 : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by norm_num)
    have h3 := lowerBoundBlock_succ i
    omega

private lemma exists_lowerBoundBlock_interval {k n : ℕ} (h0 : lowerBoundBlock 0 ≤ n)
    (hk : n < lowerBoundBlock k) :
    ∃ i < k, lowerBoundBlock i ≤ n ∧ n < lowerBoundBlock (i + 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases hlt : n < lowerBoundBlock m
      · obtain ⟨i, hi, hlo, hhi⟩ := ih hlt; exact ⟨i, Nat.lt_succ_of_lt hi, hlo, hhi⟩
      · exact ⟨m, Nat.lt_succ_self m, Nat.le_of_not_lt hlt, hk⟩

/-- Explicit $r$-colouring of $[N]$ for $N = (3^r + 7)/2$ avoiding monochromatic $\{x + y, xy\}$
with $x > y > 2$ (Section 1, line 208). -/
theorem exists_colouring_avoiding_sum_mul (r : ℕ) (hr : 1 ≤ r) :
    let N : ℕ := (3 ^ r + 7) / 2
    ∃ c : ℕ → Fin r, ∀ x y : ℕ, 2 < y → y < x →
      x + y ∈ intervalIcc N → x * y ∈ intervalIcc N → c (x + y) ≠ c (x * y) := by
  classical
  intro N
  have h2N := two_mul_lowerBoundBlock r
  have ha_top : lowerBoundBlock r = N + 1 := by dsimp [N]; omega
  let c : ℕ → Fin r := fun n ↦
    if h : ∃ i < r, lowerBoundBlock i ≤ n ∧ n < lowerBoundBlock (i + 1) then
      ⟨h.choose, h.choose_spec.1⟩
    else ⟨0, hr⟩
  have hc_eq : ∀ {n i : ℕ}, i < r → lowerBoundBlock i ≤ n → n < lowerBoundBlock (i + 1) →
      (c n).1 = i := by
    intro n i hi hlo hhi
    dsimp only [c]; split_ifs with h
    · have hs := h.choose_spec
      have h1 := lowerBoundBlock_strictMono.lt_iff_lt.mp (hlo.trans_lt hs.2.2)
      have h2 := lowerBoundBlock_strictMono.lt_iff_lt.mp (hs.2.1.trans_lt hhi)
      dsimp only; omega
    · exact absurd ⟨i, hi, hlo, hhi⟩ h
  refine ⟨c, fun x y hy hyx hsum hmul ↦ ?_⟩
  rw [mem_intervalIcc] at hsum hmul
  have h0 : lowerBoundBlock 0 = 5 := rfl
  obtain ⟨i, hi, hi_lo, hi_hi⟩ :=
    exists_lowerBoundBlock_interval (show lowerBoundBlock 0 ≤ x + y by rw [h0]; omega)
      (show x + y < lowerBoundBlock r by rw [ha_top]; omega)
  obtain ⟨j, hj, hj_lo, hj_hi⟩ :=
    exists_lowerBoundBlock_interval
      (show lowerBoundBlock 0 ≤ x * y by rw [h0]; nlinarith)
      (show x * y < lowerBoundBlock r by rw [ha_top]; omega)
  have hprod_ge : 3 * (x + y - 3) ≤ x * y := by
    zify [show 3 ≤ x + y by omega]
    nlinarith [mul_nonneg (show 0 ≤ (x : ℤ) - 3 by omega) (show 0 ≤ (y : ℤ) - 3 by omega)]
  have hai : lowerBoundBlock (i + 1) ≤ x * y := by
    rw [lowerBoundBlock_succ]
    exact (Nat.mul_le_mul_left 3 (Nat.sub_le_sub_right hi_lo 3)).trans hprod_ge
  have hij := lowerBoundBlock_strictMono.lt_iff_lt.mp (hai.trans_lt hj_hi)
  have hci := hc_eq hi hi_lo hi_hi
  have hcj := hc_eq hj hj_lo hj_hi
  intro heq; have := congrArg Fin.val heq; omega

/-! ### 2. Iterated Logarithmic Average Calculus & Factoring -/

/-- Finite sum linearity of `logAvg`. -/
theorem logAvg_sum {ι : Type*} (U : Finset ι) (S : Finset ℕ) (f : ι → ℕ → ℂ) :
    logAvg S (fun n ↦ ∑ i ∈ U, f i n) = ∑ i ∈ U, logAvg S (f i) := by
  classical
  induction U using Finset.induction with
  | empty => simp only [Finset.sum_empty, logAvg_def, zero_div, Finset.sum_const_zero]
  | insert a U ha ih => simp_rw [Finset.sum_insert ha]; rw [logAvg_add, ih]

/-- Addition linearity of `iterLogAvg`. -/
theorem iterLogAvg_add : ∀ {m : ℕ} (mcP : Fin m → Finset ℕ) (f g : (Fin m → ℕ) → ℂ),
    iterLogAvg mcP (fun ps ↦ f ps + g ps) = iterLogAvg mcP f + iterLogAvg mcP g
  | 0, _, _, _ => rfl
  | _ + 1, mcP, f, g => by
      simp only [iterLogAvg_succ]; simp_rw [iterLogAvg_add]; exact logAvg_add _ _ _

/-- Finite sum linearity of `iterLogAvg`. -/
theorem iterLogAvg_sum {ι : Type*} (U : Finset ι) {m : ℕ} (mcP : Fin m → Finset ℕ)
    (f : ι → (Fin m → ℕ) → ℂ) :
    iterLogAvg mcP (fun ps ↦ ∑ i ∈ U, f i ps) = ∑ i ∈ U, iterLogAvg mcP (f i) := by
  classical
  induction U using Finset.induction with
  | empty =>
      induction m with
      | zero => simp only [iterLogAvg_zero, Finset.sum_empty]
      | succ k ihk =>
          rw [iterLogAvg_succ, Finset.sum_empty]
          simp_rw [ihk, Finset.sum_empty]
          simp only [logAvg_def, zero_div, Finset.sum_const_zero]
  | insert a U ha ih => simp_rw [Finset.sum_insert ha]; rw [iterLogAvg_add, ih]

/-- Scalar multiplication pulls out of `iterLogAvg`. -/
theorem iterLogAvg_const_mul : ∀ {m : ℕ} (mcP : Fin m → Finset ℕ) (c : ℂ)
    (f : (Fin m → ℕ) → ℂ), iterLogAvg mcP (fun ps ↦ c * f ps) = c * iterLogAvg mcP f
  | 0, _, _, _ => rfl
  | _ + 1, mcP, c, f => by
      simp only [iterLogAvg_succ]; simp_rw [iterLogAvg_const_mul]; exact logAvg_const_mul _ _ _

/-- Constant functions have `iterLogAvg` equal to the constant on nonempty positive finsets. -/
theorem iterLogAvg_const : ∀ {m : ℕ} {mcP : Fin m → Finset ℕ}
    (_ : ∀ u, (mcP u).Nonempty) (_ : ∀ u, ∀ p ∈ mcP u, 1 ≤ p) (c : ℂ),
    iterLogAvg mcP (fun _ ↦ c) = c
  | 0, _, _, _, _ => rfl
  | _ + 1, mcP, hne, hpos, c => by
      rw [iterLogAvg_succ]
      simp_rw [iterLogAvg_const (fun u ↦ hne u.succ) (fun u ↦ hpos u.succ) c]
      exact logAvg_const (hne 0) (hpos 0) c

/-- Congruence of `iterLogAvg` for functions agreeing on `mcP`. -/
theorem iterLogAvg_congr : ∀ {m : ℕ} {mcP : Fin m → Finset ℕ} {f g : (Fin m → ℕ) → ℂ}
    (_ : ∀ ps, (∀ u, ps u ∈ mcP u) → f ps = g ps), iterLogAvg mcP f = iterLogAvg mcP g
  | 0, _, _, _, hfg => hfg Fin.elim0 fun u ↦ Fin.elim0 u
  | _ + 1, mcP, f, g, hfg => by
      rw [iterLogAvg_succ, iterLogAvg_succ, logAvg_def, logAvg_def]
      refine congrArg (· / _) (Finset.sum_congr rfl fun p hp ↦ congrArg (· / _) ?_)
      exact iterLogAvg_congr fun ps hps ↦
        hfg (Fin.cons p ps) (Fin.cases (by simpa using hp) (fun v ↦ by simpa using hps v))

/-- Interchange of `iterLogAvg` and `logAvg`. -/
theorem iterLogAvg_logAvg_comm : ∀ {m : ℕ} (mcP : Fin m → Finset ℕ) (S : Finset ℕ)
    (f : (Fin m → ℕ) → ℕ → ℂ),
    iterLogAvg mcP (fun ps ↦ logAvg S (fun n ↦ f ps n)) =
      logAvg S (fun n ↦ iterLogAvg mcP (fun ps ↦ f ps n))
  | 0, _, _, _ => rfl
  | _ + 1, mcP, S, f => by
      simp only [iterLogAvg_succ]
      simp_rw [iterLogAvg_logAvg_comm (fun i ↦ mcP i.succ) S]
      exact logAvg_comm (mcP 0) S _

/-- Imaginary part of `iterLogAvg` of a real-valued function vanishes. -/
theorem iterLogAvg_ofReal_im : ∀ {m : ℕ} (mcP : Fin m → Finset ℕ) (f : (Fin m → ℕ) → ℝ),
    (iterLogAvg mcP (fun ps ↦ (f ps : ℂ))).im = 0
  | 0, _, f => Complex.ofReal_im (f Fin.elim0)
  | _ + 1, mcP, f => by
      rw [iterLogAvg_succ]
      have hreal : (fun p : ℕ ↦
          iterLogAvg (fun i ↦ mcP i.succ) (fun ps ↦ ((f (Fin.cons p ps) : ℝ) : ℂ))) =
          fun p : ℕ ↦ (((iterLogAvg (fun i ↦ mcP i.succ)
            (fun ps ↦ (f (Fin.cons p ps) : ℂ))).re : ℝ) : ℂ) := by
        ext p
        exact Complex.ext rfl (iterLogAvg_ofReal_im (fun i ↦ mcP i.succ) fun ps ↦ f (Fin.cons p ps))
      rw [hreal, logAvg_ofReal, Complex.ofReal_im]

/-- Non-negativity of the real part of `iterLogAvg` on non-negative real-valued functions. -/
theorem iterLogAvg_ofReal_re_nonneg : ∀ {m : ℕ} (mcP : Fin m → Finset ℕ)
    (f : (Fin m → ℕ) → ℝ) (_ : ∀ ps, (∀ u, ps u ∈ mcP u) → 0 ≤ f ps),
    0 ≤ (iterLogAvg mcP (fun ps ↦ (f ps : ℂ))).re
  | 0, _, f, hf => by
      rw [iterLogAvg_zero, Complex.ofReal_re]; exact hf Fin.elim0 fun u ↦ Fin.elim0 u
  | _ + 1, mcP, f, hf => by
      rw [iterLogAvg_succ]
      have hreal : (fun p : ℕ ↦
          iterLogAvg (fun i ↦ mcP i.succ) (fun ps ↦ ((f (Fin.cons p ps) : ℝ) : ℂ))) =
          fun p : ℕ ↦ (((iterLogAvg (fun i ↦ mcP i.succ)
            (fun ps ↦ (f (Fin.cons p ps) : ℂ))).re : ℝ) : ℂ) := by
        ext p
        exact Complex.ext rfl (iterLogAvg_ofReal_im (fun i ↦ mcP i.succ) fun ps ↦ f (Fin.cons p ps))
      rw [hreal]
      refine logAvg_ofReal_re_nonneg (mcP 0) _ fun p hp ↦
        iterLogAvg_ofReal_re_nonneg (fun i ↦ mcP i.succ) _ fun ps hps ↦
          hf (Fin.cons p ps) (Fin.cases (by simpa using hp) (fun v ↦ by simpa using hps v))

private lemma sq_re_logAvg_ofReal_le {S : Finset ℕ} (hSne : S.Nonempty)
    (hSpos : ∀ n ∈ S, 1 ≤ n) (g : ℕ → ℝ) :
    ((logAvg S (fun n ↦ (g n : ℂ))).re) ^ 2 ≤
      (logAvg S (fun n ↦ (((g n) ^ 2 : ℝ) : ℂ))).re := by
  have hcs := norm_logAvg_mul_sq_le S hSpos (fun n ↦ (g n : ℂ)) (fun _ ↦ 1)
  have hc1 : (logAvg S (fun _ ↦ ((‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ))).re = 1 := by
    simp only [norm_one, one_pow, Complex.ofReal_one]
    rw [logAvg_const hSne hSpos 1, Complex.one_re]
  have hmul : (fun n : ℕ ↦ (g n : ℂ) * 1) = fun n ↦ (g n : ℂ) := funext fun _ ↦ mul_one _
  have hsq : (fun n : ℕ ↦ ((‖(g n : ℂ)‖ ^ 2 : ℝ) : ℂ)) = fun n ↦ (((g n) ^ 2 : ℝ) : ℂ) := by
    ext n; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hmul, hc1, mul_one, hsq] at hcs
  have hle : ((logAvg S (fun n ↦ (g n : ℂ))).re) ^ 2 ≤ ‖logAvg S (fun n ↦ (g n : ℂ))‖ ^ 2 := by
    rw [← sq_abs ((logAvg S (fun n ↦ (g n : ℂ))).re)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  exact hle.trans hcs

private lemma logAvg_ofReal_im_zero {S : Finset ℕ} (f : ℕ → ℝ) :
    (logAvg S (fun n ↦ (f n : ℂ))).im = 0 := by
  rw [logAvg_ofReal, Complex.ofReal_im]

/-- Cauchy--Schwarz second-moment lower bound for `iterLogAvg` composed with `logAvg`. -/
theorem sq_re_iterLogAvg_logAvg_le : ∀ {m : ℕ} {mcP : Fin m → Finset ℕ} {S : Finset ℕ}
    (_ : ∀ u, (mcP u).Nonempty) (_ : ∀ u, ∀ p ∈ mcP u, 1 ≤ p)
    (_ : S.Nonempty) (_ : ∀ n ∈ S, 1 ≤ n) (G : (Fin m → ℕ) → ℕ → ℝ),
    ((iterLogAvg mcP (fun ps ↦ logAvg S (fun n ↦ (G ps n : ℂ)))).re) ^ 2 ≤
      (iterLogAvg mcP (fun ps ↦ logAvg S (fun n ↦ (((G ps n) ^ 2 : ℝ) : ℂ)))).re
  | 0, _, S, _, _, hSne, hSpos, G => by
      simp only [iterLogAvg_zero]; exact sq_re_logAvg_ofReal_le hSne hSpos (G Fin.elim0)
  | _ + 1, mcP, S, hne, hpos, hSne, hSpos, G => by
      simp only [iterLogAvg_succ]
      let A : ℕ → ℝ := fun p ↦ (iterLogAvg (fun i ↦ mcP i.succ)
        (fun ps ↦ logAvg S (fun n ↦ (G (Fin.cons p ps) n : ℂ)))).re
      let B : ℕ → ℝ := fun p ↦ (iterLogAvg (fun i ↦ mcP i.succ)
        (fun ps ↦ logAvg S (fun n ↦ (((G (Fin.cons p ps) n) ^ 2 : ℝ) : ℂ)))).re
      have hA_eq : (fun p : ℕ ↦ iterLogAvg (fun i ↦ mcP i.succ)
          (fun ps ↦ logAvg S (fun n ↦ (G (Fin.cons p ps) n : ℂ)))) = fun p ↦ (A p : ℂ) := by
        ext p
        have hrew : (fun ps ↦ logAvg S (fun n ↦ (G (Fin.cons p ps) n : ℂ))) =
            fun ps ↦ (((logAvg S (fun n ↦ (G (Fin.cons p ps) n : ℂ))).re : ℝ) : ℂ) := by
          ext ps; exact Complex.ext rfl (logAvg_ofReal_im_zero _)
        exact Complex.ext rfl (by rw [hrew]; exact iterLogAvg_ofReal_im _ _)
      have hB_eq : (fun p : ℕ ↦ iterLogAvg (fun i ↦ mcP i.succ)
          (fun ps ↦ logAvg S (fun n ↦ (((G (Fin.cons p ps) n) ^ 2 : ℝ) : ℂ)))) =
          fun p ↦ (B p : ℂ) := by
        ext p
        have hrew : (fun ps ↦ logAvg S (fun n ↦ (((G (Fin.cons p ps) n) ^ 2 : ℝ) : ℂ))) =
            fun ps ↦ (((logAvg S (fun n ↦ (((G (Fin.cons p ps) n) ^ 2 : ℝ) : ℂ))).re : ℝ) : ℂ) := by
          ext ps; exact Complex.ext rfl (logAvg_ofReal_im_zero _)
        exact Complex.ext rfl (by rw [hrew]; exact iterLogAvg_ofReal_im _ _)
      rw [hA_eq, hB_eq]
      have hstep1 := sq_re_logAvg_ofReal_le (hne 0) (hpos 0) A
      have hdiff : (logAvg (mcP 0) (fun p ↦ (B p : ℂ))).re -
          (logAvg (mcP 0) (fun p ↦ (((A p) ^ 2 : ℝ) : ℂ))).re =
          (logAvg (mcP 0) (fun p ↦ ((B p - (A p) ^ 2 : ℝ) : ℂ))).re := by
        rw [← Complex.sub_re, ← logAvg_sub]; congr 2; ext p; push_cast; rfl
      have hnn : 0 ≤ (logAvg (mcP 0) (fun p ↦ ((B p - (A p) ^ 2 : ℝ) : ℂ))).re :=
        logAvg_ofReal_re_nonneg (mcP 0) _ fun p _ ↦ sub_nonneg.mpr
          (sq_re_iterLogAvg_logAvg_le (fun u ↦ hne u.succ) (fun u ↦ hpos u.succ)
            hSne hSpos (fun ps n ↦ G (Fin.cons p ps) n))
      linarith

private lemma iterLogAvg_cast {m n : ℕ} (h : m = n) (mcP : Fin m → Finset ℕ)
    (f : (Fin m → ℕ) → ℂ) :
    iterLogAvg mcP f =
      iterLogAvg (fun v : Fin n ↦ mcP ⟨v.1, h ▸ v.2⟩)
        (fun ps ↦ f (fun v : Fin m ↦ ps ⟨v.1, h.symm ▸ v.2⟩)) := by
  subst h; rfl

/-- Splitting `iterLogAvg` over `Fin K` into the first `d` coordinates and remaining `K - d`
coordinates (`d ≤ K`). -/
theorem iterLogAvg_take_drop : ∀ {K d : ℕ} (hd : d ≤ K) (mcP : Fin K → Finset ℕ)
    (F : (Fin K → ℕ) → ℂ),
    iterLogAvg mcP F =
      iterLogAvg (fun u : Fin d ↦ mcP ⟨u.1, by omega⟩) (fun ps₁ ↦
        iterLogAvg (fun v : Fin (K - d) ↦ mcP ⟨d + v.1, by omega⟩) (fun ps₂ ↦
          F (fun w : Fin K ↦ if hw : w.1 < d then ps₁ ⟨w.1, hw⟩ else ps₂ ⟨w.1 - d, by omega⟩)))
  | K, 0, _, mcP, F => by
      rw [iterLogAvg_zero]
      have hmcP : (fun v : Fin (K - 0) ↦ mcP ⟨0 + v.1, by omega⟩) = mcP := by
        ext v : 1; congr 1; ext; simp
      rw [hmcP]
      exact iterLogAvg_congr fun ps _ ↦ congrArg F (funext fun w ↦ by simp)
  | 0, _ + 1, hd, _, _ => by omega
  | K + 1, d + 1, hd, mcP, F => by
      rw [iterLogAvg_succ, iterLogAvg_succ]
      congr 1; ext p₀
      rw [iterLogAvg_take_drop (by omega : d ≤ K) (fun i : Fin K ↦ mcP i.succ)
        (fun ps ↦ F (Fin.cons p₀ ps))]
      congr 1; ext ps₁
      have hmcP : (fun v : Fin (K - d) ↦ mcP (⟨d + v.1, by omega⟩ : Fin K).succ) =
          fun v : Fin (K - d) ↦ mcP ⟨d + 1 + v.1, by omega⟩ := by
        ext v : 1; congr 2; ext; simp [Nat.add_right_comm]
      rw [hmcP]
      conv_rhs => rw [iterLogAvg_cast (Nat.succ_sub_succ_eq_sub K d)]
      refine iterLogAvg_congr fun ps₂ _ ↦ ?_
      congr 1; ext w
      refine Fin.cases (by simp) (fun w' ↦ ?_) w
      simp only [Fin.val_succ, Fin.cons_succ]
      by_cases hw' : w'.1 < d
      · have hw1 : w'.1 + 1 < d + 1 := by omega
        simp only [hw', hw1, ↓reduceDIte]
        exact (Fin.cons_succ (α := fun _ ↦ ℕ) p₀ ps₁ ⟨w'.1, hw'⟩).symm
      · have hw1 : ¬ (w'.1 + 1 < d + 1) := by omega
        simp only [hw', hw1, ↓reduceDIte]; congr 1; ext; simp only; omega

/-- Fubini interchange for two `iterLogAvg` blocks. -/
theorem iterLogAvg_comm : ∀ {m₁ m₂ : ℕ} (mcP₁ : Fin m₁ → Finset ℕ) (mcP₂ : Fin m₂ → Finset ℕ)
    (F : (Fin m₁ → ℕ) → (Fin m₂ → ℕ) → ℂ),
    iterLogAvg mcP₁ (fun ps₁ ↦ iterLogAvg mcP₂ (fun ps₂ ↦ F ps₁ ps₂)) =
      iterLogAvg mcP₂ (fun ps₂ ↦ iterLogAvg mcP₁ (fun ps₁ ↦ F ps₁ ps₂))
  | 0, _, _, _, _ => rfl
  | _ + 1, m₂, mcP₁, mcP₂, F => by
      simp only [iterLogAvg_succ]
      simp_rw [iterLogAvg_comm (fun i ↦ mcP₁ i.succ) mcP₂]
      exact (iterLogAvg_logAvg_comm mcP₂ (mcP₁ 0) _).symm

/-- Peeling the last coordinate `Fin.last k` from `iterLogAvg` on `Fin (k + 1)`. -/
theorem iterLogAvg_snoc : ∀ {k : ℕ} (mcQ : Fin (k + 1) → Finset ℕ)
    (H : ℕ → (Fin k → ℕ) → ℂ),
    iterLogAvg mcQ (fun qs ↦ H (qs (Fin.last k)) (fun ℓ : Fin k ↦ qs ℓ.castSucc)) =
      logAvg (mcQ (Fin.last k)) (fun p ↦
        iterLogAvg (fun ℓ : Fin k ↦ mcQ ℓ.castSucc) (fun qs' ↦ H p qs'))
  | 0, mcQ, H => by
      rw [iterLogAvg_succ]; simp only [iterLogAvg_zero, Fin.last_zero, Fin.cons_zero]
      congr 1; ext p; congr 1; ext x; exact Fin.elim0 x
  | k + 1, mcQ, H => by
      rw [iterLogAvg_succ]
      have hstep : (fun p₀ : ℕ ↦ iterLogAvg (fun i : Fin (k + 1) ↦ mcQ i.succ) (fun ps ↦
          H (Fin.cons (α := fun _ ↦ ℕ) p₀ ps (Fin.last (k + 1)))
            (fun ℓ : Fin (k + 1) ↦ Fin.cons (α := fun _ ↦ ℕ) p₀ ps ℓ.castSucc))) =
          fun p₀ : ℕ ↦ logAvg (mcQ (Fin.last (k + 1))) (fun p ↦
            iterLogAvg (fun ℓ : Fin k ↦ mcQ ℓ.castSucc.succ)
              (fun qs' ↦ H p (Fin.cons p₀ qs'))) := by
        ext p₀
        have hlast : ∀ ps : Fin (k + 1) → ℕ,
            Fin.cons (α := fun _ ↦ ℕ) p₀ ps (Fin.last (k + 1)) = ps (Fin.last k) :=
          fun ps ↦ by rw [← Fin.succ_last k, Fin.cons_succ]
        have hcast : ∀ ps : Fin (k + 1) → ℕ,
            (fun ℓ : Fin (k + 1) ↦ Fin.cons (α := fun _ ↦ ℕ) p₀ ps ℓ.castSucc) =
              Fin.cons p₀ (fun ℓ : Fin k ↦ ps ℓ.castSucc) := fun ps ↦ by
          ext ℓ; refine Fin.cases (by simp) (fun m ↦ ?_) ℓ
          rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
        simp_rw [hlast, hcast]
        exact iterLogAvg_snoc (fun i : Fin (k + 1) ↦ mcQ i.succ) (fun p qs' ↦ H p (Fin.cons p₀ qs'))
      rw [hstep, logAvg_comm]; rfl

/-- Restricting `iterLogAvg` over `Fin K` when the integrand depends only on a contiguous block of
`d` coordinates starting at `a` (`a + d ≤ K`). -/
theorem iterLogAvg_subinterval {K a d : ℕ} (had : a + d ≤ K) {mcP : Fin K → Finset ℕ}
    (hne : ∀ u, (mcP u).Nonempty) (hpos : ∀ u, ∀ p ∈ mcP u, 1 ≤ p)
    (G : (Fin d → ℕ) → ℂ) :
    iterLogAvg mcP (fun ps ↦ G (fun v : Fin d ↦ ps ⟨a + v.1, by omega⟩)) =
      iterLogAvg (fun v : Fin d ↦ mcP ⟨a + v.1, by omega⟩) G := by
  rw [iterLogAvg_take_drop (by omega : a ≤ K)]
  have hinner : ∀ ps₁ : Fin a → ℕ,
      iterLogAvg (fun v : Fin (K - a) ↦ mcP ⟨a + v.1, by omega⟩) (fun ps₂ ↦ G (fun v : Fin d ↦
        if hw : a + v.1 < a then ps₁ ⟨a + v.1, hw⟩ else ps₂ ⟨a + v.1 - a, by omega⟩)) =
      iterLogAvg (fun v : Fin d ↦ mcP ⟨a + v.1, by omega⟩) G := by
    intro ps₁; rw [iterLogAvg_take_drop (by omega : d ≤ K - a)]; congr 1; ext qs₁
    have hconst : (fun qs₂ : Fin (K - a - d) → ℕ ↦ G (fun v : Fin d ↦
        if hw : a + v.1 < a then ps₁ ⟨a + v.1, hw⟩
        else if hw2 : a + v.1 - a < d then qs₁ ⟨a + v.1 - a, hw2⟩
        else qs₂ ⟨a + v.1 - a - d, by omega⟩)) = fun _ ↦ G qs₁ := by
      ext qs₂; congr 1; ext v
      have h1 : ¬ (a + v.1 < a) := by omega
      have h2 : a + v.1 - a < d := by omega
      simp only [h1, h2, ↓reduceDIte]; congr 1; ext; simp only; omega
    rw [hconst]
    exact iterLogAvg_const (fun w ↦ hne ⟨a + (d + w.1), by omega⟩)
      (fun w ↦ hpos ⟨a + (d + w.1), by omega⟩) (G qs₁)
  simp_rw [hinner]
  exact iterLogAvg_const (fun u ↦ hne ⟨u.1, by omega⟩) (fun u ↦ hpos ⟨u.1, by omega⟩) _

/-- Splitting the product of `ps u` over `u.1 + 1 ∈ (j', j]` into the last factor `ps ⟨j - 1, _⟩`
times the almost-prime product over `Fin (j - j' - 1)`. -/
theorem prod_filter_Ioc_eq_mul_prod {K j' j : ℕ} (hj' : j' + 2 ≤ j) (hjK : j ≤ K)
    (ps : Fin K → ℕ) :
    (∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j),
        (ps u : ℤ)) =
      (ps ⟨j - 1, by omega⟩ : ℤ) *
        ((∏ ℓ : Fin (j - j' - 1), ps ⟨j' + ℓ.1, by omega⟩ : ℕ) : ℤ) := by
  let S := (Finset.univ : Finset (Fin K)).filter (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j)
  let u_last : Fin K := ⟨j - 1, by omega⟩
  have hmem : u_last ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, u_last]; omega
  rw [← Finset.mul_prod_erase S _ hmem]; congr 1; rw [Nat.cast_prod]
  refine (Finset.prod_bij (fun (ℓ : Fin (j - j' - 1)) _ ↦ (⟨j' + ℓ.1, by omega⟩ : Fin K))
    (fun ℓ _ ↦ by simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and,
      u_last, ne_eq, Fin.ext_iff]; omega)
    (fun ℓ₁ _ ℓ₂ _ h12 ↦ Fin.ext (by have := congrArg Fin.val h12; dsimp at this; omega))
    (fun u hu ↦ by
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and, u_last,
        ne_eq, Fin.ext_iff] at hu
      exact ⟨⟨u.1 - j', by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ ↦ rfl)).symm

/-- Factoring `iterLogAvg` over `Fin K` when the integrand depends only on the prime product over
`u.1 + 1 ∈ (j', j]`, peeling off `mcP ⟨j - 1, _⟩` and the sub-family over `(j', j - 1]`. -/
theorem iterLogAvg_filter_Ioc {K j' j : ℕ} (hj' : j' + 2 ≤ j) (hjK : j ≤ K)
    {mcP : Fin K → Finset ℕ} (hne : ∀ u, (mcP u).Nonempty) (hpos : ∀ u, ∀ p ∈ mcP u, 1 ≤ p)
    (Φ : ℤ → ℂ) :
    iterLogAvg mcP (fun ps ↦
        Φ (∏ u ∈ (Finset.univ : Finset (Fin K)).filter (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j),
            (ps u : ℤ))) =
      logAvg (mcP ⟨j - 1, by omega⟩) (fun p ↦
        iterLogAvg (fun ℓ : Fin (j - j' - 1) ↦ mcP ⟨j' + ℓ.1, by omega⟩) (fun qs ↦
          Φ ((p : ℤ) * ((∏ ℓ : Fin (j - j' - 1), qs ℓ : ℕ) : ℤ)))) := by
  simp_rw [prod_filter_Ioc_eq_mul_prod hj' hjK]
  let k : ℕ := j - j' - 1
  let G : (Fin (k + 1) → ℕ) → ℂ := fun ws ↦
    Φ ((ws (Fin.last k) : ℤ) * ((∏ ℓ : Fin k, ws ℓ.castSucc : ℕ) : ℤ))
  have hrew : (fun ps : Fin K → ℕ ↦
      Φ ((ps ⟨j - 1, by omega⟩ : ℤ) * ((∏ ℓ : Fin k, ps ⟨j' + ℓ.1, by omega⟩ : ℕ) : ℤ))) =
      fun ps : Fin K → ℕ ↦ G (fun v : Fin (k + 1) ↦ ps ⟨j' + v.1, by omega⟩) := by
    ext ps; dsimp only [G]; congr 4; ext; simp only [Fin.val_last, k]; omega
  rw [hrew, iterLogAvg_subinterval (by omega : j' + (k + 1) ≤ K) hne hpos G]
  dsimp only [G]
  rw [iterLogAvg_snoc (fun v : Fin (k + 1) ↦ mcP ⟨j' + v.1, by omega⟩)
    (fun p qs ↦ Φ ((p : ℤ) * ((∏ ℓ : Fin k, qs ℓ : ℕ) : ℤ)))]
  have hlast : (⟨j' + (Fin.last k).1, by omega⟩ : Fin K) = ⟨j - 1, by omega⟩ := by
    ext; simp only [Fin.val_last, k]; omega
  rw [hlast]; rfl

/-! ### 3. Section 7.1 Parameters, Scales, and Divisibility -/

/-- Scale parameter $K = C_0 r^8$. -/
def paramK (C₀ r : ℕ) : ℕ := C₀ * r ^ 8

/-- Definitional equality for `paramK`. -/
theorem paramK_def (C₀ r : ℕ) : paramK C₀ r = C₀ * r ^ 8 := by rfl

/-- Scale count $t = K^2$. -/
def paramT (C₀ r : ℕ) : ℕ := (paramK C₀ r) ^ 2

/-- Definitional equality for `paramT`. -/
theorem paramT_def (C₀ r : ℕ) : paramT C₀ r = (paramK C₀ r) ^ 2 := by rfl

/-- Highly divisible base $V = (\lceil r^{41/10} \rceil^{C_{\mathrm{inv}}})!$. -/
noncomputable def paramV (C_inv r : ℕ) : ℕ :=
  (⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊ ^ C_inv).factorial

/-- Definitional equality for `paramV`. -/
theorem paramV_def (C_inv r : ℕ) :
    paramV C_inv r = (⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊ ^ C_inv).factorial := by rfl

/-- Baseline interval threshold $N_0(r) = \lceil \exp(\exp(r^{50})) \rceil$. -/
noncomputable def paramN0 (r : ℕ) : ℕ :=
  ⌈Real.exp (Real.exp ((r : ℝ) ^ 50))⌉₊

/-- Definitional equality for `paramN0`. -/
theorem paramN0_def (r : ℕ) :
    paramN0 r = ⌈Real.exp (Real.exp ((r : ℝ) ^ 50))⌉₊ := by rfl

/-- Any integer $N \ge \exp(\exp(r^{50}))$ satisfies `paramN0 r ≤ N`. -/
theorem paramN0_le_of_exp_exp_le {r N : ℕ}
    (hN : Real.exp (Real.exp ((r : ℝ) ^ 50)) ≤ (N : ℝ)) : paramN0 r ≤ N := by
  rw [paramN0_def]; exact Nat.ceil_le.mpr hN

/-- Inclusion `[paramN0 r] ⊆ [N]` whenever $\exp(\exp(r^{50})) \le N$. -/
theorem intervalIcc_paramN0_subset {r N : ℕ}
    (hN : Real.exp (Real.exp ((r : ℝ) ^ 50)) ≤ (N : ℝ)) :
    intervalIcc (paramN0 r) ⊆ intervalIcc N := by
  rw [intervalIcc_def, intervalIcc_def]
  exact Finset.Icc_subset_Icc_right (paramN0_le_of_exp_exp_le hN)

/-- Set of candidate highly divisible multipliers $B_0 = \{V^{4^i} : i \in [t]\}$. -/
noncomputable def bSet0 (C_inv C₀ r : ℕ) : Finset ℕ :=
  (intervalIcc (paramT C₀ r)).image (fun i ↦ (paramV C_inv r) ^ (4 ^ i))

/-- Definitional equality for `bSet0`. -/
theorem bSet0_def (C_inv C₀ r : ℕ) :
    bSet0 C_inv C₀ r =
      (intervalIcc (paramT C₀ r)).image (fun i ↦ (paramV C_inv r) ^ (4 ^ i)) := by rfl

/-- Doubly-indexed scale sequence
$H_{i,j} = \lfloor \exp(\exp(r^{25}(4 K i + j))) \rfloor$. -/
noncomputable def scaleH (C₀ r i j : ℕ) : ℕ :=
  ⌊Real.exp (Real.exp ((r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + (j : ℝ))))⌋₊

/-- Definitional equality for `scaleH`. -/
theorem scaleH_def (C₀ r i j : ℕ) :
    scaleH C₀ r i j =
      ⌊Real.exp (Real.exp ((r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + (j : ℝ))))⌋₊ := by rfl

/-- Prime set $\mathcal{P}_{i,j} = \{p \text{ prime} : H_{i, 2j-1} \le p \le H_{i, 2j}\}$
(Section 7.1, line 849). -/
noncomputable def primeSetP (C₀ r i j : ℕ) : Finset ℕ :=
  (Finset.Icc (scaleH C₀ r i (2 * j - 1)) (scaleH C₀ r i (2 * j))).filter Nat.Prime

/-- Definitional equality for `primeSetP`. -/
theorem primeSetP_def (C₀ r i j : ℕ) :
    primeSetP C₀ r i j =
      (Finset.Icc (scaleH C₀ r i (2 * j - 1)) (scaleH C₀ r i (2 * j))).filter Nat.Prime := by rfl

/-- Membership characterization for `primeSetP`. -/
@[simp]
theorem mem_primeSetP {C₀ r i j p : ℕ} :
    p ∈ primeSetP C₀ r i j ↔
      (scaleH C₀ r i (2 * j - 1) ≤ p ∧ p ≤ scaleH C₀ r i (2 * j)) ∧ p.Prime := by
  rw [primeSetP_def, Finset.mem_filter, Finset.mem_Icc]

/-- `paramV` is always positive. -/
theorem paramV_pos (C_inv r : ℕ) : 1 ≤ paramV C_inv r := by
  rw [paramV_def]; exact Nat.factorial_pos _

/-- Lower bound `r ^ 4 ≤ ⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊` for `r ≥ 1`. -/
theorem pow_four_le_ceil_rpow {r : ℕ} (hr : 1 ≤ r) :
    r ^ 4 ≤ ⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊ := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpow : ((r ^ 4 : ℕ) : ℝ) ≤ (r : ℝ) ^ (41 / 10 : ℝ) :=
    (show ((r ^ 4 : ℕ) : ℝ) = (r : ℝ) ^ (4 : ℝ) by norm_num).trans_le
      (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num))
  exact Nat.cast_le.mp (hpow.trans (Nat.le_ceil _))

/-- Upper bound `⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊ ≤ r ^ 5` for `r ≥ 1`. -/
theorem ceil_rpow_le_pow_five {r : ℕ} (hr : 1 ≤ r) :
    ⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊ ≤ r ^ 5 := by
  rw [Nat.ceil_le]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  calc (r : ℝ) ^ (41 / 10 : ℝ) ≤ (r : ℝ) ^ (5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    _ = ((r ^ 5 : ℕ) : ℝ) := by norm_num

/-- For `C_inv ≥ 1` and `r ≥ 2`, `4 ≤ paramV C_inv r`. -/
theorem four_le_paramV {C_inv r : ℕ} (hC : 1 ≤ C_inv) (hr : 2 ≤ r) :
    4 ≤ paramV C_inv r := by
  rw [paramV_def]
  have hbase : 16 ≤ ⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊ :=
    (show 16 ≤ r ^ 4 from (by norm_num : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_left hr 4).trans
      (pow_four_le_ceil_rpow (by omega))
  have hpow : 16 ≤ ⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊ ^ C_inv :=
    (show 16 ≤ 16 ^ C_inv from Nat.le_self_pow (by omega) 16).trans
      (Nat.pow_le_pow_left hbase C_inv)
  exact (by norm_num : 4 ≤ 16).trans (hpow.trans (Nat.self_le_factorial _))

/-- Cardinality of `bSet0` equals `paramT C₀ r` when `C_inv ≥ 1` and `r ≥ 2`. -/
theorem card_bSet0 {C_inv C₀ r : ℕ} (hC : 1 ≤ C_inv) (hr : 2 ≤ r) :
    (bSet0 C_inv C₀ r).card = paramT C₀ r := by
  rw [bSet0_def, Finset.card_image_of_injective, card_intervalIcc]
  have hV : 1 < paramV C_inv r := by have := four_le_paramV hC hr; omega
  exact fun i₁ i₂ heq ↦
    Nat.pow_right_injective (by norm_num : 1 < 4) (Nat.pow_right_injective hV heq)

/-- Quartic divisibility `(V ^ (4 ^ m₁)) ^ 4 ∣ V ^ (4 ^ m₂)` for `m₁ < m₂`. -/
theorem pow_four_pow_four_dvd {V m₁ m₂ : ℕ} (hm : m₁ < m₂) :
    (V ^ (4 ^ m₁)) ^ 4 ∣ V ^ (4 ^ m₂) := by
  rw [← pow_mul, mul_comm]
  exact pow_dvd_pow V ((pow_succ' 4 m₁) ▸ Nat.pow_le_pow_right (by norm_num) hm)

/-- Divisibility `(V ^ (4 ^ m₁)) ^ 2 * V ∣ V ^ (4 ^ m₂)` for `m₁ < m₂`. -/
theorem sq_mul_dvd_pow_four_pow {V m₁ m₂ : ℕ} (hm : m₁ < m₂) :
    (V ^ (4 ^ m₁)) ^ 2 * V ∣ V ^ (4 ^ m₂) := by
  have h4 : 4 * 4 ^ m₁ ≤ 4 ^ m₂ := (pow_succ' 4 m₁) ▸ Nat.pow_le_pow_right (by norm_num) hm
  have h1 : 1 ≤ 4 ^ m₁ := Nat.one_le_pow m₁ 4 (by norm_num)
  calc (V ^ (4 ^ m₁)) ^ 2 * V = V ^ (4 ^ m₁ * 2 + 1) := by rw [← pow_mul, pow_succ]
    _ ∣ V ^ (4 ^ m₂) := pow_dvd_pow V (by omega)

/-! ### 4. Scale Hierarchy and Mertens Lower Bound -/

/-- Explicit threshold above which all scale-hierarchy inequalities `\label{h-heir}` and Mertens
estimates of Section 7.1 hold simultaneously. -/
def scaleThreshold (C_inv C₀ : ℕ) : ℕ :=
  max 100 (max ((64 * C₀) ^ 6) (100 * C_inv))

/-- Definitional equality for `scaleThreshold`. -/
theorem scaleThreshold_def (C_inv C₀ : ℕ) :
    scaleThreshold C_inv C₀ = max 100 (max ((64 * C₀) ^ 6) (100 * C_inv)) := by rfl

/-- `scaleThreshold` is always at least `100`. -/
theorem hundred_le_scaleThreshold (C_inv C₀ : ℕ) : 100 ≤ scaleThreshold C_inv C₀ := by
  rw [scaleThreshold_def]; exact le_max_left _ _

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
private lemma exp_one_lt_three : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]

private lemma four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [two_lt_exp_one, h2]

private lemma exp_sub_one_lt_floor_exp {E : ℝ} (hE : 2 ≤ E) :
    Real.exp (E - 1) < (⌊Real.exp E⌋₊ : ℝ) := by
  have hexp1 : 2 < Real.exp (E - 1) :=
    two_lt_exp_one.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hdiff : Real.exp E - Real.exp (E - 1) = Real.exp (E - 1) * (Real.exp 1 - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, sub_add_cancel]
  have hgt1 : 1 < Real.exp E - Real.exp (E - 1) := by nlinarith [two_lt_exp_one, hexp1, hdiff]
  linarith [Nat.lt_floor_add_one (Real.exp E)]

private lemma floor_exp_exp_pow_lt {x y : ℝ} {m : ℕ} (hx : 0 ≤ x) (hy : 1 ≤ y)
    (hm : (m + 1 : ℝ) < Real.exp (y - x)) :
    (⌊Real.exp (Real.exp x)⌋₊) ^ m < ⌊Real.exp (Real.exp y)⌋₊ := by
  refine Nat.cast_lt (α := ℝ).mp ?_
  have hpow_le : ((⌊Real.exp (Real.exp x)⌋₊ : ℝ)) ^ m ≤ Real.exp ((m : ℝ) * Real.exp x) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) m).trans_eq
      (Real.exp_nat_mul _ _).symm
  have hexp_x : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hprod : ((m : ℝ) + 1) * Real.exp x < Real.exp y := by
    calc ((m : ℝ) + 1) * Real.exp x < Real.exp (y - x) * Real.exp x :=
          mul_lt_mul_of_pos_right hm (Real.exp_pos x)
      _ = Real.exp y := by rw [← Real.exp_add, sub_add_cancel]
  have hEy : 2 ≤ Real.exp y := two_lt_exp_one.le.trans (Real.exp_le_exp.mpr hy)
  push_cast
  exact (hpow_le.trans_lt (Real.exp_lt_exp.mpr (by nlinarith))).trans (exp_sub_one_lt_floor_exp hEy)

private lemma log_log_floor_exp_exp_bounds {x : ℝ} (hx : 3 ≤ x) :
    x - 1 / 4 < Real.log (Real.log (⌊Real.exp (Real.exp x)⌋₊ : ℝ)) ∧
      Real.log (Real.log (⌊Real.exp (Real.exp x)⌋₊ : ℝ)) ≤ x := by
  set H : ℕ := ⌊Real.exp (Real.exp x)⌋₊
  have hexp2 : 4 < Real.exp (x - 1 / 4) :=
    four_lt_exp_two.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hexp_q : (5 / 4 : ℝ) < Real.exp (1 / 4 : ℝ) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  have hfac : Real.exp x - Real.exp (x - 1 / 4) =
      Real.exp (x - 1 / 4) * (Real.exp (1 / 4 : ℝ) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, sub_add_cancel]
  have hEx : 2 ≤ Real.exp x := two_lt_exp_one.le.trans (Real.exp_le_exp.mpr (by linarith))
  have hH_lo : Real.exp (Real.exp (x - 1 / 4)) < (H : ℝ) :=
    (Real.exp_lt_exp.mpr (by nlinarith)).trans (exp_sub_one_lt_floor_exp hEx)
  have hH_hi : (H : ℝ) ≤ Real.exp (Real.exp x) := Nat.floor_le (Real.exp_pos _).le
  have hH_pos : 0 < (H : ℝ) := lt_trans (Real.exp_pos _) hH_lo
  have hlog_lo : Real.exp (x - 1 / 4) < Real.log (H : ℝ) := by
    rw [← Real.log_exp (Real.exp (x - 1 / 4))]; exact Real.log_lt_log (Real.exp_pos _) hH_lo
  have hlog_hi : Real.log (H : ℝ) ≤ Real.exp x := by
    rw [← Real.log_exp (Real.exp x)]; exact Real.log_le_log hH_pos hH_hi
  refine ⟨?_, ?_⟩
  · rw [← Real.log_exp (x - 1 / 4)]; exact Real.log_lt_log (Real.exp_pos _) hlog_lo
  · rw [← Real.log_exp x]; exact Real.log_le_log (lt_trans (Real.exp_pos _) hlog_lo) hlog_hi

private lemma scaleH_arg_ge_three {C₀ r i j : ℕ} (hC₀ : 1 ≤ C₀) (hr : 3 ≤ r)
    (hi : 1 ≤ i) (_hj : 1 ≤ j) :
    (3 : ℝ) ≤ (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j - 1 : ℕ) : ℝ)) := by
  rw [paramK_def]; push_cast
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr25 : (3 : ℝ) ^ 25 ≤ (r : ℝ) ^ 25 := pow_le_pow_left₀ (by norm_num) hr3 25
  have hC₀1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hr8 : (1 : ℝ) ≤ (r : ℝ) ^ 8 := one_le_pow₀ (by linarith)
  have h4 : (4 : ℝ) ≤ 4 * (C₀ : ℝ) * (r : ℝ) ^ 8 * (i : ℝ) := by
    have : (1 : ℝ) ≤ (C₀ : ℝ) * (r : ℝ) ^ 8 := one_le_mul_of_one_le_of_one_le hC₀1 hr8
    nlinarith [mul_le_mul_of_nonneg_left hi1 (by positivity : 0 ≤ (C₀ : ℝ) * (r : ℝ) ^ 8)]
  have hnn : 0 ≤ ((2 * j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [show (3 : ℝ) ≤ (3 : ℝ) ^ 25 by norm_num]

/-- For `r ≥ 1`, `exp(r^{50}) ≤ log(paramN0 r)`. -/
theorem exp_pow_fifty_le_log_paramN0 {r : ℕ} (_hr : 1 ≤ r) :
    Real.exp ((r : ℝ) ^ 50) ≤ Real.log (paramN0 r : ℝ) := by
  rw [paramN0_def]
  calc Real.exp ((r : ℝ) ^ 50)
      = Real.log (Real.exp (Real.exp ((r : ℝ) ^ 50))) := (Real.log_exp _).symm
    _ ≤ Real.log (⌈Real.exp (Real.exp ((r : ℝ) ^ 50))⌉₊ : ℝ) :=
        Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)

/-- For `r ≥ 1`, `2 ≤ paramN0 r`. -/
theorem two_le_paramN0 {r : ℕ} (_hr : 1 ≤ r) : 2 ≤ paramN0 r := by
  rw [paramN0_def]
  have h3 : ((2 : ℕ) : ℝ) ≤ Real.exp (Real.exp ((r : ℝ) ^ 50)) := by
    have : (0 : ℝ) ≤ (r : ℝ) ^ 50 := by positivity
    simpa using two_lt_exp_one.le.trans (Real.exp_le_exp.mpr (Real.one_le_exp this))
  exact Nat.cast_le.mp (h3.trans (Nat.le_ceil _))

/-- For `r ≥ 1`, `r ^ 50 ≤ log (log (paramN0 r))`. -/
theorem pow_fifty_le_log_log_paramN0 {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ^ 50 ≤ Real.log (Real.log (paramN0 r : ℝ)) :=
  (Real.log_exp ((r : ℝ) ^ 50)).symm ▸
    Real.log_le_log (Real.exp_pos _) (exp_pow_fifty_le_log_paramN0 hr)

/-- First inequality of `\label{h-heir}`:
$\exp(\exp((\log \log N_0)^{1/10})) < V^{4^t}$. -/
theorem exp_exp_log_log_lt_paramV_pow {C_inv C₀ r : ℕ} (hC_inv : 1 ≤ C_inv) (hC₀ : 1 ≤ C₀)
    (hr : scaleThreshold C_inv C₀ ≤ r) :
    Real.exp (Real.exp ((Real.log (Real.log (paramN0 r : ℝ))) ^ (1 / 10 : ℝ))) <
      (paramV C_inv r : ℝ) ^ (4 ^ paramT C₀ r) := by
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hN0_le : (paramN0 r : ℝ) ≤ 2 * Real.exp (Real.exp ((r : ℝ) ^ 50)) := by
    have hE_ge2 : (2 : ℝ) ≤ Real.exp (Real.exp ((r : ℝ) ^ 50)) :=
      two_lt_exp_one.le.trans (Real.exp_le_exp.mpr (Real.one_le_exp (by positivity)))
    rw [paramN0_def]
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (Real.exp ((r : ℝ) ^ 50))).le]
  have hN0_pos : (0 : ℝ) < (paramN0 r : ℝ) := by
    exact_mod_cast (by have := two_le_paramN0 (by omega : 1 ≤ r); omega : 0 < paramN0 r)
  have hmul : 2 * Real.exp (Real.exp ((r : ℝ) ^ 50)) ≤ Real.exp (Real.exp ((r : ℝ) ^ 50) + 1) := by
    rw [Real.exp_add, mul_comm (Real.exp _) (Real.exp 1)]
    exact mul_le_mul_of_nonneg_right two_lt_exp_one.le (Real.exp_pos _).le
  have hlogN0_le : Real.log (paramN0 r : ℝ) ≤ Real.exp ((r : ℝ) ^ 50 + 1) := by
    have h1 : Real.log (paramN0 r : ℝ) ≤ Real.exp ((r : ℝ) ^ 50) + 1 :=
      (Real.log_le_log hN0_pos (hN0_le.trans hmul)).trans_eq (Real.log_exp _)
    have hexp0 : 1 ≤ Real.exp ((r : ℝ) ^ 50) := Real.one_le_exp (by positivity)
    rw [Real.exp_add]; nlinarith [two_lt_exp_one]
  have hlog_pos : 0 < Real.log (paramN0 r : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) (exp_pow_fifty_le_log_paramN0 (by omega))
  have hloglog_le : Real.log (Real.log (paramN0 r : ℝ)) ≤ (r : ℝ) ^ 60 := by
    have h1 : Real.log (Real.log (paramN0 r : ℝ)) ≤ (r : ℝ) ^ 50 + 1 :=
      (Real.log_le_log hlog_pos hlogN0_le).trans_eq (Real.log_exp _)
    have h2 : (2 : ℝ) ≤ (r : ℝ) ^ 10 :=
      (show (2 : ℝ) ≤ 100 by norm_num).trans
        ((by exact_mod_cast hr100 : (100 : ℝ) ≤ r).trans (le_self_pow₀ hr1 (by norm_num)))
    have h50 : (1 : ℝ) ≤ (r : ℝ) ^ 50 := one_le_pow₀ hr1
    nlinarith [show (r : ℝ) ^ 60 = (r : ℝ) ^ 10 * (r : ℝ) ^ 50 by ring]
  have hrpow_le : (Real.log (Real.log (paramN0 r : ℝ))) ^ (1 / 10 : ℝ) ≤ (r : ℝ) ^ 6 := by
    have hnn := (pow_nonneg (Nat.cast_nonneg r) 50).trans (pow_fifty_le_log_log_paramN0 (by omega))
    calc _ ≤ ((r : ℝ) ^ 60) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow hnn hloglog_le (by norm_num)
      _ = (r : ℝ) ^ 6 := by
          rw [← Real.rpow_natCast (r : ℝ) 60, ← Real.rpow_mul (Nat.cast_nonneg r)]; norm_num
  have hr6_lt_t : (r : ℝ) ^ 6 < (paramT C₀ r : ℝ) := by
    rw [paramT_def, paramK_def]
    have ht_ge : r ^ 16 ≤ (C₀ * r ^ 8) ^ 2 :=
      (show r ^ 16 = (1 * r ^ 8) ^ 2 by ring) ▸ Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hC₀) 2
    exact_mod_cast (Nat.pow_lt_pow_right (by omega : 1 < r) (by norm_num)).trans_le ht_ge
  have hexp_t_lt : Real.exp (paramT C₀ r : ℝ) < (4 : ℝ) ^ (paramT C₀ r) := by
    rw [← mul_one (paramT C₀ r : ℝ), Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (exp_one_lt_three.trans (by norm_num)) (Real.exp_pos 1).le
      (by rw [paramT_def, paramK_def]; positivity)
  have hV_gt_e : Real.exp 1 < (paramV C_inv r : ℝ) :=
    exp_one_lt_three.trans_le (by
      have hV4 : (4 : ℝ) ≤ paramV C_inv r := by exact_mod_cast four_le_paramV hC_inv (by omega)
      linarith)
  calc Real.exp (Real.exp ((Real.log (Real.log (paramN0 r : ℝ))) ^ (1 / 10 : ℝ)))
      ≤ Real.exp (Real.exp ((r : ℝ) ^ 6)) := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hrpow_le)
    _ < Real.exp (Real.exp (paramT C₀ r : ℝ)) := Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr hr6_lt_t)
    _ < Real.exp ((4 : ℝ) ^ (paramT C₀ r)) := Real.exp_lt_exp.mpr hexp_t_lt
    _ = (Real.exp 1) ^ (4 ^ paramT C₀ r) := by rw [← Real.exp_nat_mul, mul_one]; norm_num
    _ < (paramV C_inv r : ℝ) ^ (4 ^ paramT C₀ r) :=
        pow_lt_pow_left₀ hV_gt_e (Real.exp_pos 1).le (by positivity)

private lemma paramV_pow_cube_lt_scaleH_one_zero {C_inv C₀ r : ℕ} (hC_inv : 1 ≤ C_inv)
    (hC₀ : 1 ≤ C₀) (hr : scaleThreshold C_inv C₀ ≤ r) :
    ((paramV C_inv r) ^ (4 ^ paramT C₀ r)) ^ 3 < scaleH C₀ r 1 0 := by
  rw [scaleThreshold_def] at hr
  have hr100 : 100 ≤ r := (le_max_left _ _).trans hr
  have hr_max := (le_max_right _ _).trans hr
  have hrC₀ : C₀ ≤ r := ((Nat.le_mul_of_pos_left C₀ (by norm_num)).trans
    (Nat.le_self_pow (by norm_num) _)).trans ((le_max_left _ _).trans hr_max)
  have hrC_inv : 100 * C_inv ≤ r := (le_max_right _ _).trans hr_max
  refine Nat.cast_lt (α := ℝ).mp ?_
  set M : ℕ := ⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊ ^ C_inv
  have hM_le : M ≤ r ^ (5 * C_inv) :=
    (Nat.pow_le_pow_left (ceil_rpow_le_pow_five (by omega)) C_inv).trans_eq (pow_mul r 5 C_inv).symm
  have hM_pos : 1 ≤ M :=
    Nat.one_le_pow _ _ ((Nat.one_le_pow 4 r (by omega)).trans (pow_four_le_ceil_rpow (by omega)))
  have hV_le_exp : (paramV C_inv r : ℝ) ≤ Real.exp (Real.exp (10 * (C_inv : ℝ) * (r : ℝ))) := by
    have hfac : (paramV C_inv r : ℝ) ≤ (M : ℝ) ^ M := by
      rw [paramV_def]; exact_mod_cast Nat.factorial_le_pow M
    have hMM : (M : ℝ) ^ M ≤ Real.exp ((M : ℝ) ^ 2) := by
      have hpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      rw [← Real.rpow_natCast (M : ℝ) M, Real.rpow_def_of_pos hpos]
      have hlogM : Real.log (M : ℝ) ≤ (M : ℝ) :=
        (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hM2_le : (M : ℝ) ^ 2 ≤ Real.exp (10 * (C_inv : ℝ) * (r : ℝ)) := by
      have hM_r : (M : ℝ) ≤ (r : ℝ) ^ (5 * C_inv) := by exact_mod_cast hM_le
      have hr_exp : (r : ℝ) ≤ Real.exp (r : ℝ) := (Real.add_one_le_exp (r : ℝ)).trans' (by linarith)
      calc (M : ℝ) ^ 2 ≤ ((r : ℝ) ^ (5 * C_inv)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_r 2
        _ = (r : ℝ) ^ (10 * C_inv) := by rw [← pow_mul]; ring_nf
        _ ≤ (Real.exp (r : ℝ)) ^ (10 * C_inv) := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_exp _
        _ = Real.exp (10 * (C_inv : ℝ) * (r : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    exact hfac.trans (hMM.trans (Real.exp_le_exp.mpr hM2_le))
  have hpow_le : (((paramV C_inv r : ℝ)) ^ (4 ^ paramT C₀ r)) ^ 3 ≤
      Real.exp (Real.exp (2 * (paramT C₀ r : ℝ) + 10 * (C_inv : ℝ) * (r : ℝ) + 2)) := by
    have h4_pow : ((4 ^ paramT C₀ r : ℕ) : ℝ) ≤ Real.exp (2 * (paramT C₀ r : ℝ)) := by
      push_cast
      exact (pow_le_pow_left₀ (by norm_num) four_lt_exp_two.le _).trans_eq
        (by rw [← Real.exp_nat_mul]; ring_nf)
    calc (((paramV C_inv r : ℝ)) ^ (4 ^ paramT C₀ r)) ^ 3
        = (paramV C_inv r : ℝ) ^ (3 * 4 ^ paramT C₀ r) := by rw [← pow_mul]; ring_nf
      _ ≤ (Real.exp (Real.exp (10 * (C_inv : ℝ) * (r : ℝ)))) ^ (3 * 4 ^ paramT C₀ r) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hV_le_exp _
      _ = Real.exp (((3 * 4 ^ paramT C₀ r : ℕ) : ℝ) *
            Real.exp (10 * (C_inv : ℝ) * (r : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((Real.exp 2 * Real.exp (2 * (paramT C₀ r : ℝ))) *
            Real.exp (10 * (C_inv : ℝ) * (r : ℝ))) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul (by linarith [four_lt_exp_two]) h4_pow (by positivity) (by positivity)
      _ = Real.exp (Real.exp (2 * (paramT C₀ r : ℝ) + 10 * (C_inv : ℝ) * (r : ℝ) + 2)) := by
          congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hC₀1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hexp_gap : 2 * (paramT C₀ r : ℝ) + 10 * (C_inv : ℝ) * (r : ℝ) + 2 <
      (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (1 : ℝ) + (0 : ℝ)) - 1 := by
    rw [paramT_def, paramK_def]; push_cast
    have hC₀_le : (C₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrC₀
    have hCinv_le : 10 * (C_inv : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 10 * C_inv ≤ r)
    have hr17 : (r : ℝ) ^ 17 ≤ (r : ℝ) ^ 33 := pow_le_pow_right₀ hr1 (by norm_num)
    have hr2 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 33 := pow_le_pow_right₀ hr1 (by norm_num)
    have hr33 : (100 : ℝ) ≤ (r : ℝ) ^ 33 :=
      (by exact_mod_cast hr100 : (100 : ℝ) ≤ r).trans (le_self_pow₀ hr1 (by norm_num))
    have hC₀r16 : (C₀ : ℝ) ^ 2 * (r : ℝ) ^ 16 ≤ (C₀ : ℝ) * (r : ℝ) ^ 17 := by
      have h1 : (C₀ : ℝ) * (r : ℝ) ^ 16 ≤ (r : ℝ) * (r : ℝ) ^ 16 :=
        mul_le_mul_of_nonneg_right hC₀_le (pow_nonneg (Nat.cast_nonneg r) 16)
      nlinarith [show (C₀ : ℝ) ^ 2 * (r : ℝ) ^ 16 = (C₀ : ℝ) * ((C₀ : ℝ) * (r : ℝ) ^ 16) by ring,
        show (C₀ : ℝ) * ((r : ℝ) * (r : ℝ) ^ 16) = (C₀ : ℝ) * (r : ℝ) ^ 17 by ring]
    nlinarith
  have hK1 : (1 : ℝ) ≤ (paramK C₀ r : ℝ) := by
    rw [paramK_def]; push_cast; exact one_le_mul_of_one_le_of_one_le hC₀1 (one_le_pow₀ hr1)
  have hpos_arg : 1 ≤ (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0) := by
    nlinarith [one_le_pow₀ hr1 (n := 25)]
  have hEy : 2 ≤ Real.exp ((r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0)) :=
    two_lt_exp_one.le.trans (Real.exp_le_exp.mpr hpos_arg)
  have hexp_lt : Real.exp (2 * (paramT C₀ r : ℝ) + 10 * (C_inv : ℝ) * (r : ℝ) + 2) <
      Real.exp ((r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0)) - 1 := by
    have h1 := Real.exp_lt_exp.mpr hexp_gap
    have hdiff : Real.exp ((r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0)) -
        Real.exp ((r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0) - 1) =
        Real.exp ((r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0) - 1) * (Real.exp 1 - 1) := by
      rw [mul_sub, ← Real.exp_add, sub_add_cancel]; ring
    have hexp_gt2 : 2 < Real.exp ((r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0) - 1) := by
      have harg2 : 1 ≤ (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0) - 1 := by
        linarith [show (0 : ℝ) ≤ 2 * (paramT C₀ r : ℝ) + 10 * (C_inv : ℝ) * (r : ℝ) by positivity]
      exact two_lt_exp_one.trans_le (Real.exp_le_exp.mpr harg2)
    nlinarith [two_lt_exp_one, hexp_gt2, hdiff]
  rw [scaleH_def]; push_cast
  exact (hpow_le.trans_lt (Real.exp_lt_exp.mpr hexp_lt)).trans (exp_sub_one_lt_floor_exp hEy)

/-- Second inequality of `\label{h-heir}`: $V^{4^t} < H_{1,0}$ (and hence $\max B_0 < H_{1,1}$). -/
theorem paramV_pow_lt_scaleH_one_zero {C_inv C₀ r : ℕ} (hC_inv : 1 ≤ C_inv) (hC₀ : 1 ≤ C₀)
    (hr : scaleThreshold C_inv C₀ ≤ r) :
    (paramV C_inv r) ^ (4 ^ paramT C₀ r) < scaleH C₀ r 1 0 :=
  (Nat.le_self_pow (by norm_num) _).trans_lt (paramV_pow_cube_lt_scaleH_one_zero hC_inv hC₀ hr)

/-- Power gap between consecutive `j`-scales: `(scaleH C₀ r i j) ^ m < scaleH C₀ r i (j + 1)`
whenever `r ≥ 3` and `m ≤ r ^ 20`. -/
theorem scaleH_pow_lt_succ {C₀ r i j m : ℕ} (hr : 3 ≤ r) (hm : m ≤ r ^ 20) :
    (scaleH C₀ r i j) ^ m < scaleH C₀ r i (j + 1) := by
  rw [scaleH_def, scaleH_def]
  refine floor_exp_exp_pow_lt (by positivity) ?_ ?_
  · push_cast
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 25 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
    have hnn : 0 ≤ 4 * (paramK C₀ r : ℝ) * (i : ℝ) + (j : ℝ) := by positivity
    nlinarith
  · have hdiff : (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((j + 1 : ℕ) : ℝ)) -
        (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + (j : ℝ)) = (r : ℝ) ^ 25 := by
      push_cast; ring
    rw [hdiff]
    have hm_r : (m : ℝ) ≤ (r : ℝ) ^ 20 := by exact_mod_cast hm
    have hr5 : (3 : ℝ) ^ 5 ≤ (r : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) 5
    have hr20 : (1 : ℝ) ≤ (r : ℝ) ^ 20 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
    have hm_le : (m : ℝ) + 1 ≤ (r : ℝ) ^ 25 := by
      nlinarith [show (r : ℝ) ^ 25 = (r : ℝ) ^ 20 * (r : ℝ) ^ 5 by ring,
        show (3 : ℝ) ^ 5 = 243 by norm_num]
    have hlt := Real.add_one_lt_exp (by positivity : (r : ℝ) ^ 25 ≠ 0)
    linarith

/-- Strict monotonicity of `scaleH C₀ r i j` in `j` for `r ≥ 3`. -/
theorem scaleH_strictMono_right {C₀ r i j₁ j₂ : ℕ} (hr : 3 ≤ r) (hj : j₁ < j₂) :
    scaleH C₀ r i j₁ < scaleH C₀ r i j₂ :=
  strictMono_nat_of_lt_succ (fun k ↦ by
    simpa using scaleH_pow_lt_succ (C₀ := C₀) (i := i) (j := k) (m := 1) hr
      (Nat.one_le_pow 20 r (by omega))) hj

/-- Quadratic step bound `(scaleH C₀ r i m) ^ 2 < scaleH C₀ r i (m + 1)` for `r ≥ 3`. -/
theorem scaleH_sq_lt_succ {C₀ r i m : ℕ} (hr : 3 ≤ r) :
    (scaleH C₀ r i m) ^ 2 < scaleH C₀ r i (m + 1) :=
  scaleH_pow_lt_succ hr ((by norm_num : 2 ≤ 3 ^ 20).trans (Nat.pow_le_pow_left hr 20))

/-- Twentieth-power step bound `(scaleH C₀ r i m) ^ 20 < scaleH C₀ r i (m + 1)` for `r ≥ 3`. -/
theorem scaleH_pow_twenty_lt_succ {C₀ r i m : ℕ} (hr : 3 ≤ r) :
    (scaleH C₀ r i m) ^ 20 < scaleH C₀ r i (m + 1) :=
  scaleH_pow_lt_succ hr ((by norm_num : 20 ≤ 3 ^ 20).trans (Nat.pow_le_pow_left hr 20))

/-- Quartic gap across outer scale blocks:
`(scaleH C₀ r i (2 * paramK C₀ r)) ^ 4 < scaleH C₀ r (i + 1) 0` for `C₀ ≥ 1` and `r ≥ 3`. -/
theorem scaleH_top_pow_four_lt_succ_zero {C₀ r i : ℕ} (hC₀ : 1 ≤ C₀) (hr : 3 ≤ r) :
    (scaleH C₀ r i (2 * paramK C₀ r)) ^ 4 < scaleH C₀ r (i + 1) 0 := by
  rw [scaleH_def, scaleH_def]
  have hK_ge1 : 1 ≤ paramK C₀ r := by rw [paramK_def]; exact Nat.mul_pos hC₀ (by positivity)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 25 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
  have hK1 : (1 : ℝ) ≤ (paramK C₀ r : ℝ) := by exact_mod_cast hK_ge1
  refine floor_exp_exp_pow_lt (by positivity) ?_ ?_
  · push_cast; have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hK_i : (1 : ℝ) ≤ (paramK C₀ r : ℝ) * ((i : ℝ) + 1) := by nlinarith
    nlinarith
  · have hdiff : (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * ((i + 1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) -
        (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * paramK C₀ r : ℕ) : ℝ)) =
        2 * (paramK C₀ r : ℝ) * (r : ℝ) ^ 25 := by push_cast; ring
    rw [hdiff]
    have hr25 : (3 : ℝ) ^ 25 ≤ (r : ℝ) ^ 25 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) 25
    have hgt5 : (5 : ℝ) < 2 * (paramK C₀ r : ℝ) * (r : ℝ) ^ 25 := by
      nlinarith [show (5 : ℝ) < 2 * (3 : ℝ) ^ 25 by norm_num]
    have hexp := Real.add_one_lt_exp (by positivity : 2 * (paramK C₀ r : ℝ) * (r : ℝ) ^ 25 ≠ 0)
    push_cast; linarith

/-- Strict step between blocks `scaleH C₀ r i (2 * paramK C₀ r) < scaleH C₀ r (i + 1) 0`. -/
theorem scaleH_lt_succ_zero {C₀ r i : ℕ} (hC₀ : 1 ≤ C₀) (hr : 3 ≤ r) :
    scaleH C₀ r i (2 * paramK C₀ r) < scaleH C₀ r (i + 1) 0 := by
  have h1 : 1 ≤ scaleH C₀ r i (2 * paramK C₀ r) := by
    rw [scaleH_def]; exact Nat.floor_pos.mpr (Real.one_le_exp (Real.exp_pos _).le)
  exact (Nat.le_self_pow (by norm_num) _).trans_lt (scaleH_top_pow_four_lt_succ_zero hC₀ hr)

/-- Scale separation `r ^ 20 * V ^ (4 ^ t) * H_{i,0} < H_{i+1,0}` (Section 7.3, line 919). -/
theorem mul_paramV_pow_mul_scaleH_lt_succ_zero {C_inv C₀ r i : ℕ} (hC_inv : 1 ≤ C_inv)
    (hC₀ : 1 ≤ C₀) (hr : scaleThreshold C_inv C₀ ≤ r) :
    r ^ 20 * (paramV C_inv r) ^ (4 ^ paramT C₀ r) * scaleH C₀ r i 0 <
      scaleH C₀ r (i + 1) 0 := by
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr
  have hV_lt := paramV_pow_lt_scaleH_one_zero hC_inv hC₀ hr
  have hV4 : 4 ≤ paramV C_inv r := four_le_paramV hC_inv (by omega)
  have hsq_lt_pow : ∀ n : ℕ, n ^ 2 < 4 ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
        · norm_num
        · have h4k : 4 ≤ 4 ^ k := (pow_one 4).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hk)
          have hk2 : k ^ 2 + 2 * k + 1 ≤ 4 * k ^ 2 := by nlinarith
          calc (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
            _ ≤ 4 * k ^ 2 := hk2
            _ < 4 * 4 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
            _ = 4 ^ (k + 1) := (pow_succ' 4 k).symm
  have hm_lt_pow : ∀ m : ℕ, m < 4 ^ m := fun m ↦ by
    induction m with | zero => norm_num | succ k ih => rw [pow_succ]; omega
  have hr20_lt : r ^ 20 < (paramV C_inv r) ^ (4 ^ paramT C₀ r) := by
    have ht16 : r ^ 16 ≤ paramT C₀ r := by
      rw [paramT_def, paramK_def]
      calc r ^ 16 = (1 * r ^ 8) ^ 2 := by ring
        _ ≤ (C₀ * r ^ 8) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right (r ^ 8) hC₀) 2
    have h20_lt_4t : r ^ 20 < 4 ^ (paramT C₀ r) :=
      ((Nat.pow_lt_pow_right (by omega : 1 < r) (by norm_num)).trans_eq (pow_mul r 16 2)).trans_le
        ((Nat.pow_le_pow_left ht16 2).trans (hsq_lt_pow _).le)
    exact h20_lt_4t.trans_le ((Nat.pow_lt_pow_right (by norm_num) (hm_lt_pow _)).le.trans
      (Nat.pow_le_pow_left hV4 _))
  have hVpow4 : 4 ≤ (paramV C_inv r) ^ (4 ^ paramT C₀ r) :=
    hV4.trans (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _)
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · have hH00 : scaleH C₀ r 0 0 ≤ 2 := by
      rw [scaleH_def]; simp only [CharP.cast_eq_zero, mul_zero, add_zero, Real.exp_zero]
      exact Nat.le_of_lt_succ ((Nat.floor_lt (Real.exp_pos 1).le).mpr exp_one_lt_three)
    have hprod : r ^ 20 * (paramV C_inv r) ^ (4 ^ paramT C₀ r) * scaleH C₀ r 0 0 ≤
        ((paramV C_inv r) ^ (4 ^ paramT C₀ r)) ^ 3 := by
      calc _ ≤ (paramV C_inv r) ^ (4 ^ paramT C₀ r) * (paramV C_inv r) ^ (4 ^ paramT C₀ r) *
              (paramV C_inv r) ^ (4 ^ paramT C₀ r) := by gcongr; exact hH00.trans (by omega)
        _ = ((paramV C_inv r) ^ (4 ^ paramT C₀ r)) ^ 3 := by ring
    exact hprod.trans_lt (paramV_pow_cube_lt_scaleH_one_zero hC_inv hC₀ hr)
  · have hmono_i : scaleH C₀ r 1 0 ≤ scaleH C₀ r i 0 := by
      rw [scaleH_def, scaleH_def]
      refine Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_))
      have hi1 : 1 ≤ i := hi_pos
      gcongr
    have h1 := (hr20_lt.trans hV_lt).trans_le hmono_i
    have h2 := hV_lt.trans_le hmono_i
    have hK_pos : 0 < 2 * paramK C₀ r := by
      rw [paramK_def]; exact Nat.mul_pos (by norm_num) (Nat.mul_pos hC₀ (by positivity))
    have h3 := (scaleH_strictMono_right (C₀ := C₀) (r := r) (i := i) (by omega) hK_pos).le
    have hH_pos : 1 ≤ scaleH C₀ r i 0 := by
      rw [scaleH_def]; exact Nat.floor_pos.mpr (Real.one_le_exp (Real.exp_pos _).le)
    have hprod : r ^ 20 * (paramV C_inv r) ^ (4 ^ paramT C₀ r) * scaleH C₀ r i 0 <
        (scaleH C₀ r i 0) ^ 4 := by
      calc _ < scaleH C₀ r i 0 * scaleH C₀ r i 0 * scaleH C₀ r i 0 := by gcongr
        _ = (scaleH C₀ r i 0) ^ 3 := by ring
        _ ≤ (scaleH C₀ r i 0) ^ 4 := Nat.pow_le_pow_right hH_pos (by norm_num)
    exact hprod.trans
      ((Nat.pow_le_pow_left h3 4).trans_lt (scaleH_top_pow_four_lt_succ_zero hC₀ (by omega)))

/-- Auxiliary floor comparison `(scaleH C₀ r i 0) ^ 2 ≤ ⌊(scaleH C₀ r i 1 : ℝ) ^ (1 / 8 : ℝ)⌋₊`
(Section 7.3, line 958). -/
theorem scaleH_zero_sq_le_floor_rpow {C₀ r i : ℕ} (hr : 3 ≤ r) :
    (scaleH C₀ r i 0) ^ 2 ≤ ⌊(scaleH C₀ r i 1 : ℝ) ^ (1 / 8 : ℝ)⌋₊ := by
  refine Nat.le_floor ?_
  have h16 : (scaleH C₀ r i 0) ^ 16 < scaleH C₀ r i 1 :=
    scaleH_pow_lt_succ hr ((by norm_num : 16 ≤ 3 ^ 20).trans (Nat.pow_le_pow_left hr 20))
  have h16_r : ((scaleH C₀ r i 0 : ℝ) ^ 2) ^ 8 ≤ (scaleH C₀ r i 1 : ℝ) := by
    calc ((scaleH C₀ r i 0 : ℝ) ^ 2) ^ 8 = ((scaleH C₀ r i 0 ^ 16 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (scaleH C₀ r i 1 : ℝ) := by exact_mod_cast h16.le
  calc ((scaleH C₀ r i 0 ^ 2 : ℕ) : ℝ)
      = (((scaleH C₀ r i 0 : ℝ) ^ 2) ^ 8) ^ (1 / 8 : ℝ) := by
        push_cast
        rw [← Real.rpow_natCast ((scaleH C₀ r i 0 : ℝ) ^ 2) 8, ← Real.rpow_mul (by positivity)]
        norm_num
    _ ≤ (scaleH C₀ r i 1 : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h16_r (by norm_num)

/-- Top scale bound of `\label{h-heir}`:
`scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) < exp ((log (paramN0 r)) ^ (1 / 10))`. -/
theorem scaleH_top_lt_exp_log_rpow {C_inv C₀ r : ℕ} (hC₀ : 1 ≤ C₀)
    (hr : scaleThreshold C_inv C₀ ≤ r) :
    (scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) : ℝ) <
      Real.exp ((Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ)) := by
  rw [scaleThreshold_def] at hr
  have hr100 : 100 ≤ r := (le_max_left _ _).trans hr
  have hr64 : (64 * C₀) ^ 6 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hC₀3_le : (64 : ℝ) ^ 3 * (C₀ : ℝ) ^ 3 ≤ (r : ℝ) := by
    have h1 : (64 * C₀) ^ 3 ≤ (64 * C₀) ^ 6 :=
      Nat.pow_le_pow_right (by positivity) (by norm_num)
    have h2 : ((64 * C₀ : ℕ) : ℝ) ^ 3 ≤ (r : ℝ) := by exact_mod_cast h1.trans hr64
    calc (64 : ℝ) ^ 3 * (C₀ : ℝ) ^ 3 = ((64 * C₀ : ℕ) : ℝ) ^ 3 := by push_cast; ring
      _ ≤ (r : ℝ) := h2
  have harg_lt : (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (paramT C₀ r : ℝ) +
      ((2 * paramK C₀ r : ℕ) : ℝ)) < (r : ℝ) ^ 50 * (1 / 10 : ℝ) := by
    rw [paramT_def, paramK_def]; push_cast
    have hC1 : (C₀ : ℝ) ≤ (r : ℝ) := by
      have h1 : (C₀ : ℝ) ≤ (C₀ : ℝ) ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) C₀
      nlinarith [show (1 : ℝ) ≤ (64 : ℝ) ^ 3 by norm_num,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) C₀) 3]
    have hr16 : (100 : ℝ) ≤ (r : ℝ) ^ 16 :=
      (by exact_mod_cast hr100 : (100 : ℝ) ≤ r).trans (le_self_pow₀ hr1 (by norm_num))
    have hpoly : (r : ℝ) ^ 25 * (4 * ((C₀ : ℝ) * (r : ℝ) ^ 8) *
        (((C₀ : ℝ) * (r : ℝ) ^ 8) ^ 2) + 2 * ((C₀ : ℝ) * (r : ℝ) ^ 8)) =
        4 * (C₀ : ℝ) ^ 3 * (r : ℝ) ^ 49 + 2 * (C₀ : ℝ) * (r : ℝ) ^ 33 := by ring
    have ht1 : 4 * (C₀ : ℝ) ^ 3 * (r : ℝ) ^ 49 ≤ (1 / 1000 : ℝ) * (r : ℝ) ^ 50 := by
      have h4 : 4000 * (C₀ : ℝ) ^ 3 ≤ (r : ℝ) := by
        nlinarith [show (4000 : ℝ) ≤ (64 : ℝ) ^ 3 by norm_num,
          pow_nonneg (Nat.cast_nonneg (α := ℝ) C₀) 3]
      have hmul : 4000 * (C₀ : ℝ) ^ 3 * (r : ℝ) ^ 49 ≤ (r : ℝ) * (r : ℝ) ^ 49 :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      linarith [show (r : ℝ) * (r : ℝ) ^ 49 = (r : ℝ) ^ 50 by ring]
    have ht2 : 2 * (C₀ : ℝ) * (r : ℝ) ^ 33 ≤ (1 / 50 : ℝ) * (r : ℝ) ^ 50 := by
      have h1 : 2 * (C₀ : ℝ) * (r : ℝ) ^ 33 ≤ 2 * (r : ℝ) ^ 34 := by
        have := mul_le_mul_of_nonneg_right hC1 (by positivity : 0 ≤ (r : ℝ) ^ 33)
        linarith [show (r : ℝ) * (r : ℝ) ^ 33 = (r : ℝ) ^ 34 by ring]
      have h2 : 100 * (r : ℝ) ^ 34 ≤ (r : ℝ) ^ 50 := by
        have := mul_le_mul_of_nonneg_right hr16 (by positivity : 0 ≤ (r : ℝ) ^ 34)
        linarith [show (r : ℝ) ^ 16 * (r : ℝ) ^ 34 = (r : ℝ) ^ 50 by ring]
      linarith
    have hr50_pos : (0 : ℝ) < (r : ℝ) ^ 50 := by positivity
    linarith
  have hlogN0 : Real.exp ((r : ℝ) ^ 50 * (1 / 10 : ℝ)) ≤
      (Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ) := by
    have h1 := exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r)
    calc Real.exp ((r : ℝ) ^ 50 * (1 / 10 : ℝ))
        = (Real.exp ((r : ℝ) ^ 50)) ^ (1 / 10 : ℝ) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      _ ≤ (Real.log (paramN0 r : ℝ)) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (Real.exp_pos _).le h1 (by norm_num)
  rw [scaleH_def]
  exact (Nat.floor_le (Real.exp_pos _).le).trans_lt
    (Real.exp_lt_exp.mpr ((Real.exp_lt_exp.mpr harg_lt).trans_le hlogN0))

/-- Double-logarithmic gap on prime intervals (`1 ≤ i`, `1 ≤ j`):
`1 / 2 * r ^ 25 ≤ log (log (scaleH C₀ r i (2 * j))) - log (log (scaleH C₀ r i (2 * j - 1)))`
for `C₀ ≥ 1` and `r ≥ 3`. -/
theorem double_log_scaleH_sub_ge {C₀ r i j : ℕ} (hC₀ : 1 ≤ C₀) (hr : 3 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (1 / 2 : ℝ) * (r : ℝ) ^ 25 ≤
      Real.log (Real.log (scaleH C₀ r i (2 * j) : ℝ)) -
        Real.log (Real.log (scaleH C₀ r i (2 * j - 1) : ℝ)) := by
  have hx' := scaleH_arg_ge_three hC₀ hr hi hj
  have hx_ge : 3 ≤ (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j : ℕ) : ℝ)) := by
    have hle : ((2 * j - 1 : ℕ) : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (2 * j) 1
    exact hx'.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hlo := (log_log_floor_exp_exp_bounds hx_ge).1
  have hhi : Real.log (Real.log (scaleH C₀ r i (2 * j - 1) : ℝ)) ≤
      (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j - 1 : ℕ) : ℝ)) := by
    have hfl : (scaleH C₀ r i (2 * j - 1) : ℝ) ≤
        Real.exp (Real.exp ((r : ℝ) ^ 25 *
          (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j - 1 : ℕ) : ℝ)))) := by
      rw [scaleH_def]; exact Nat.floor_le (Real.exp_pos _).le
    have hH_gt : Real.exp (Real.exp 2) < (scaleH C₀ r i (2 * j - 1) : ℝ) := by
      rw [scaleH_def]
      have hEx : 2 ≤ Real.exp ((r : ℝ) ^ 25 *
          (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j - 1 : ℕ) : ℝ))) :=
        two_lt_exp_one.le.trans (Real.exp_le_exp.mpr (by linarith))
      have hexp_diff : Real.exp (Real.exp 2) <
          Real.exp (Real.exp ((r : ℝ) ^ 25 *
            (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j - 1 : ℕ) : ℝ))) - 1) :=
        Real.exp_lt_exp.mpr (by
          nlinarith [two_lt_exp_one, four_lt_exp_two, Real.exp_le_exp.mpr hx',
            show Real.exp 3 = Real.exp 2 * Real.exp 1 by rw [← Real.exp_add]; norm_num])
      exact hexp_diff.trans (exp_sub_one_lt_floor_exp hEx)
    have hpos1 : (1 : ℝ) < (scaleH C₀ r i (2 * j - 1) : ℝ) :=
      (Real.one_lt_exp_iff.mpr (Real.exp_pos 2)).trans hH_gt
    have hlog1 := (Real.log_le_log (by linarith) hfl).trans_eq (Real.log_exp _)
    exact (Real.log_le_log (Real.log_pos hpos1) hlog1).trans_eq (Real.log_exp _)
  have hcast : ((2 * j : ℕ) : ℝ) - ((2 * j - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
  have hr25 : (1 : ℝ) ≤ (r : ℝ) ^ 25 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
  have hdiff : (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j : ℕ) : ℝ)) -
      (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j - 1 : ℕ) : ℝ)) =
      (r : ℝ) ^ 25 := by
    calc _ = (r : ℝ) ^ 25 * (((2 * j : ℕ) : ℝ) - ((2 * j - 1 : ℕ) : ℝ)) := by ring
      _ = (r : ℝ) ^ 25 := by rw [hcast, mul_one]
  have hlo' : (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j : ℕ) : ℝ)) - 1 / 4 <
      Real.log (Real.log (scaleH C₀ r i (2 * j) : ℝ)) := by simpa [scaleH_def] using hlo
  linarith

/-- Prime reciprocal sum lower bound on `primeSetP C₀ r i j`:
`1 / 4 * r ^ 25 ≤ ∑ p ∈ primeSetP C₀ r i j, (p : ℝ)⁻¹` for `C₀ ≥ 1`, `r ≥ 3`, `1 ≤ i`, `1 ≤ j`. -/
theorem sum_primeSetP_inv_ge {C₀ r i j : ℕ} (hC₀ : 1 ≤ C₀) (hr : 3 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (1 / 4 : ℝ) * (r : ℝ) ^ 25 ≤ ∑ p ∈ primeSetP C₀ r i j, ((p : ℝ)⁻¹) := by
  set a : ℕ := scaleH C₀ r i (2 * j - 1)
  set b : ℕ := scaleH C₀ r i (2 * j)
  have ha_ge : 4 ≤ a := by
    have h3 := scaleH_arg_ge_three hC₀ hr hi hj
    have hE3' : (8 : ℝ) < Real.exp 3 := by
      have : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [two_lt_exp_one, four_lt_exp_two, this]
    have hE3 := four_lt_exp_two.trans
      (Real.exp_lt_exp.mpr (by linarith : (2 : ℝ) < Real.exp 3 - 1))
    have hEx : 2 ≤ Real.exp ((r : ℝ) ^ 25 *
        (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j - 1 : ℕ) : ℝ))) :=
      two_lt_exp_one.le.trans (Real.exp_le_exp.mpr (by linarith))
    have hfl : ((4 : ℕ) : ℝ) < (a : ℝ) := by
      rw [show (a : ℝ) = (⌊Real.exp (Real.exp ((r : ℝ) ^ 25 *
        (4 * (paramK C₀ r : ℝ) * (i : ℝ) + ((2 * j - 1 : ℕ) : ℝ))))⌋₊ : ℝ) from rfl]
      exact (hE3.trans_le (Real.exp_le_exp.mpr (by linarith [Real.exp_le_exp.mpr h3]))).trans
        (exp_sub_one_lt_floor_exp hEx)
    exact Nat.cast_le (α := ℝ).mp hfl.le
  have hab : a < b := scaleH_strictMono_right hr (by omega)
  have hlog_a : 1 ≤ Real.log (a : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ a)))
  have hlog_b : 1 ≤ Real.log (b : ℝ) :=
    hlog_a.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab.le))
  have hm_a := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (x := (a : ℝ)) (by exact_mod_cast (by omega : 2 ≤ a))
  have hm_b := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (x := (b : ℝ)) (by exact_mod_cast (by omega : 2 ≤ b))
  rw [abs_le] at hm_a hm_b
  have herr_le : 15 / Real.log (b : ℝ) + 15 / Real.log (a : ℝ) ≤ 30 := by
    linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 15) hlog_b,
      div_le_self (by norm_num : (0 : ℝ) ≤ 15) hlog_a]
  have hsum_eq :
      EulerProduct.mertensSecondSum (b : ℝ) - EulerProduct.mertensSecondSum (a : ℝ) ≤
        ∑ p ∈ primeSetP C₀ r i j, ((p : ℝ)⁻¹) := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
      Nat.floor_natCast, Nat.floor_natCast,
      Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_eq_filter_Icc_one]
    let Q := (Finset.Icc (a + 1) b).filter Nat.Prime
    have hdisj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime) Q := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Q, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
      omega
    have hsub : (Finset.Icc 1 b).filter Nat.Prime ⊆
        (Finset.Icc 1 a).filter Nat.Prime ∪ Q := by
      intro p hp
      simp only [Q, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      rcases le_or_gt p a with hpa | hap
      · left; exact ⟨⟨hp.1.1, hpa⟩, hp.2⟩
      · right; exact ⟨⟨hap, hp.1.2⟩, hp.2⟩
    have hQ_sub : Q ⊆ primeSetP C₀ r i j := by
      intro p hp
      simp only [Q, Finset.mem_filter, Finset.mem_Icc, mem_primeSetP] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hsum1 : ∑ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (1 / (p : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime ∪ Q, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum2 : ∑ p ∈ Q, (1 / (p : ℝ)) ≤ ∑ p ∈ primeSetP C₀ r i j, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ by positivity
    rw [Finset.sum_union hdisj] at hsum1
    have hsum_P : (∑ p ∈ primeSetP C₀ r i j, 1 / (p : ℝ)) =
        ∑ p ∈ primeSetP C₀ r i j, ((p : ℝ)⁻¹) := Finset.sum_congr rfl fun _ _ ↦ one_div _
    linarith
  have hgap := double_log_scaleH_sub_ge hC₀ hr hi hj
  have hr25_ge : (120 : ℝ) ≤ (r : ℝ) ^ 25 :=
    (show (120 : ℝ) ≤ (3 : ℝ) ^ 25 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) 25)
  linarith [hm_a.2, hm_b.1]

/-- Non-emptiness of `primeSetP C₀ r i j` for `C₀ ≥ 1`, `r ≥ 3`, `1 ≤ i`, `1 ≤ j`. -/
theorem primeSetP_nonempty {C₀ r i j : ℕ} (hC₀ : 1 ≤ C₀) (hr : 3 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) : (primeSetP C₀ r i j).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hge := sum_primeSetP_inv_ge (C₀ := C₀) (r := r) (i := i) (j := j) hC₀ hr hi hj
  rw [hne, Finset.sum_empty] at hge
  have : (0 : ℝ) < (r : ℝ) ^ 25 := by positivity
  linarith

end Papers.arxiv_2511_09365
