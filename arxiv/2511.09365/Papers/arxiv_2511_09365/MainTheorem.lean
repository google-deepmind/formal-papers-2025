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

public import Papers.arxiv_2511_09365.EnergyTelescoping
public import Papers.arxiv_2511_09365.InverseTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Main Theorem: Double-Exponential Ramsey Bounds for $\{x + y, xy\}$

This module completes the proof of Theorem 1.1 (`\label{thm:main}`, lines 203–205) and its
infinitary corollary (Section 1.1, line 213) of Green and Sawhney (`arXiv:2511.09365v2`) under
standard Lean axioms.

## Main declarations

* `proj_ramsey_46`: Section 7.3 inequality `\label{proj-ramsey-46}` (line 937), showing that
  replacing the large projection $\Pi^{\mathrm{lrg}}_{i,j} f$ by $f$ at a single scale $(i, j)$
  incurs an error at most $r^{-41/10} \le 2^{-26} r^{-4}$, deduced by applying Proposition 5.1
  (`main_sec3`) against `u1LogNorm_proj_sub_le`.
* `desired_result`: Section 7.3 positivity inequality `\label{desired-result}` (line 902),
  combining `large_proj_positivity` with `proj_ramsey_46`.
* `thm_main`: Theorem 1.1 (`\label{thm:main}`, lines 203–205) — for $r \ge r_0$ and
  $N \ge \exp\exp(r^{50})$, every $r$-colouring of $[N]$ contains a monochromatic copy of
  $\{x + y, xy\}$ with $x > y > 2$.
* `infinite_monochromatic_sum_mul`: Section 1.1 (line 213) — every finite colouring of $\mathbb{N}$
  admits infinitely many monochromatic pairs $\{x + y, xy\}$ with $x > y > 2$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`):
* Section 7.3 (`\label{proj-ramsey-46}`, line 937): `proj_ramsey_46`.
* Section 7.3 (`\label{desired-result}`, line 902): `desired_result`.
* Section 1 (`Theorem 1.1`, lines 203–205): `thm_main`.
* Section 1.1 (line 213): `infinite_monochromatic_sum_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

private lemma scaleH_mono_left' {C₀ r i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    scaleH C₀ r i₁ j ≤ scaleH C₀ r i₂ j := by
  rw [scaleH_def, scaleH_def]
  refine Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_))
  have : (i₁ : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hi
  gcongr

private lemma scaleH_mono_right' {C₀ r i j₁ j₂ : ℕ} (hr : 3 ≤ r) (hj : j₁ ≤ j₂) :
    scaleH C₀ r i j₁ ≤ scaleH C₀ r i j₂ := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact le_rfl
  · exact (scaleH_strictMono_right hr hlt).le

private lemma scaleH_pos' (C₀ r i j : ℕ) : 1 ≤ scaleH C₀ r i j := by
  rw [scaleH_def]; exact Nat.floor_pos.mpr (Real.one_le_exp (Real.exp_pos _).le)

private lemma prod_Icc_scaleH_lt_sq {C₀ r i m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) :
    ∏ u ∈ Finset.Icc 1 m, scaleH C₀ r i (2 * u) < (scaleH C₀ r i (2 * m)) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.prod_singleton]
      have h1 := scaleH_pos' C₀ r i 0
      have h2 := scaleH_strictMono_right (C₀ := C₀) (i := i) hr (by omega : 0 < 2 * 1)
      nlinarith
  | succ k hk ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]
      have hsq := scaleH_sq_lt_succ (C₀ := C₀) (i := i) (m := 2 * k) hr
      have hmono := scaleH_strictMono_right (C₀ := C₀) (i := i) hr
        (by omega : 2 * k + 1 < 2 * (k + 1))
      have hpos : 0 < scaleH C₀ r i (2 * (k + 1)) := scaleH_pos' C₀ r i _
      nlinarith [ih.trans (hsq.trans hmono)]

private lemma four_mul_pow_le_exp_of_factorial_le {x : ℝ} {m : ℕ}
    (hx : 4 * ((m + 1).factorial : ℝ) ≤ x) : 4 * x ^ m ≤ Real.exp x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hsum := Real.sum_le_exp_of_nonneg hx_pos.le (m + 2)
  have hterm : x ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 2), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ x ^ i / (i.factorial : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega))
  have hle : 4 * x ^ m ≤ x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ)), pow_succ']
    calc 4 * x ^ m * ((m + 1).factorial : ℝ)
        = (4 * ((m + 1).factorial : ℝ)) * x ^ m := by ring
      _ ≤ x * x ^ m := mul_le_mul_of_nonneg_right hx (by positivity)
  exact hle.trans (hterm.trans hsum)

private lemma exp_sub_one_lt_floor_exp' {E : ℝ} (hE : 2 ≤ E) :
    Real.exp (E - 1) < (⌊Real.exp E⌋₊ : ℝ) := by
  have hexp1 : 2 < Real.exp (E - 1) :=
    (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1).trans_le
      (Real.exp_le_exp.mpr (by linarith))
  have hdiff : Real.exp E - Real.exp (E - 1) = Real.exp (E - 1) * (Real.exp 1 - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, sub_add_cancel]
  have hgt1 : 1 < Real.exp E - Real.exp (E - 1) := by
    nlinarith [Real.exp_one_gt_d9, hexp1, hdiff]
  linarith [Nat.lt_floor_add_one (Real.exp E)]

private lemma isOneBounded_sub_of_nonnegOneBounded {f g : ℤ → ℂ}
    (hf : IsNonnegOneBounded f) (hg : IsNonnegOneBounded g) :
    IsOneBounded (fun n ↦ f n - g n) := fun n ↦ by
  obtain ⟨hf_im, hf_lo, hf_hi⟩ := isNonnegOneBounded_iff.mp hf n
  obtain ⟨hg_im, hg_lo, hg_hi⟩ := isNonnegOneBounded_iff.mp hg n
  have him : (f n - g n).im = 0 := by simp [hf_im, hg_im]
  have hre_abs : |(f n - g n).re| ≤ 1 := by
    rw [Complex.sub_re, abs_le]; constructor <;> linarith
  have hnorm : ‖f n - g n‖ = |(f n - g n).re| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, him, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  linarith

private lemma log_log_N_ge_two {r : ℕ} (hr : 100 ≤ r) :
    2 * Real.log (paramN0 r : ℝ) ^ (1 / 10 : ℝ) ≤
      Real.log (paramN0 r : ℝ) ^ (3 / 20 : ℝ) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have h20 : (20 : ℝ) ≤ (r : ℝ) ^ 50 :=
    (by norm_num : (20 : ℝ) ≤ 100).trans
      ((by exact_mod_cast hr : (100 : ℝ) ≤ r).trans (le_self_pow₀ hr1 (by norm_num)))
  have h2_20 : (2 : ℝ) ^ 20 ≤ Real.log (paramN0 r : ℝ) := by
    have h1 : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 20
    have h2 : (Real.exp 1) ^ 20 = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans (h2 ▸ (Real.exp_le_exp.mpr h20).trans (exp_pow_fifty_le_log_paramN0 (by omega)))
  have hL_pos : 0 < Real.log (paramN0 r : ℝ) := lt_of_lt_of_le (by positivity) h2_20
  have h2_rpow : (2 : ℝ) ≤ Real.log (paramN0 r : ℝ) ^ (1 / 20 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) h2_20 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    have h2 : ((2 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hsum : (1 / 20 : ℝ) + (1 / 10 : ℝ) = 3 / 20 := by norm_num
  calc 2 * Real.log (paramN0 r : ℝ) ^ (1 / 10 : ℝ)
      ≤ Real.log (paramN0 r : ℝ) ^ (1 / 20 : ℝ) * Real.log (paramN0 r : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right h2_rpow (by positivity)
    _ = Real.log (paramN0 r : ℝ) ^ (3 / 20 : ℝ) := by
        rw [← Real.rpow_add hL_pos, hsum]

/-- Single-scale projection replacement bound `\label{proj-ramsey-46}` (Section 7.3, line 937):
replacing $\Pi^{\mathrm{lrg}}_{i,j} f$ by $f$ at a single scale $(i, j)$ incurs an error of at
most $(2 : \mathbb{R})^{-26} / r^4$ for all sufficiently large $r$. -/
theorem proj_ramsey_46 :
    ∃ C_inv ≥ 1, ∀ (C₀ : ℕ), 1 ≤ C₀ → ∃ r₀ : ℕ, 3 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ (c : ℕ → Fin r) (ℓ : Fin r)
      (e : ℕ → ℕ),
      (∀ u v, 1 ≤ u → u < v → v ≤ paramK C₀ r → e u < e v) →
      (∀ u, 1 ≤ u → u ≤ paramK C₀ r → 1 ≤ e u ∧ e u ≤ paramT C₀ r) →
      ∀ (j' : ℕ), 1 ≤ j' ∧ j' + 2 ≤ paramK C₀ r →
      ∀ (i j : ℕ), 1 ≤ i ∧ i ≤ paramT C₀ r → j' + 2 ≤ j ∧ j ≤ paramK C₀ r →
        let K : ℕ := paramK C₀ r
        let N : ℕ := paramN0 r
        let indA : ℤ → ℂ := posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ)
        let b : ℕ → ℕ := fun m ↦ (paramV C_inv r) ^ (4 ^ (e m))
        let f : ℤ → ℂ := fun n ↦ indA ((b j' : ℤ) * n)
        let Q : ℕ → ℕ := fun m ↦ scaleQ C_inv r e j' m
        let mcP : ℕ → Fin K → Finset ℕ := fun i u ↦ primeSetP C₀ r i (u.1 + 1)
        (iterLogAvg (mcP i) (fun ps ↦
          logAvg (intervalIcc N) (fun n ↦
            (proj (Q j) (scaleH C₀ r i 0) f
                ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
                  (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                    (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) -
              f ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
                (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                  (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)))) *
              indA ((b j : ℤ) *
                (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                  (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re ≤
          (2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4 := by
  obtain ⟨C_inv, C_pow, δ₀, hC_inv, _hC_pow, hδ₀_pos, _hδ₀_half, hmain⟩ := main_sec3
  refine ⟨C_inv, hC_inv, fun C₀ hC₀ ↦ ?_⟩
  let r₀ : ℕ := max (scaleThreshold C_inv C₀)
    (max ((2 ^ 26 : ℕ) ^ 10) (max (⌈δ₀⁻¹⌉₊ + 1) (4 * (5 * C_pow + 1).factorial)))
  refine ⟨r₀, (by norm_num : 3 ≤ 100).trans ((hundred_le_scaleThreshold _ C₀).trans
    (le_max_left _ _)), ?_⟩
  intro r hr c ℓ e he_mono he_mem j' hj' i j hi_bd hj_bd K N indA b f Q mcP
  have hr_st : scaleThreshold C_inv C₀ ≤ r := (le_max_left _ _).trans hr
  have hr_260 : (2 ^ 26 : ℕ) ^ 10 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr_δ₀ : ⌈δ₀⁻¹⌉₊ + 1 ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hr_fac : 4 * (5 * C_pow + 1).factorial ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hr100 : 100 ≤ r := (hundred_le_scaleThreshold C_inv C₀).trans hr_st
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr64 : (64 * C₀) ^ 6 ≤ r := by
    rw [scaleThreshold_def] at hr_st
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hr_st)
  have hC₀_le_r : C₀ ≤ r := ((Nat.le_mul_of_pos_left C₀ (by norm_num)).trans
    (Nat.le_self_pow (by norm_num) _)).trans hr64
  have hK_le_r9 : (K : ℝ) ≤ (r : ℝ) ^ 9 := by
    dsimp [K]; rw [paramK_def]; push_cast
    calc (C₀ : ℝ) * (r : ℝ) ^ 8 ≤ (r : ℝ) * (r : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hC₀_le_r) (by positivity)
      _ = (r : ℝ) ^ 9 := by ring
  let M_ceil : ℕ := ⌈(r : ℝ) ^ (41 / 10 : ℝ)⌉₊
  have hM_ge_r4 : r ^ 4 ≤ M_ceil := pow_four_le_ceil_rpow (by omega)
  have hM_le_r5 : M_ceil ≤ r ^ 5 := ceil_rpow_le_pow_five (by omega)
  let δ : ℝ := (M_ceil : ℝ)⁻¹
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_bound : δ ≤ (2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4 := by
    have hr_10 : (2 : ℝ) ^ 26 ≤ (r : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hr_260 : (((2 ^ 26 : ℕ) ^ 10 : ℕ) : ℝ) ≤ (r : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 10)
      have h2 : (((2 ^ 26 : ℕ) ^ 10 : ℕ) : ℝ) ^ (1 / 10 : ℝ) = (2 : ℝ) ^ 26 := by
        rw [Nat.cast_pow, ← Real.rpow_natCast ((2 ^ 26 : ℕ) : ℝ) 10,
          ← Real.rpow_mul (by positivity), show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num,
          Real.rpow_one, Nat.cast_pow, Nat.cast_ofNat]
      linarith only [h1, h2]
    have hr_41 : (2 : ℝ) ^ 26 * (r : ℝ) ^ 4 ≤ (M_ceil : ℝ) := by
      calc (2 : ℝ) ^ 26 * (r : ℝ) ^ 4
          ≤ (r : ℝ) ^ (1 / 10 : ℝ) * (r : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right hr_10 (by positivity)
        _ = (r : ℝ) ^ (1 / 10 : ℝ) * (r : ℝ) ^ ((4 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        _ = (r : ℝ) ^ (41 / 10 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
        _ ≤ (M_ceil : ℝ) := Nat.le_ceil _
    rw [show (-26 : ℤ) = -((26 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_eq_mul_inv,
      ← mul_inv]
    dsimp [δ]
    exact inv_anti₀ (by positivity) hr_41
  refine le_trans ?_ hδ_le_bound
  by_contra hgt; push Not at hgt
  have hδ_le_norm : δ ≤ ‖iterLogAvg (mcP i) (fun ps ↦
      logAvg (intervalIcc N) (fun n ↦
        (proj (Q j) (scaleH C₀ r i 0) f
            ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
              (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) -
          f ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
            (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
              (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)))) *
          indA ((b j : ℤ) *
            (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
              (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))‖ :=
    hgt.le.trans (Complex.re_le_norm _)
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    have h1 : δ₀⁻¹ ≤ (r : ℝ) := by
      linarith [Nat.le_ceil (δ₀⁻¹),
        (by exact_mod_cast hr_δ₀ : (⌈δ₀⁻¹⌉₊ : ℝ) + 1 ≤ r)]
    have h2 : (r : ℝ) ≤ (M_ceil : ℝ) :=
      ((by rw [Real.rpow_one] : (r : ℝ) = (r : ℝ) ^ (1 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num))).trans (Nat.le_ceil _)
    dsimp [δ]; rw [← inv_inv δ₀]
    exact inv_anti₀ (inv_pos.mpr hδ₀_pos) (h1.trans h2)
  let k : ℕ := j - j' - 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  let lam : ℕ := (paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j'))
  let a' : Fin k → ℕ := fun ℓ' ↦ scaleH C₀ r i (2 * (j' + ℓ'.1 + 1) - 1)
  let b' : Fin k → ℕ := fun ℓ' ↦ scaleH C₀ r i (2 * (j' + ℓ'.1 + 1))
  let P₁ : ℝ := (scaleH C₀ r i (2 * j - 1) : ℝ)
  let P₂ : ℝ := ((scaleH C₀ r i (2 * j) + 1 : ℕ) : ℝ)
  let P'₁ : ℝ := (scaleH C₀ r i (2 * j' + 1) : ℝ)
  let P'₂ : ℝ := (scaleH C₀ r i (2 * j - 2) : ℝ) ^ 2 + 1
  let H : ℕ := (scaleH C₀ r i 0) ^ 2
  let f₁ : ℤ → ℂ := fun n ↦ proj (Q j) (scaleH C₀ r i 0) f n - f n
  let f₂ : ℤ → ℂ := fun x ↦ indA ((b j' : ℤ) ^ 2 * x)
  have hk_log : (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
    have hk_K : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : k ≤ K)
    have hr9_50 : (r : ℝ) ^ 9 ≤ (r : ℝ) ^ 50 := pow_le_pow_right₀ hr1 (by norm_num)
    exact hk_K.trans (hK_le_r9.trans (hr9_50.trans (pow_fifty_le_log_log_paramN0 (by omega))))
  have hinvδ_log : 1 / δ ≤ Real.log (Real.log (N : ℝ)) := by
    rw [one_div, inv_inv]
    have hM5 : (M_ceil : ℝ) ≤ (r : ℝ) ^ 5 := by exact_mod_cast hM_le_r5
    exact hM5.trans ((pow_le_pow_right₀ hr1 (by norm_num : 5 ≤ 50)).trans
      (pow_fifty_le_log_log_paramN0 (by omega)))
  have hk_δ : (k : ℝ) ≤ δ ^ (-10 : ℤ) := by
    have hk_K : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : k ≤ K)
    have hr9_40 : (r : ℝ) ^ 9 ≤ (r : ℝ) ^ 40 := pow_le_pow_right₀ hr1 (by norm_num)
    have h40 : (r : ℝ) ^ 40 ≤ δ ^ (-10 : ℤ) := by
      rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      dsimp [δ]; rw [inv_pow, inv_inv]
      have h := Nat.pow_le_pow_left hM_ge_r4 10
      rw [← pow_mul] at h; exact_mod_cast h
    exact hk_K.trans ((hK_le_r9.trans hr9_40).trans h40)
  have hP'₁_exp : Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ := by
    have h1 := exp_exp_log_log_lt_paramV_pow hC_inv hC₀ hr_st
    have h2 : (paramV C_inv r : ℝ) ^ (4 ^ paramT C₀ r) < (scaleH C₀ r 1 0 : ℝ) :=
      by exact_mod_cast paramV_pow_lt_scaleH_one_zero hC_inv hC₀ hr_st
    have h3 : scaleH C₀ r 1 0 ≤ scaleH C₀ r i (2 * j' + 1) :=
      (scaleH_mono_left' hi_bd.1).trans (scaleH_mono_right' (by omega) (by omega))
    dsimp [P'₁]; exact (h1.trans h2).le.trans (by exact_mod_cast h3)
  have hH_mid_ge4 : 4 ≤ scaleH C₀ r i (2 * j - 2) :=
    (four_le_paramV hC_inv (by omega)).trans ((Nat.le_self_pow (by positivity) _).trans
      ((paramV_pow_lt_scaleH_one_zero hC_inv hC₀ hr_st).le.trans
        ((scaleH_mono_left' hi_bd.1).trans (scaleH_mono_right' (by omega) (by omega)))))
  have hP'₁₂ : P'₁ < P'₂ := by
    have hlt : scaleH C₀ r i (2 * j' + 1) < scaleH C₀ r i (2 * j - 2) :=
      scaleH_strictMono_right (by omega) (by omega)
    have hlt_r : P'₁ < (scaleH C₀ r i (2 * j - 2) : ℝ) := by dsimp [P'₁]; exact_mod_cast hlt
    have hmid_ge1 : (1 : ℝ) ≤ (scaleH C₀ r i (2 * j - 2) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ scaleH C₀ r i (2 * j - 2))
    dsimp [P'₂]; nlinarith only [hlt_r, hmid_ge1]
  have hP'₂_10 : P'₂ ^ 10 ≤ P₁ := by
    have hmid_r : (4 : ℝ) ≤ (scaleH C₀ r i (2 * j - 2) : ℝ) := by exact_mod_cast hH_mid_ge4
    have hsq_le_cube : P'₂ ≤ (scaleH C₀ r i (2 * j - 2) : ℝ) ^ 3 := by
      dsimp [P'₂]; nlinarith only [hmid_r]
    have h30 : (scaleH C₀ r i (2 * j - 2)) ^ 30 < scaleH C₀ r i (2 * j - 1) := by
      have hsucc : 2 * j - 1 = (2 * j - 2) + 1 := by omega
      rw [hsucc]
      exact scaleH_pow_lt_succ (by omega)
        ((by norm_num : 30 ≤ 100).trans ((le_trans hr100 (Nat.le_self_pow (by norm_num) r))))
    have h30_r : ((scaleH C₀ r i (2 * j - 2) : ℝ) ^ 3) ^ 10 ≤ P₁ := by
      calc ((scaleH C₀ r i (2 * j - 2) : ℝ) ^ 3) ^ 10
          = ((scaleH C₀ r i (2 * j - 2) ^ 30 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ P₁ := by dsimp [P₁]; exact_mod_cast h30.le
    exact (pow_le_pow_left₀ (by dsimp [P'₂]; positivity) hsq_le_cube 10).trans h30_r
  have hP'₂P₁ : P'₂ < P₁ := by
    have hP'₂_gt1 : 1 < P'₂ := by
      have hmid_r : (4 : ℝ) ≤ (scaleH C₀ r i (2 * j - 2) : ℝ) := by exact_mod_cast hH_mid_ge4
      dsimp [P'₂]; nlinarith only [hmid_r]
    exact (lt_self_pow₀ hP'₂_gt1 (by norm_num : 1 < 10)).trans_le hP'₂_10
  have hP₁₂ : (3 / 2 : ℝ) * P₁ ≤ P₂ := by
    have hP₁_ge4 : 4 ≤ scaleH C₀ r i (2 * j - 1) :=
      hH_mid_ge4.trans (scaleH_mono_right' (by omega) (by omega))
    have hP₁_r : (4 : ℝ) ≤ P₁ := by dsimp [P₁]; exact_mod_cast hP₁_ge4
    have hsq := scaleH_sq_lt_succ (C₀ := C₀) (r := r) (i := i) (m := 2 * j - 1) (by omega)
    have hsucc : 2 * j = (2 * j - 1) + 1 := by omega
    have hsq_r : P₁ ^ 2 < (scaleH C₀ r i (2 * j) : ℝ) := by
      dsimp [P₁]; rw [hsucc]; exact_mod_cast hsq
    dsimp [P₂]; push_cast; nlinarith only [hP₁_r, hsq_r]
  have hP₂_lt : P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
    have htop := scaleH_top_lt_exp_log_rpow (C_inv := C_inv) hC₀ hr_st
    have hle_top : (scaleH C₀ r i (2 * j) : ℝ) ≤
        (scaleH C₀ r (paramT C₀ r) (2 * paramK C₀ r) : ℝ) := by
      exact_mod_cast (scaleH_mono_left' hi_bd.2).trans (scaleH_mono_right' (by omega) (by omega))
    have htop' : (scaleH C₀ r i (2 * j) : ℝ) < Real.exp ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) :=
      hle_top.trans_lt htop
    have hP₂_le : P₂ ≤ 2 * Real.exp ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by
      have hexp1 : 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) :=
        Real.one_le_exp (by positivity)
      dsimp [P₂]; push_cast; linarith only [htop', hexp1]
    have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
      have hr50 : (1 : ℝ) ≤ (r : ℝ) ^ 50 := one_le_pow₀ hr1
      have hexp := exp_pow_fifty_le_log_paramN0 (by omega : 1 ≤ r)
      have hadd := Real.add_one_le_exp ((r : ℝ) ^ 50)
      dsimp [N]; linarith only [hr50, hexp, hadd]
    have h2_eq : (2 : ℝ) * Real.exp ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) =
        Real.exp (Real.log 2 + (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    have harg : Real.log 2 + (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) <
        (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
      have hlog2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have hrpow1 : 1 ≤ (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) := Real.one_le_rpow hlogN1 (by norm_num)
      have h320 : 2 * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (Real.log (N : ℝ)) ^ (3 / 20 : ℝ) :=
        log_log_N_ge_two hr100
      have hle14 : (Real.log (N : ℝ)) ^ (3 / 20 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlogN1 (by norm_num)
      linarith only [hlog2, hrpow1, h320, hle14]
    exact hP₂_le.trans_lt (h2_eq ▸ Real.exp_lt_exp.mpr harg)
  have hlam1 : 1 ≤ lam := Nat.one_le_pow _ _ (paramV_pos C_inv r)
  have hlam_lt_P'₁ : (lam : ℝ) < P'₁ := by
    have hlam_le : lam ≤ (paramV C_inv r) ^ (4 ^ paramT C₀ r) :=
      Nat.pow_le_pow_right (paramV_pos C_inv r) ((Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by norm_num) (he_mem j (by omega) hj_bd.2).2))
    have hV_lt := paramV_pow_lt_scaleH_one_zero hC_inv hC₀ hr_st
    have h1 : scaleH C₀ r 1 0 ≤ scaleH C₀ r i (2 * j' + 1) :=
      (scaleH_mono_left' hi_bd.1).trans (scaleH_mono_right' (by omega) (by omega))
    dsimp [P'₁]; exact_mod_cast hlam_le.trans_lt (hV_lt.trans_le h1)
  have hlamX : (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
    have hP₁_pos : 0 < P₁ := by
      have h0 : (0 : ℝ) < P'₂ ^ 10 := by dsimp [P'₂]; positivity
      linarith only [hP'₂_10, h0]
    linarith only [hlam_lt_P'₁, hP'₁₂, hP'₂P₁, hP₁₂, hP₂_lt]
  have hlam_prime : ∀ p : ℕ, p.Prime → p ∣ lam → (p : ℝ) < P'₁ := fun p _ hp_dvd ↦
    (by exact_mod_cast Nat.le_of_dvd hlam1 hp_dvd : (p : ℝ) ≤ (lam : ℝ)).trans_lt hlam_lt_P'₁
  have hab_range : ∀ ℓ' : Fin k, P'₁ ≤ (a' ℓ' : ℝ) ∧ (b' ℓ' : ℝ) < P'₂ := fun ℓ' ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [P'₁, a']
      exact_mod_cast scaleH_mono_right' (C₀ := C₀) (r := r) (i := i)
        (by omega : 3 ≤ r) (by omega : 2 * j' + 1 ≤ 2 * (j' + ℓ'.1 + 1) - 1)
    · have hb_le : b' ℓ' ≤ scaleH C₀ r i (2 * j - 2) :=
        scaleH_mono_right' (by omega) (by dsimp [k] at ℓ'; omega)
      have hb_r : (b' ℓ' : ℝ) ≤ (scaleH C₀ r i (2 * j - 2) : ℝ) := by exact_mod_cast hb_le
      have hmid_ge1 : (1 : ℝ) ≤ (scaleH C₀ r i (2 * j - 2) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ scaleH C₀ r i (2 * j - 2))
      dsimp [P'₂]; nlinarith only [hb_r, hmid_ge1]
  have hp'_range : ∀ p' ∈ almostPrimeSet a' b', P'₁ ≤ (p' : ℝ) ∧ (p' : ℝ) < P'₂ := by
    intro p' hp'
    rw [mem_almostPrimeSet] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    have hq_pos : ∀ ℓ' : Fin k, 1 ≤ q ℓ' := fun ℓ' ↦ (mem_primeIntervalSet.mp (hq ℓ')).2.2.pos
    have hlo : P'₁ ≤ ((∏ ℓ' : Fin k, q ℓ' : ℕ) : ℝ) := by
      have h0 : a' ⟨0, hk1⟩ ≤ q ⟨0, hk1⟩ := (mem_primeIntervalSet.mp (hq ⟨0, hk1⟩)).1
      have hprod : q ⟨0, hk1⟩ ≤ ∏ ℓ' : Fin k, q ℓ' :=
        Finset.single_le_prod (fun ℓ' _ ↦ hq_pos ℓ') (Finset.mem_univ (⟨0, hk1⟩ : Fin k))
      exact (hab_range ⟨0, hk1⟩).1.trans (by exact_mod_cast h0.trans hprod)
    have hhi : ((∏ ℓ' : Fin k, q ℓ' : ℕ) : ℝ) < P'₂ := by
      have h1 : ∏ ℓ' : Fin k, q ℓ' ≤ ∏ ℓ' : Fin k, b' ℓ' :=
        Finset.prod_le_prod fun ℓ' _ ↦ (mem_primeIntervalSet.mp (hq ℓ')).2.1
      have h2 : ∏ ℓ' : Fin k, b' ℓ' ≤ ∏ u ∈ Finset.Icc 1 (j - 1), scaleH C₀ r i (2 * u) := by
        have hinj : (Finset.univ : Finset (Fin k)).image (fun ℓ' : Fin k ↦ j' + ℓ'.1 + 1) ⊆
            Finset.Icc 1 (j - 1) := by
          intro x hx; rw [Finset.mem_image] at hx; obtain ⟨ℓ', _, rfl⟩ := hx
          rw [Finset.mem_Icc]; dsimp [k] at ℓ'; omega
        have hprod_eq : ∏ ℓ' : Fin k, b' ℓ' =
            ∏ x ∈ (Finset.univ : Finset (Fin k)).image (fun ℓ' : Fin k ↦ j' + ℓ'.1 + 1),
              scaleH C₀ r i (2 * x) := by
          rw [Finset.prod_image]; exact fun x _ y _ hxy ↦ by omega
        rw [hprod_eq]
        exact Finset.prod_le_prod_of_subset_of_one_le hinj fun _ _ _ ↦ scaleH_pos' C₀ r i _
      have h3 := prod_Icc_scaleH_lt_sq (C₀ := C₀) (r := r) (i := i)
        (by omega : 3 ≤ r) (by omega : 1 ≤ j - 1)
      have h4 : (scaleH C₀ r i (2 * (j - 1))) ^ 2 = (scaleH C₀ r i (2 * j - 2)) ^ 2 := by
        congr 2; omega
      have hlt_sq : ∏ ℓ' : Fin k, q ℓ' < (scaleH C₀ r i (2 * j - 2)) ^ 2 + 1 :=
        Nat.lt_succ_of_le (h1.trans (h2.trans (h4 ▸ h3.le)))
      dsimp [P'₂]; exact_mod_cast hlt_sq
    exact ⟨hlo, hhi⟩
  have hab_log : ∀ ℓ' : Fin k, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
      Real.log (Real.log (b' ℓ' : ℝ)) - Real.log (Real.log (a' ℓ' : ℝ)) := fun ℓ' ↦ by
    have hgap := double_log_scaleH_sub_ge hC₀ (by omega : 3 ≤ r) hi_bd.1
      (by omega : 1 ≤ j' + ℓ'.1 + 1)
    have h64 : (64 : ℝ) * (C₀ : ℝ) ≤ (r : ℝ) ^ (19 / 100 : ℝ) := by
      have h1 : ((64 * C₀ : ℕ) : ℝ) ^ 6 ≤ (r : ℝ) := by exact_mod_cast hr64
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      have h3 : (((64 * C₀ : ℕ) : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) = ((64 * C₀ : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
      have h4 : (r : ℝ) ^ (1 / 6 : ℝ) ≤ (r : ℝ) ^ (19 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      push_cast at h2 h3; linarith only [h2, h3, h4]
    have hδ_rpow : δ ^ (-(41 / 10 : ℝ)) ≤ 32 * (r : ℝ) ^ (1681 / 100 : ℝ) := by
      have hM_up : (M_ceil : ℝ) ≤ 2 * (r : ℝ) ^ (41 / 10 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (r : ℝ) ^ (41 / 10 : ℝ) := Real.one_le_rpow hr1 (by norm_num)
        linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (r : ℝ) ^ (41 / 10 : ℝ)), h1]
      have hinv_eq : δ ^ (-(41 / 10 : ℝ)) = (M_ceil : ℝ) ^ (41 / 10 : ℝ) := by
        dsimp [δ]; rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv]
      have hpow1 : (M_ceil : ℝ) ^ (41 / 10 : ℝ) ≤
          (2 * (r : ℝ) ^ (41 / 10 : ℝ)) ^ (41 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hM_up (by norm_num)
      have hpow2 : (2 * (r : ℝ) ^ (41 / 10 : ℝ)) ^ (41 / 10 : ℝ) =
          (2 : ℝ) ^ (41 / 10 : ℝ) * (r : ℝ) ^ (1681 / 100 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2; norm_num
      have h2_le : (2 : ℝ) ^ (41 / 10 : ℝ) ≤ 32 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (41 / 10 : ℝ) ≤ 5)).trans (by norm_num)
      calc δ ^ (-(41 / 10 : ℝ)) ≤ (2 : ℝ) ^ (41 / 10 : ℝ) * (r : ℝ) ^ (1681 / 100 : ℝ) :=
            hinv_eq ▸ hpow1.trans_eq hpow2
        _ ≤ 32 * (r : ℝ) ^ (1681 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right h2_le (by positivity)
    have hk_le_K : (k : ℝ) ≤ (C₀ : ℝ) * (r : ℝ) ^ 8 := by
      calc (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : k ≤ K)
        _ = (C₀ : ℝ) * (r : ℝ) ^ 8 := by dsimp [K]; rw [paramK_def]; push_cast; rfl
    calc (k : ℝ) * δ ^ (-(41 / 10 : ℝ))
        ≤ ((C₀ : ℝ) * (r : ℝ) ^ 8) * (32 * (r : ℝ) ^ (1681 / 100 : ℝ)) :=
          mul_le_mul hk_le_K hδ_rpow (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (64 * (C₀ : ℝ)) * ((r : ℝ) ^ (8 : ℕ) * (r : ℝ) ^ (1681 / 100 : ℝ)) := by
          ring
      _ ≤ (1 / 2 : ℝ) * (r : ℝ) ^ (19 / 100 : ℝ) *
            ((r : ℝ) ^ (8 : ℕ) * (r : ℝ) ^ (1681 / 100 : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * (r : ℝ) ^ (25 : ℕ) := by
          rw [← Real.rpow_natCast (r : ℝ) 8, mul_assoc, ← Real.rpow_add (by positivity),
            ← Real.rpow_add (by positivity), ← Real.rpow_natCast (r : ℝ) 25]
          congr 2; norm_num
      _ ≤ Real.log (Real.log (b' ℓ' : ℝ)) - Real.log (Real.log (a' ℓ' : ℝ)) := hgap
  have hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a' ℓ₁) (b' ℓ₁))
      (Set.Icc (a' ℓ₂) (b' ℓ₂))) := by
    intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_iff]; intro x ⟨hx1, hx2⟩
    have hlt_or : ℓ₁.1 < ℓ₂.1 ∨ ℓ₂.1 < ℓ₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hlt_or with hlt | hlt
    · have := scaleH_strictMono_right (C₀ := C₀) (r := r) (i := i) (by omega)
        (by omega : 2 * (j' + ℓ₁.1 + 1) < 2 * (j' + ℓ₂.1 + 1) - 1)
      have := hx1.2.trans_lt (this.trans_le hx2.1); omega
    · have := scaleH_strictMono_right (C₀ := C₀) (r := r) (i := i) (by omega)
        (by omega : 2 * (j' + ℓ₂.1 + 1) < 2 * (j' + ℓ₁.1 + 1) - 1)
      have := hx2.2.trans_lt (this.trans_le hx1.1); omega
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (scaleH_pos' C₀ r i 0)
  have hH_le : (H : ℝ) ≤ P₁ ^ (1 / 8 : ℝ) := by
    have hfl := scaleH_zero_sq_le_floor_rpow (C₀ := C₀) (r := r) (i := i) (by omega)
    have h1 : (H : ℝ) ≤ (scaleH C₀ r i 1 : ℝ) ^ (1 / 8 : ℝ) :=
      (by exact_mod_cast hfl : (H : ℝ) ≤ (⌊(scaleH C₀ r i 1 : ℝ) ^ (1 / 8 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h2 : (scaleH C₀ r i 1 : ℝ) ≤ P₁ := by
      dsimp [P₁]
      exact_mod_cast scaleH_mono_right' (C₀ := C₀) (r := r) (i := i)
        (by omega : 3 ≤ r) (by omega : 1 ≤ 2 * j - 1)
    exact h1.trans (Real.rpow_le_rpow (by positivity) h2 (by norm_num))
  have hind_nn : IsNonnegOneBounded indA := isNonnegOneBounded_posIndicator _
  have hf_nn : IsNonnegOneBounded f := fun x ↦ hind_nn ((b j' : ℤ) * x)
  have hf₁ : IsOneBounded f₁ := isOneBounded_sub_of_nonnegOneBounded (hf_nn.proj _ _) hf_nn
  have hf₂ : IsOneBounded f₂ := hind_nn.isOneBounded.comp_mul ((b j' : ℤ) ^ 2)
  have hkey_eq :
      iterLogAvg (mcP i) (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
        (proj (Q j) (scaleH C₀ r i 0) f
            ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
              (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) -
          f ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
            (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
              (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)))) *
          indA ((b j : ℤ) *
            (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
              (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ)))) =
        logAvg (intervalIcc N) (fun n ↦
          logAvg ((Finset.Ico ⌈P₁⌉₊ ⌈P₂⌉₊).filter Nat.Prime) (fun p ↦
            logAvg (almostPrimeSet a' b') (fun p' ↦
              f₁ ((n : ℤ) + (lam : ℤ) * (p : ℤ) * (p' : ℤ)) *
                f₂ ((lam : ℤ) * (n : ℤ) * (p : ℤ) * (p' : ℤ))))) := by
    rw [iterLogAvg_logAvg_comm]
    refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
    have hmcP_ne : ∀ u, (mcP i u).Nonempty := fun u ↦
      primeSetP_nonempty hC₀ (by omega) hi_bd.1 (by omega)
    have hmcP_pos : ∀ u, ∀ p ∈ mcP i u, 1 ≤ p := fun u p hp ↦ (mem_primeSetP.mp hp).2.pos
    have hbj_eq : (b j : ℤ) = (b j' : ℤ) ^ 2 * (lam : ℤ) := by
      dsimp [b, lam]; norm_cast; rw [← pow_mul, ← pow_add]; congr 1
      have he : e j' < e j := he_mono j' j hj'.1 (by omega) hj_bd.2
      have h4 : 4 * 4 ^ (e j') ≤ 4 ^ (e j) :=
        (pow_succ' 4 (e j')) ▸ Nat.pow_le_pow_right (by norm_num) he
      have h1 : 1 ≤ 4 ^ (e j') := Nat.one_le_pow _ _ (by norm_num)
      omega
    let Φ : ℤ → ℂ := fun Pprod ↦
      f₁ ((n : ℤ) + (lam : ℤ) * Pprod) * f₂ ((lam : ℤ) * (n : ℤ) * Pprod)
    have hrew_Φ : (fun ps : Fin K → ℕ ↦
        (proj (Q j) (scaleH C₀ r i 0) f ((n : ℤ) + (lam : ℤ) *
            (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
              (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) -
          f ((n : ℤ) + (lam : ℤ) * (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
            (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)))) *
          indA ((b j : ℤ) * (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
            (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))) =
        fun ps ↦ Φ (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
          (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) := by
      ext ps; dsimp [Φ, f₁, f₂]; rw [hbj_eq]; congr 2; ring
    rw [hrew_Φ, iterLogAvg_filter_Ioc hj_bd.1 hj_bd.2 hmcP_ne hmcP_pos Φ]
    have hP_eq : mcP i ⟨j - 1, by omega⟩ = (Finset.Ico ⌈P₁⌉₊ ⌈P₂⌉₊).filter Nat.Prime := by
      have hj_eq : (⟨j - 1, by omega⟩ : Fin K).1 + 1 = j := by dsimp; omega
      have hceil1 : ⌈P₁⌉₊ = scaleH C₀ r i (2 * j - 1) := by
        dsimp [P₁]; exact Nat.ceil_natCast _
      have hceil2 : ⌈P₂⌉₊ = scaleH C₀ r i (2 * j) + 1 := by
        dsimp [P₂]; exact Nat.ceil_natCast _
      have hIco_eq : Finset.Ico (scaleH C₀ r i (2 * j - 1)) (scaleH C₀ r i (2 * j) + 1) =
          Finset.Icc (scaleH C₀ r i (2 * j - 1)) (scaleH C₀ r i (2 * j)) := by
        ext p; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      change primeSetP C₀ r i ((⟨j - 1, by omega⟩ : Fin K).1 + 1) = _
      rw [hj_eq, primeSetP_def, hceil1, hceil2, hIco_eq]
    have hmcP_sub : (fun ℓ' : Fin k ↦ mcP i ⟨j' + ℓ'.1, by omega⟩) =
        fun ℓ' : Fin k ↦ primeIntervalSet (a' ℓ') (b' ℓ') :=
      funext fun ℓ' ↦ by
        change primeSetP C₀ r i (j' + ℓ'.1 + 1) = primeIntervalSet (a' ℓ') (b' ℓ')
        rw [primeSetP_def, primeIntervalSet_def]
    rw [hP_eq]; refine congrArg (logAvg _) (funext fun p ↦ ?_)
    rw [hmcP_sub,
      ← logAvg_almostPrimeSet_eq_iterLogAvg hdisj (fun x : ℕ ↦ Φ ((p : ℤ) * (x : ℤ)))]
    refine congrArg (logAvg (almostPrimeSet a' b')) (funext fun p' ↦ ?_)
    dsimp [Φ]; ring_nf
  have hmain_bd := hmain hδ0 hδ_le_δ₀ hk1 hk_log hinvδ_log hk_δ hP'₁_exp hP'₁₂ hP'₂P₁ hP₁₂ hP₂_lt
    hP'₂_10 hlam1 hlamX hlam_prime hab_range hp'_range hab_log hdisj hH1 hH_le hf₁ hf₂
    (hkey_eq ▸ hδ_le_norm)
  have hQ_eq : lam * (⌊δ ^ (-(C_inv : ℝ))⌋₊).factorial = Q j := by
    have hV : (⌊δ ^ (-(C_inv : ℝ))⌋₊).factorial = paramV C_inv r := by
      rw [paramV_def]; dsimp [δ]
      rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
        Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast]
    rw [hV]; dsimp [Q, lam]; rw [scaleQ_def, ← pow_succ]
  have hproj_bd := u1LogNorm_proj_sub_le (N := N) (q := Q j) (H := H) (H' := scaleH C₀ r i 0)
    (scaleH_pos' C₀ r i 0) (Nat.le_self_pow (by norm_num) _) hf_nn.isOneBounded
  have hH_eq : (H : ℝ) = (scaleH C₀ r i 0 : ℝ) ^ 2 := by dsimp [H]; push_cast; rfl
  have hdiv_lt : 4 * (scaleH C₀ r i 0 : ℝ) / (H : ℝ) < δ ^ C_pow := by
    have hHi_pos : 1 ≤ scaleH C₀ r i 0 := scaleH_pos' C₀ r i 0
    have hH1_lt : 4 * ((M_ceil : ℝ) ^ C_pow) < (scaleH C₀ r i 0 : ℝ) := by
      have h1 : 4 * ((M_ceil : ℝ) ^ C_pow) ≤ 4 * (r : ℝ) ^ (5 * C_pow) := by
        calc 4 * ((M_ceil : ℝ) ^ C_pow) ≤ 4 * (((r : ℝ) ^ 5) ^ C_pow) := by
              gcongr; exact_mod_cast hM_le_r5
          _ = 4 * (r : ℝ) ^ (5 * C_pow) := by rw [← pow_mul]
      have h2 := four_mul_pow_le_exp_of_factorial_le (x := (r : ℝ)) (m := 5 * C_pow)
        (by exact_mod_cast hr_fac)
      let E : ℝ := Real.exp ((r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0))
      have hK1 : 1 ≤ paramK C₀ r := by rw [paramK_def]; exact Nat.mul_pos hC₀ (by positivity)
      have hE_ge2 : 2 ≤ E := by
        have hpos_arg : 1 ≤ (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0) := by
          have := one_le_pow₀ hr1 (n := 25)
          have : (1 : ℝ) ≤ (paramK C₀ r : ℝ) := by exact_mod_cast hK1
          nlinarith
        exact (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr hpos_arg)
      have hr_lt_E : (r : ℝ) < E - 1 := by
        have hr25 : (r : ℝ) ≤ (r : ℝ) ^ 25 := le_self_pow₀ hr1 (by norm_num)
        have harg : (r : ℝ) + 2 ≤ (r : ℝ) ^ 25 * (4 * (paramK C₀ r : ℝ) * 1 + 0) := by
          have : (1 : ℝ) ≤ (paramK C₀ r : ℝ) := by exact_mod_cast hK1
          nlinarith
        linarith [Real.add_one_lt_exp (by positivity : (r : ℝ) ^ 25 *
          (4 * (paramK C₀ r : ℝ) * 1 + 0) ≠ 0)]
      have h3 : Real.exp (r : ℝ) < (scaleH C₀ r 1 0 : ℝ) := by
        refine (Real.exp_lt_exp.mpr hr_lt_E).trans ?_
        rw [scaleH_def]; push_cast
        exact exp_sub_one_lt_floor_exp' hE_ge2
      have h4 : (scaleH C₀ r 1 0 : ℝ) ≤ (scaleH C₀ r i 0 : ℝ) :=
        by exact_mod_cast scaleH_mono_left' hi_bd.1
      exact h1.trans_lt (h2.trans_lt (h3.trans_le h4))
    have hH0 : (0 : ℝ) < (scaleH C₀ r i 0 : ℝ) := by exact_mod_cast hHi_pos
    have hM0 : (0 : ℝ) < (M_ceil : ℝ) ^ C_pow := by positivity
    rw [hH_eq, show 4 * (scaleH C₀ r i 0 : ℝ) / (scaleH C₀ r i 0 : ℝ) ^ 2 =
        4 / (scaleH C₀ r i 0 : ℝ) by field_simp,
      show δ ^ C_pow = ((M_ceil : ℝ) ^ C_pow)⁻¹ by dsimp [δ]; rw [inv_pow],
      ← one_div, div_lt_div_iff₀ hH0 hM0]
    linarith only [hH1_lt]
  have hcomb : u1LogNorm N (Q j) H f₁ ≤ 4 * (scaleH C₀ r i 0 : ℝ) / (H : ℝ) := by
    simpa only [f₁] using hproj_bd
  rw [hQ_eq] at hmain_bd
  linarith only [hmain_bd, hcomb, hdiv_lt]

/-- Section 7.3 positivity inequality `\label{desired-result}` (line 902): removing the large
projections from `large_proj_positivity` leaves a positive lower bound on the monochromatic
$\{x + y, xy\}$ sum. -/
theorem desired_result :
    ∃ (C_inv C₀ : ℕ), 1 ≤ C_inv ∧ 1 ≤ C₀ ∧ ∃ r₀ : ℕ, 3 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ c : ℕ → Fin r,
      let K : ℕ := paramK C₀ r
      let t : ℕ := paramT C₀ r
      let N : ℕ := paramN0 r
      let indA : Fin r → ℤ → ℂ := fun ℓ ↦ posIndicator (fun m ↦ m ∈ intervalIcc N ∧ c m = ℓ)
      ∃ (ℓ : Fin r) (e : ℕ → ℕ)
        (_ : ∀ u v, 1 ≤ u → u < v → v ≤ K → e u < e v)
        (_ : ∀ u, 1 ≤ u → u ≤ K → 1 ≤ e u ∧ e u ≤ t)
        (j' : ℕ) (_ : 1 ≤ j' ∧ j' + 2 ≤ K)
        (I : Finset ℕ) (_ : I ⊆ intervalIcc t) (_ : K ≤ I.card) (hIne : I.Nonempty),
        let I_star : Finset ℕ := I.erase (I.max' hIne)
        let b : ℕ → ℕ := fun m ↦ (paramV C_inv r) ^ (4 ^ (e m))
        let f : ℤ → ℂ := fun n ↦ indA ℓ ((b j' : ℤ) * n)
        let mcP : ℕ → Fin K → Finset ℕ := fun i u ↦ primeSetP C₀ r i (u.1 + 1)
        (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤
          ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K,
            (iterLogAvg (mcP i) (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦
                f ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
                  (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                    (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) *
                indA ℓ ((b j : ℤ) *
                  (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                    (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re := by
  obtain ⟨C_inv, hC_inv, h46⟩ := proj_ramsey_46
  obtain ⟨C₀, hC₀, r₀_pos, hr₀_pos, hpos⟩ := large_proj_positivity C_inv hC_inv
  obtain ⟨r₀_46, hr₀_46, hbound46⟩ := h46 C₀ hC₀
  refine ⟨C_inv, C₀, hC_inv, hC₀, max r₀_pos r₀_46, le_trans hr₀_pos (le_max_left _ _), ?_⟩
  intro r hr c K t N indA
  obtain ⟨ℓ, e, he_mono, he_mem, j', hj', I, hI_sub, hI_card, hIne, _, _, hpos_sum⟩ :=
    hpos r ((le_max_left _ _).trans hr) c
  refine ⟨ℓ, e, he_mono, he_mem, j', hj', I, hI_sub, hI_card, hIne, ?_⟩
  let I_star : Finset ℕ := I.erase (I.max' hIne)
  let b : ℕ → ℕ := fun m ↦ (paramV C_inv r) ^ (4 ^ (e m))
  let f : ℤ → ℂ := fun n ↦ indA ℓ ((b j' : ℤ) * n)
  let Q : ℕ → ℕ := fun m ↦ scaleQ C_inv r e j' m
  let mcP : ℕ → Fin K → Finset ℕ := fun i u ↦ primeSetP C₀ r i (u.1 + 1)
  let lrgTerm : ℕ → ℕ → ℝ := fun i j ↦ (iterLogAvg (mcP i) (fun ps ↦
    logAvg (intervalIcc N) (fun n ↦
      proj (Q j) (scaleH C₀ r i 0) f
        ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
          (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
            (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) *
      indA ℓ ((b j : ℤ) * (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
        (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re
  let fTerm : ℕ → ℕ → ℝ := fun i j ↦ (iterLogAvg (mcP i) (fun ps ↦
    logAvg (intervalIcc N) (fun n ↦
      f ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
        (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
          (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) *
      indA ℓ ((b j : ℤ) * (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
        (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re
  have hdiff_per : ∀ i ∈ I_star, ∀ j ∈ Finset.Icc (j' + 2) K,
      lrgTerm i j - fTerm i j ≤ (2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4 := fun i hi j hj ↦ by
    have hi_icc := mem_intervalIcc.mp (hI_sub (Finset.erase_subset _ _ hi))
    have hj_mem := Finset.mem_Icc.mp hj
    have h46_ij := hbound46 r ((le_max_right _ _).trans hr) c ℓ e he_mono he_mem j' hj' i j
      hi_icc hj_mem
    have heq : lrgTerm i j - fTerm i j =
        (iterLogAvg (mcP i) (fun ps ↦ logAvg (intervalIcc N) (fun n ↦
          (proj (Q j) (scaleH C₀ r i 0) f
              ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
                (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                  (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ))) -
            f ((n : ℤ) + (((paramV C_inv r) ^ (4 ^ (e j) - 2 * 4 ^ (e j')) : ℕ) : ℤ) *
              (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
                (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)))) *
          indA ℓ ((b j : ℤ) * (∏ u ∈ (Finset.univ : Finset (Fin K)).filter
            (fun u ↦ j' < u.1 + 1 ∧ u.1 + 1 ≤ j), (ps u : ℤ)) * (n : ℤ))))).re := by
      dsimp [lrgTerm, fTerm]
      rw [← Complex.sub_re, ← iterLogAvg_sub]; congr 2; ext ps
      rw [← logAvg_sub]; congr 1; ext n; rw [sub_mul]
    exact heq ▸ h46_ij
  have hdiff_sum : (∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, lrgTerm i j) -
      (∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, fTerm i j) ≤
      (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 := by
    rw [← Finset.sum_sub_distrib]
    have h1 : (∑ i ∈ I_star, (∑ j ∈ Finset.Icc (j' + 2) K, lrgTerm i j -
        ∑ j ∈ Finset.Icc (j' + 2) K, fTerm i j)) =
        ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, (lrgTerm i j - fTerm i j) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_sub_distrib]
    rw [h1]
    have h2 : ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, (lrgTerm i j - fTerm i j) ≤
        ∑ _i ∈ I_star, ∑ _j ∈ Finset.Icc (j' + 2) K, ((2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4) :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hdiff_per i hi j hj
    have hI_le : (I_star.card : ℝ) ≤ (I.card : ℝ) :=
      by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    have hJ_le : ((Finset.Icc (j' + 2) K).card : ℝ) ≤ (K : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - (j' + 2) ≤ K)
    have h2_eq : (∑ _i ∈ I_star, ∑ _j ∈ Finset.Icc (j' + 2) K,
        ((2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4)) =
        ((I_star.card : ℝ) * ((Finset.Icc (j' + 2) K).card : ℝ)) *
          ((2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]; ring
    have hmul_le : ((I_star.card : ℝ) * ((Finset.Icc (j' + 2) K).card : ℝ)) *
        ((2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4) ≤
        ((I.card : ℝ) * (K : ℝ)) * ((2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hI_le hJ_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have hmul_eq : ((I.card : ℝ) * (K : ℝ)) * ((2 : ℝ) ^ (-26 : ℤ) / (r : ℝ) ^ 4) =
        (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 := by ring
    exact (h2.trans_eq h2_eq).trans (hmul_le.trans_eq hmul_eq)
  let S_lrg : ℝ := ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, lrgTerm i j
  let S_f : ℝ := ∑ i ∈ I_star, ∑ j ∈ Finset.Icc (j' + 2) K, fTerm i j
  have hpos_sum' : (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤ S_lrg := hpos_sum
  have hdiff_sum' : S_lrg - S_f ≤
      (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 := hdiff_sum
  have h25_26 : (2 : ℝ) ^ (-25 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 -
      (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 =
      (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 := by
    norm_num [zpow_neg]; ring
  change (2 : ℝ) ^ (-26 : ℤ) * ((K : ℝ) * (I.card : ℝ)) / (r : ℝ) ^ 4 ≤ S_f
  linarith only [hpos_sum', hdiff_sum', h25_26]

/-- Theorem 1.1 (`\label{thm:main}`, lines 203–205): there is an absolute constant $r_0$ such that
for every integer $r \ge r_0$ and every $N \ge \exp\exp(r^{50})$, any $r$-colouring of $[N]$
contains a monochromatic copy of $\{x + y, xy\}$ with $x > y > 2$. -/
theorem thm_main :
    ∃ r₀ : ℕ, 3 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ N : ℕ, Real.exp (Real.exp ((r : ℝ) ^ 50)) ≤ (N : ℝ) →
      ∀ c : ℕ → Fin r, ∃ x y : ℕ, 2 < y ∧ y < x ∧
        x + y ∈ intervalIcc N ∧ x * y ∈ intervalIcc N ∧ c (x + y) = c (x * y) := by
  obtain ⟨C_inv, C₀, hC_inv, hC₀, r₀_des, hr₀_des, hdes⟩ := desired_result
  obtain ⟨r₀_ext, hr₀_ext, hext⟩ :=
    exists_monochromatic_of_desired_result C_inv C₀ hC_inv hC₀ ((2 : ℝ) ^ (-26 : ℤ)) (by positivity)
  refine ⟨max r₀_des r₀_ext, le_trans hr₀_des (le_max_left _ _), ?_⟩
  intro r hr N hN c
  obtain ⟨ℓ, e, he_mono, he_mem, j', hj', I, hI_sub, hI_card, hIne, hpos⟩ :=
    hdes r ((le_max_left _ _).trans hr) c
  obtain ⟨x, y, hy, hyx, hx_mem, hy_mem, hceq⟩ :=
    hext r ((le_max_right _ _).trans hr) c ℓ e he_mono he_mem j' hj' I hI_sub hI_card hIne hpos
  exact ⟨x, y, hy, hyx, intervalIcc_paramN0_subset hN hx_mem, intervalIcc_paramN0_subset hN hy_mem,
    hceq⟩

/-- Infinitary corollary (Section 1.1, line 213): every $r$-colouring of $\mathbb{N}$ ($r \ge 1$)
contains infinitely many monochromatic pairs $\{x + y, xy\}$ with $x > y > 2$. -/
theorem infinite_monochromatic_sum_mul :
    ∀ r ≥ 1, ∀ c : ℕ → Fin r,
      ({S : Finset ℕ | ∃ x y : ℕ, 2 < y ∧ y < x ∧ c (x + y) = c (x * y) ∧
        S = ({x + y, x * y} : Finset ℕ)}).Infinite := by
  obtain ⟨r₀, _, hmain⟩ := thm_main
  exact infinite_monochromatic_pairs_of_finite_bound r₀ paramN0
    (fun r hr c ↦ hmain r hr (paramN0 r) (by rw [paramN0_def]; exact Nat.le_ceil _) c)

/-- Ordered-pair form of the infinitary corollary (Section 1.1, line 213): every $r$-colouring of
$\mathbb{N}$ ($r \ge 1$) admits infinitely many pairs $(x, y) \in \mathbb{N}^2$ with $x > y > 2$
and $c(x + y) = c(xy)$. -/
theorem infinite_monochromatic_sum_mul_pairs :
    ∀ r ≥ 1, ∀ c : ℕ → Fin r,
      ({p : ℕ × ℕ | 2 < p.2 ∧ p.2 < p.1 ∧ c (p.1 + p.2) = c (p.1 * p.2)}).Infinite := by
  obtain ⟨r₀, _, hmain⟩ := thm_main
  exact infinite_monochromatic_of_finite_bound r₀ paramN0
    (fun r hr c ↦ hmain r hr (paramN0 r) (by rw [paramN0_def]; exact Nat.le_ceil _) c)

end Papers.arxiv_2511_09365

