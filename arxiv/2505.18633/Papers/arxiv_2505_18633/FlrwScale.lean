module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Nakamura, Takuma Yoshizumi,
   "Nonexistence of global weak solutions of Klein-Gordon equations with gauge variant
   semilinear terms in Friedmann-Lemaître-Robertson-Walker spacetimes", arXiv:2505.18633 (v1),
   https://arxiv.org/abs/2505.18633v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18633.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FLRW Scale Factors, Curved Mass Identities, and Characteristic Radii

This module establishes the explicit differential, sign, and blow-up properties of the
power-law and exponential Friedmann-Lemaître-Robertson-Walker (FLRW) scale factors $a(t)$,
their squared curved masses $M^2(t)$, the sign-change time $T_1$, and closed-form formulas for
their characteristic light-cone radii $r(t) = r_0 + \int_0^t c / a(s)\,ds$.

## Main declarations

* `Papers.arxiv_2505_18633.flrwFiniteEnd_pos`, `Papers.arxiv_2505_18633.flrwScale_pos`,
  `Papers.arxiv_2505_18633.flrwScale_pos_of_lt_finiteEnd`,
  `Papers.arxiv_2505_18633.flrwScale_contDiff`,
  `Papers.arxiv_2505_18633.flrwScale_contDiff_Ico`: positivity and $C^2$ regularity of the FLRW
  scale factor on $[0, \infty)$ or $[0, T_0)$.
* `Papers.arxiv_2505_18633.flrwScale_deriv_div`,
  `Papers.arxiv_2505_18633.curvedMassSqReal_flrwScale`: exact identities for $\dot{a}/a$ and
  the squared curved mass $M^2(t)$.
* `Papers.arxiv_2505_18633.flrwCurvedMassSq_cases`,
  `Papers.arxiv_2505_18633.flrw_t0_infinite_iff`,
  `Papers.arxiv_2505_18633.flrw_regime_elimination`,
  `Papers.arxiv_2505_18633.flrw_regime_classification`,
  `Papers.arxiv_2505_18633.flrwCurvedMassSq_sign_change`: sign classification, blow-up as
  $t \nearrow T_0$, regime elimination, and sign-change time $T_1$.
* `Papers.arxiv_2505_18633.charRadius_flrwScale`: closed-form formulas for the characteristic
  radius $r(t) = r_0 + \int_0^t c / a(s)\,ds$ across all six parameter regimes.

## Source correspondence

* `arXiv:2505.18633v1`, Section 1 (`(R-Def-T_0)`, `(Def-a)`, `(M-FLRW)`, `(Def-T1)`), and
  Section 3 (Lemma 3.1, equations `(3.1)` and `(3.2)`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_18633

open Filter MeasureTheory Set
open scoped Topology

/-! ### Private algebraic helpers -/

/-- Evaluation of the FLRW scale factor in the de Sitter case $\sigma = -1$. -/
lemma flrwScale_eq_exp (n : ℕ) (a₀ H t : ℝ) :
    flrwScale n a₀ (-1) H t = a₀ * Real.exp (H * t) := by rw [flrwScale_def]; simp

/-- Evaluation of the FLRW scale factor in the power-law case $\sigma \ne -1$. -/
lemma flrwScale_eq_rpow {n : ℕ} {a₀ σ H t : ℝ} (hσ : σ ≠ -1) :
    flrwScale n a₀ σ H t =
      a₀ * (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ (2 / ((n : ℝ) * (1 + σ))) := by
  rw [flrwScale_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hσ

/-- Positivity of the affine base $1 + n(1+\sigma)Ht/2$ for $t \ge 0$ when $(1+\sigma)H \ge 0$. -/
lemma flrwBase_pos_of_nonneg {n : ℕ} {σ H t : ℝ}
    (hn : 1 ≤ n) (hσH : 0 ≤ (1 + σ) * H) (ht : 0 ≤ t) :
    0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod : 0 ≤ (n : ℝ) * ((1 + σ) * H) * t / 2 := by positivity
  linarith

private lemma flrwBase_pos_of_lt_finiteEnd {n : ℕ} {σ H t : ℝ}
    (hn : 1 ≤ n) (hσH : (1 + σ) * H < 0) (ht : t < flrwFiniteEnd n σ H) :
    0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2 := by
  rw [flrwFiniteEnd_def, ite_eq_left_iff.mpr fun h ↦ absurd hσH h] at ht
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hden : (n : ℝ) * (1 + σ) * H < 0 := by nlinarith
  have hmul := mul_lt_mul_of_neg_left ht hden
  rw [mul_neg, mul_div_cancel₀ _ hden.ne] at hmul; linarith

private lemma flrwScale_pos_of_base_pos {n : ℕ} {a₀ σ H t : ℝ}
    (ha₀ : 0 < a₀) (hB : 0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2) :
    0 < flrwScale n a₀ σ H t := by
  by_cases hσ : σ = -1
  · subst hσ; rw [flrwScale_eq_exp]; exact mul_pos ha₀ (Real.exp_pos _)
  · rw [flrwScale_eq_rpow hσ]; exact mul_pos ha₀ (Real.rpow_pos_of_pos hB _)

private lemma flrwScale_contDiffOn_of_base_pos {n : ℕ} {a₀ σ H : ℝ} {s : Set ℝ}
    (hs : ∀ t ∈ s, 0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2) :
    ContDiffOn ℝ 2 (flrwScale n a₀ σ H) s := by
  by_cases hσ : σ = -1
  · subst hσ
    rw [show flrwScale n a₀ (-1) H = fun t ↦ a₀ * Real.exp (H * t) from
      funext (flrwScale_eq_exp n a₀ H)]
    exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn
  · rw [show flrwScale n a₀ σ H =
        fun t ↦ a₀ * (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ (2 / ((n : ℝ) * (1 + σ))) from
      funext fun _ ↦ flrwScale_eq_rpow hσ]
    have hB : ContDiff ℝ 2 (fun t ↦ 1 + (n : ℝ) * (1 + σ) * H * t / 2) :=
      contDiff_const.add ((contDiff_const.mul contDiff_id).div_const 2)
    exact fun t ht ↦
      (contDiffAt_const.mul (hB.contDiffAt.rpow_const_of_ne (hs t ht).ne')).contDiffWithinAt

/-! ### Section 1: FLRW scale factor and curved mass identities -/

/-- The finite lifespan $T_0 = -\frac{2}{n(1+\sigma)H}$ is strictly positive when $n \ge 1$ and
$(1+\sigma)H < 0$. -/
lemma flrwFiniteEnd_pos {n : ℕ} {σ H : ℝ} (hn : 1 ≤ n) (hσH : (1 + σ) * H < 0) :
    0 < flrwFiniteEnd n σ H := by
  rw [flrwFiniteEnd_def, ite_eq_left_iff.mpr fun h ↦ absurd hσH h]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact neg_pos.mpr (div_neg_of_pos_of_neg two_pos (by nlinarith))

/-- Positivity of the FLRW scale factor $a(t)$ on $[0, \infty)$ when $(1 + \sigma) H \ge 0$. -/
lemma flrwScale_pos {n : ℕ} {a₀ σ H t : ℝ}
    (hn : 1 ≤ n) (ha₀ : 0 < a₀) (hσH : 0 ≤ (1 + σ) * H) (ht : 0 ≤ t) :
    0 < flrwScale n a₀ σ H t :=
  flrwScale_pos_of_base_pos ha₀ (flrwBase_pos_of_nonneg hn hσH ht)

/-- Positivity of the FLRW scale factor $a(t)$ for $t < T_0$ when $(1 + \sigma) H < 0$. -/
lemma flrwScale_pos_of_lt_finiteEnd {n : ℕ} {a₀ σ H t : ℝ}
    (hn : 1 ≤ n) (ha₀ : 0 < a₀) (hσH : (1 + σ) * H < 0) (ht : t < flrwFiniteEnd n σ H) :
    0 < flrwScale n a₀ σ H t :=
  flrwScale_pos_of_base_pos ha₀ (flrwBase_pos_of_lt_finiteEnd hn hσH ht)

/-- $C^2$ regularity of the FLRW scale factor $a(t)$ on $[0, \infty)$ when $(1+\sigma)H \ge 0$. -/
lemma flrwScale_contDiff {n : ℕ} {a₀ σ H : ℝ} (hn : 1 ≤ n) (hσH : 0 ≤ (1 + σ) * H) :
    ContDiffOn ℝ 2 (flrwScale n a₀ σ H) (Ici 0) :=
  flrwScale_contDiffOn_of_base_pos fun _ ht ↦ flrwBase_pos_of_nonneg hn hσH ht

/-- $C^2$ regularity of the FLRW scale factor $a(t)$ on $[0, T_0)$ when $(1+\sigma)H < 0$. -/
lemma flrwScale_contDiff_Ico {n : ℕ} {a₀ σ H : ℝ} (hn : 1 ≤ n) (hσH : (1 + σ) * H < 0) :
    ContDiffOn ℝ 2 (flrwScale n a₀ σ H) (Ico 0 (flrwFiniteEnd n σ H)) :=
  flrwScale_contDiffOn_of_base_pos fun _ ht ↦ flrwBase_pos_of_lt_finiteEnd hn hσH ht.2

private lemma flrwScale_hasDerivAt_of_ne {n : ℕ} {a₀ σ H t : ℝ}
    (hn : 1 ≤ n) (hσ : σ ≠ -1) (hB : 0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2) :
    HasDerivAt (flrwScale n a₀ σ H)
      (a₀ * H * (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ (2 / ((n : ℝ) * (1 + σ)) - 1)) t := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1σ : 1 + σ ≠ 0 := fun h ↦ hσ (by linarith)
  rw [show flrwScale n a₀ σ H =
      fun s ↦ a₀ * (1 + (n : ℝ) * (1 + σ) * H * s / 2) ^ (2 / ((n : ℝ) * (1 + σ))) from
    funext fun _ ↦ flrwScale_eq_rpow hσ]
  have hlin : HasDerivAt (fun s ↦ 1 + (n : ℝ) * (1 + σ) * H * s / 2)
      ((n : ℝ) * (1 + σ) * H / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul ((n : ℝ) * (1 + σ) * H) |>.div_const 2).const_add 1
  convert (hlin.rpow_const (Or.inl hB.ne')).const_mul a₀ using 1
  field_simp [hn0, h1σ]

/-- Exact Hubble ratio identity $\frac{\dot{a}(t)}{a(t)} = H (a(t) / a_0)^{-n(1+\sigma)/2}$ for
the FLRW scale factor. -/
theorem flrwScale_deriv_div {n : ℕ} {a₀ σ H t : ℝ}
    (hn : 1 ≤ n) (ha₀ : 0 < a₀) (hB : 0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2) :
    deriv (flrwScale n a₀ σ H) t / flrwScale n a₀ σ H t =
      H * (flrwScale n a₀ σ H t / a₀) ^ (-((n : ℝ) * (1 + σ) / 2)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hσ : σ = -1
  · subst hσ
    have heq : flrwScale n a₀ (-1) H = fun s ↦ a₀ * Real.exp (H * s) :=
      funext (flrwScale_eq_exp n a₀ H)
    have hd : HasDerivAt (flrwScale n a₀ (-1) H) (a₀ * (Real.exp (H * t) * H)) t := by
      rw [heq]; simpa using ((hasDerivAt_id t).const_mul H).exp.const_mul a₀
    rw [hd.deriv, heq]
    simp only [add_neg_cancel, mul_zero, zero_div, neg_zero, Real.rpow_zero, mul_one]
    field_simp [ha₀.ne', Real.exp_ne_zero (H * t)]
  · have h1σ : 1 + σ ≠ 0 := fun h ↦ hσ (by linarith)
    set α : ℝ := (n : ℝ) * (1 + σ)
    have hα : α ≠ 0 := mul_ne_zero hn_ne h1σ
    set B : ℝ := 1 + α * H * t / 2
    change 0 < B at hB
    rw [(flrwScale_hasDerivAt_of_ne hn hσ hB).deriv, flrwScale_eq_rpow hσ]
    have hB_pow : B ^ (2 / α) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have hdiv : a₀ * H * B ^ (2 / α - 1) / (a₀ * B ^ (2 / α)) = H * B ^ (-1 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hB]; field_simp [ha₀.ne', hB_pow]
    have hrhs : (a₀ * B ^ (2 / α) / a₀) ^ (-(α / 2)) = B ^ (-1 : ℝ) := by
      rw [mul_div_cancel_left₀ _ ha₀.ne', ← Real.rpow_mul hB.le]; congr 1; field_simp [hα]
    rw [hdiv, ← hrhs]

/-- Exact formula $M^2(t) = m^2 + \sigma (nH/2c)^2 (1 + n(1+\sigma)Ht/2)^{-2}$ for the squared
curved mass of the FLRW scale factor. -/
theorem curvedMassSqReal_flrwScale {n : ℕ} {c mSq a₀ σ H t : ℝ}
    (hn : 1 ≤ n) (hc : c ≠ 0) (ha₀ : 0 < a₀) (hB : 0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2) :
    curvedMassSqReal c mSq n (flrwScale n a₀ σ H) t = flrwCurvedMassSq n c mSq σ H t := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [curvedMassSqReal_def, flrwCurvedMassSq_def]
  by_cases hσ : σ = -1
  · subst hσ
    have heq : flrwScale n a₀ (-1) H = fun s ↦ a₀ * Real.exp (H * s) :=
      funext (flrwScale_eq_exp n a₀ H)
    have hd1 : deriv (flrwScale n a₀ (-1) H) = fun s ↦ a₀ * (Real.exp (H * s) * H) := by
      ext s; rw [heq]
      exact (by simpa using ((hasDerivAt_id s).const_mul H).exp.const_mul a₀ :
        HasDerivAt (fun r ↦ a₀ * Real.exp (H * r)) (a₀ * (Real.exp (H * s) * H)) s).deriv
    have hd2 : deriv (fun s ↦ a₀ * (Real.exp (H * s) * H)) t =
        a₀ * (Real.exp (H * t) * H * H) :=
      (by simpa using (((hasDerivAt_id t).const_mul H).exp.mul_const H).const_mul a₀ :
        HasDerivAt (fun s ↦ a₀ * (Real.exp (H * s) * H))
          (a₀ * (Real.exp (H * t) * H * H)) t).deriv
    rw [hd1, hd2, heq]; simp only [add_neg_cancel, mul_zero]; norm_num
    field_simp [ha₀.ne', hc, Real.exp_ne_zero (H * t)]; ring
  · have h1σ : 1 + σ ≠ 0 := fun h ↦ hσ (by linarith)
    set α : ℝ := (n : ℝ) * (1 + σ)
    have hα : α ≠ 0 := mul_ne_zero hn_ne h1σ
    set B : ℝ → ℝ := fun s ↦ 1 + α * H * s / 2
    change 0 < B t at hB
    have hB_open : IsOpen {s : ℝ | 0 < B s} :=
      isOpen_lt continuous_const
        (continuous_const.add ((continuous_const.mul continuous_id).div_const 2))
    have hev : deriv (flrwScale n a₀ σ H) =ᶠ[𝓝 t] fun s ↦ a₀ * H * B s ^ (2 / α - 1) := by
      filter_upwards [hB_open.mem_nhds hB] with s hs
      exact (flrwScale_hasDerivAt_of_ne hn hσ hs).deriv
    have hB_deriv : HasDerivAt B (α * H / 2) t := by
      simpa [B] using (((hasDerivAt_id t).const_mul (α * H)).div_const 2).const_add 1
    have hd2 : deriv (deriv (flrwScale n a₀ σ H)) t =
        a₀ * H * ((2 / α - 1) * B t ^ (2 / α - 2) * (α * H / 2)) := by
      rw [hev.deriv_eq]
      have hr := (hB_deriv.rpow_const (p := 2 / α - 1) (Or.inl hB.ne')).const_mul (a₀ * H)
      convert hr.deriv using 2
      rw [show 2 / α - 1 - 1 = 2 / α - 2 by ring]
      ring
    rw [hev.self_of_nhds, hd2, flrwScale_eq_rpow hσ]
    have hB_pow : B t ^ (2 / α) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have hq1 : a₀ * H * B t ^ (2 / α - 1) / (a₀ * B t ^ (2 / α)) = H * B t ^ (-1 : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hB]; field_simp [ha₀.ne', hB_pow]
    have hq2 : a₀ * H * ((2 / α - 1) * B t ^ (2 / α - 2) * (α * H / 2)) / (a₀ * B t ^ (2 / α)) =
        H ^ 2 * (1 - α / 2) * B t ^ (-2 : ℝ) := by
      rw [show 2 / α - 2 = 2 / α + (-2 : ℝ) by ring, Real.rpow_add hB]
      field_simp [ha₀.ne', hB_pow, hα]
    rw [hq1, hq2]
    have hz1 : (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ (-2 : ℤ) = (B t ^ (-1 : ℝ)) ^ 2 := by
      change B t ^ (-2 : ℤ) = (B t ^ (-1 : ℝ)) ^ 2
      rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
    have hz2 : B t ^ (-2 : ℝ) = (B t ^ (-1 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
    rw [hz1, hz2]; simp only [α]; field_simp [hc]; ring

private lemma flrwBase_zpow_bounds {n : ℕ} {σ H t : ℝ}
    (hn : 1 ≤ n) (hσH : 0 < (1 + σ) * H) (ht : 0 ≤ t) :
    0 < (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ (-2 : ℤ) ∧
      (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ (-2 : ℤ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod : 0 ≤ (n : ℝ) * ((1 + σ) * H) * t / 2 := by positivity
  have hB1 : 1 ≤ 1 + (n : ℝ) * (1 + σ) * H * t / 2 := by linarith
  have hB0 : 0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2 := by linarith
  rw [zpow_neg, zpow_ofNat]
  exact ⟨inv_pos.mpr (sq_pos_of_pos hB0), inv_le_one_of_one_le₀ (by nlinarith)⟩

private lemma flrwBase_zpow_ge_one_of_lt {n : ℕ} {σ H t : ℝ}
    (hn : 1 ≤ n) (hσH : (1 + σ) * H < 0) (ht0 : 0 ≤ t) (ht : t < flrwFiniteEnd n σ H) :
    1 ≤ (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ (-2 : ℤ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hB0 := flrwBase_pos_of_lt_finiteEnd hn hσH ht
  have hprod : (n : ℝ) * ((1 + σ) * H) * t / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn_pos.le hσH.le) ht0)
      zero_le_two
  have hB1 : 1 + (n : ℝ) * (1 + σ) * H * t / 2 ≤ 1 := by linarith
  rw [zpow_neg, zpow_ofNat]; exact (one_le_inv₀ (sq_pos_of_pos hB0)).mpr (by nlinarith)

private lemma flrwBase_inv_sq_tendsto {n : ℕ} {σ H : ℝ}
    (hn : 1 ≤ n) (hσH : (1 + σ) * H < 0) :
    Filter.Tendsto (fun t ↦ ((1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ 2)⁻¹)
      (nhdsWithin (flrwFiniteEnd n σ H) (Iio (flrwFiniteEnd n σ H))) Filter.atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1σ : 1 + σ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hσH; exact lt_irrefl 0 hσH
  have hH : H ≠ 0 := by rintro rfl; simp at hσH
  set T₀ := flrwFiniteEnd n σ H
  have hT₀ : 1 + (n : ℝ) * (1 + σ) * H * T₀ / 2 = 0 := by
    dsimp [T₀]; rw [flrwFiniteEnd_def, ite_eq_left_iff.mpr fun h ↦ absurd hσH h]
    field_simp [hn_pos.ne', h1σ, hH]; ring
  have hB_tend : Filter.Tendsto (fun t ↦ (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ 2)
      (nhdsWithin T₀ (Iio T₀)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc_cont : Continuous (fun t : ℝ ↦ (1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ 2) := by
        fun_prop
      simpa [hT₀] using hc_cont.tendsto T₀ |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sq_pos_of_pos (flrwBase_pos_of_lt_finiteEnd hn hσH ht)
  exact Filter.Tendsto.inv_tendsto_nhdsGT_zero hB_tend

/-- Sign, monotonicity, and blow-up classification of the FLRW squared curved mass $M^2(t)$
across all six parameter regimes. -/
theorem flrwCurvedMassSq_cases {n : ℕ} {c mSq σ H : ℝ} (hn : 1 ≤ n) (hc : c ≠ 0) :
    ((H = 0 ∨ σ = 0) → ∀ t, flrwCurvedMassSq n c mSq σ H t = mSq) ∧
    ((H ≠ 0 ∧ σ = -1) → ∀ t, flrwCurvedMassSq n c mSq σ H t = mSq - ((n : ℝ) * H / (2 * c)) ^ 2) ∧
    ((0 < H ∧ 0 < σ) → ∀ t ≥ 0,
      mSq < flrwCurvedMassSq n c mSq σ H t ∧
        flrwCurvedMassSq n c mSq σ H t ≤ mSq + σ * ((n : ℝ) * H / (2 * c)) ^ 2) ∧
    ((0 < (1 + σ) * H ∧ σ < 0) → ∀ t ≥ 0,
      mSq + σ * ((n : ℝ) * H / (2 * c)) ^ 2 ≤ flrwCurvedMassSq n c mSq σ H t ∧
        flrwCurvedMassSq n c mSq σ H t < mSq) ∧
    ((H < 0 ∧ 0 < σ) →
      (∀ t ∈ Ico 0 (flrwFiniteEnd n σ H),
        mSq + σ * ((n : ℝ) * H / (2 * c)) ^ 2 ≤ flrwCurvedMassSq n c mSq σ H t) ∧
      Filter.Tendsto (flrwCurvedMassSq n c mSq σ H)
        (nhdsWithin (flrwFiniteEnd n σ H) (Iio (flrwFiniteEnd n σ H))) Filter.atTop) ∧
    (((1 + σ) * H < 0 ∧ σ < 0) →
      (∀ t ∈ Ico 0 (flrwFiniteEnd n σ H),
        flrwCurvedMassSq n c mSq σ H t ≤ mSq + σ * ((n : ℝ) * H / (2 * c)) ^ 2) ∧
      Filter.Tendsto (flrwCurvedMassSq n c mSq σ H)
        (nhdsWithin (flrwFiniteEnd n σ H) (Iio (flrwFiniteEnd n σ H))) Filter.atBot) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcoeff_pos : ∀ {H' : ℝ}, H' ≠ 0 → 0 < ((n : ℝ) * H' / (2 * c)) ^ 2 := fun hH' ↦
    sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hn_pos.ne' hH') (mul_ne_zero two_ne_zero hc))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl) t <;> simp [flrwCurvedMassSq_def]
  · rintro ⟨_, rfl⟩ t; simp [flrwCurvedMassSq_def]; ring
  · rintro ⟨hH, hσ⟩ t ht
    have h1σ : 0 < 1 + σ := by linarith
    obtain ⟨hz0, hz1⟩ := flrwBase_zpow_bounds hn (mul_pos h1σ hH) ht
    have hC : 0 < σ * ((n : ℝ) * H / (2 * c)) ^ 2 := mul_pos hσ (hcoeff_pos hH.ne')
    rw [flrwCurvedMassSq_def]; exact ⟨by linarith [mul_pos hC hz0], by nlinarith⟩
  · rintro ⟨hσH, hσ⟩ t ht
    have hH : H ≠ 0 := by rintro rfl; simp at hσH
    obtain ⟨hz0, hz1⟩ := flrwBase_zpow_bounds hn hσH ht
    have hC : σ * ((n : ℝ) * H / (2 * c)) ^ 2 < 0 := mul_neg_of_neg_of_pos hσ (hcoeff_pos hH)
    rw [flrwCurvedMassSq_def]; exact ⟨by nlinarith, by linarith [mul_neg_of_neg_of_pos hC hz0]⟩
  · rintro ⟨hH, hσ⟩
    have hσH : (1 + σ) * H < 0 := mul_neg_of_pos_of_neg (by linarith) hH
    have hC : 0 < σ * ((n : ℝ) * H / (2 * c)) ^ 2 := mul_pos hσ (hcoeff_pos hH.ne)
    have heq : flrwCurvedMassSq n c mSq σ H =
        fun t ↦ σ * ((n : ℝ) * H / (2 * c)) ^ 2 *
          ((1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ 2)⁻¹ + mSq := by
      ext t; rw [flrwCurvedMassSq_def, zpow_neg, zpow_ofNat]; ring
    refine ⟨fun t ht ↦ ?_, heq ▸ (Filter.Tendsto.const_mul_atTop hC
      (flrwBase_inv_sq_tendsto hn hσH)).atTop_add tendsto_const_nhds⟩
    have hz1 := flrwBase_zpow_ge_one_of_lt hn hσH ht.1 ht.2
    rw [flrwCurvedMassSq_def]; nlinarith
  · rintro ⟨hσH, hσ⟩
    have hH : H ≠ 0 := by rintro rfl; simp at hσH
    have hC : σ * ((n : ℝ) * H / (2 * c)) ^ 2 < 0 := mul_neg_of_neg_of_pos hσ (hcoeff_pos hH)
    have heq : flrwCurvedMassSq n c mSq σ H =
        fun t ↦ σ * ((n : ℝ) * H / (2 * c)) ^ 2 *
          ((1 + (n : ℝ) * (1 + σ) * H * t / 2) ^ 2)⁻¹ + mSq := by
      ext t; rw [flrwCurvedMassSq_def, zpow_neg, zpow_ofNat]; ring
    refine ⟨fun t ht ↦ ?_, heq ▸ (Filter.Tendsto.const_mul_atTop_of_neg hC
      (flrwBase_inv_sq_tendsto hn hσH)).atBot_add tendsto_const_nhds⟩
    have hz1 := flrwBase_zpow_ge_one_of_lt hn hσH ht.1 ht.2
    rw [flrwCurvedMassSq_def]; nlinarith

/-- Characterization of the infinite-lifespan condition $T_0 = \infty$ (`0 ≤ (1 + σ) * H`):
$H = 0$, $(H \ne 0 \land \sigma = -1)$, $(H > 0 \land \sigma > -1)$, or
$(H < 0 \land \sigma < -1)$. -/
theorem flrw_t0_infinite_iff (σ H : ℝ) :
    0 ≤ (1 + σ) * H ↔
      (H = 0) ∨ (H ≠ 0 ∧ σ = -1) ∨ (0 < H ∧ -1 < σ) ∨ (H < 0 ∧ σ < -1) := by
  constructor
  · intro hσH
    by_cases hH : H = 0
    · exact Or.inl hH
    · by_cases hσ : σ = -1
      · exact Or.inr (Or.inl ⟨hH, hσ⟩)
      · rcases lt_or_gt_of_ne hH with hHneg | hHpos
        · have h1σ : 1 + σ ≤ 0 := nonpos_of_mul_nonneg_left hσH hHneg
          exact Or.inr (Or.inr (Or.inr ⟨hHneg, lt_of_le_of_ne (by linarith) hσ⟩))
        · have h1σ : 0 ≤ 1 + σ := nonneg_of_mul_nonneg_left hσH hHpos
          exact Or.inr (Or.inr (Or.inl ⟨hHpos, lt_of_le_of_ne (by linarith) (Ne.symm hσ)⟩))
  · rintro (rfl | ⟨_, rfl⟩ | ⟨hH, hσ⟩ | ⟨hH, hσ⟩)
    · simp
    · simp
    · exact mul_nonneg (by linarith) hH.le
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hH.le

/-- Parameter-regime elimination `(Proof-Cor-3-1000)`: under the curved-mass bounds
$M^2(t) \le 0$ and $N^2 + M^2(t) \ge 0$ on $[0, T_0)$, Lemma 3.1 (3)(v)–(vi) eliminates the
three finite-lifespan regimes $(H < 0 \land \sigma > 0)$, $(H > 0 \land \sigma < -1)$, and
$(H < 0 \land -1 < \sigma < 0)$. -/
theorem flrw_regime_elimination {n : ℕ} {c mSq σ H N : ℝ}
    (hn : 1 ≤ n) (hc : c ≠ 0)
    (hM_le : ∀ t ∈ Ico 0 (flrwFiniteEnd n σ H), flrwCurvedMassSq n c mSq σ H t ≤ 0)
    (hNM : ∀ t ∈ Ico 0 (flrwFiniteEnd n σ H), 0 ≤ N ^ 2 + flrwCurvedMassSq n c mSq σ H t) :
    ¬ (H < 0 ∧ 0 < σ) ∧ ¬ (0 < H ∧ σ < -1) ∧ ¬ (H < 0 ∧ -1 < σ ∧ σ < 0) := by
  obtain ⟨_, _, _, _, h_v, h_vi⟩ :=
    flrwCurvedMassSq_cases (n := n) (c := c) (mSq := mSq) (σ := σ) (H := H) hn hc
  have hIco_mem : ∀ {T₀ : ℝ}, 0 < T₀ → Ico (0 : ℝ) T₀ ∈ nhdsWithin T₀ (Iio T₀) :=
    fun hT₀ ↦ Filter.mem_of_superset (Ioo_mem_nhdsLT hT₀) Ioo_subset_Ico_self
  have hnot_vi : (1 + σ) * H < 0 → σ < 0 → False := by
    intro hσH hσ
    have hT₀ : 0 < flrwFiniteEnd n σ H := flrwFiniteEnd_pos hn hσH
    have htend := (h_vi ⟨hσH, hσ⟩).2
    have hev_lt : ∀ᶠ t in nhdsWithin (flrwFiniteEnd n σ H) (Iio (flrwFiniteEnd n σ H)),
        flrwCurvedMassSq n c mSq σ H t < -(N ^ 2) :=
      htend.eventually (eventually_lt_atBot (-(N ^ 2)))
    obtain ⟨t, ht_lt, ht_mem⟩ := (hev_lt.and (hIco_mem hT₀)).exists
    linarith [hNM t ht_mem]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hH, hσ⟩
    have hσH : (1 + σ) * H < 0 := mul_neg_of_pos_of_neg (by linarith) hH
    have hT₀ : 0 < flrwFiniteEnd n σ H := flrwFiniteEnd_pos hn hσH
    have htend := (h_v ⟨hH, hσ⟩).2
    have hev_gt : ∀ᶠ t in nhdsWithin (flrwFiniteEnd n σ H) (Iio (flrwFiniteEnd n σ H)),
        0 < flrwCurvedMassSq n c mSq σ H t :=
      htend.eventually (eventually_gt_atTop (0 : ℝ))
    obtain ⟨t, ht_gt, ht_mem⟩ := (hev_gt.and (hIco_mem hT₀)).exists
    linarith [hM_le t ht_mem]
  · rintro ⟨hH, hσ⟩
    exact hnot_vi (mul_neg_of_neg_of_pos (by linarith) hH) (by linarith)
  · rintro ⟨hH, hσ1, hσ2⟩
    exact hnot_vi (mul_neg_of_pos_of_neg (by linarith) hH) hσ2

/-- Combined regime classification: combining `flrw_regime_elimination` with exclusion of
$(H < 0 \land \sigma = 0)$ (where $a$ vanishes at $T_0 = -2/(nH)$) leaves only the four
infinite-lifespan regimes. -/
theorem flrw_regime_classification {n : ℕ} {c mSq σ H N : ℝ}
    (hn : 1 ≤ n) (hc : c ≠ 0)
    (hM_le : ∀ t ∈ Ico 0 (flrwFiniteEnd n σ H), flrwCurvedMassSq n c mSq σ H t ≤ 0)
    (hNM : ∀ t ∈ Ico 0 (flrwFiniteEnd n σ H), 0 ≤ N ^ 2 + flrwCurvedMassSq n c mSq σ H t)
    (hnot_crunch0 : ¬ (H < 0 ∧ σ = 0)) :
    (H = 0) ∨ (H ≠ 0 ∧ σ = -1) ∨ (0 < H ∧ -1 < σ) ∨ (H < 0 ∧ σ < -1) := by
  obtain ⟨h1, h2, h3⟩ := flrw_regime_elimination hn hc hM_le hNM
  rw [← flrw_t0_infinite_iff]
  by_contra hlt
  push Not at hlt
  rcases lt_trichotomy H 0 with hHneg | rfl | hHpos
  · have h1σ : 0 < 1 + σ := pos_of_mul_neg_left hlt hHneg.le
    rcases lt_trichotomy σ 0 with hσneg | rfl | hσpos
    · exact h3 ⟨hHneg, by linarith, hσneg⟩
    · exact hnot_crunch0 ⟨hHneg, rfl⟩
    · exact h1 ⟨hHneg, hσpos⟩
  · simp at hlt
  · have h1σ : 1 + σ < 0 := neg_of_mul_neg_left hlt hHpos.le
    exact h2 ⟨hHpos, by linarith⟩

/-- The squared curved mass vanishes at the sign-change time $T_1$ when $(1+\sigma)H < 0$,
$\sigma < 0$, and $m > \sqrt{|\sigma|} n |H| / (2c)$. -/
theorem flrwCurvedMassSq_sign_change {n : ℕ} {c m σ H : ℝ}
    (hn : 1 ≤ n) (hc : 0 < c) (hσH : (1 + σ) * H < 0) (hσ : σ < 0)
    (hm : Real.sqrt |σ| * (n : ℝ) * |H| / (2 * c) < m) :
    flrwCurvedMassSq n c (m ^ 2) σ H (flrwSignChangeTime n σ H c m) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1σ : 1 + σ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hσH; exact lt_irrefl 0 hσH
  have hH : H ≠ 0 := by rintro rfl; simp at hσH
  have hm_pos : 0 < m := lt_of_le_of_lt (by positivity) hm
  rw [flrwCurvedMassSq_def, flrwSignChangeTime_def]
  have hB : 1 + (n : ℝ) * (1 + σ) * H *
      (-(2 / ((n : ℝ) * (1 + σ) * H)) * (1 - Real.sqrt |σ| * (n : ℝ) * |H| / (2 * c * m))) / 2 =
      Real.sqrt |σ| * (n : ℝ) * |H| / (2 * c * m) := by
    field_simp [hn_pos.ne', h1σ, hH, hc.ne', hm_pos.ne']; ring
  rw [hB, zpow_neg, zpow_ofNat]
  simp only [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg σ), sq_abs]
  rw [abs_of_neg hσ]; field_simp [hσ.ne, hn_pos.ne', hH, hc.ne', hm_pos.ne']; ring

/-! ### Section 2: Explicit characteristic light-cone radius formulas -/

private lemma charRadius_of_hasDerivAt {c r₀ t : ℝ} {a F : ℝ → ℝ}
    (ha_cont : ContinuousOn a (uIcc 0 t)) (ha_ne : ∀ s ∈ uIcc 0 t, a s ≠ 0)
    (hF0 : F 0 = 0) (hF_deriv : ∀ s ∈ uIcc 0 t, HasDerivAt F (c / a s) s) :
    charRadius c a r₀ t = r₀ + F t := by
  rw [charRadius_def]
  have hint : IntervalIntegrable (fun s ↦ c / a s) volume 0 t :=
    (ContinuousOn.div continuousOn_const ha_cont ha_ne).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint, hF0, sub_zero]

/-- Characteristic radius in Minkowski space ($H = 0$): $r(t) = r_0 + c t / a_0$. -/
theorem charRadius_flrwScale_zero {n : ℕ} {c a₀ σ H r₀ t : ℝ}
    (ha₀ : 0 < a₀) (hH : H = 0) :
    charRadius c (flrwScale n a₀ σ H) r₀ t = r₀ + c * t / a₀ := by
  have ha : flrwScale n a₀ σ H = fun _ ↦ a₀ := by
    ext s; rw [flrwScale_def, hH]; split_ifs <;> simp
  rw [charRadius_of_hasDerivAt (F := fun s ↦ c * s / a₀)
    (by rw [ha]; exact continuousOn_const) (by rw [ha]; intro _ _; exact ha₀.ne')
    (by simp) (fun s _ ↦ ?_)]
  rw [ha]; simpa using ((hasDerivAt_id s).const_mul c).div_const a₀

/-- Characteristic radius in de Sitter spacetime ($H \ne 0$, $\sigma = -1$):
$r(t) = r_0 + \frac{c}{a_0 H}(1 - e^{-Ht})$. -/
theorem charRadius_flrwScale_deSitter {n : ℕ} {c a₀ σ H r₀ t : ℝ}
    (ha₀ : 0 < a₀) (hH : H ≠ 0) (hσ : σ = -1) :
    charRadius c (flrwScale n a₀ σ H) r₀ t =
      r₀ + c / (a₀ * H) * (1 - Real.exp (-H * t)) := by
  subst hσ
  have ha : flrwScale n a₀ (-1) H = fun s ↦ a₀ * Real.exp (H * s) :=
    funext (flrwScale_eq_exp n a₀ H)
  rw [charRadius_of_hasDerivAt (F := fun s ↦ c / (a₀ * H) * (1 - Real.exp (-H * s)))
    (by rw [ha]; fun_prop) (by rw [ha]; intro s _; exact mul_ne_zero ha₀.ne' (Real.exp_ne_zero _))
    (by simp) (fun s _ ↦ ?_)]
  rw [ha]
  have hd : HasDerivAt (fun s ↦ c / (a₀ * H) * (1 - Real.exp (-H * s)))
      (c / (a₀ * H) * (-(Real.exp (-H * s) * (-H)))) s := by
    simpa using (((hasDerivAt_id s).const_mul (-H)).exp.const_sub 1).const_mul (c / (a₀ * H))
  convert hd using 1
  rw [neg_mul, Real.exp_neg]; field_simp [ha₀.ne', hH, Real.exp_ne_zero (H * s)]

/-- Contracting de Sitter form ($H < 0$, $\sigma = -1$) of the characteristic radius:
$r(t) = r_0 - \frac{c}{a_0 H}(e^{-Ht} - 1)$. -/
theorem charRadius_flrwScale_deSitter_neg {n : ℕ} {c a₀ σ H r₀ t : ℝ}
    (ha₀ : 0 < a₀) (hH : H < 0) (hσ : σ = -1) :
    charRadius c (flrwScale n a₀ σ H) r₀ t =
      r₀ - c / (a₀ * H) * (Real.exp (-H * t) - 1) := by
  rw [charRadius_flrwScale_deSitter ha₀ hH.ne hσ]; ring

/-- Non-exponential, non-conformal power-law form ($\sigma \ne -1$, $\sigma \ne -1 + 2/n$) of the
characteristic radius. -/
theorem charRadius_flrwScale_power {n : ℕ} {c a₀ σ H r₀ t : ℝ}
    (hn : 1 ≤ n) (ha₀ : 0 < a₀) (hH : H ≠ 0) (hσ1 : σ ≠ -1) (hσ2 : σ ≠ -1 + 2 / (n : ℝ))
    (ht : 0 ≤ t) (hB : 0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2) :
    charRadius c (flrwScale n a₀ σ H) r₀ t =
      r₀ + 2 * c / (a₀ * H * ((n : ℝ) * (1 + σ) - 2)) *
        ((flrwScale n a₀ σ H t / a₀) ^ ((n : ℝ) * (1 + σ) / 2 - 1) - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1σ : 1 + σ ≠ 0 := fun h ↦ hσ1 (by linarith)
  set α : ℝ := (n : ℝ) * (1 + σ)
  have hα : α ≠ 0 := mul_ne_zero hn_ne h1σ
  have hα2 : α - 2 ≠ 0 := by
    intro h; apply hσ2
    have h1 : (n : ℝ) * (1 + σ) = 2 := by linarith
    calc σ = (1 + σ) - 1 := by ring
      _ = ((n : ℝ) * (1 + σ)) / (n : ℝ) - 1 := by field_simp [hn_ne]
      _ = -1 + 2 / (n : ℝ) := by rw [h1]; ring
  set B : ℝ → ℝ := fun s ↦ 1 + α * H * s / 2
  change 0 < B t at hB
  have hB_uIcc : ∀ s ∈ uIcc 0 t, 0 < B s := by
    intro s hs; rw [uIcc_of_le ht] at hs
    by_cases hαH : 0 ≤ α * H
    · have : 0 ≤ α * H * s / 2 := mul_nonneg (mul_nonneg hαH hs.1) (by norm_num)
      dsimp [B]; linarith
    · push Not at hαH
      have : α * H * t ≤ α * H * s := mul_le_mul_of_nonpos_left hs.2 hαH.le
      dsimp [B] at hB ⊢; linarith
  have ha : flrwScale n a₀ σ H = fun s ↦ a₀ * B s ^ (2 / α) :=
    funext fun _ ↦ flrwScale_eq_rpow hσ1
  set F : ℝ → ℝ := fun s ↦ 2 * c / (a₀ * H * (α - 2)) * (B s ^ (1 - 2 / α) - 1)
  rw [charRadius_of_hasDerivAt (F := F)
    (by
      rw [ha]; intro s hs
      have hBc : ContinuousWithinAt B (uIcc 0 t) s := by dsimp [B]; fun_prop
      exact ContinuousWithinAt.mul continuousWithinAt_const
        (ContinuousWithinAt.rpow_const hBc (Or.inl (hB_uIcc s hs).ne')))
    (by rw [ha]; intro s hs; exact mul_ne_zero ha₀.ne' (Real.rpow_pos_of_pos (hB_uIcc s hs) _).ne')
    (by simp [F, B]) (fun s hs ↦ ?_)]
  · dsimp [F]; rw [ha, mul_div_cancel_left₀ _ ha₀.ne', ← Real.rpow_mul hB.le]
    congr 2; field_simp [hα]
  · rw [ha]
    have hBs : HasDerivAt B (α * H / 2) s := by
      simpa [B] using (((hasDerivAt_id s).const_mul (α * H)).div_const 2).const_add 1
    have hd := ((hBs.rpow_const (p := 1 - 2 / α) (Or.inl (hB_uIcc s hs).ne')).sub_const 1).const_mul
      (2 * c / (a₀ * H * (α - 2)))
    convert hd using 1
    rw [show 1 - 2 / α - 1 = -(2 / α) by ring, Real.rpow_neg (hB_uIcc s hs).le]
    have hBp : B s ^ (2 / α) ≠ 0 := (Real.rpow_pos_of_pos (hB_uIcc s hs) _).ne'
    field_simp [ha₀.ne', hH, hα, hα2, hBp]

/-- Subcritical expanding form ($H > 0$, $-1 < \sigma < -1 + 2/n$) of the characteristic radius. -/
theorem charRadius_flrwScale_power_subcrit {n : ℕ} {c a₀ σ H r₀ t : ℝ}
    (hn : 1 ≤ n) (ha₀ : 0 < a₀) (hH : 0 < H) (hσ1 : -1 < σ) (hσ2 : σ < -1 + 2 / (n : ℝ))
    (ht : 0 ≤ t) :
    charRadius c (flrwScale n a₀ σ H) r₀ t =
      r₀ + 2 * c / (a₀ * H * (2 - (n : ℝ) * (1 + σ))) *
        (1 - (flrwScale n a₀ σ H t / a₀) ^ ((n : ℝ) * (1 + σ) / 2 - 1)) := by
  have hB : 0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2 :=
    flrwBase_pos_of_nonneg hn (mul_nonneg (by linarith) hH.le) ht
  rw [charRadius_flrwScale_power hn ha₀ hH.ne' (by linarith) hσ2.ne ht hB]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2α : 2 - (n : ℝ) * (1 + σ) ≠ 0 := by
    have : (n : ℝ) * (1 + σ) < (n : ℝ) * (2 / (n : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith) hn_pos
    have : (n : ℝ) * (2 / (n : ℝ)) = 2 := by field_simp [hn_pos.ne']
    linarith
  rw [show (n : ℝ) * (1 + σ) - 2 = -(2 - (n : ℝ) * (1 + σ)) by ring]
  field_simp [ha₀.ne', hH.ne', h2α]; ring

/-- Conformal critical form ($H > 0$, $\sigma = -1 + 2/n$) of the characteristic radius:
$r(t) = r_0 + \frac{c}{a_0 H}\log(1 + H t)$. -/
theorem charRadius_flrwScale_crit {n : ℕ} {c a₀ σ H r₀ t : ℝ}
    (hn : 1 ≤ n) (ha₀ : 0 < a₀) (hH : 0 < H) (hσ : σ = -1 + 2 / (n : ℝ)) (ht : 0 ≤ t) :
    charRadius c (flrwScale n a₀ σ H) r₀ t =
      r₀ + c / (a₀ * H) * Real.log (1 + H * t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hσ1 : σ ≠ -1 := by
    have : (0 : ℝ) < 2 / (n : ℝ) := by positivity
    linarith
  have h1σ : 1 + σ = 2 / (n : ℝ) := by linarith
  have hα : (n : ℝ) * (1 + σ) = 2 := by rw [h1σ]; field_simp [hn_pos.ne']
  have ha : flrwScale n a₀ σ H = fun s ↦ a₀ * (1 + H * s) := by
    ext s; rw [flrwScale_eq_rpow hσ1, hα, div_self two_ne_zero, Real.rpow_one]; ring
  have hpos_uIcc : ∀ s ∈ uIcc 0 t, 0 < 1 + H * s := by
    intro s hs; rw [uIcc_of_le ht] at hs; nlinarith [hs.1]
  rw [charRadius_of_hasDerivAt (F := fun s ↦ c / (a₀ * H) * Real.log (1 + H * s))
    (by rw [ha]; fun_prop) (by rw [ha]; intro s hs; exact mul_ne_zero ha₀.ne' (hpos_uIcc s hs).ne')
    (by simp) (fun s hs ↦ ?_)]
  rw [ha]
  have hd : HasDerivAt (fun s ↦ c / (a₀ * H) * Real.log (1 + H * s))
      (c / (a₀ * H) * (H / (1 + H * s))) s := by
    simpa using (((hasDerivAt_id s).const_mul H).const_add 1 |>.log
      (hpos_uIcc s hs).ne').const_mul (c / (a₀ * H))
  convert hd using 1; field_simp [ha₀.ne', hH.ne', (hpos_uIcc s hs).ne']

/-- Combined explicit formulas for the characteristic radius $r(t)$ across all six parameter
regimes. -/
theorem charRadius_flrwScale {n : ℕ} {c a₀ σ H r₀ t : ℝ}
    (hn : 1 ≤ n) (ha₀ : 0 < a₀) (ht : 0 ≤ t) :
    (H = 0 → charRadius c (flrwScale n a₀ σ H) r₀ t = r₀ + c * t / a₀) ∧
    ((0 < H ∧ σ = -1) → charRadius c (flrwScale n a₀ σ H) r₀ t =
      r₀ + c / (a₀ * H) * (1 - Real.exp (-H * t))) ∧
    ((H < 0 ∧ σ = -1) → charRadius c (flrwScale n a₀ σ H) r₀ t =
      r₀ - c / (a₀ * H) * (Real.exp (-H * t) - 1)) ∧
    (((0 < H ∧ σ ≠ -1 ∧ σ ≠ -1 + 2 / (n : ℝ)) ∨ (H < 0 ∧ σ < -1)) →
      0 < 1 + (n : ℝ) * (1 + σ) * H * t / 2 →
      charRadius c (flrwScale n a₀ σ H) r₀ t =
        r₀ + 2 * c / (a₀ * H * ((n : ℝ) * (1 + σ) - 2)) *
          ((flrwScale n a₀ σ H t / a₀) ^ ((n : ℝ) * (1 + σ) / 2 - 1) - 1)) ∧
    ((0 < H ∧ -1 < σ ∧ σ < -1 + 2 / (n : ℝ)) →
      charRadius c (flrwScale n a₀ σ H) r₀ t =
        r₀ + 2 * c / (a₀ * H * (2 - (n : ℝ) * (1 + σ))) *
          (1 - (flrwScale n a₀ σ H t / a₀) ^ ((n : ℝ) * (1 + σ) / 2 - 1))) ∧
    ((0 < H ∧ σ = -1 + 2 / (n : ℝ)) →
      charRadius c (flrwScale n a₀ σ H) r₀ t = r₀ + c / (a₀ * H) * Real.log (1 + H * t)) := by
  refine ⟨charRadius_flrwScale_zero ha₀, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hH, hσ⟩; exact charRadius_flrwScale_deSitter ha₀ hH.ne' hσ
  · rintro ⟨hH, hσ⟩; exact charRadius_flrwScale_deSitter_neg ha₀ hH hσ
  · rintro (⟨hH, hσ1, hσ2⟩ | ⟨hH, hσ⟩) hB
    · exact charRadius_flrwScale_power hn ha₀ hH.ne' hσ1 hσ2 ht hB
    · have hσ2 : σ ≠ -1 + 2 / (n : ℝ) := by
        have : (0 : ℝ) < 2 / (n : ℝ) := by positivity
        linarith
      exact charRadius_flrwScale_power hn ha₀ hH.ne hσ.ne hσ2 ht hB
  · rintro ⟨hH, hσ1, hσ2⟩; exact charRadius_flrwScale_power_subcrit hn ha₀ hH hσ1 hσ2 ht
  · rintro ⟨hH, hσ⟩; exact charRadius_flrwScale_crit hn ha₀ hH hσ ht

end Papers.arxiv_2505_18633
