module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.ContourEdges

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2505_14228.OscillatoryBounds
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Contour Decomposition and Low-Frequency Asymptotics for Shifted Zeta Zeros

This module assembles the rectangular contour decomposition of the shifted zeta-zero sum
$\mathcal{I}(x, y, \tau)$ (`arXiv:2505.14228v1`, Section 3) from the horizontal, right-vertical,
and left-vertical edge estimates in `ContourEdges`, proves the ordinate-perturbation and
bounded-height bounds, and deduces the unconditional low-frequency asymptotic
($0 \le \tau \le c x \log 2$) of Theorem 2 together with its
conditional dyadic consequence under `RiemannHypothesis` (Part 1).

## Main declarations

* `Papers.arxiv_2505_14228.exists_norm_shiftedZetaZeroSum_strip_le`,
  `Papers.arxiv_2505_14228.exists_norm_shiftedZetaZeroSum_le_on_compact`,
  `Papers.arxiv_2505_14228.exists_norm_shiftedZetaZeroSum_sub_shifted_le`,
  `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdIntervalIntegral_sub_shifted_le`: unit-strip,
  bounded-height, and good-ordinate perturbation bounds.
* `Papers.arxiv_2505_14228.exists_shiftedZetaZeroSum_good_ordinates_decomp`,
  `Papers.arxiv_2505_14228.exists_good_ordinates_shiftedZetaZeroSum_decomp`: master contour
  decomposition reducing $\mathcal{I}(x, y, \tau) - \int_x^y \frac{t^{-i\tau}}{2\pi}
  \log\frac{t}{2\pi}\,dt$ to $-\frac{1}{2\pi}\sum_{n\ge 2}\frac{\Lambda(n)}{n^{1+\eta}}
  \mathcal{L}(n)$ up to $O(e^{\tau/(2x)}((\log x)^2 + (\tau/x)\log x))$.
* `Papers.arxiv_2505_14228.exists_norm_shiftedZetaZeroSum_sub_intervalIntegral_le`: first part
  of Theorem 2, showing $\mathcal{I}(x, y, \tau) =
  \int_x^y \frac{t^{-i\tau}}{2\pi}\log\frac{t}{2\pi}\,dt + O((\log x)^2)$ uniformly on
  $2 \le x \le y \le K_y x$ and $0 \le \tau \le c x \log 2$ ($0 < c < 1$).
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau`,
  `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau_unrestricted`:
  first inequality of Corollary 1: $\sum_{x \le \gamma < 2x} \gamma^{-i\tau}
  \ll \frac{x\log x}{|\tau|} + (\log x)^2$ under `RiemannHypothesis` for
  $1 \le |\tau| \le c x \log 2$.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Section 3 (Eqs. (9)–(16), lines 254–352, 404–405):
    `exists_norm_shiftedZetaZeroSum_strip_le`, `exists_norm_shiftedZetaZeroSum_sub_shifted_le`,
    `exists_shiftedZetaZeroSum_good_ordinates_decomp`,
    `exists_good_ordinates_shiftedZetaZeroSum_decomp`.
  - Section 1, first part of Theorem 2 (lines 135–140):
    `exists_norm_shiftedZetaZeroSum_sub_intervalIntegral_le`.
  - Section 1, first part of Corollary 1 (lines 153–157):
    `exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau`,
    `exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau_unrestricted`.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Elementary Helpers and Perturbation Estimates -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [le_iff_lt_or_eq]; left
  rw [Real.lt_log_iff_exp_lt two_pos]
  have h1 : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp two_pos]
  linarith [Real.exp_one_gt_d9]

private lemma two_le_log_ten : (2 : ℝ) ≤ Real.log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos 1]

private lemma log_two_pi_le_two : Real.log (2 * π) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hp : π < 3.15 := by linarith [Real.pi_lt_d20]
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he.le 2, he2]

private lemma riemannZeta_ne_zero_of_re_neg_of_im_pos {s : ℂ} (hre : s.re < 0) (him : 0 < s.im) :
    riemannZeta s ≠ 0 := by
  intro h0
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at him
  have h1s0 : 1 - s ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hG1 : Gammaℝ s ≠ 0 := by
    rw [Gammaℝ_def]; refine mul_ne_zero (by simp [Real.pi_ne_zero]) (Gamma_ne_zero fun m hm ↦ ?_)
    have := congrArg Complex.im hm; simp at this; linarith
  have hζ1s : riemannZeta (1 - s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  rw [riemannZeta_def_of_ne_zero hs0] at h0
  have hc0 : completedRiemannZeta s = 0 := (div_eq_zero_iff.mp h0).resolve_right hG1
  have hc1 : completedRiemannZeta (1 - s) = 0 := by rw [completedRiemannZeta_one_sub, hc0]
  exact hζ1s (by rw [riemannZeta_def_of_ne_zero h1s0, hc1, zero_div])

private lemma norm_contourWeight_zetaZeroVal_le {x τ : ℝ} (hx : 0 < x) (hτ : 0 ≤ τ)
    {i : ZetaZeroIdx} (hi : x ≤ (zetaZeroVal i).im) :
    ‖(I * ((1 / 2 : ℂ) - zetaZeroVal i)) ^ (-(τ : ℂ) * I)‖ ≤ Real.exp (τ / (2 * x)) := by
  set ρ : ℂ := zetaZeroVal i
  have him : 0 < ρ.im := hx.trans_le hi
  have hstrip := zetaZeroVal_mem_criticalStrip i
  have hρ_eq : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * I := (Complex.re_add_im ρ).symm
  rw [← contourWeight_def, hρ_eq]
  rcases le_total ρ.re (1 / 2) with hle | hge
  · refine (norm_contourWeight_le_of_le_half him hle hτ).trans (Real.exp_le_exp.mpr ?_)
    have hnum : (1 / 2 - ρ.re) * τ ≤ (1 / 2) * τ :=
      mul_le_mul_of_nonneg_right (by linarith [hstrip.1]) hτ
    calc (1 / 2 - ρ.re) * τ / ρ.im
        ≤ (1 / 2) * τ / ρ.im := div_le_div_of_nonneg_right hnum him.le
      _ ≤ (1 / 2) * τ / x := div_le_div_of_nonneg_left (by positivity) hx hi
      _ = τ / (2 * x) := by ring
  · refine (norm_contourWeight_le_one_of_half_le him hge hτ).trans ?_
    exact Real.one_le_exp (by positivity)

/-- Unit-interval upper bound on `‖shiftedZetaZeroSum a b τ‖` for `2 ≤ a ≤ b ≤ a + 1` and
`0 ≤ τ`. -/
theorem exists_norm_shiftedZetaZeroSum_strip_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a b τ : ℝ,
      2 ≤ a → a ≤ b → b ≤ a + 1 → 0 ≤ τ →
        ‖shiftedZetaZeroSum a b τ‖ ≤ C * Real.exp (τ / (2 * a)) * Real.log b := by
  let C₀ : ℝ := 13 * (Real.log 162 / Real.log 2 + 1) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun a b τ ha hab hb1 hτ ↦ ?_⟩
  have ha0 : 0 < a := by linarith
  have hloga : Real.log 2 ≤ Real.log a := Real.log_le_log two_pos ha
  have hlogb : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  let F_ab := (finite_zetaZeroIdx_im_mem_Ico a b).toFinset
  let F_unit := (finite_zetaZeroIdx_im_mem_Icc a (a + 1)).toFinset
  have hsub : F_ab ⊆ F_unit := by
    intro i hi
    simp only [F_ab, F_unit, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ico, mem_Icc] at hi ⊢
    exact ⟨hi.1, hi.2.le.trans hb1⟩
  have hcard_le : (F_ab.card : ℝ) ≤ (F_unit.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hunit : (F_unit.card : ℝ) ≤ 13 * Real.log (36 * (a + 7)) :=
    Complex.zeroCount_strip_unit_le ha
  have hlog_bd : Real.log (36 * (a + 7)) ≤ (Real.log 162 / Real.log 2 + 1) * Real.log b := by
    have hmul : 36 * (a + 7) ≤ 162 * a := by linarith
    calc Real.log (36 * (a + 7))
        ≤ Real.log (162 * a) := Real.log_le_log (by positivity) hmul
      _ = Real.log 162 + Real.log a := Real.log_mul (by norm_num) ha0.ne'
      _ ≤ (Real.log 162 / Real.log 2) * Real.log a + Real.log a := by
          have h1 : Real.log 162 ≤ (Real.log 162 / Real.log 2) * Real.log a := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
            exact mul_le_mul_of_nonneg_left hloga (Real.log_nonneg (by norm_num))
          linarith
      _ = (Real.log 162 / Real.log 2 + 1) * Real.log a := by ring
      _ ≤ (Real.log 162 / Real.log 2 + 1) * Real.log b :=
          mul_le_mul_of_nonneg_left hlogb (by positivity)
  have hcard_bd : (F_ab.card : ℝ) ≤ C₀ * Real.log b := by
    calc (F_ab.card : ℝ) ≤ (F_unit.card : ℝ) := hcard_le
      _ ≤ 13 * Real.log (36 * (a + 7)) := hunit
      _ ≤ 13 * ((Real.log 162 / Real.log 2 + 1) * Real.log b) :=
          mul_le_mul_of_nonneg_left hlog_bd (by norm_num)
      _ ≤ C₀ * Real.log b := by dsimp [C₀]; nlinarith [hlog2_pos.trans_le (hloga.trans hlogb)]
  rw [shiftedZetaZeroSum_def]
  calc ‖∑ i ∈ F_ab, (I * ((1 / 2 : ℂ) - zetaZeroVal i)) ^ (-(τ : ℂ) * I)‖
      ≤ ∑ i ∈ F_ab, ‖(I * ((1 / 2 : ℂ) - zetaZeroVal i)) ^ (-(τ : ℂ) * I)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ F_ab, Real.exp (τ / (2 * a)) := Finset.sum_le_sum fun i hi ↦
        norm_contourWeight_zetaZeroVal_le ha0 hτ
          ((finite_zetaZeroIdx_im_mem_Ico a b).mem_toFinset.mp hi).1
    _ = (F_ab.card : ℝ) * Real.exp (τ / (2 * a)) := by simp
    _ ≤ (C₀ * Real.log b) * Real.exp (τ / (2 * a)) :=
        mul_le_mul_of_nonneg_right hcard_bd (Real.exp_pos _).le
    _ = C₀ * Real.exp (τ / (2 * a)) * Real.log b := by ring

/-- Uniform bound on `‖shiftedZetaZeroSum x y τ‖` across any compact height range `2 ≤ x ≤ X₀`
(`x ≤ y ≤ K_y * x`, `0 ≤ τ`). -/
theorem exists_norm_shiftedZetaZeroSum_le_on_compact {X₀ K_y : ℝ} (hKy : 1 ≤ K_y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y τ : ℝ,
      2 ≤ x → x ≤ X₀ → x ≤ y → y ≤ K_y * x → 0 ≤ τ →
        ‖shiftedZetaZeroSum x y τ‖ ≤ C * Real.exp (τ / (2 * x)) * Real.log x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (zetaZeroCount (K_y * X₀ + 1) : ℝ) / Real.log 2 + 1
  refine ⟨C, by dsimp [C]; positivity, fun x y τ hx hxX _ hyK hτ ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hloga : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  let F_xy := (finite_zetaZeroIdx_im_mem_Ico x y).toFinset
  let F_top := (finite_zetaZeroIdx_im_mem_Ioo 0 (K_y * X₀ + 1)).toFinset
  have hsub : F_xy ⊆ F_top := by
    intro i hi
    simp only [F_xy, F_top, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ico, mem_Ioo] at hi ⊢
    have hy_ub : y < K_y * X₀ + 1 := by nlinarith [hKy, hxX]
    exact ⟨hx0.trans_le hi.1, hi.2.trans hy_ub⟩
  have hcard : (F_xy.card : ℝ) ≤ (zetaZeroCount (K_y * X₀ + 1) : ℝ) := by
    rw [zetaZeroCount_eq_card]
    exact_mod_cast Finset.card_le_card hsub
  have hcard_log : (F_xy.card : ℝ) ≤ C * Real.log x := by
    have h1 : (zetaZeroCount (K_y * X₀ + 1) : ℝ) ≤
        ((zetaZeroCount (K_y * X₀ + 1) : ℝ) / Real.log 2) * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hloga (Nat.cast_nonneg _)
    dsimp [C]
    nlinarith [hlog2_pos.trans_le hloga]
  rw [shiftedZetaZeroSum_def]
  calc ‖∑ i ∈ F_xy, (I * ((1 / 2 : ℂ) - zetaZeroVal i)) ^ (-(τ : ℂ) * I)‖
      ≤ ∑ i ∈ F_xy, ‖(I * ((1 / 2 : ℂ) - zetaZeroVal i)) ^ (-(τ : ℂ) * I)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ F_xy, Real.exp (τ / (2 * x)) := Finset.sum_le_sum fun i hi ↦
        norm_contourWeight_zetaZeroVal_le hx0 hτ
          ((finite_zetaZeroIdx_im_mem_Ico x y).mem_toFinset.mp hi).1
    _ = (F_xy.card : ℝ) * Real.exp (τ / (2 * x)) := by simp
    _ ≤ (C * Real.log x) * Real.exp (τ / (2 * x)) :=
        mul_le_mul_of_nonneg_right hcard_log (Real.exp_pos _).le
    _ = C * Real.exp (τ / (2 * x)) * Real.log x := by ring

/-- Ordinate-perturbation bound for `shiftedZetaZeroSum` when `(x, y)` is nudged to good
ordinates `(x', y')` with `x ≤ x' ≤ x + 1`, `y ≤ y' ≤ y + 1`, and `x' ≤ y'`. -/
theorem exists_norm_shiftedZetaZeroSum_sub_shifted_le {K_y : ℝ} (hKy : 1 ≤ K_y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y x' y' τ : ℝ,
      10 ≤ x → x ≤ y → y ≤ K_y * x →
      x ≤ x' → x' ≤ x + 1 → y ≤ y' → y' ≤ y + 1 → x' ≤ y' → 0 ≤ τ →
        ‖shiftedZetaZeroSum x y τ - shiftedZetaZeroSum x' y' τ‖ ≤
          C * Real.exp (τ / (2 * x)) * Real.log x := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_shiftedZetaZeroSum_strip_le
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogKy : 0 ≤ Real.log (K_y + 1) := Real.log_nonneg (by linarith)
  let M_K : ℝ := Real.log (K_y + 1) / Real.log 10 + 1
  have hMK_pos : 0 < M_K := by
    dsimp [M_K]; positivity
  refine ⟨C₀ * (2 + M_K), by positivity,
    fun x y x' y' τ hx hxy hyK hxx' hx'1 hyy' hy'1 hx'y' hτ ↦ ?_⟩
  have hdiff_eq :
      shiftedZetaZeroSum x y τ - shiftedZetaZeroSum x' y' τ =
        shiftedZetaZeroSum x x' τ - shiftedZetaZeroSum y y' τ := by
    have h1 := shiftedZetaZeroSum_add_adjacent hxx' hx'y' τ
    have h2 := shiftedZetaZeroSum_add_adjacent hxy hyy' τ
    linear_combination h2 - h1
  have hx'0 : 0 < x' := by linarith
  have hy0 : 0 < y := by linarith
  have hlogx : 2 ≤ Real.log x := two_le_log_ten.trans (Real.log_le_log (by norm_num) hx)
  have hlog_x' : Real.log x' ≤ 2 * Real.log x := by
    have hx'2 : x' ≤ 2 * x := by linarith
    calc Real.log x' ≤ Real.log (2 * x) := Real.log_le_log hx'0 hx'2
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero (by linarith)
      _ ≤ 2 * Real.log x := by linarith [log_two_lt_one]
  have hlog_y' : Real.log y' ≤ M_K * Real.log x := by
    have hy'K : y' ≤ (K_y + 1) * x := by nlinarith
    calc Real.log y' ≤ Real.log ((K_y + 1) * x) := Real.log_le_log (by linarith) hy'K
      _ = Real.log (K_y + 1) + Real.log x := Real.log_mul (by positivity) (by linarith)
      _ ≤ (Real.log (K_y + 1) / Real.log 10) * Real.log x + Real.log x := by
          have h1 : Real.log (K_y + 1) ≤ (Real.log (K_y + 1) / Real.log 10) * Real.log x := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog10_pos]
            exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx) hlogKy
          linarith
      _ = M_K * Real.log x := by dsimp [M_K]; ring
  have hb1 : ‖shiftedZetaZeroSum x x' τ‖ ≤ C₀ * Real.exp (τ / (2 * x)) * (2 * Real.log x) :=
    (hC₀ x x' τ (by linarith) hxx' hx'1 hτ).trans
      (mul_le_mul_of_nonneg_left hlog_x' (by positivity))
  have hb2 : ‖shiftedZetaZeroSum y y' τ‖ ≤ C₀ * Real.exp (τ / (2 * x)) * (M_K * Real.log x) := by
    have hexp : Real.exp (τ / (2 * y)) ≤ Real.exp (τ / (2 * x)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hτ (by positivity) (by linarith))
    have hstrip := hC₀ y y' τ (by linarith) hyy' hy'1 hτ
    calc ‖shiftedZetaZeroSum y y' τ‖
        ≤ C₀ * Real.exp (τ / (2 * y)) * Real.log y' := hstrip
      _ ≤ C₀ * Real.exp (τ / (2 * x)) * (M_K * Real.log x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hC₀_pos.le) hlog_y'
            (Real.log_nonneg (by linarith)) (by positivity)
  rw [hdiff_eq]
  calc ‖shiftedZetaZeroSum x x' τ - shiftedZetaZeroSum y y' τ‖
      ≤ ‖shiftedZetaZeroSum x x' τ‖ + ‖shiftedZetaZeroSum y y' τ‖ := norm_sub_le _ _
    _ ≤ C₀ * Real.exp (τ / (2 * x)) * (2 * Real.log x) +
          C₀ * Real.exp (τ / (2 * x)) * (M_K * Real.log x) := add_le_add hb1 hb2
    _ = C₀ * (2 + M_K) * Real.exp (τ / (2 * x)) * Real.log x := by ring

private lemma norm_zetaZeroOrdIntervalIntegral_le_of_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (τ : ℝ) :
    ‖zetaZeroOrdIntervalIntegral a b τ‖ ≤ (b - a) * (Real.log b + 2) := by
  rw [zetaZeroOrdIntervalIntegral_def]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hpt : ∀ t ∈ Set.Ioc a b,
      ‖((t : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
          (Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤ Real.log b + 2 := fun t ht ↦ by
    have ht0 : 0 < t := ha0.trans ht.1
    have ht1 : 1 ≤ t := by linarith [ht.1]
    rw [norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos ht0, show (-(τ : ℂ) * I).re = 0 by simp,
      Real.rpow_zero, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
    have h2pi1 : 1 / (2 * π) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    have hlog_div : |Real.log (t / (2 * π))| ≤ Real.log b + 2 := by
      rw [Real.log_div ht0.ne' (by positivity), abs_le]
      have hlogt : Real.log t ≤ Real.log b := Real.log_le_log ht0 ht.2
      have hnn1 : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hnn2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      exact ⟨by linarith [log_two_pi_le_two], by linarith⟩
    calc (1 / (2 * π)) * |Real.log (t / (2 * π))|
        ≤ 1 * (Real.log b + 2) := mul_le_mul h2pi1 hlog_div (abs_nonneg _) zero_le_one
      _ = Real.log b + 2 := one_mul _
  have hle := intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hpt)
    (intervalIntegrable_const (μ := volume))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact hle

/-- Ordinate-perturbation bound for `zetaZeroOrdIntervalIntegral x y τ` when `(x, y)` is replaced
by `(x', y')` with `x ≤ x' ≤ x + 1`, `y ≤ y' ≤ y + 1`, and `x' ≤ y'`. -/
theorem exists_norm_zetaZeroOrdIntervalIntegral_sub_shifted_le {K_y : ℝ} (hKy : 1 ≤ K_y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y x' y' τ : ℝ,
      10 ≤ x → x ≤ y → y ≤ K_y * x →
      x ≤ x' → x' ≤ x + 1 → y ≤ y' → y' ≤ y + 1 → x' ≤ y' →
        ‖zetaZeroOrdIntervalIntegral x' y' τ - zetaZeroOrdIntervalIntegral x y τ‖ ≤
          C * Real.log x := by
  have hlogKy : 0 ≤ Real.log (K_y + 1) := Real.log_nonneg (by linarith)
  let L_K : ℝ := Real.log (K_y + 1) + 4
  refine ⟨2 * L_K, by dsimp [L_K]; positivity,
    fun x y x' y' τ hx hxy hyK hxx' hx'1 hyy' hy'1 _ ↦ ?_⟩
  have hdiff :
      zetaZeroOrdIntervalIntegral x' y' τ - zetaZeroOrdIntervalIntegral x y τ =
        zetaZeroOrdIntervalIntegral y y' τ - zetaZeroOrdIntervalIntegral x x' τ := by
    rw [zetaZeroOrdIntervalIntegral_eq_sub_mainTerm (by linarith) (by linarith),
      zetaZeroOrdIntervalIntegral_eq_sub_mainTerm (by linarith) (by linarith),
      zetaZeroOrdIntervalIntegral_eq_sub_mainTerm (by linarith) (by linarith),
      zetaZeroOrdIntervalIntegral_eq_sub_mainTerm (by linarith) (by linarith)]
    ring
  have hlogx : 2 ≤ Real.log x := two_le_log_ten.trans (Real.log_le_log (by norm_num) hx)
  have hb1 : ‖zetaZeroOrdIntervalIntegral y y' τ‖ ≤ L_K * Real.log x := by
    have hy'K : y' ≤ (K_y + 1) * x := by nlinarith
    have hlog_y' : Real.log y' ≤ Real.log (K_y + 1) + Real.log x := by
      calc Real.log y' ≤ Real.log ((K_y + 1) * x) := Real.log_le_log (by linarith) hy'K
        _ = Real.log (K_y + 1) + Real.log x := Real.log_mul (by positivity) (by linarith)
    calc ‖zetaZeroOrdIntervalIntegral y y' τ‖
        ≤ (y' - y) * (Real.log y' + 2) :=
          norm_zetaZeroOrdIntervalIntegral_le_of_le (by linarith) hyy' τ
      _ ≤ 1 * (Real.log (K_y + 1) + Real.log x + 2) :=
          mul_le_mul (by linarith) (by linarith)
            (by linarith [Real.log_nonneg (by linarith : 1 ≤ y')]) zero_le_one
      _ ≤ L_K * Real.log x := by
          dsimp [L_K]
          nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ K_y + 1)]
  have hb2 : ‖zetaZeroOrdIntervalIntegral x x' τ‖ ≤ L_K * Real.log x := by
    have hlog_x' : Real.log x' ≤ Real.log 2 + Real.log x := by
      calc Real.log x' ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero (by linarith)
    calc ‖zetaZeroOrdIntervalIntegral x x' τ‖
        ≤ (x' - x) * (Real.log x' + 2) :=
          norm_zetaZeroOrdIntervalIntegral_le_of_le (by linarith) hxx' τ
      _ ≤ 1 * (Real.log 2 + Real.log x + 2) :=
          mul_le_mul (by linarith) (by linarith)
            (by linarith [Real.log_nonneg (by linarith : 1 ≤ x')]) zero_le_one
      _ ≤ L_K * Real.log x := by
          dsimp [L_K]
          nlinarith [log_two_lt_one, Real.log_nonneg (by linarith : (1 : ℝ) ≤ K_y + 1)]
  rw [hdiff]
  calc ‖zetaZeroOrdIntervalIntegral y y' τ - zetaZeroOrdIntervalIntegral x x' τ‖
      ≤ ‖zetaZeroOrdIntervalIntegral y y' τ‖ + ‖zetaZeroOrdIntervalIntegral x x' τ‖ :=
        norm_sub_le _ _
    _ ≤ L_K * Real.log x + L_K * Real.log x := add_le_add hb1 hb2
    _ = 2 * L_K * Real.log x := by ring

/-! ### 2. Master Rectangular Contour Decomposition -/

/-- Good-ordinate rectangular contour decomposition (`arXiv:2505.14228v1`, Section 3): for any
`10 ≤ x`, `x + 1 ≤ y ≤ K_y * x`, and `0 ≤ τ ≤ K_τ * x * log x` with `4 * τ ≤ x ^ 2`, there exist
zeta-zero-avoiding ordinates `x' ∈ [x, x + 1]` and `y' ∈ [y, y + 1]` (`x' ≤ y'`) such that
`shiftedZetaZeroSum x' y' τ` agrees with `zetaZeroOrdIntervalIntegral x' y' τ - (2π)⁻¹ ∑' n,
(Λ(n)/n^(1+η)) * leftVerticalModeIntegral x' y' (1/2+η) τ n` up to
`O(exp(τ/(2x)) * ((log x)^2 + (τ/x) * log x))`. -/
theorem exists_shiftedZetaZeroSum_good_ordinates_decomp {K_y : ℝ} (hKy : 1 ≤ K_y) (K_τ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y τ : ℝ,
      10 ≤ x → x + 1 ≤ y → y ≤ K_y * x → 0 ≤ τ → τ ≤ K_τ * x * Real.log x → 4 * τ ≤ x ^ 2 →
        ∃ x' y' : ℝ, x ≤ x' ∧ x' ≤ x + 1 ∧ y ≤ y' ∧ y' ≤ y + 1 ∧ x' ≤ y' ∧
          ‖shiftedZetaZeroSum x' y' τ -
              (zetaZeroOrdIntervalIntegral x' y' τ -
                (1 / (2 * (π : ℂ))) * ∑' n : ℕ,
                  (((ArithmeticFunction.vonMangoldt n : ℝ) /
                    (n : ℝ) ^ (1 + 1 / Real.log x) : ℝ) : ℂ) *
                    leftVerticalModeIntegral x' y' (1 / 2 + 1 / Real.log x) τ n)‖ ≤
            C * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
  obtain ⟨C_z, hCz_pos, hCz⟩ := Complex.exists_horizontal_neg_logDeriv_riemannZeta_bound
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_norm_right_vertical_integral_le
  obtain ⟨C_J1, hCJ1_pos, hCJ1⟩ :=
    exists_norm_delta_vertical_sub_intervalIntegral_le (K_τ := K_τ) hKy
  obtain ⟨C_J2, hCJ2_pos, hCJ2⟩ := exists_norm_left_vertical_zeta_sub_mode_tsum_le K_τ
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogKy : 0 ≤ Real.log (K_y + 1) := Real.log_nonneg (by linarith)
  let L_K : ℝ := Real.log (K_y + 1) / Real.log 10 + 1
  have hLK_pos : 0 < L_K := by dsimp [L_K]; positivity
  let C_h : ℝ := C_z * Real.exp (max K_τ 0) * (4 + L_K ^ 2)
  let C_out : ℝ := 2 * C_h + C₂ * 2 + C_J1 + C_J2
  refine ⟨C_out, by dsimp [C_out, C_h]; positivity, fun x y τ hx hxy1 hyK hτ0 hτK h4τ ↦ ?_⟩
  have hy10 : 10 ≤ y := by linarith
  obtain ⟨x', hx'_mem, hx'_av, hx'_bd⟩ := hCz x hx
  obtain ⟨y', hy'_mem, hy'_av, hy'_bd⟩ := hCz y hy10
  have hxx' : x ≤ x' := hx'_mem.1
  have hx'1 : x' ≤ x + 1 := hx'_mem.2
  have hyy' : y ≤ y' := hy'_mem.1
  have hy'1 : y' ≤ y + 1 := hy'_mem.2
  have hx'y' : x' ≤ y' := by linarith
  have hlogx : 2 ≤ Real.log x := two_le_log_ten.trans (Real.log_le_log (by norm_num) hx)
  set η : ℝ := 1 / Real.log x
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have h4τ' : 4 * τ ≤ x' ^ 2 := h4τ.trans (pow_le_pow_left₀ (by linarith) hxx' 2)
  have hrect :=
    shiftedZetaZeroSum_eq_rect_integral (τ := τ) hη_pos (by linarith) hx'y' hx'_av hy'_av
  let g_L1 : ℝ → ℂ := fun t ↦ zetaDeltaLogDeriv ((-η : ℂ) + (t : ℂ) * I) *
    contourWeight τ ((-η : ℂ) + (t : ℂ) * I)
  let g_L2 : ℝ → ℂ := fun t ↦ (-logDeriv riemannZeta ((1 : ℂ) - ((-η : ℂ) + (t : ℂ) * I))) *
    contourWeight τ ((-η : ℂ) + (t : ℂ) * I)
  have hcw_cont : ContinuousOn (fun t : ℝ ↦ contourWeight τ ((-η : ℂ) + (t : ℂ) * I))
      (Set.uIcc x' y') :=
    (differentiableOn_contourWeight τ).continuousOn.comp (by fun_prop) fun t ht ↦ by
      rw [uIcc_of_le hx'y'] at ht
      change 0 < ((-η : ℂ) + (t : ℂ) * I).im; simp; linarith [ht.1]
  have hg1_cont : ContinuousOn g_L1 (Set.uIcc x' y') := by
    refine ContinuousOn.mul ?_ hcw_cont
    exact differentiableOn_zetaDeltaLogDeriv.continuousOn.comp (by fun_prop) fun t ht ↦ by
      rw [uIcc_of_le hx'y'] at ht
      change 0 < ((-η : ℂ) + (t : ℂ) * I).im; simp; linarith [ht.1]
  have hg2_cont : ContinuousOn g_L2 (Set.uIcc x' y') := by
    refine ContinuousOn.mul ?_ hcw_cont
    intro t ht
    rw [uIcc_of_le hx'y'] at ht
    set u : ℂ := (1 : ℂ) - ((-η : ℂ) + (t : ℂ) * I)
    have hu_re_eq : u.re = 1 + η := by simp [u]
    have hu_re : 1 < u.re := by linarith
    have hu1 : u ≠ 1 := fun h ↦ by rw [h, one_re] at hu_re; exact lt_irrefl 1 hu_re
    have hu_ne : riemannZeta u ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hu_re
    have hdζ : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hζ_an : AnalyticAt ℂ riemannZeta u := hdζ.analyticAt (isOpen_ne.mem_nhds hu1)
    have hsub : DifferentiableAt ℂ (fun z : ℂ ↦ (1 : ℂ) - z) ((-η : ℂ) + (t : ℂ) * I) := by
      fun_prop
    have hld_at : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta ((1 : ℂ) - z))
        ((-η : ℂ) + (t : ℂ) * I) :=
      (((AnalyticAt.logDeriv hζ_an hu_ne).differentiableAt.neg).comp
        ((-η : ℂ) + (t : ℂ) * I) hsub).continuousAt
    exact (ContinuousAt.comp (g := fun z : ℂ ↦ -logDeriv riemannZeta ((1 : ℂ) - z))
      (f := fun y : ℝ ↦ (-η : ℂ) + (y : ℂ) * I) hld_at (by fun_prop)).continuousWithinAt
  have hleft_split :
      (∫ t in x'..y', logDeriv riemannZeta ((-η : ℂ) + (t : ℂ) * I) *
          contourWeight τ ((-η : ℂ) + (t : ℂ) * I)) =
        (∫ t in x'..y', g_L1 t) + (∫ t in x'..y', g_L2 t) := by
    have hcongr :
        (∫ t in x'..y', logDeriv riemannZeta ((-η : ℂ) + (t : ℂ) * I) *
            contourWeight τ ((-η : ℂ) + (t : ℂ) * I)) =
          ∫ t in x'..y', (g_L1 t + g_L2 t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx'y'] at ht
      set s : ℂ := (-η : ℂ) + (t : ℂ) * I
      have hs_re_eq : s.re = -η := by simp [s]
      have hs_im_eq : s.im = t := by simp [s]
      have hs_re : s.re < 0 := by linarith
      have hs_im : 0 < s.im := by linarith [ht.1]
      have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_re_neg_of_im_pos hs_re hs_im
      dsimp [g_L1, g_L2]
      rw [logDeriv_riemannZeta_eq_zetaDeltaLogDeriv_sub hs_im hζs]
      ring
    rw [hcongr,
      intervalIntegral.integral_add hg1_cont.intervalIntegrable hg2_cont.intervalIntegrable]
  have h2pi_ne : 2 * (π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')
  let I₁ : ℂ := (1 / (2 * (π : ℂ) * I)) *
    ∫ σ in (-η)..(3 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (x' : ℂ) * I) *
      contourWeight τ ((σ : ℂ) + (x' : ℂ) * I)
  let I₃ : ℂ := (1 / (2 * (π : ℂ) * I)) *
    ∫ σ in (-η)..(3 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (y' : ℂ) * I) *
      contourWeight τ ((σ : ℂ) + (y' : ℂ) * I)
  let I₂ : ℂ := (1 / (2 * (π : ℂ))) *
    ∫ t in x'..y', logDeriv riemannZeta ((3 / 2 : ℂ) + (t : ℂ) * I) *
      contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I)
  let J₁ : ℂ := -(1 / (2 * (π : ℂ))) * ∫ t in x'..y', g_L1 t
  let J₂ : ℂ := -(1 / (2 * (π : ℂ))) * ∫ t in x'..y', g_L2 t
  let M_term : ℂ := zetaZeroOrdIntervalIntegral x' y' τ
  let S_term : ℂ := -(1 / (2 * (π : ℂ))) * ∑' n : ℕ,
    (((ArithmeticFunction.vonMangoldt n : ℝ) /
      (n : ℝ) ^ (1 + 1 / Real.log x) : ℝ) : ℂ) *
      leftVerticalModeIntegral x' y' (1 / 2 + 1 / Real.log x) τ n
  have hrect_simp : shiftedZetaZeroSum x' y' τ = I₁ - I₃ + I₂ + J₁ + J₂ := by
    rw [hrect, hleft_split]
    dsimp [I₁, I₃, I₂, J₁, J₂]
    have hIdiv : (1 / (2 * (π : ℂ) * I)) * I = 1 / (2 * (π : ℂ)) := by
      field_simp [h2pi_ne, I_ne_zero]
    have hmul_I : ∀ A B C D₁ D₂ : ℂ,
        (1 / (2 * (π : ℂ) * I)) * (A - B + I * C - I * (D₁ + D₂)) =
          (1 / (2 * (π : ℂ) * I)) * A - (1 / (2 * (π : ℂ) * I)) * B +
            (1 / (2 * (π : ℂ))) * C + (-(1 / (2 * (π : ℂ))) * D₁) +
            (-(1 / (2 * (π : ℂ))) * D₂) := fun A B C D₁ D₂ ↦ by
      rw [← hIdiv]; ring
    exact hmul_I _ _ _ _ _
  have hlog_x' : Real.log x' ≤ L_K * Real.log x := by
    have hx'K : x' ≤ (K_y + 1) * x := by nlinarith [hyK, hxy1]
    calc Real.log x' ≤ Real.log ((K_y + 1) * x) := Real.log_le_log (by linarith) hx'K
      _ = Real.log (K_y + 1) + Real.log x := Real.log_mul (by positivity) (by linarith)
      _ ≤ (Real.log (K_y + 1) / Real.log 10) * Real.log x + Real.log x := by
          have h1 : Real.log (K_y + 1) ≤ (Real.log (K_y + 1) / Real.log 10) * Real.log x := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < Real.log 10)]
            exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx)
              (Real.log_nonneg (by linarith))
          linarith
      _ = L_K * Real.log x := by dsimp [L_K]; ring
  have hlog_y' : Real.log y' ≤ L_K * Real.log x := by
    have hy'K : y' ≤ (K_y + 1) * x := by nlinarith [hyK]
    calc Real.log y' ≤ Real.log ((K_y + 1) * x) := Real.log_le_log (by linarith) hy'K
      _ = Real.log (K_y + 1) + Real.log x := Real.log_mul (by positivity) (by linarith)
      _ ≤ (Real.log (K_y + 1) / Real.log 10) * Real.log x + Real.log x := by
          have h1 : Real.log (K_y + 1) ≤ (Real.log (K_y + 1) / Real.log 10) * Real.log x := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < Real.log 10)]
            exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx)
              (Real.log_nonneg (by linarith))
          linarith
      _ = L_K * Real.log x := by dsimp [L_K]; ring
  have hI1_bd : ‖I₁‖ ≤ C_h * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) :=
    by
    have hb := norm_horizontal_contour_integral_le hx rfl hxx' hτ0 hτK hCz_pos.le hx'_bd
    have hsq : (Real.log x') ^ 2 ≤ (4 + L_K ^ 2) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
      have hsq1 : (Real.log x') ^ 2 ≤ (L_K * Real.log x) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_x' 2
      have hnn : 0 ≤ (τ / x) * Real.log x := by positivity
      nlinarith [sq_nonneg L_K, sq_nonneg (Real.log x)]
    calc ‖I₁‖ ≤ (C_z * Real.exp (max K_τ 0)) * Real.exp (τ / (2 * x)) * (Real.log x') ^ 2 := hb
      _ ≤ (C_z * Real.exp (max K_τ 0)) * Real.exp (τ / (2 * x)) *
            ((4 + L_K ^ 2) * ((Real.log x) ^ 2 + (τ / x) * Real.log x)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = C_h * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
          dsimp [C_h]; ring
  have hI3_bd : ‖I₃‖ ≤ C_h * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) :=
    by
    have hb := norm_horizontal_contour_integral_le hx rfl (by linarith : x ≤ y') hτ0 hτK hCz_pos.le
      hy'_bd
    have hsq : (Real.log y') ^ 2 ≤ (4 + L_K ^ 2) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
      have hsq1 : (Real.log y') ^ 2 ≤ (L_K * Real.log x) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_y' 2
      have hnn : 0 ≤ (τ / x) * Real.log x := by positivity
      nlinarith [sq_nonneg L_K, sq_nonneg (Real.log x)]
    calc ‖I₃‖ ≤ (C_z * Real.exp (max K_τ 0)) * Real.exp (τ / (2 * x)) * (Real.log y') ^ 2 := hb
      _ ≤ (C_z * Real.exp (max K_τ 0)) * Real.exp (τ / (2 * x)) *
            ((4 + L_K ^ 2) * ((Real.log x) ^ 2 + (τ / x) * Real.log x)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = C_h * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
          dsimp [C_h]; ring
  have hI2_bd :
      ‖I₂‖ ≤ (C₂ * 2) * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
    have hb := hC₂ x x' y' τ hx hxx' hx'y' hτ0 h4τ'
    have hexp1 : 1 ≤ Real.exp (τ / (2 * x)) := Real.one_le_exp (by positivity)
    have hquad_ge : 1 + τ / x ≤ 2 * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
      have hnn : 0 ≤ τ / x := div_nonneg hτ0 (by linarith)
      nlinarith only [hlogx, hnn]
    have hlin :
        1 + τ / x ≤ 2 * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
      calc 1 + τ / x ≤ 2 * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := hquad_ge
        _ = 1 * (2 * ((Real.log x) ^ 2 + (τ / x) * Real.log x)) := (one_mul _).symm
        _ ≤ Real.exp (τ / (2 * x)) * (2 * ((Real.log x) ^ 2 + (τ / x) * Real.log x)) :=
            mul_le_mul_of_nonneg_right hexp1 (by positivity)
        _ = 2 * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by ring
    calc ‖I₂‖ ≤ C₂ * (1 + τ / x) := hb
      _ ≤ C₂ * (2 * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x)) :=
          mul_le_mul_of_nonneg_left hlin hC₂_pos.le
      _ = (C₂ * 2) * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by ring
  have hneg_η : (-η : ℂ) = ((-1 / Real.log x : ℝ) : ℂ) := by dsimp [η]; push_cast; ring
  have hJ1_bd :
      ‖J₁ - M_term‖ ≤ C_J1 * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) :=
    by
    have hb := hCJ1 x y x' y' τ hx (by linarith) hyK hxx' (by linarith) hx'y' hy'1 hτ0 hτK
    have h1 : Real.log x ≤ (Real.log x) ^ 2 + (τ / x) * Real.log x := by
      have hnn : 0 ≤ (τ / x) * Real.log x := by positivity
      nlinarith
    have hsplit_J1 : J₁ = -(1 / (2 * (π : ℂ))) * ∫ t in x'..y',
        zetaDeltaLogDeriv (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) *
          contourWeight τ (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) := by
      dsimp [J₁, g_L1]; simp_rw [hneg_η]
    rw [← hsplit_J1] at hb
    change ‖J₁ - M_term‖ ≤ C_J1 * Real.exp (τ / (2 * x)) * Real.log x at hb
    calc ‖J₁ - M_term‖ ≤ C_J1 * Real.exp (τ / (2 * x)) * Real.log x := hb
      _ ≤ C_J1 * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hJ2_bd :
      ‖J₂ - S_term‖ ≤ C_J2 * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) :=
    by
    have hb := hCJ2 x x' y' τ hx hxx' hx'y' hτ0 hτK h4τ'
    have hsplit_J2 : J₂ = -(1 / (2 * (π : ℂ))) * ∫ t in x'..y',
        (-logDeriv riemannZeta ((1 : ℂ) - (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I))) *
          contourWeight τ (((-1 / Real.log x : ℝ) : ℂ) + (t : ℂ) * I) := by
      dsimp [J₂, g_L2]; simp_rw [hneg_η]
    rw [← hsplit_J2] at hb
    change ‖J₂ - S_term‖ ≤ C_J2 * Real.exp (τ / (2 * x)) * (τ / x) * Real.log x at hb
    have h1 : (τ / x) * Real.log x ≤ (Real.log x) ^ 2 + (τ / x) * Real.log x :=
      le_add_of_nonneg_left (sq_nonneg _)
    calc ‖J₂ - S_term‖ ≤ C_J2 * Real.exp (τ / (2 * x)) * ((τ / x) * Real.log x) := by
          linarith only [hb]
      _ ≤ C_J2 * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨x', y', hxx', hx'1, hyy', hy'1, hx'y', ?_⟩
  have hrearr :
      shiftedZetaZeroSum x' y' τ -
        (zetaZeroOrdIntervalIntegral x' y' τ -
          (1 / (2 * (π : ℂ))) * ∑' n : ℕ,
            (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
              leftVerticalModeIntegral x' y' (1 / 2 + η) τ n) =
      I₁ - I₃ + I₂ + (J₁ - M_term) + (J₂ - S_term) := by
    rw [hrect_simp]; dsimp [M_term, S_term, η]; ring
  rw [hrearr]
  calc ‖I₁ - I₃ + I₂ + (J₁ - M_term) + (J₂ - S_term)‖
      ≤ ‖I₁ - I₃ + I₂ + (J₁ - M_term)‖ + ‖J₂ - S_term‖ := norm_add_le _ _
    _ ≤ ‖I₁ - I₃ + I₂‖ + ‖J₁ - M_term‖ + ‖J₂ - S_term‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (‖I₁ - I₃‖ + ‖I₂‖) + ‖J₁ - M_term‖ + ‖J₂ - S_term‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (‖I₁‖ + ‖I₃‖ + ‖I₂‖) + ‖J₁ - M_term‖ + ‖J₂ - S_term‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ C_out * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
        dsimp [C_out]; linarith

/-- Combined contour decomposition comparing the original `(x, y)` sum `shiftedZetaZeroSum x y τ`
and `zetaZeroOrdIntervalIntegral x y τ` to the good-ordinate mode series over `[x', y']`. -/
theorem exists_good_ordinates_shiftedZetaZeroSum_decomp {K_y : ℝ} (hKy : 1 ≤ K_y) (K_τ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y τ : ℝ,
      10 ≤ x → x + 1 ≤ y → y ≤ K_y * x → 0 ≤ τ → τ ≤ K_τ * x * Real.log x → 4 * τ ≤ x ^ 2 →
        ∃ x' y' : ℝ, x ≤ x' ∧ x' ≤ x + 1 ∧ y ≤ y' ∧ y' ≤ y + 1 ∧ x' ≤ y' ∧
          ‖shiftedZetaZeroSum x y τ -
              (zetaZeroOrdIntervalIntegral x y τ -
                (1 / (2 * (π : ℂ))) * ∑' n : ℕ,
                  (((ArithmeticFunction.vonMangoldt n : ℝ) /
                    (n : ℝ) ^ (1 + 1 / Real.log x) : ℝ) : ℂ) *
                    leftVerticalModeIntegral x' y' (1 / 2 + 1 / Real.log x) τ n)‖ ≤
            C * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_shiftedZetaZeroSum_good_ordinates_decomp hKy K_τ
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_norm_shiftedZetaZeroSum_sub_shifted_le hKy
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_norm_zetaZeroOrdIntervalIntegral_sub_shifted_le hKy
  refine ⟨C₁ + C₂ + C₃, by positivity, fun x y τ hx hxy1 hyK hτ0 hτK h4τ ↦ ?_⟩
  obtain ⟨x', y', hxx', hx'1, hyy', hy'1, hx'y', hdec⟩ :=
    hC₁ x y τ hx hxy1 hyK hτ0 hτK h4τ
  have hlogx : 2 ≤ Real.log x := two_le_log_ten.trans (Real.log_le_log (by norm_num) hx)
  have h1 := hC₂ x y x' y' τ hx (by linarith) hyK hxx' hx'1 hyy' hy'1 hx'y' hτ0
  have h2 := hC₃ x y x' y' τ hx (by linarith) hyK hxx' hx'1 hyy' hy'1 hx'y'
  have hexp1 : 1 ≤ Real.exp (τ / (2 * x)) := Real.one_le_exp (by positivity)
  have hlog_sq : Real.log x ≤ (Real.log x) ^ 2 + (τ / x) * Real.log x := by
    have hnn : 0 ≤ (τ / x) * Real.log x := by positivity
    nlinarith
  have hb2 : ‖shiftedZetaZeroSum x y τ - shiftedZetaZeroSum x' y' τ‖ ≤
      C₂ * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) :=
    h1.trans (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
  have hb3 : ‖zetaZeroOrdIntervalIntegral x' y' τ - zetaZeroOrdIntervalIntegral x y τ‖ ≤
      C₃ * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
    calc ‖zetaZeroOrdIntervalIntegral x' y' τ - zetaZeroOrdIntervalIntegral x y τ‖
        ≤ C₃ * Real.log x := h2
      _ ≤ C₃ * (Real.exp (τ / (2 * x)) * Real.log x) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hexp1) hC₃_pos.le
      _ ≤ C₃ * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_sq (Real.exp_pos _).le) hC₃_pos.le
  refine ⟨x', y', hxx', hx'1, hyy', hy'1, hx'y', ?_⟩
  let S_mode : ℂ := (1 / (2 * (π : ℂ))) * ∑' n : ℕ,
    (((ArithmeticFunction.vonMangoldt n : ℝ) /
      (n : ℝ) ^ (1 + 1 / Real.log x) : ℝ) : ℂ) *
      leftVerticalModeIntegral x' y' (1 / 2 + 1 / Real.log x) τ n
  have hsplit : shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode) =
      (shiftedZetaZeroSum x y τ - shiftedZetaZeroSum x' y' τ) +
      (zetaZeroOrdIntervalIntegral x' y' τ - zetaZeroOrdIntervalIntegral x y τ) +
      (shiftedZetaZeroSum x' y' τ - (zetaZeroOrdIntervalIntegral x' y' τ - S_mode)) := by ring
  rw [hsplit]
  calc ‖_‖
      ≤ ‖(shiftedZetaZeroSum x y τ - shiftedZetaZeroSum x' y' τ) +
          (zetaZeroOrdIntervalIntegral x' y' τ - zetaZeroOrdIntervalIntegral x y τ)‖ +
          ‖shiftedZetaZeroSum x' y' τ - (zetaZeroOrdIntervalIntegral x' y' τ - S_mode)‖ :=
        norm_add_le _ _
    _ ≤ ‖shiftedZetaZeroSum x y τ - shiftedZetaZeroSum x' y' τ‖ +
          ‖zetaZeroOrdIntervalIntegral x' y' τ - zetaZeroOrdIntervalIntegral x y τ‖ +
          ‖shiftedZetaZeroSum x' y' τ - (zetaZeroOrdIntervalIntegral x' y' τ - S_mode)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (C₁ + C₂ + C₃) * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := by
        linarith

/-! ### 3. Unconditional Low-Frequency Asymptotic and Conditional Part 1 -/

/-- First part of Theorem 2: for fixed `c ∈ (0, 1)` and `K_y ≥ 1`,
uniformly on `2 ≤ x ≤ y ≤ K_y * x` and `0 ≤ τ ≤ c * x * log 2`,
`‖shiftedZetaZeroSum x y τ - zetaZeroOrdIntervalIntegral x y τ‖ ≤ C * (Real.log x) ^ 2`. -/
theorem exists_norm_shiftedZetaZeroSum_sub_intervalIntegral_le
    {c K_y : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hKy : 1 ≤ K_y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y τ : ℝ,
      2 ≤ x → x ≤ y → y ≤ K_y * x → 0 ≤ τ → τ ≤ c * x * Real.log 2 →
        ‖shiftedZetaZeroSum x y τ - zetaZeroOrdIntervalIntegral x y τ‖ ≤ C * (Real.log x) ^ 2 := by
  obtain ⟨C_dec, hCdec_pos, hCdec⟩ := exists_good_ordinates_shiftedZetaZeroSum_decomp hKy 1
  obtain ⟨C_cmp, hCcmp_pos, hCcmp⟩ :=
    exists_norm_shiftedZetaZeroSum_le_on_compact (X₀ := 10) hKy
  obtain ⟨C_str, hCstr_pos, hCstr⟩ := exists_norm_shiftedZetaZeroSum_strip_le
  obtain ⟨C_L, hCL_pos, hCL⟩ := exists_tsum_vonMangoldt_one_add_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogKy : 0 ≤ Real.log (K_y + 1) := Real.log_nonneg (by linarith)
  have hlog10Ky : 0 ≤ Real.log (10 * K_y) := Real.log_nonneg (by linarith)
  let M_exp : ℝ := Real.exp 1
  let C_mode : ℝ := 2 * M_exp / ((1 - c) * Real.log 2)
  let C_int_small : ℝ := (10 * K_y + 1) * (Real.log (10 * K_y) + 2) / (Real.log 2) ^ 2
  let C_int_short : ℝ := (Real.log (K_y + 1) / Real.log 10 + 4) / Real.log 10
  let C_small : ℝ := C_cmp * 2 / Real.log 2 + C_int_small
  let C_short : ℝ := C_str * 2 * (Real.log 2 / Real.log 10 + 1) + C_int_short
  let C_main : ℝ := C_dec * 2 * 2 + C_L * C_mode
  refine ⟨max (max C_small C_short) C_main + 1,
    by dsimp [C_small, C_short, C_main, C_int_small, C_int_short, C_mode, M_exp]; positivity,
    fun x y τ hx hxy hyK hτ0 hτc ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hloga : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hc_log2 : c * Real.log 2 ≤ 1 := by
    nlinarith only [hc0, hc1, log_two_lt_one, hlog2_pos]
  have hτ_div : τ / x ≤ 1 := by
    rw [div_le_one hx0]
    calc τ ≤ c * x * Real.log 2 := hτc
      _ = (c * Real.log 2) * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right hc_log2 hx0.le
      _ = x := one_mul x
  have hexp_half : Real.exp (τ / (2 * x)) ≤ 2 := by
    have h1 : τ / (2 * x) ≤ 1 / 2 := by
      rw [show τ / (2 * x) = (1 / 2) * (τ / x) by ring]
      linarith only [hτ_div]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hsq_gt : 4 < (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) := by nlinarith only [hgt]
      linarith only [hsq, hsq_gt, Real.exp_one_lt_d9]
    exact (Real.exp_le_exp.mpr h1).trans h2
  by_cases hx10 : x < 10
  · have h1 := hCcmp x y τ hx hx10.le hxy hyK hτ0
    have hsum_bd : ‖shiftedZetaZeroSum x y τ‖ ≤ (C_cmp * 2 / Real.log 2) * (Real.log x) ^ 2 := by
      have hdiv : Real.log x ≤ (1 / Real.log 2) * (Real.log x) ^ 2 := by
        rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]; nlinarith
      calc ‖shiftedZetaZeroSum x y τ‖ ≤ C_cmp * Real.exp (τ / (2 * x)) * Real.log x := h1
        _ ≤ C_cmp * 2 * ((1 / Real.log 2) * (Real.log x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_half hCcmp_pos.le) hdiv
              (Real.log_nonneg (by linarith)) (by positivity)
        _ = (C_cmp * 2 / Real.log 2) * (Real.log x) ^ 2 := by ring
    have hint_bd : ‖zetaZeroOrdIntervalIntegral x y τ‖ ≤ C_int_small * (Real.log x) ^ 2 := by
      have hy_ub : y ≤ 10 * K_y := by nlinarith
      have hb := norm_zetaZeroOrdIntervalIntegral_le_of_le hx hxy τ
      have hlen : y - x ≤ 10 * K_y + 1 := by linarith
      have hlogb : Real.log y + 2 ≤ Real.log (10 * K_y) + 2 := by
        linarith [Real.log_le_log (by linarith) hy_ub]
      have hprod : (y - x) * (Real.log y + 2) ≤ (10 * K_y + 1) * (Real.log (10 * K_y) + 2) :=
        mul_le_mul hlen hlogb (by linarith [Real.log_nonneg (by linarith : 1 ≤ y)]) (by positivity)
      have h1_le : 1 ≤ (Real.log x) ^ 2 / (Real.log 2) ^ 2 := by
        rw [one_le_div (pow_pos hlog2_pos 2)]; exact pow_le_pow_left₀ hlog2_pos.le hloga 2
      calc ‖zetaZeroOrdIntervalIntegral x y τ‖ ≤ (y - x) * (Real.log y + 2) := hb
        _ ≤ (10 * K_y + 1) * (Real.log (10 * K_y) + 2) := hprod
        _ ≤ ((10 * K_y + 1) * (Real.log (10 * K_y) + 2)) * ((Real.log x) ^ 2 / (Real.log 2) ^ 2) :=
            le_mul_of_one_le_right (by positivity) h1_le
        _ = C_int_small * (Real.log x) ^ 2 := by dsimp [C_int_small]; ring
    calc ‖shiftedZetaZeroSum x y τ - zetaZeroOrdIntervalIntegral x y τ‖
        ≤ ‖shiftedZetaZeroSum x y τ‖ + ‖zetaZeroOrdIntervalIntegral x y τ‖ := norm_sub_le _ _
      _ ≤ C_small * (Real.log x) ^ 2 := by dsimp [C_small]; linarith
      _ ≤ (max (max C_small C_short) C_main + 1) * (Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by linarith [le_max_left C_small C_short,
              le_max_left (max C_small C_short) C_main]) (sq_nonneg _)
  · push Not at hx10
    have hlog10 : 2 ≤ Real.log x := two_le_log_ten.trans (Real.log_le_log (by norm_num) hx10)
    by_cases hy1 : y < x + 1
    · have hb_str := hCstr x y τ hx hxy hy1.le hτ0
      have hlog_y : Real.log y ≤ (Real.log 2 / Real.log 10 + 1) * Real.log x := by
        have hy2x : y ≤ 2 * x := by linarith
        calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hy2x
          _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx0.ne'
          _ ≤ (Real.log 2 / Real.log 10) * Real.log x + Real.log x := by
              have h1 : Real.log 2 ≤ (Real.log 2 / Real.log 10) * Real.log x := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hlog10_pos]
                exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx10)
                  hlog2_pos.le
              linarith
          _ = (Real.log 2 / Real.log 10 + 1) * Real.log x := by ring
      have hlog_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
      have hsum_bd : ‖shiftedZetaZeroSum x y τ‖ ≤
          C_str * 2 * (Real.log 2 / Real.log 10 + 1) * (Real.log x) ^ 2 := by
        calc ‖shiftedZetaZeroSum x y τ‖
            ≤ C_str * Real.exp (τ / (2 * x)) * Real.log y := hb_str
          _ ≤ C_str * 2 * ((Real.log 2 / Real.log 10 + 1) * (Real.log x) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_half hCstr_pos.le)
                (hlog_y.trans (mul_le_mul_of_nonneg_left hlog_sq (by positivity)))
                (Real.log_nonneg (by linarith)) (by positivity)
          _ = C_str * 2 * (Real.log 2 / Real.log 10 + 1) * (Real.log x) ^ 2 := by ring
      have hint_bd : ‖zetaZeroOrdIntervalIntegral x y τ‖ ≤ C_int_short * (Real.log x) ^ 2 := by
        have hb := norm_zetaZeroOrdIntervalIntegral_le_of_le hx hxy τ
        have hyK1 : y ≤ (K_y + 1) * x := by nlinarith
        have hlogy : Real.log y + 2 ≤ (Real.log (K_y + 1) / Real.log 10 + 2) * Real.log x := by
          calc Real.log y + 2 ≤ Real.log ((K_y + 1) * x) + 2 := by
                linarith [Real.log_le_log (by linarith) hyK1]
            _ = Real.log (K_y + 1) + Real.log x + 2 := by rw [Real.log_mul (by positivity) hx0.ne']
            _ ≤ (Real.log (K_y + 1) / Real.log 10) * Real.log x + Real.log x + Real.log x := by
                have h1 : Real.log (K_y + 1) ≤ (Real.log (K_y + 1) / Real.log 10) * Real.log x :=
                  by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hlog10_pos]
                  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx10) hlogKy
                linarith
            _ = (Real.log (K_y + 1) / Real.log 10 + 2) * Real.log x := by ring
        calc ‖zetaZeroOrdIntervalIntegral x y τ‖
            ≤ (y - x) * (Real.log y + 2) := hb
          _ ≤ 1 * ((Real.log (K_y + 1) / Real.log 10 + 2) * Real.log x) :=
              mul_le_mul (by linarith) hlogy (by linarith [Real.log_nonneg (by linarith : 1 ≤ y)])
                zero_le_one
          _ ≤ C_int_short * (Real.log x) ^ 2 := by
              dsimp [C_int_short]
              have h1_le : 1 ≤ Real.log x / Real.log 10 := by
                rw [one_le_div hlog10_pos]
                exact Real.log_le_log (by norm_num) hx10
              have hnn_term : 0 ≤ (Real.log (K_y + 1) / Real.log 10 + 4) * Real.log x := by
                positivity
              calc 1 * ((Real.log (K_y + 1) / Real.log 10 + 2) * Real.log x)
                  ≤ (Real.log (K_y + 1) / Real.log 10 + 4) * Real.log x := by linarith
                _ ≤ (Real.log (K_y + 1) / Real.log 10 + 4) * Real.log x *
                      (Real.log x / Real.log 10) :=
                    le_mul_of_one_le_right hnn_term h1_le
                _ = ((Real.log (K_y + 1) / Real.log 10 + 4) / Real.log 10) * (Real.log x) ^ 2 :=
                    by ring
      calc ‖shiftedZetaZeroSum x y τ - zetaZeroOrdIntervalIntegral x y τ‖
          ≤ ‖shiftedZetaZeroSum x y τ‖ + ‖zetaZeroOrdIntervalIntegral x y τ‖ := norm_sub_le _ _
        _ ≤ C_short * (Real.log x) ^ 2 := by dsimp [C_short]; linarith
        _ ≤ (max (max C_small C_short) C_main + 1) * (Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (by linarith [le_max_right C_small C_short,
                le_max_left (max C_small C_short) C_main]) (sq_nonneg _)
    · push Not at hy1
      have hτK : τ ≤ 1 * x * Real.log x := by
        calc τ ≤ c * x * Real.log 2 := hτc
          _ ≤ 1 * x * Real.log 2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc1.le hx0.le) hlog2_pos.le
          _ ≤ 1 * x * Real.log x := mul_le_mul_of_nonneg_left hloga (by linarith)
      have h4τ : 4 * τ ≤ x ^ 2 := by
        calc 4 * τ ≤ 4 * (c * x * Real.log 2) := mul_le_mul_of_nonneg_left hτc (by norm_num)
          _ = 4 * ((c * Real.log 2) * x) := by ring
          _ ≤ 4 * (1 * x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_log2 hx0.le)
              (by norm_num)
          _ ≤ x ^ 2 := by nlinarith only [hx10]
      obtain ⟨x', y', hxx', _, _, _, hx'y', hdec⟩ :=
        hCdec x y τ hx10 hy1 hyK hτ0 hτK h4τ
      set η : ℝ := 1 / Real.log x
      set d : ℝ := 1 / 2 + η
      have hη_pos : 0 < η := by dsimp [η]; positivity
      have hη_le : η ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hlog10
      have hd_pos : 0 < d := by dsimp [d]; linarith
      have hd_le1 : d ≤ 1 := by dsimp [d]; linarith
      have hsum_η : Summable
          (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) :=
        summable_vonMangoldt_div_rpow (by linarith)
      have hS_le : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) ≤
          C_L * Real.log x := by
        calc ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)
            ≤ C_L / η := hCL η hη_pos (by linarith)
          _ = C_L * Real.log x := by dsimp [η]; field_simp [(by linarith : Real.log x ≠ 0)]
      have hmode_bd : ∀ n : ℕ,
          (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) *
            ‖leftVerticalModeIntegral x' y' d τ n‖ ≤
          ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) * C_mode := by
        intro n
        rcases le_or_gt n 1 with hn1 | hn2
        · have hvm0 : (ArithmeticFunction.vonMangoldt n : ℝ) = 0 := by
            interval_cases n <;> simp
          simp [hvm0]
        · have hcoeff_nn : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) :=
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
          have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos hn_ge2
          have hpos_Icc : ∀ t ∈ Set.Icc x' y', 0 < t := fun t ht ↦ by linarith [ht.1]
          have hne_Icc : ∀ t ∈ Set.Icc x' y', t ≠ 0 := fun t ht ↦ (hpos_Icc t ht).ne'
          let ph : ℝ → ℝ := fun t ↦ (t * Real.log (n : ℝ) - τ * Real.log t) / (2 * π)
          let ph' : ℝ → ℝ := fun t ↦ (Real.log (n : ℝ) - τ / t) / (2 * π)
          have hph_d : ∀ t ∈ Set.Icc x' y', HasDerivAt ph (ph' t) t := fun t ht ↦ by
            have ht0 : 0 < t := hpos_Icc t ht
            have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.log (n : ℝ)) (Real.log (n : ℝ)) t := by
              simpa using (hasDerivAt_id t).mul_const (Real.log (n : ℝ))
            have h2 : HasDerivAt (fun u : ℝ ↦ τ * Real.log u) (τ / t) t := by
              simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht0.ne').const_mul τ
            exact ((h1.sub h2).div_const (2 * π)).congr_deriv rfl
          have hph'_c : ContinuousOn ph' (Set.Icc x' y') :=
            ((continuousOn_const.sub
              (continuousOn_const.div continuousOn_id hne_Icc))).div_const _
          have hph'_m : MonotoneOn ph' (Set.Icc x' y') := fun t₁ ht₁ t₂ _ h12 ↦ by
            dsimp [ph']
            have hdiv : τ / t₂ ≤ τ / t₁ :=
              div_le_div_of_nonneg_left hτ0 (hpos_Icc t₁ ht₁) h12
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hlam_pos : 0 < (1 - c) * Real.log 2 / (2 * π) :=
            div_pos (mul_pos (sub_pos.mpr hc1) hlog2_pos) (by positivity)
          have hph'_lb : ∀ t ∈ Set.Icc x' y',
              (1 - c) * Real.log 2 / (2 * π) ≤ |ph' t| := fun t ht ↦ by
            dsimp [ph']
            have hτt_le : τ / t ≤ c * Real.log 2 := by
              calc τ / t ≤ τ / x := div_le_div_of_nonneg_left hτ0 hx0 (hxx'.trans ht.1)
                _ ≤ (c * x * Real.log 2) / x := div_le_div_of_nonneg_right hτc hx0.le
                _ = c * Real.log 2 := by field_simp [hx0.ne']
            have hdiff_pos : (1 - c) * Real.log 2 ≤ Real.log (n : ℝ) - τ / t := by linarith
            have hdiff_gt0 : 0 < Real.log (n : ℝ) - τ / t :=
              lt_of_lt_of_le (mul_pos (sub_pos.mpr hc1) hlog2_pos) hdiff_pos
            rw [abs_div, abs_of_pos hdiff_gt0, abs_of_pos (by positivity)]
            exact div_le_div_of_nonneg_right hdiff_pos (by positivity)
          have hG_anti : AntitoneOn (fun t : ℝ ↦ Real.exp (d * τ / t)) (Set.Icc x' y') :=
            fun t₁ ht₁ t₂ _ h12 ↦ Real.exp_le_exp.mpr <|
              div_le_div_of_nonneg_left (mul_nonneg hd_pos.le hτ0) (hpos_Icc t₁ ht₁) h12
          have hG_le : ∀ t ∈ Set.Icc x' y', Real.exp (d * τ / t) ≤ M_exp := fun t ht ↦ by
            refine Real.exp_le_exp.mpr ?_
            have h1 : d * τ / t ≤ τ / x :=
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hd_le1 hτ0 |>.trans_eq (one_mul τ))
                (hpos_Icc t ht).le).trans
                (div_le_div_of_nonneg_left hτ0 hx0 (hxx'.trans ht.1))
            exact h1.trans hτ_div
          have hvdc := norm_integral_mul_stdExp_le_of_monotone_weight_deriv hx'y'
            (by dsimp [M_exp]; positivity) hlam_pos hph_d hph'_c (Or.inl hph'_m) hph'_lb
            (fun _ _ ↦ (Real.exp_pos _).le) hG_le (Or.inr hG_anti)
          rw [leftVerticalModeIntegral_def]
          refine hvdc.trans_eq ?_
          dsimp [C_mode]
          field_simp [Real.pi_pos.ne', (sub_pos.mpr hc1).ne', hlog2_pos.ne']
      let S_mode : ℂ := (1 / (2 * (π : ℂ))) * ∑' n : ℕ,
        (((ArithmeticFunction.vonMangoldt n : ℝ) /
          (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
          leftVerticalModeIntegral x' y' d τ n
      have hS_summ : Summable (fun n : ℕ ↦
          (((ArithmeticFunction.vonMangoldt n : ℝ) /
            (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
            leftVerticalModeIntegral x' y' d τ n) := by
        rw [← summable_norm_iff]
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hsum_η.mul_right C_mode)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
        exact hmode_bd n
      have hS_bd : ‖S_mode‖ ≤ C_L * C_mode * (Real.log x) ^ 2 := by
        dsimp [S_mode]
        rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have h2pi1 : 1 / (2 * π) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
        have hsum_bd :
            ‖∑' n : ℕ, (((ArithmeticFunction.vonMangoldt n : ℝ) /
                (n : ℝ) ^ (1 + η) : ℝ) : ℂ) * leftVerticalModeIntegral x' y' d τ n‖ ≤
              C_L * C_mode * Real.log x := by
          calc ‖∑' n : ℕ, _‖
              ≤ ∑' n : ℕ, ‖(((ArithmeticFunction.vonMangoldt n : ℝ) /
                  (n : ℝ) ^ (1 + η) : ℝ) : ℂ) * leftVerticalModeIntegral x' y' d τ n‖ :=
                norm_tsum_le_tsum_norm hS_summ.norm
            _ ≤ ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) * C_mode :=
                by
                  refine Summable.tsum_le_tsum (fun n ↦ ?_) hS_summ.norm (hsum_η.mul_right C_mode)
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg
                      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
                  exact hmode_bd n
            _ = (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) * C_mode :=
                tsum_mul_right
            _ ≤ (C_L * Real.log x) * C_mode :=
                mul_le_mul_of_nonneg_right hS_le (by dsimp [C_mode, M_exp]; positivity)
            _ = C_L * C_mode * Real.log x := by ring
        have hlog_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
        calc (1 / (2 * π)) * ‖∑' n : ℕ, _‖
            ≤ 1 * (C_L * C_mode * Real.log x) :=
              mul_le_mul h2pi1 hsum_bd (norm_nonneg _) zero_le_one
          _ ≤ C_L * C_mode * (Real.log x) ^ 2 := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hlog_sq
                (mul_nonneg hCL_pos.le (by dsimp [C_mode, M_exp]; positivity))
      have hdec_bd :
          ‖shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode)‖ ≤
            C_dec * 2 * 2 * (Real.log x) ^ 2 := by
        have hlog_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith only [hlog10]
        have hquad : (Real.log x) ^ 2 + (τ / x) * Real.log x ≤ 2 * (Real.log x) ^ 2 := by
          have h1 : (τ / x) * Real.log x ≤ 1 * Real.log x :=
            mul_le_mul_of_nonneg_right hτ_div (by linarith only [hlog10])
          linarith only [h1, hlog_sq]
        calc ‖shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode)‖
            ≤ C_dec * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := hdec
          _ ≤ C_dec * 2 * (2 * (Real.log x) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_half hCdec_pos.le) hquad
                (by positivity) (by positivity)
          _ = C_dec * 2 * 2 * (Real.log x) ^ 2 := by ring
      have htri : shiftedZetaZeroSum x y τ - zetaZeroOrdIntervalIntegral x y τ =
          (shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode)) - S_mode := by
        ring
      rw [htri]
      calc ‖(shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode)) - S_mode‖
          ≤ ‖shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode)‖ + ‖S_mode‖ :=
            norm_sub_le _ _
        _ ≤ C_main * (Real.log x) ^ 2 := by
            dsimp [C_main]
            linarith only [hdec_bd, hS_bd]
        _ ≤ (max (max C_small C_short) C_main + 1) * (Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (by linarith only [le_max_right (max C_small C_short) C_main]) (sq_nonneg _)

/-- Unrestricted conditional dyadic estimate (Corollary 1, Part 1) under
`RiemannHypothesis`: for `0 < c < 1`, uniformly over all `x, τ` with `1 ≤ |τ| ≤ c * x * log 2`,
`‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C * (x * log x / |τ| + (log x) ^ 2)`. -/
theorem exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau_unrestricted
    (hRH : RiemannHypothesis) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C * (x * Real.log x / |τ| + (Real.log x) ^ 2) := by
  obtain ⟨C_un, hCun_pos, hCun⟩ :=
    exists_norm_shiftedZetaZeroSum_sub_intervalIntegral_le hc0 hc1 (K_y := 2) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_int : ℝ := (2 / Real.pi) * (1 + 3 / Real.log 2) + 1
  refine ⟨max C_un C_int + 1, by positivity, fun x τ hτ1 hτc ↦ ?_⟩
  have hx_pos : 0 < x := by
    by_contra hle; push Not at hle
    have : c * x * Real.log 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc0.le hle) hlog2_pos.le
    linarith
  have hx_gt_one : 1 < x := by
    have hc_log2 : c * Real.log 2 < 1 := by nlinarith [log_two_lt_one]
    have h1 : 1 ≤ c * x * Real.log 2 := hτ1.trans hτc
    have : (c * Real.log 2) * 1 < (c * Real.log 2) * x := by
      nlinarith [mul_pos hc0 hlog2_pos]
    exact lt_of_mul_lt_mul_left this (mul_pos hc0 hlog2_pos).le
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt_one
  by_cases hx2 : x < 2
  · rw [zetaZeroOrdDyadicSum_eq_zero_of_le_fourteen hx_pos (by linarith) τ, norm_zero]
    have hnn : 0 ≤ x * Real.log x / |τ| + (Real.log x) ^ 2 := by positivity
    positivity
  · push Not at hx2
    have hτ0 : |τ| ≠ 0 := by linarith
    have hloga : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx2
    have hsum_eq_norm : ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ =
        ‖shiftedZetaZeroSum x (2 * x) |τ|‖ := by
      rcases le_or_gt 0 τ with hpos | hneg
      · rw [abs_of_nonneg hpos, shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum_of_rh hRH x (2 * x) τ]
      · rw [abs_of_neg hneg, shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum_of_rh hRH x (2 * x) (-τ),
          zetaZeroOrdDyadicSum_neg_right hx_pos τ, Complex.norm_conj]
    have hmain_x : ‖zetaZeroOrdMainTerm x |τ|‖ ≤
        (1 / Real.pi) * (1 + 3 / Real.log 2) * (x * Real.log x / |τ|) := by
      have hm := norm_zetaZeroOrdMainTerm_le_div_abs_tau hx_pos hτ0
      rw [abs_abs] at hm
      have hlog_div : |Real.log (x / (2 * π))| + 1 ≤
          (1 + 3 / Real.log 2) * Real.log x := by
        rw [Real.log_div hx_pos.ne' (by positivity)]
        have h1 : |Real.log x - Real.log (2 * π)| ≤ Real.log x + 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg hlogx_pos.le,
            abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
          linarith [log_two_pi_le_two]
        have h2 : 3 ≤ (3 / Real.log 2) * Real.log x := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
        linarith
      calc ‖zetaZeroOrdMainTerm x |τ|‖
          ≤ (x / (2 * π * |τ|)) * (|Real.log (x / (2 * π))| + 1) := hm
        _ ≤ (x / (π * |τ|)) * ((1 + 3 / Real.log 2) * Real.log x) := by
            refine mul_le_mul (div_le_div_of_nonneg_left hx_pos.le (by positivity)
              (by nlinarith [Real.pi_pos, hτ1])) hlog_div (by positivity) (by positivity)
        _ = (1 / Real.pi) * (1 + 3 / Real.log 2) * (x * Real.log x / |τ|) := by ring
    have hmain_2x : ‖zetaZeroOrdMainTerm (2 * x) |τ|‖ ≤
        (1 / Real.pi) * (1 + 3 / Real.log 2) * (x * Real.log x / |τ|) := by
      have hm := norm_zetaZeroOrdMainTerm_le_div_abs_tau (by positivity : 0 < 2 * x) hτ0
      rw [abs_abs] at hm
      have hlog_div : |Real.log ((2 * x) / (2 * π))| + 1 ≤
          (1 + 3 / Real.log 2) * Real.log x := by
        have hsimpl : (2 * x) / (2 * π) = x / π := by field_simp
        rw [hsimpl, Real.log_div hx_pos.ne' Real.pi_pos.ne']
        have hpi_le : Real.log π ≤ 2 :=
          (Real.log_le_log Real.pi_pos (by linarith [Real.pi_pos])).trans log_two_pi_le_two
        have h1 : |Real.log x - Real.log π| ≤ Real.log x + 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg hlogx_pos.le,
            abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
          linarith
        have h2 : 3 ≤ (3 / Real.log 2) * Real.log x := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
        linarith
      calc ‖zetaZeroOrdMainTerm (2 * x) |τ|‖
          ≤ (2 * x / (2 * π * |τ|)) * (|Real.log ((2 * x) / (2 * π))| + 1) := hm
        _ = (x / (π * |τ|)) * (|Real.log ((2 * x) / (2 * π))| + 1) := by ring
        _ ≤ (x / (π * |τ|)) * ((1 + 3 / Real.log 2) * Real.log x) :=
            mul_le_mul_of_nonneg_left hlog_div (by positivity)
        _ = (1 / Real.pi) * (1 + 3 / Real.log 2) * (x * Real.log x / |τ|) := by ring
    have hint_bd : ‖zetaZeroOrdIntervalIntegral x (2 * x) |τ|‖ ≤
        C_int * (x * Real.log x / |τ|) := by
      rw [zetaZeroOrdIntervalIntegral_eq_sub_mainTerm hx_pos (by positivity)]
      have hA_nn : 0 ≤ x * Real.log x / |τ| := by positivity
      calc ‖zetaZeroOrdMainTerm (2 * x) |τ| - zetaZeroOrdMainTerm x |τ|‖
          ≤ ‖zetaZeroOrdMainTerm (2 * x) |τ|‖ + ‖zetaZeroOrdMainTerm x |τ|‖ := norm_sub_le _ _
        _ ≤ (1 / Real.pi) * (1 + 3 / Real.log 2) * (x * Real.log x / |τ|) +
              (1 / Real.pi) * (1 + 3 / Real.log 2) * (x * Real.log x / |τ|) :=
            add_le_add hmain_2x hmain_x
        _ = ((2 / Real.pi) * (1 + 3 / Real.log 2)) * (x * Real.log x / |τ|) := by ring
        _ ≤ C_int * (x * Real.log x / |τ|) := by
            dsimp [C_int]
            exact mul_le_mul_of_nonneg_right (by linarith) hA_nn
    have herr_bd := hCun x (2 * x) |τ| hx2 (by linarith) (by linarith) (abs_nonneg τ) hτc
    rw [hsum_eq_norm,
      show shiftedZetaZeroSum x (2 * x) |τ| =
        (shiftedZetaZeroSum x (2 * x) |τ| - zetaZeroOrdIntervalIntegral x (2 * x) |τ|) +
          zetaZeroOrdIntervalIntegral x (2 * x) |τ| by ring]
    calc ‖(shiftedZetaZeroSum x (2 * x) |τ| - zetaZeroOrdIntervalIntegral x (2 * x) |τ|) +
            zetaZeroOrdIntervalIntegral x (2 * x) |τ|‖
        ≤ ‖shiftedZetaZeroSum x (2 * x) |τ| - zetaZeroOrdIntervalIntegral x (2 * x) |τ|‖ +
            ‖zetaZeroOrdIntervalIntegral x (2 * x) |τ|‖ := norm_add_le _ _
      _ ≤ C_un * (Real.log x) ^ 2 + C_int * (x * Real.log x / |τ|) := add_le_add herr_bd hint_bd
      _ ≤ (max C_un C_int + 1) * (x * Real.log x / |τ| + (Real.log x) ^ 2) := by
          have hnn1 : 0 ≤ x * Real.log x / |τ| := by positivity
          have hnn2 : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
          nlinarith [le_max_left C_un C_int, le_max_right C_un C_int]

/-- Conditional dyadic exponential-sum estimate (Corollary 1, Part 1) restricted
to `2 ≤ x` and `1 ≤ |τ| ≤ c * x * log 2` under `RiemannHypothesis`. -/
theorem exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau
    (hRH : RiemannHypothesis) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → 1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C * (x * Real.log x / |τ| + (Real.log x) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau_unrestricted hRH hc0 hc1
  exact ⟨C, hC_pos, fun x τ _ hτ1 hτc ↦ hC x τ hτ1 hτc⟩

end Papers.arxiv_2505_14228
