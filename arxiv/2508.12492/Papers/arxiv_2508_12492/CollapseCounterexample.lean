module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.SelfSimilarReduction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Counterexample to Unrepaired Global Self-Similar Monotonicity

Explicit Picard–Lindelöf ODE construction for both pressureless (`A = 0`) and isothermal (`A = 1`)
regimes demonstrating that the global upper bound `W(y) < -1 / 3` and density monotonicity
`R'(y) < 0` in Section 3.2 of Nedeljkov and Ružičić (`arXiv:2508.12492v1`,
`Gravitational_collapse_HE_v2.tex` lines 886–893) require an initial-density or barrier hypothesis
such as `0 < -2 W(y) - R(y)` (`thm_main_anl_repaired`) or `d₁ ≤ (2 / 3) ε`
(`thm_main_anl_of_small_d1`).

Starting from collapse initial data at `ε = 1` with `ṽ = -0.01`, `ṽ₁ = -0.02`, and `d₁ = 10⁶`
(so `W(1) = -1.01`, `W'(1) = -0.01 < 0`, and `R(1) = 10⁶`), piecewise Picard–Lindelöf continuation
produces a classical solution `(R, W)` of `IsSelfSimilarODEOn A` on `[1, y_final]` (`1 < y_final`)
that crosses `-1 / 3 < W(y)` with `0 < R'(y)`.

## Main declarations

- `Papers.arxiv_2508_12492.disproof_thm_main_anl`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Section 3.2:
- `\label{thm:main_anl}` (counterexample without barrier / small-`d₁` assumption):
  `disproof_thm_main_anl`

## Formalization Notes

- In `\label{thm:main_anl}` (`Gravitational_collapse_HE_v2.tex`, lines 886–893), the conclusion
  `W(y) < -1 / 3` and `R'(y) < 0` for all `y ≥ ε` does not hold for arbitrary `d₁ > 0` without the
  barrier condition `-2 W(y) - R(y) > 0`: when `R(ε) = d₁ / ε` is large relative to `|W(ε)|`,
  `H'(y)` becomes positive before `H(y)` remains negative, driving `W(y)` above `-1 / 3` and
  `R'(y)` positive (`disproof_thm_main_anl`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_12492

open Filter Metric Set Topology
open scoped NNReal

section Counterexample

private lemma sInf_ge_of_cont {g : ℝ → ℝ} {I : Set ℝ} {S : Set ℝ} {c : ℝ}
    (hS_sub : S ⊆ I) (hS_ne : S.Nonempty) (hS_bdd : BddBelow S)
    (hc_sub : ∀ y ∈ S, c ≤ g y) (hcont : ContinuousWithinAt g I (sInf S)) : c ≤ g (sInf S) := by
  have h_tend : Tendsto g (𝓝[S] (sInf S)) (𝓝 (g (sInf S))) :=
    hcont.tendsto.mono_left (nhdsWithin_mono (sInf S) hS_sub)
  have hne_bot : (𝓝[S] (sInf S)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]; exact csInf_mem_closure hS_ne hS_bdd
  exact ge_of_tendsto h_tend (by filter_upwards [self_mem_nhdsWithin] with y hy; exact hc_sub y hy)

private def ceVF (A y : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => -(x 0 / y) * (3 + 1 / x 1)
  | 1 => 1500 * x 2
  | 2 => ((1 / 2) * x 1 * (1500 * x 2 * y + x 1 + 1) - 5000 * x 0 +
      ((1500 * x 2 * y + 1) ^ 2 + 4 * x 1 + 3 * x 1 ^ 2 -
        (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) / (x 1 * y ^ 2)) / 1500

private def ceX0 : Fin 3 → ℝ
  | 0 => -101
  | 1 => -1.01
  | 2 => -0.01 / 1500

private def InBox (x : Fin 3 → ℝ) : Prop :=
  |x 0| ≤ 105 ∧ x 1 ∈ Set.Icc (-1.5 : ℝ) (-0.15) ∧ |x 2| ≤ 1

private lemma mem_closedBall_fin3 {x₀ x : Fin 3 → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    x ∈ Metric.closedBall x₀ a ↔ ∀ i : Fin 3, |x i - x₀ i| ≤ a := by
  simp [Metric.mem_closedBall, dist_pi_le_iff ha, Real.dist_eq]

private lemma norm_fin3_le {x : Fin 3 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h0 : |x 0| ≤ L) (h1 : |x 1| ≤ L) (h2 : |x 2| ≤ L) : ‖x‖ ≤ L := by
  rw [pi_norm_le_iff_of_nonneg hL]; intro i; fin_cases i <;> simpa [Real.norm_eq_abs]

private lemma ceVF_continuousOn {A : ℝ} {x : Fin 3 → ℝ} (hx : InBox x) :
    ContinuousOn (fun y ↦ ceVF A y x) (Set.Icc (0.99 : ℝ) 1.02) := by
  have hv_ne : x 1 ≠ 0 := by linarith [hx.2.1.2]
  have hy_ne : ∀ y ∈ Set.Icc (0.99 : ℝ) 1.02, y ≠ 0 := fun y hy ↦ by linarith [hy.1]
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i <;> dsimp [ceVF]
  · exact ((continuousOn_const.div continuousOn_id hy_ne).neg).mul continuousOn_const
  · exact continuousOn_const
  · have hden_ne : ∀ y ∈ Set.Icc (0.99 : ℝ) 1.02, x 1 * y ^ 2 ≠ 0 :=
      fun y hy ↦ mul_ne_zero hv_ne (pow_ne_zero 2 (hy_ne y hy))
    have h1 : ContinuousOn (fun y : ℝ ↦ (1 / 2) * x 1 * (1500 * x 2 * y + x 1 + 1) - 5000 * x 0)
        (Set.Icc (0.99 : ℝ) 1.02) := by fun_prop
    have h2 : ContinuousOn (fun y : ℝ ↦ (1500 * x 2 * y + 1) ^ 2 + 4 * x 1 +
        3 * x 1 ^ 2 - (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) (Set.Icc (0.99 : ℝ) 1.02) := by
      fun_prop
    exact (h1.add (h2.div (by fun_prop) hden_ne)).div_const 1500

private def ceQ (A y v w : ℝ) : ℝ :=
  (1500 * w * y + 1) ^ 2 + 4 * v + 3 * v ^ 2 - (A / 2) * (1500 * w * y + 3 * v + 1)

private lemma ceQ_bounds {A y v₁ w₁ v₂ w₂ d : ℝ} (hA : |A| ≤ 1)
    (hy_pos : 0 < y) (hy_ub : y ≤ 1.02) (hv1 : |v₁| ≤ 1.5) (hv2 : |v₂| ≤ 1.5)
    (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1) (hdv : |v₁ - v₂| ≤ d) (hdw : |w₁ - w₂| ≤ d) :
    |ceQ A y v₂ w₂| ≤ 3000000 ∧ |ceQ A y v₁ w₁ - ceQ A y v₂ w₂| ≤ 6000000 * d := by
  have hd_nn : 0 ≤ d := (abs_nonneg _).trans hdv
  have hA2 : |A / 2| ≤ 0.5 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hw1y : |1500 * w₁ * y| ≤ 1530 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500), abs_of_pos hy_pos]
    nlinarith [hw1, hy_ub]
  have hw2y : |1500 * w₂ * y| ≤ 1530 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500), abs_of_pos hy_pos]
    nlinarith [hw2, hy_ub]
  refine ⟨?_, ?_⟩
  · dsimp [ceQ]
    have hsq : |1500 * w₂ * y + 1| ≤ 1531 :=
      (abs_add_le _ _).trans (by linarith [(abs_one : |(1 : ℝ)| = 1)])
    have hsq2 : (1500 * w₂ * y + 1) ^ 2 ≤ 2400000 := by nlinarith [abs_le.mp hsq]
    have h4 : |4 * v₂| ≤ 6 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have h3 : |3 * v₂ ^ 2| ≤ 9 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sq]; nlinarith [abs_le.mp hv2]
    have h43 : |4 * v₂ + 3 * v₂ ^ 2| ≤ 15 := (abs_add_le _ _).trans (by linarith)
    have h3v : |3 * v₂| ≤ 4.5 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have hlin2 : |1500 * w₂ * y + 3 * v₂ + 1| ≤ 1540 := (abs_add_le _ _).trans
      (by linarith [abs_add_le (1500 * w₂ * y) (3 * v₂), (abs_one : |(1 : ℝ)| = 1)])
    have hA_t : |(A / 2) * (1500 * w₂ * y + 3 * v₂ + 1)| ≤ 1000 := by
      rw [abs_mul]; exact (mul_le_mul hA2 hlin2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [show (1500 * w₂ * y + 1) ^ 2 + 4 * v₂ + 3 * v₂ ^ 2 - (A / 2) * (1500 * w₂ * y + 3 * v₂ + 1)
        = ((1500 * w₂ * y + 1) ^ 2 + (4 * v₂ + 3 * v₂ ^ 2)) -
          (A / 2) * (1500 * w₂ * y + 3 * v₂ + 1) by ring]
    have hp12 := abs_add_le ((1500 * w₂ * y + 1) ^ 2) (4 * v₂ + 3 * v₂ ^ 2); rw [abs_sq] at hp12
    exact (abs_sub _ _).trans (by linarith)
  · have hid : ceQ A y v₁ w₁ - ceQ A y v₂ w₂ = 1500 * y * (w₁ - w₂) *
        (1500 * w₁ * y + 1500 * w₂ * y + 2) + (4 + 3 * (v₁ + v₂)) * (v₁ - v₂) -
        (A / 2) * (1500 * y * (w₁ - w₂) + 3 * (v₁ - v₂)) := by dsimp [ceQ]; ring
    have ha1 : |1500 * y * (w₁ - w₂)| ≤ 1530 * d := by
      rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hy_pos)]; nlinarith [hy_ub, hdw]
    have ha2 : |1500 * w₁ * y + 1500 * w₂ * y + 2| ≤ 3100 := (abs_add_le _ _).trans
      (by linarith [abs_add_le (1500 * w₁ * y) (1500 * w₂ * y), (abs_two : |(2 : ℝ)| = 2)])
    have ha : |1500 * y * (w₁ - w₂) * (1500 * w₁ * y + 1500 * w₂ * y + 2)| ≤ 5000000 * d := by
      rw [abs_mul]; exact (mul_le_mul ha1 ha2 (abs_nonneg _) (by positivity)).trans (by linarith)
    have h3s : |3 * (v₁ + v₂)| ≤ 9 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [abs_add_le v₁ v₂]
    have h43 : |4 + 3 * (v₁ + v₂)| ≤ 20 :=
      (abs_add_le _ _).trans (by linarith [(by norm_num : |(4 : ℝ)| = 4)])
    have hb : |(4 + 3 * (v₁ + v₂)) * (v₁ - v₂)| ≤ 20 * d := by
      rw [abs_mul]; exact mul_le_mul h43 hdv (abs_nonneg _) (by norm_num)
    have h3v : |3 * (v₁ - v₂)| ≤ 3 * d := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have hc : |(A / 2) * (1500 * y * (w₁ - w₂) + 3 * (v₁ - v₂))| ≤ 1000 * d := by
      have hlin : |1500 * y * (w₁ - w₂) + 3 * (v₁ - v₂)| ≤ 1533 * d :=
        (abs_add_le _ _).trans (by linarith)
      rw [abs_mul]; exact (mul_le_mul hA2 hlin (abs_nonneg _) (by positivity)).trans (by linarith)
    rw [hid]
    have hsub := abs_sub (1500 * y * (w₁ - w₂) * (1500 * w₁ * y + 1500 * w₂ * y + 2) +
      (4 + 3 * (v₁ + v₂)) * (v₁ - v₂)) ((A / 2) * (1500 * y * (w₁ - w₂) + 3 * (v₁ - v₂)))
    have hadd := abs_add_le (1500 * y * (w₁ - w₂) * (1500 * w₁ * y + 1500 * w₂ * y + 2))
      ((4 + 3 * (v₁ + v₂)) * (v₁ - v₂))
    linarith

private lemma ceVF_lipschitzOnWith {A : ℝ} (hA : |A| ≤ 1) {y : ℝ}
    (hy : y ∈ Set.Icc (0.99 : ℝ) 1.02) {s : Set (Fin 3 → ℝ)} (hs : ∀ x ∈ s, InBox x) :
    LipschitzOnWith (10 ^ 7 : ℝ≥0) (ceVF A y) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hb₁ := hs x₁ hx₁; have hb₂ := hs x₂ hx₂; set d := dist x₁ x₂
  have hd_nn : 0 ≤ d := dist_nonneg
  have hdu : |x₁ 0 - x₂ 0| ≤ d := by simpa [Real.dist_eq] using dist_le_pi_dist x₁ x₂ 0
  have hdv : |x₁ 1 - x₂ 1| ≤ d := by simpa [Real.dist_eq] using dist_le_pi_dist x₁ x₂ 1
  have hdw : |x₁ 2 - x₂ 2| ≤ d := by simpa [Real.dist_eq] using dist_le_pi_dist x₁ x₂ 2
  have hy_pos : 0 < y := by linarith [hy.1]
  have hv1_abs : |x₁ 1| ≤ 1.5 := abs_le.mpr ⟨hb₁.2.1.1, by linarith [hb₁.2.1.2]⟩
  have hv2_abs : |x₂ 1| ≤ 1.5 := abs_le.mpr ⟨hb₂.2.1.1, by linarith [hb₂.2.1.2]⟩
  have hv1_lb : 0.15 ≤ |x₁ 1| := by rw [abs_of_neg (by linarith [hb₁.2.1.2])]; linarith [hb₁.2.1.2]
  have hv2_lb : 0.15 ≤ |x₂ 1| := by rw [abs_of_neg (by linarith [hb₂.2.1.2])]; linarith [hb₂.2.1.2]
  have hv1_ne : x₁ 1 ≠ 0 := by linarith [hb₁.2.1.2]
  have hv2_ne : x₂ 1 ≠ 0 := by linarith [hb₂.2.1.2]
  have hy_ne : y ≠ 0 := hy_pos.ne'
  rw [show ((10 ^ 7 : ℝ≥0) : ℝ) = 10 ^ 7 by norm_num, dist_pi_le_iff (by positivity)]
  intro i; rw [Real.dist_eq]; fin_cases i <;> dsimp
  · have heq1 : ceVF A y x₁ 0 - ceVF A y x₂ 0 = (3 / y) * (x₂ 0 - x₁ 0) +
        ((x₂ 0 - x₁ 0) * x₁ 1 + x₁ 0 * (x₁ 1 - x₂ 1)) / (y * x₁ 1 * x₂ 1) := by
      dsimp [ceVF]; field_simp [hy_ne, hv1_ne, hv2_ne]; ring
    have ht1 : |(3 / y) * (x₂ 0 - x₁ 0)| ≤ 4 * d := by
      rw [abs_mul, abs_of_pos (div_pos (by norm_num) hy_pos), abs_sub_comm]
      exact mul_le_mul ((div_le_iff₀ hy_pos).mpr (by linarith [hy.1])) hdu (abs_nonneg _)
        (by norm_num)
    have h1 : |(x₂ 0 - x₁ 0) * x₁ 1| ≤ 1.5 * d := by
      rw [abs_mul, abs_sub_comm]; linarith [mul_le_mul hdu hv1_abs (abs_nonneg _) hd_nn]
    have h2 : |x₁ 0 * (x₁ 1 - x₂ 1)| ≤ 105 * d := by
      rw [abs_mul]; exact mul_le_mul hb₁.1 hdv (abs_nonneg _) (by norm_num)
    have hnum_le : |(x₂ 0 - x₁ 0) * x₁ 1 + x₁ 0 * (x₁ 1 - x₂ 1)| ≤ 106.5 * d :=
      (abs_add_le _ _).trans (by linarith)
    have h12 : (0.0225 : ℝ) ≤ |x₁ 1| * |x₂ 1| := by nlinarith [hv1_lb, hv2_lb]
    have hden_lb : 0.02 ≤ |y * x₁ 1 * x₂ 1| := by
      rw [abs_mul, abs_mul, abs_of_pos hy_pos]; nlinarith [hy.1, h12]
    have ht2 : |((x₂ 0 - x₁ 0) * x₁ 1 + x₁ 0 * (x₁ 1 - x₂ 1)) / (y * x₁ 1 * x₂ 1)| ≤ 6000 * d := by
      rw [abs_div]; exact (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_lb).trans
        (by rw [div_le_iff₀ (by norm_num)]; linarith)
    rw [heq1]; exact (abs_add_le _ _).trans (by linarith)
  · rw [show ceVF A y x₁ 1 - ceVF A y x₂ 1 = 1500 * (x₁ 2 - x₂ 2) by dsimp [ceVF]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500)]; linarith
  · have heq3 : ceVF A y x₁ 2 - ceVF A y x₂ 2 =
        ((x₁ 1 - x₂ 1) * (1500 * x₁ 2 * y + x₁ 1 + 1) +
          x₂ 1 * (1500 * y * (x₁ 2 - x₂ 2) + (x₁ 1 - x₂ 1))) / 3000 -
        (5000 / 1500) * (x₁ 0 - x₂ 0) + ((ceQ A y (x₁ 1) (x₁ 2) - ceQ A y (x₂ 1) (x₂ 2)) * x₂ 1 +
          ceQ A y (x₂ 1) (x₂ 2) * (x₂ 1 - x₁ 1)) / (1500 * x₁ 1 * x₂ 1 * y ^ 2) := by
      dsimp [ceVF, ceQ]; field_simp [hy_ne, hv1_ne, hv2_ne]; ring
    have hw1 : |1500 * x₁ 2 * y| ≤ 1530 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500), abs_of_pos hy_pos]
      nlinarith [hb₁.2.2, hy.2]
    have hwy1 : |1500 * x₁ 2 * y + x₁ 1 + 1| ≤ 1600 := by
      linarith [abs_add_le (1500 * x₁ 2 * y + x₁ 1) (1 : ℝ), abs_add_le (1500 * x₁ 2 * y) (x₁ 1),
        (abs_one : |(1 : ℝ)| = 1), hv1_abs]
    have ha1_p : |(x₁ 1 - x₂ 1) * (1500 * x₁ 2 * y + x₁ 1 + 1)| ≤ 1600 * d := by
      rw [abs_mul]; linarith [mul_le_mul hdv hwy1 (abs_nonneg _) hd_nn]
    have h1500d : |1500 * y * (x₁ 2 - x₂ 2)| ≤ 1530 * d := by
      rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hy_pos)]; nlinarith [hy.2, hdw]
    have hbin : |1500 * y * (x₁ 2 - x₂ 2) + (x₁ 1 - x₂ 1)| ≤ 1600 * d :=
      (abs_add_le _ _).trans (by linarith)
    have hc1_p : |x₂ 1 * (1500 * y * (x₁ 2 - x₂ 2) + (x₁ 1 - x₂ 1))| ≤ 2400 * d := by
      rw [abs_mul]; exact (mul_le_mul hv2_abs hbin (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hp1 : |((x₁ 1 - x₂ 1) * (1500 * x₁ 2 * y + x₁ 1 + 1) +
        x₂ 1 * (1500 * y * (x₁ 2 - x₂ 2) + (x₁ 1 - x₂ 1))) / 3000| ≤ 2 * d := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3000)]
      linarith [(abs_add_le _ _).trans (add_le_add ha1_p hc1_p)]
    have hp2 : |(5000 / 1500) * (x₁ 0 - x₂ 0)| ≤ 4 * d := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5000 / 1500)]; linarith
    obtain ⟨hQ2, hQdiff⟩ :=
      ceQ_bounds hA hy_pos hy.2 hv1_abs hv2_abs hb₁.2.2 hb₂.2.2 hdv hdw
    have hp3_1 : |(ceQ A y (x₁ 1) (x₁ 2) - ceQ A y (x₂ 1) (x₂ 2)) * x₂ 1| ≤ 9000000 * d := by
      rw [abs_mul]
      exact (mul_le_mul hQdiff hv2_abs (abs_nonneg _) (by positivity)).trans (by linarith)
    have hp3_2 : |ceQ A y (x₂ 1) (x₂ 2) * (x₂ 1 - x₁ 1)| ≤ 3000000 * d := by
      rw [abs_mul, abs_sub_comm]
      linarith [mul_le_mul hQ2 hdv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3000000)]
    have hden_12 : (0.0225 : ℝ) ≤ |x₁ 1| * |x₂ 1| := by nlinarith [hv1_lb, hv2_lb]
    have hy2_lb : (0.98 : ℝ) ≤ y ^ 2 := by nlinarith [hy.1]
    have hden3 : 30 ≤ |1500 * x₁ 1 * x₂ 1 * y ^ 2| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500), abs_sq]
      nlinarith [hden_12, hy2_lb]
    have hnum3 : |(ceQ A y (x₁ 1) (x₁ 2) - ceQ A y (x₂ 1) (x₂ 2)) * x₂ 1 +
        ceQ A y (x₂ 1) (x₂ 2) * (x₂ 1 - x₁ 1)| ≤ 12000000 * d :=
      (abs_add_le _ _).trans (by linarith)
    have hp3 : |((ceQ A y (x₁ 1) (x₁ 2) - ceQ A y (x₂ 1) (x₂ 2)) * x₂ 1 +
        ceQ A y (x₂ 1) (x₂ 2) * (x₂ 1 - x₁ 1)) / (1500 * x₁ 1 * x₂ 1 * y ^ 2)| ≤ 500000 * d := by
      rw [abs_div]; exact (div_le_div₀ (by positivity) hnum3 (by norm_num) hden3).trans
        (by rw [div_le_iff₀ (by norm_num)]; linarith)
    rw [heq3]
    have hsub12 := abs_sub (((x₁ 1 - x₂ 1) * (1500 * x₁ 2 * y + x₁ 1 + 1) +
      x₂ 1 * (1500 * y * (x₁ 2 - x₂ 2) + (x₁ 1 - x₂ 1))) / 3000) ((5000 / 1500) * (x₁ 0 - x₂ 0))
    have hadd123 := abs_add_le (((x₁ 1 - x₂ 1) * (1500 * x₁ 2 * y + x₁ 1 + 1) +
      x₂ 1 * (1500 * y * (x₁ 2 - x₂ 2) + (x₁ 1 - x₂ 1))) / 3000 - (5000 / 1500) * (x₁ 0 - x₂ 0))
      (((ceQ A y (x₁ 1) (x₁ 2) - ceQ A y (x₂ 1) (x₂ 2)) * x₂ 1 +
        ceQ A y (x₂ 1) (x₂ 2) * (x₂ 1 - x₁ 1)) / (1500 * x₁ 1 * x₂ 1 * y ^ 2))
    linarith

private lemma ceVF_dw_term_bounds {A y : ℝ} {x : Fin 3 → ℝ} {V WY : ℝ}
    (hA : |A| ≤ 1) (hv : |x 1| ≤ V) (hV : 0 ≤ V) (hwy : |1500 * x 2 * y| ≤ WY) :
    |(1 / 2) * x 1 * (1500 * x 2 * y + x 1 + 1)| ≤ (1 / 2) * V * (WY + V + 1) ∧
    |4 * x 1 + 3 * x 1 ^ 2 - (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)| ≤
      4 * V + 3 * V ^ 2 + (1 / 2) * (WY + 3 * V + 1) := by
  have h1 : |(1 / 2) * x 1 * (1500 * x 2 * y + x 1 + 1)| ≤ (1 / 2) * V * (WY + V + 1) := by
    have hlin : |1500 * x 2 * y + x 1 + 1| ≤ WY + V + 1 := (abs_add_le _ _).trans (by
      linarith [abs_add_le (1500 * x 2 * y) (x 1), (abs_one : |(1 : ℝ)| = 1)])
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) hlin (abs_nonneg _)
      (by positivity)
  have hA2 : |A / 2| ≤ 1 / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h3v : |3 * x 1| ≤ 3 * V := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have hlinA : |1500 * x 2 * y + 3 * x 1 + 1| ≤ WY + 3 * V + 1 := (abs_add_le _ _).trans (by
    linarith [abs_add_le (1500 * x 2 * y) (3 * x 1), (abs_one : |(1 : ℝ)| = 1)])
  have hA_t : |(A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)| ≤ (1 / 2) * (WY + 3 * V + 1) := by
    rw [abs_mul]; exact mul_le_mul hA2 hlinA (abs_nonneg _) (by positivity)
  have h4 : |4 * x 1| ≤ 4 * V := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have h3 : |3 * x 1 ^ 2| ≤ 3 * V ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sq]; nlinarith [abs_le.mp hv, hV]
  have h43 : |4 * x 1 + 3 * x 1 ^ 2| ≤ 4 * V + 3 * V ^ 2 := (abs_add_le _ _).trans (by linarith)
  exact ⟨h1, (abs_sub _ _).trans (by linarith)⟩

private lemma ceVF_dw_num_frac {A y : ℝ} {x : Fin 3 → ℝ} {V WY vy2_lb : ℝ}
    (hA : |A| ≤ 1) (hv : |x 1| ≤ V) (hV : 0 ≤ V) (hWY : 0 ≤ WY)
    (hwy : |1500 * x 2 * y| ≤ WY) (hvy2_pos : 0 < vy2_lb) (hvy2 : vy2_lb ≤ |x 1 * y ^ 2|) :
    |(1 / 2) * x 1 * (1500 * x 2 * y + x 1 + 1)| ≤ (1 / 2) * V * (WY + V + 1) ∧
    |((1500 * x 2 * y + 1) ^ 2 + 4 * x 1 + 3 * x 1 ^ 2 -
      (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) / (x 1 * y ^ 2)| ≤
      ((WY + 1) ^ 2 + 4 * V + 3 * V ^ 2 + (1 / 2) * (WY + 3 * V + 1)) / vy2_lb := by
  obtain ⟨h1, hrem⟩ := ceVF_dw_term_bounds hA hv hV hwy
  have hsq : |1500 * x 2 * y + 1| ≤ WY + 1 :=
    (abs_add_le _ _).trans (by linarith [(abs_one : |(1 : ℝ)| = 1)])
  have hsq2 : (1500 * x 2 * y + 1) ^ 2 ≤ (WY + 1) ^ 2 := by nlinarith [abs_le.mp hsq, hWY]
  have hsplit : (1500 * x 2 * y + 1) ^ 2 + 4 * x 1 + 3 * x 1 ^ 2 -
      (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1) = (1500 * x 2 * y + 1) ^ 2 +
      (4 * x 1 + 3 * x 1 ^ 2 - (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) := by ring
  have hp := abs_add_le ((1500 * x 2 * y + 1) ^ 2)
    (4 * x 1 + 3 * x 1 ^ 2 - (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1))
  rw [abs_sq] at hp; refine ⟨h1, ?_⟩; rw [abs_div, hsplit]
  exact div_le_div₀ (by positivity) (by linarith) hvy2_pos hvy2

private lemma ceVF_dw_abs_le {A y : ℝ} {x : Fin 3 → ℝ} {U V WY vy2_lb : ℝ}
    (hA : |A| ≤ 1) (hu : |x 0| ≤ U) (hv : |x 1| ≤ V) (hV : 0 ≤ V) (hWY : 0 ≤ WY)
    (hwy : |1500 * x 2 * y| ≤ WY) (hvy2_pos : 0 < vy2_lb) (hvy2 : vy2_lb ≤ |x 1 * y ^ 2|) :
    |ceVF A y x 2| ≤ ((1 / 2) * V * (WY + V + 1) + 5000 * U +
      ((WY + 1) ^ 2 + 4 * V + 3 * V ^ 2 + (1 / 2) * (WY + 3 * V + 1)) / vy2_lb) / 1500 := by
  obtain ⟨h1, hfrac⟩ := ceVF_dw_num_frac hA hv hV hWY hwy hvy2_pos hvy2
  have h2 : |5000 * x 0| ≤ 5000 * U := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5000)]; linarith
  dsimp [ceVF]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1500)]
  have h12 := abs_sub ((1 / 2) * x 1 * (1500 * x 2 * y + x 1 + 1)) (5000 * x 0)
  have h123 := abs_add_le ((1 / 2) * x 1 * (1500 * x 2 * y + x 1 + 1) - 5000 * x 0)
    (((1500 * x 2 * y + 1) ^ 2 + 4 * x 1 + 3 * x 1 ^ 2 -
      (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) / (x 1 * y ^ 2))
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

private lemma ceVF_P'_lower_ge {A y : ℝ} {x : Fin 3 → ℝ} {u_hi V WY vy2_lb : ℝ}
    (hA : |A| ≤ 1) (hu : x 0 ≤ u_hi) (hv : |x 1| ≤ V) (hV : 0 ≤ V) (hWY : 0 ≤ WY)
    (hwy : |1500 * x 2 * y| ≤ WY) (hvy2_pos : 0 < vy2_lb) (hvy2 : vy2_lb ≤ |x 1 * y ^ 2|) :
    -((1 / 2) * V * (WY + V + 1)) - 5000 * u_hi -
      ((WY + 1) ^ 2 + 4 * V + 3 * V ^ 2 + (1 / 2) * (WY + 3 * V + 1)) / vy2_lb ≤
      1500 * ceVF A y x 2 := by
  obtain ⟨h1, hfrac⟩ := ceVF_dw_num_frac hA hv hV hWY hwy hvy2_pos hvy2
  have heq : 1500 * ceVF A y x 2 = (1 / 2) * x 1 * (1500 * x 2 * y + x 1 + 1) - 5000 * x 0 +
      ((1500 * x 2 * y + 1) ^ 2 + 4 * x 1 + 3 * x 1 ^ 2 -
        (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) / (x 1 * y ^ 2) := by dsimp [ceVF]; ring
  rw [heq]; linarith [abs_le.mp h1, abs_le.mp hfrac]

private lemma ceVF_P'_upper_le {A y : ℝ} {x : Fin 3 → ℝ} {u_lo V WY sq_lb vy2_lb vy2_ub : ℝ}
    (hA : |A| ≤ 1) (hu : u_lo ≤ x 0) (hv : |x 1| ≤ V) (hV : 0 ≤ V)
    (hvy_neg : x 1 * y ^ 2 < 0) (hwy : |1500 * x 2 * y| ≤ WY)
    (hsq_lb : sq_lb ≤ (1500 * x 2 * y + 1) ^ 2) (hvy2_lb_pos : 0 < vy2_lb)
    (hvy2_lb : vy2_lb ≤ |x 1 * y ^ 2|) (hvy2_ub : |x 1 * y ^ 2| ≤ vy2_ub) (hsq_nn : 0 ≤ sq_lb) :
    1500 * ceVF A y x 2 ≤ (1 / 2) * V * (WY + V + 1) - 5000 * u_lo - sq_lb / vy2_ub +
      (4 * V + 3 * V ^ 2 + (1 / 2) * (WY + 3 * V + 1)) / vy2_lb := by
  obtain ⟨h1, hrem⟩ := ceVF_dw_term_bounds hA hv hV hwy
  have hWY : 0 ≤ WY := (abs_nonneg _).trans hwy
  have hrem_frac : |(4 * x 1 + 3 * x 1 ^ 2 - (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) /
      (x 1 * y ^ 2)| ≤ (4 * V + 3 * V ^ 2 + (1 / 2) * (WY + 3 * V + 1)) / vy2_lb := by
    rw [abs_div]; exact div_le_div₀ (by positivity) hrem hvy2_lb_pos hvy2_lb
  have hvy_ub_pos : 0 < vy2_ub := hvy2_lb_pos.trans_le (hvy2_lb.trans hvy2_ub)
  have hsq_frac : (1500 * x 2 * y + 1) ^ 2 / (x 1 * y ^ 2) ≤ -(sq_lb / vy2_ub) := by
    have hneg_vy : -(x 1 * y ^ 2) ≤ vy2_ub := by rwa [← abs_of_neg hvy_neg]
    have hfrac1 : -(x 1 * y ^ 2) / vy2_ub ≤ 1 := (div_le_one hvy_ub_pos).mpr hneg_vy
    rw [← neg_div, div_le_iff_of_neg hvy_neg]
    have hid : (-sq_lb / vy2_ub) * (x 1 * y ^ 2) = sq_lb * (-(x 1 * y ^ 2) / vy2_ub) := by ring
    nlinarith [hsq_lb, hsq_nn, hfrac1]
  have hsplit : ((1500 * x 2 * y + 1) ^ 2 + 4 * x 1 + 3 * x 1 ^ 2 -
      (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) / (x 1 * y ^ 2) =
      (1500 * x 2 * y + 1) ^ 2 / (x 1 * y ^ 2) +
      (4 * x 1 + 3 * x 1 ^ 2 - (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) / (x 1 * y ^ 2) := by
    ring
  have heq : 1500 * ceVF A y x 2 = (1 / 2) * x 1 * (1500 * x 2 * y + x 1 + 1) - 5000 * x 0 +
      ((1500 * x 2 * y + 1) ^ 2 + 4 * x 1 + 3 * x 1 ^ 2 -
        (A / 2) * (1500 * x 2 * y + 3 * x 1 + 1)) / (x 1 * y ^ 2) := by dsimp [ceVF]; ring
  rw [heq, hsplit]; linarith [abs_le.mp h1, abs_le.mp hrem_frac, hu, hsq_frac]

private lemma mem_closedBall_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {α : ℝ → E} {t₀ tmax : ℝ} {x₀ : E} {a L : ℝ} (hα₀ : α t₀ = x₀)
    (hderiv : ∀ t ∈ Set.Icc t₀ tmax, HasDerivWithinAt α (f t (α t)) (Set.Icc t₀ tmax) t)
    (hL_nn : 0 ≤ L) (hbound : ∀ t ∈ Set.Icc t₀ tmax, ∀ x ∈ Metric.closedBall x₀ a, ‖f t x‖ ≤ L)
    (htime : L * (tmax - t₀) < a) : ∀ t ∈ Set.Icc t₀ tmax, ‖α t - x₀‖ ≤ L * (t - t₀) := by
  have hcont : ContinuousOn α (Set.Icc t₀ tmax) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  let S : Set ℝ := {s ∈ Set.Icc t₀ tmax | a ≤ ‖α s - x₀‖}
  have hS_empty : S = ∅ := by
    by_contra hne
    have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_ge : t₀ ≤ s₀ := le_csInf hS_ne fun s hs ↦ hs.1.1
    obtain ⟨s₁, hs₁⟩ := id hS_ne
    have hs₀_le : s₀ ≤ tmax := (csInf_le hS_bdd hs₁).trans hs₁.1.2
    have hs₀_norm : a ≤ ‖α s₀ - x₀‖ :=
      sInf_ge_of_cont (g := fun s ↦ ‖α s - x₀‖) (I := Set.Icc t₀ tmax) (S := S)
        (fun _ hs ↦ hs.1) hS_ne hS_bdd (fun _ hs ↦ hs.2)
        ((hcont s₀ ⟨hs₀_ge, hs₀_le⟩).sub continuousWithinAt_const).norm
    have hbefore : ∀ s ∈ Set.Ico t₀ s₀, ‖α s - x₀‖ < a := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2) (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hs₀_le⟩, not_lt.mp hge⟩)
    have hsub : Set.Icc t₀ s₀ ⊆ Set.Icc t₀ tmax := Set.Icc_subset_Icc_right hs₀_le
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hderiv s (hsub hs)).mono hsub)
      (fun s hs ↦ hbound s (hsub (Set.Ico_subset_Icc_self hs)) (α s)
        (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using (hbefore s hs).le)))
      s₀ ⟨hs₀_ge, le_rfl⟩
    rw [hα₀] at hmvt; linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hs₀_le t₀) hL_nn]
  intro t ht
  have hbefore : ∀ s ∈ Set.Ico t₀ t, ‖α s - x₀‖ < a := fun s hs ↦ by
    by_contra hge; have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht.2⟩, not_lt.mp hge⟩
    rw [hS_empty] at hsS; exact hsS
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ tmax := Set.Icc_subset_Icc_right ht.2
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs ↦ (hderiv s (hsub hs)).mono hsub)
    (fun s hs ↦ hbound s (hsub (Set.Ico_subset_Icc_self hs)) (α s)
      (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using (hbefore s hs).le)))
    t ⟨ht.1, le_rfl⟩
  rwa [hα₀] at hmvt

private lemma mem_closedBall_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {α : ℝ → E} {tmin tmax t₀ : ℝ} {x₀ : E} {a L : ℝ}
    (ht₀ : t₀ ∈ Set.Icc tmin tmax) (hα₀ : α t₀ = x₀)
    (hderiv : ∀ t ∈ Set.Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Set.Icc tmin tmax) t)
    (hL_nn : 0 ≤ L) (hbound : ∀ t ∈ Set.Icc tmin tmax, ∀ x ∈ Metric.closedBall x₀ a, ‖f t x‖ ≤ L)
    (htime : L * max (tmax - t₀) (t₀ - tmin) < a) :
    ∀ t ∈ Set.Icc tmin tmax, ‖α t - x₀‖ ≤ L * |t - t₀| := by
  have hR := mem_closedBall_right hα₀
    (fun t ht ↦ (hderiv t ⟨ht₀.1.trans ht.1, ht.2⟩).mono (Set.Icc_subset_Icc_left ht₀.1))
    hL_nn (fun t ht ↦ hbound t ⟨ht₀.1.trans ht.1, ht.2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hL_nn) htime)
  let β : ℝ → E := fun s ↦ α (2 * t₀ - s)
  have hβ₀ : β t₀ = x₀ := by dsimp [β]; rw [two_mul, add_sub_cancel_right, hα₀]
  have hβ_d : ∀ s ∈ Set.Icc t₀ (2 * t₀ - tmin),
      HasDerivWithinAt β (-f (2 * t₀ - s) (β s)) (Set.Icc t₀ (2 * t₀ - tmin)) s := fun s hs ↦ by
    have hs' : 2 * t₀ - s ∈ Set.Icc tmin tmax := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
    have hmaps : Set.MapsTo (fun r ↦ 2 * t₀ - r) (Set.Icc t₀ (2 * t₀ - tmin))
        (Set.Icc tmin tmax) := fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1, ht₀.2]⟩
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ 2 * t₀ - r) (-1)
        (Set.Icc t₀ (2 * t₀ - tmin)) s := ((hasDerivAt_id s).const_sub (2 * t₀)).hasDerivWithinAt
    simpa only [Function.comp_def, neg_smul, one_smul] using
      (hderiv (2 * t₀ - s) hs').scomp s hlin hmaps
  have hmax : 2 * t₀ - tmin - t₀ ≤ max (tmax - t₀) (t₀ - tmin) := by
    rw [show 2 * t₀ - tmin - t₀ = t₀ - tmin by ring]; exact le_max_right _ _
  have hL := mem_closedBall_right hβ₀ hβ_d
    hL_nn (fun s hs x hx ↦ by
      rw [norm_neg]
      exact hbound (2 * t₀ - s) ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩ x hx)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmax hL_nn) htime)
  intro t ht; rcases le_or_gt t₀ t with hle | hlt
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hR t ⟨hle, ht.2⟩
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have hlt' := hL (2 * t₀ - t) ⟨by linarith, by linarith [ht.1]⟩
    rw [show 2 * t₀ - t - t₀ = t₀ - t by ring] at hlt'; simpa [β, sub_sub_cancel] using hlt'

private lemma ceVF_du_abs_le {A y : ℝ} {x : Fin 3 → ℝ} (y_lo U v_lo v_hi C B : ℝ)
    (hy_lo : 0 < y_lo) (hy : y_lo ≤ y) (hu : |x 0| ≤ U) (hU : 0 ≤ U)
    (hv1 : v_lo ≤ x 1) (hv2 : x 1 ≤ v_hi) (hv_neg : v_hi < 0)
    (hC1 : -C ≤ 3 + 1 / v_hi) (hC2 : 3 + 1 / v_lo ≤ C) (hB : U / y_lo * C ≤ B) :
    |ceVF A y x 0| ≤ B := by
  have hy_pos : 0 < y := hy_lo.trans_le hy
  have hv_lo_neg : v_lo < 0 := (hv1.trans hv2).trans_lt hv_neg
  have hxv_neg : x 1 < 0 := hv2.trans_lt hv_neg
  have hinv1 : 1 / v_hi ≤ 1 / x 1 := by
    rw [le_div_iff_of_neg hxv_neg]; have h1 : (1 / v_hi) * v_hi = 1 := div_mul_cancel₀ 1 hv_neg.ne
    have h2 : 1 / v_hi < 0 := div_neg_of_pos_of_neg one_pos hv_neg; nlinarith
  have hinv2 : 1 / x 1 ≤ 1 / v_lo := by
    rw [div_le_iff_of_neg hxv_neg]
    have h1 : (1 / v_lo) * v_lo = 1 := div_mul_cancel₀ 1 hv_lo_neg.ne
    have h2 : 1 / v_lo < 0 := div_neg_of_pos_of_neg one_pos hv_lo_neg; nlinarith
  have h3v : |3 + 1 / x 1| ≤ C := abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp [ceVF]; rw [abs_mul, abs_neg, abs_div, abs_of_pos hy_pos]
  exact (mul_le_mul (div_le_div₀ hU hu hy_lo hy) h3v (abs_nonneg _)
    (div_nonneg hU hy_lo.le)).trans hB

private lemma mvt_Icc_bounds {f f' : ℝ → ℝ} {a b : ℝ} (m M : ℝ) (hab : a < b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hbd : ∀ t ∈ Set.Icc a b, m ≤ f' t ∧ f' t ≤ M) :
    m * (b - a) ≤ f b - f a ∧ f b - f a ≤ M * (b - a) := by
  obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ (hf t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hbc := hbd c (Set.Ioo_subset_Icc_self hcIoo); rw [hslope] at hbc
  exact ⟨(le_div_iff₀ (sub_pos.mpr hab)).mp hbc.1, (div_le_iff₀ (sub_pos.mpr hab)).mp hbc.2⟩

private lemma mvt_Icc_ge {f f' : ℝ → ℝ} {a b : ℝ} (m : ℝ) (hab : a < b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hbd : ∀ t ∈ Set.Icc a b, m ≤ f' t) : m * (b - a) ≤ f b - f a := by
  obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ (hf t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hbc := hbd c (Set.Ioo_subset_Icc_self hcIoo); rw [hslope] at hbc
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp hbc

private lemma ceVF_picard_ball {A : ℝ} (hA : |A| ≤ 1) {tmin tmax : ℝ}
    (htmin : 0.99 ≤ tmin) (htmax : tmax ≤ 1.02) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc tmin tmax)
    (x₀ : Fin 3 → ℝ) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hbox : ∀ x ∈ Metric.closedBall x₀ a, InBox x)
    (hnorm : ∀ y ∈ Set.Icc tmin tmax, ∀ x ∈ Metric.closedBall x₀ a, ‖ceVF A y x‖ ≤ L)
    (htime : L * max (tmax - t₀) (t₀ - tmin) < a) :
    ∃ α : ℝ → Fin 3 → ℝ, α t₀ = x₀ ∧
      (∀ y ∈ Set.Icc tmin tmax, HasDerivWithinAt α (ceVF A y (α y)) (Set.Icc tmin tmax) y) ∧
      ∀ y ∈ Set.Icc tmin tmax, ∀ i : Fin 3, |α y i - x₀ i| ≤ L * |y - t₀| := by
  let a' : ℝ≥0 := ⟨a, ha⟩; let L' : ℝ≥0 := ⟨L, hL⟩; let t₀' : Set.Icc tmin tmax := ⟨t₀, ht₀⟩
  have h1 : (a' : ℝ) = a := rfl; have h2 : (L' : ℝ) = L := rfl
  have h3 : ((0 : ℝ≥0) : ℝ) = 0 := rfl; have h4 : (t₀' : ℝ) = t₀ := rfl
  have hpl : IsPicardLindelof (ceVF A) t₀' x₀ a' 0 L' (10 ^ 7 : ℝ≥0) :=
    ⟨fun y hy ↦ ceVF_lipschitzOnWith hA ⟨htmin.trans hy.1, hy.2.trans htmax⟩ hbox,
      fun x hx ↦ (ceVF_continuousOn (hbox x hx)).mono (Set.Icc_subset_Icc htmin htmax),
      hnorm, by rw [h1, h2, h3, h4]; linarith⟩
  obtain ⟨α, hinit, hderiv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hball := mem_closedBall_of_hasDerivWithinAt ht₀ hinit hderiv hL hnorm htime
  refine ⟨α, hinit, hderiv, fun y hy i ↦ ?_⟩
  have hi : |α y i - x₀ i| ≤ ‖α y - x₀‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (α y - x₀) i
  exact hi.trans (hball y hy)

private lemma ceVF_step1_picard {A : ℝ} (hA : |A| ≤ 1) :
    ∃ α₀ : ℝ → Fin 3 → ℝ,
      α₀ 1 = ceX0 ∧
      (∀ y ∈ Set.Icc (0.99995 : ℝ) 1.0005,
        HasDerivWithinAt α₀ (ceVF A y (α₀ y)) (Set.Icc (0.99995 : ℝ) 1.0005) y) ∧
      (∀ y ∈ Set.Icc (1 : ℝ) 1.0005, α₀ y 1 ≤ -0.25) ∧
      |α₀ 1.0005 0 + 101| ≤ 0.225 ∧ -1.0101 ≤ α₀ 1.0005 1 ∧ α₀ 1.0005 1 ≤ -0.32 ∧
      160 / 1500 ≤ α₀ 1.0005 2 ∧ α₀ 1.0005 2 ≤ 850 / 1500 := by
  have hc0 : ceX0 0 = -101 := rfl; have hc1 : ceX0 1 = -1.01 := rfl
  have hc2 : ceX0 2 = -0.01 / 1500 := rfl
  have hbox : ∀ x ∈ Metric.closedBall ceX0 (0.23 : ℝ), InBox x := by
    intro x hx; rw [mem_closedBall_fin3 (by norm_num)] at hx
    have h0 := abs_le.mp (hx 0); have h1 := abs_le.mp (hx 1); have h2 := abs_le.mp (hx 2)
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hnorm : ∀ y ∈ Set.Icc (0.99995 : ℝ) 1.0005,
      ∀ x ∈ Metric.closedBall ceX0 (0.23 : ℝ), ‖ceVF A y x‖ ≤ 450 := by
    intro y hy x hx; rw [mem_closedBall_fin3 (by norm_num)] at hx
    have h0 := abs_le.mp (hx 0); have h1 := abs_le.mp (hx 1); have h2 := abs_le.mp (hx 2)
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2
    have hy_pos : 0 < y := by linarith [hy.1]
    have hv_neg : x 1 < 0 := by linarith
    have hu_abs : |x 0| ≤ 101.23 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hv_abs : |x 1| ≤ 1.24 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hw_abs : |x 2| ≤ 0.2301 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine norm_fin3_le (by norm_num) ?_ ?_ ?_
    · exact ceVF_du_abs_le 0.99995 101.23 (-1.24) (-0.78) 2.25 450 (by norm_num) hy.1 hu_abs
        (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · dsimp [ceVF]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500)]; linarith
    · have hwy : |1500 * x 2 * y| ≤ 346 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500), abs_of_pos hy_pos]
        nlinarith [hy.2, hw_abs]
      have hvy2 : 0.77 ≤ |x 1 * y ^ 2| := by
        rw [abs_mul, abs_sq, abs_of_neg hv_neg]; nlinarith [hy.1, h1.2]
      exact (ceVF_dw_abs_le hA hu_abs hv_abs (by norm_num) (by norm_num) hwy (by norm_num)
        hvy2).trans (by norm_num)
  obtain ⟨α₀, hα₀_init, hα₀_deriv, hball⟩ := ceVF_picard_ball hA (by norm_num) (by norm_num)
    1 ⟨by norm_num, by norm_num⟩ ceX0 0.23 450 (by norm_num) (by norm_num) hbox hnorm (by norm_num)
  have h_on_1 : ∀ y ∈ Set.Icc (1 : ℝ) 1.0005, ∀ i : Fin 3, |α₀ y i - ceX0 i| ≤ 0.225 := by
    intro y hy i; have hnb := hball y ⟨by linarith [hy.1], hy.2⟩ i
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)] at hnb; linarith [hy.2]
  have hP_bd : ∀ y ∈ Set.Icc (1 : ℝ) 1.0005,
      350000 ≤ 1500 * ceVF A y (α₀ y) 2 ∧ 1500 * ceVF A y (α₀ y) 2 ≤ 507000 := by
    intro y hy
    have h0 := abs_le.mp (h_on_1 y hy 0); have h1 := abs_le.mp (h_on_1 y hy 1)
    have h2 := abs_le.mp (h_on_1 y hy 2); rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2
    have hy_pos : 0 < y := by linarith [hy.1]
    have hv_neg : α₀ y 1 < 0 := by linarith
    have hv_abs : |α₀ y 1| ≤ 1.235 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hw_abs : |α₀ y 2| ≤ 0.2251 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hwy : |1500 * α₀ y 2 * y| ≤ 339 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500), abs_of_pos hy_pos]
      nlinarith [hy.2, hw_abs]
    have hvy2 : 0.78 ≤ |α₀ y 1 * y ^ 2| := by
      rw [abs_mul, abs_sq, abs_of_neg hv_neg]; nlinarith [hy.1, h1.2]
    have hvy2_ub : |α₀ y 1 * y ^ 2| ≤ 1.25 := by
      rw [abs_mul, abs_sq, abs_of_neg hv_neg]; nlinarith [hy.2, h1.1]
    have hvy_neg : α₀ y 1 * y ^ 2 < 0 := mul_neg_of_neg_of_pos hv_neg (sq_pos_of_pos hy_pos)
    exact ⟨le_trans (by norm_num) (ceVF_P'_lower_ge hA (u_hi := -100.775) (by linarith) hv_abs
        (by norm_num) (by norm_num) hwy (by norm_num) hvy2),
      le_trans (ceVF_P'_upper_le hA (u_lo := -101.225) (vy2_ub := 1.25) (by linarith) hv_abs
        (by norm_num) hvy_neg hwy (sq_nonneg _) (by norm_num) hvy2 hvy2_ub le_rfl) (by norm_num)⟩
  let P : ℝ → ℝ := fun y ↦ 1500 * α₀ y 2
  have hP_deriv : ∀ y ∈ Set.Icc (1 : ℝ) 1.0005,
      HasDerivWithinAt P (1500 * ceVF A y (α₀ y) 2) (Set.Icc (1 : ℝ) 1.0005) y := fun y hy ↦
    (hasDerivWithinAt_pi.1 ((hα₀_deriv y (Set.Icc_subset_Icc_left (by norm_num) hy)).mono
      (Set.Icc_subset_Icc_left (by norm_num))) 2).const_mul 1500
  have hP1 : P 1 = -0.01 := by dsimp [P]; rw [hα₀_init, hc2]; norm_num
  have hP_mvt_all : ∀ y ∈ Set.Icc (1 : ℝ) 1.0005, -0.01 ≤ P y ∧ P y ≤ 253.5 := by
    intro y hy; rcases hy.1.eq_or_lt with rfl | hy1
    · rw [hP1]; norm_num
    · have hsub : Set.Icc (1 : ℝ) y ⊆ Set.Icc (1 : ℝ) 1.0005 := Set.Icc_subset_Icc_right hy.2
      have hm := mvt_Icc_bounds 350000 507000 hy1
        (fun t ht ↦ (hP_deriv t (hsub ht)).mono hsub) (fun t ht ↦ hP_bd t (hsub ht))
      constructor <;> nlinarith [hy.1, hy.2, hm.1, hm.2, hP1]
  have hP_end := mvt_Icc_bounds 350000 507000 (by norm_num : (1 : ℝ) < 1.0005) hP_deriv hP_bd
  have hW_deriv : ∀ y ∈ Set.Icc (1 : ℝ) 1.0005,
      HasDerivWithinAt (fun t ↦ α₀ t 1) (P y) (Set.Icc (1 : ℝ) 1.0005) y := fun y hy ↦ by
    simpa [P, ceVF] using hasDerivWithinAt_pi.1
      ((hα₀_deriv y (Set.Icc_subset_Icc_left (by norm_num) hy)).mono
        (Set.Icc_subset_Icc_left (by norm_num))) 1
  have hW_end := mvt_Icc_bounds (-0.01) 253.5 (by norm_num : (1 : ℝ) < 1.0005) hW_deriv hP_mvt_all
  have hW1 : α₀ 1 1 = -1.01 := by rw [hα₀_init, hc1]
  refine ⟨α₀, hα₀_init, hα₀_deriv, ?_, ?_, by linarith [hW_end.1, hW1],
    by linarith [hW_end.2, hW1], by dsimp [P] at hP_end; linarith [hP_end.1, hP1],
    by dsimp [P] at hP_end; linarith [hP_end.2, hP1]⟩
  · intro y hy; have h1 := abs_le.mp (h_on_1 y hy 1); rw [hc1] at h1; linarith
  · have h0 := h_on_1 1.0005 ⟨by norm_num, le_rfl⟩ 0
    rw [hc0] at h0; simpa [sub_neg_eq_add] using h0

private lemma hasDerivWithinAt_piecewise_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : ℝ → E} {f : ℝ → E → E} {a m b : ℝ} (ham : a < m) (hmb : m < b) (heq : α m = β m)
    (hα : ∀ y ∈ Set.Icc a m, HasDerivWithinAt α (f y (α y)) (Set.Icc a m) y)
    (hβ : ∀ y ∈ Set.Icc m b, HasDerivWithinAt β (f y (β y)) (Set.Icc m b) y) :
    ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt (fun t ↦ if t ≤ m then α t else β t)
        (f y (if y ≤ m then α y else β y)) (Set.Icc a b) y := by
  let γ : ℝ → E := fun t ↦ if t ≤ m then α t else β t
  intro y hy; rcases lt_trichotomy y m with hym | hym | hmy
  · have hγ_y : γ y = α y := by simp [γ, hym.le]
    change HasDerivWithinAt γ (f y (γ y)) (Set.Icc a b) y; rw [hγ_y]
    have hnhds : Set.Icc a m ∈ 𝓝[Set.Icc a b] y := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio m, Iio_mem_nhds hym, fun t ht ↦ ⟨ht.2.1, ht.1.le⟩⟩
    exact ((hα y ⟨hy.1, hym.le⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
      ((by filter_upwards [Iio_mem_nhds hym] with t ht; simp [γ, ht.le] : γ =ᶠ[𝓝 y] α).filter_mono
        nhdsWithin_le_nhds) hγ_y
  · subst y
    have hα_left : HasDerivWithinAt γ (f m (α m)) (Set.Iic m) m :=
      ((hα m ⟨ham.le, le_rfl⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Ioi a, Ioi_mem_nhds ham, fun t ht ↦ ⟨ht.1.le, ht.2⟩⟩)).congr
        (fun t ht ↦ by simp [γ, Set.mem_Iic.mp ht]) (by simp [γ])
    have hβ_right : HasDerivWithinAt γ (f m (β m)) (Set.Ici m) m :=
      ((hβ m ⟨le_rfl, hmb.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio b, Iio_mem_nhds hmb, fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩)).congr (fun t ht ↦ by
          rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | hlt
          · simp [γ, heq]
          · simp [γ, not_le.mpr hlt]) (by simp [γ, heq])
    rw [← heq] at hβ_right
    have hunion := hα_left.union hβ_right; rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    change HasDerivWithinAt γ (f m (γ m)) (Set.Icc a b) m; simpa [γ] using hunion.hasDerivWithinAt
  · have hγ_y : γ y = β y := by simp [γ, not_le.mpr hmy]
    change HasDerivWithinAt γ (f y (γ y)) (Set.Icc a b) y; rw [hγ_y]
    have hmem : Set.Icc m b ∈ 𝓝[Set.Icc a b] y := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Ioi m, Ioi_mem_nhds hmy, fun t ht ↦ ⟨ht.1.le, ht.2.2⟩⟩
    exact ((hβ y ⟨hmy.le, hy.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      ((by filter_upwards [Ioi_mem_nhds hmy] with t (ht : m < t); simp [γ, not_le.mpr ht] :
        γ =ᶠ[𝓝 y] β).filter_mono nhdsWithin_le_nhds) hγ_y

private lemma ceVF_step2_picard {A : ℝ} (hA : |A| ≤ 1) {y₀ : ℝ} {x₀ : Fin 3 → ℝ}
    (hy₀ : y₀ ∈ Set.Icc (1.0005 : ℝ) 1.0055) (hu₀ : x₀ 0 ∈ Set.Icc (-102.5 : ℝ) (-99.5))
    (hv₀ : x₀ 1 ∈ Set.Icc (-1.02 : ℝ) (-0.25))
    (hw₀ : x₀ 2 ∈ Set.Icc (160 / 1500 : ℝ) (850 / 1500)) :
    ∃ β : ℝ → Fin 3 → ℝ,
      β y₀ = x₀ ∧ (∀ y ∈ Set.Icc y₀ (y₀ + 0.00001),
        HasDerivWithinAt β (ceVF A y (β y)) (Set.Icc y₀ (y₀ + 0.00001)) y) ∧
      (∀ y ∈ Set.Icc y₀ (y₀ + 0.00001), β y 1 ≤ -0.25 ∨ -0.32 < x₀ 1) ∧
      |β (y₀ + 0.00001) 0 - x₀ 0| ≤ 235 * 0.00001 ∧
      x₀ 1 + 160 * 0.00001 ≤ β (y₀ + 0.00001) 1 ∧
      β (y₀ + 0.00001) 2 ∈ Set.Icc (160 / 1500 : ℝ) (850 / 1500) := by
  let δ : ℝ := 0.00001; let tmax : ℝ := y₀ + δ
  have hbox : ∀ x ∈ Metric.closedBall x₀ (0.06 : ℝ), InBox x := by
    intro x hx; rw [mem_closedBall_fin3 (by norm_num)] at hx
    have h0 := abs_le.mp (hx 0); have h1 := abs_le.mp (hx 1); have h2 := abs_le.mp (hx 2)
    exact ⟨abs_le.mpr ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩,
      ⟨by linarith [hv₀.1], by linarith [hv₀.2]⟩,
      abs_le.mpr ⟨by linarith [hw₀.1], by linarith [hw₀.2]⟩⟩
  have hnorm : ∀ y ∈ Set.Icc y₀ tmax,
      ∀ x ∈ Metric.closedBall x₀ (0.06 : ℝ), ‖ceVF A y x‖ ≤ 3600 := by
    intro y hy x hx; rw [mem_closedBall_fin3 (by norm_num)] at hx
    have h0 := abs_le.mp (hx 0); have h1 := abs_le.mp (hx 1); have h2 := abs_le.mp (hx 2)
    have hy_pos : 0 < y := by linarith [hy.1, hy₀.1]
    have hv_neg : x 1 < 0 := by linarith [hv₀.2]
    have hu_abs : |x 0| ≤ 102.56 := abs_le.mpr ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
    have hv_abs : |x 1| ≤ 1.08 := abs_le.mpr ⟨by linarith [hv₀.1], by linarith [hv₀.2]⟩
    have hw_abs : |x 2| ≤ 0.63 := abs_le.mpr ⟨by linarith [hw₀.1], by linarith [hw₀.2]⟩
    refine norm_fin3_le (by norm_num) ?_ ?_ ?_
    · exact ceVF_du_abs_le 1.0005 102.56 (-1.08) (-0.19) 2.3 3600 (by norm_num)
        (by linarith [hy.1, hy₀.1]) hu_abs (by norm_num) (by linarith [hv₀.1])
        (by linarith [hv₀.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · dsimp [ceVF]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500)]; linarith
    · have hy_ub : y ≤ 1.006 := by dsimp [tmax, δ] at hy; linarith [hy.2, hy₀.2]
      have hwy : |1500 * x 2 * y| ≤ 951 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500), abs_of_pos hy_pos]
        nlinarith [hy_ub, hw_abs]
      have hvy2 : 0.19 ≤ |x 1 * y ^ 2| := by
        rw [abs_mul, abs_sq, abs_of_neg hv_neg]; nlinarith [hy.1, hy₀.1, h1.2, hv₀.2]
      exact (ceVF_dw_abs_le hA hu_abs hv_abs (by norm_num) (by norm_num) hwy (by norm_num)
        hvy2).trans (by norm_num)
  obtain ⟨β, hβ_init, hβ_deriv, hball⟩ := ceVF_picard_ball hA (by linarith [hy₀.1])
    (by dsimp [tmax, δ]; linarith [hy₀.2]) y₀ ⟨le_rfl, by norm_num [tmax, δ]⟩ x₀
    0.06 3600 (by norm_num) (by norm_num) hbox hnorm (by dsimp [tmax, δ]; norm_num)
  have h_on : ∀ y ∈ Set.Icc y₀ tmax, ∀ i : Fin 3, |β y i - x₀ i| ≤ 0.036 := by
    intro y hy i; have hnb := hball y hy i
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)] at hnb; dsimp [tmax, δ] at hy; linarith [hy.2]
  have hvy_bd : ∀ y ∈ Set.Icc y₀ tmax,
      |β y 1| ≤ 1.056 ∧ β y 1 * y ^ 2 < 0 ∧ |1500 * β y 2 * y| ≤ 910 ∧
      0.21 ≤ |β y 1 * y ^ 2| ∧ |β y 1 * y ^ 2| ≤ 1.08 := by
    intro y hy; have h1 := abs_le.mp (h_on y hy 1); have h2 := abs_le.mp (h_on y hy 2)
    have hy_pos : 0 < y := by linarith [hy.1, hy₀.1]
    have hy_ub : y ≤ 1.006 := by dsimp [tmax, δ] at hy; linarith [hy.2, hy₀.2]
    have hv_neg : β y 1 < 0 := by linarith [hv₀.2]
    have hw_abs : |β y 2| ≤ 0.603 := abs_le.mpr ⟨by linarith [hw₀.1], by linarith [hw₀.2]⟩
    refine ⟨abs_le.mpr ⟨by linarith [hv₀.1], by linarith [hv₀.2]⟩,
      mul_neg_of_neg_of_pos hv_neg (sq_pos_of_pos hy_pos), ?_, ?_, ?_⟩
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1500), abs_of_pos hy_pos]
      nlinarith [hy_ub, hw_abs]
    · rw [abs_mul, abs_sq, abs_of_neg hv_neg]; nlinarith [hy.1, hy₀.1, h1.2, hv₀.2]
    · rw [abs_mul, abs_sq, abs_of_neg hv_neg]; nlinarith [hy_ub, h1.1, hv₀.1]
  let P : ℝ → ℝ := fun y ↦ 1500 * β y 2
  have hP_deriv : ∀ y ∈ Set.Icc y₀ tmax,
      HasDerivWithinAt P (1500 * ceVF A y (β y) 2) (Set.Icc y₀ tmax) y :=
    fun y hy ↦ (hasDerivWithinAt_pi.1 (hβ_deriv y hy) 2).const_mul 1500
  have hP_upper : ∀ y ∈ Set.Icc y₀ tmax, 1500 * ceVF A y (β y) 2 ≤ 515900 := by
    intro y hy; obtain ⟨hv_abs, hvy_neg, hwy, hvy2, hvy2_ub⟩ := hvy_bd y hy
    have h0 := abs_le.mp (h_on y hy 0)
    exact (ceVF_P'_upper_le hA (u_lo := -102.536) (vy2_ub := 1.08) (by linarith [hu₀.1]) hv_abs
      (by norm_num) hvy_neg hwy (sq_nonneg _) (by norm_num) hvy2 hvy2_ub le_rfl).trans (by norm_num)
  have hP_ge_160 : ∀ y ∈ Set.Icc y₀ tmax, 160 ≤ P y := by
    by_cases hP0 : P y₀ ≤ 220
    · have hP'_pos : ∀ y ∈ Set.Icc y₀ tmax, 0 ≤ 1500 * ceVF A y (β y) 2 := by
        intro y hy; obtain ⟨hv_abs, _, _, hvy2, _⟩ := hvy_bd y hy
        have h0 := abs_le.mp (h_on y hy 0); have h2 := abs_le.mp (h_on y hy 2)
        dsimp [P] at hP0; rw [hβ_init] at hP0
        have hw_ub : 1500 * β y 2 ≤ 274 := by linarith
        have hw_lb : 106 ≤ 1500 * β y 2 := by linarith [hw₀.1]
        have hy_ub : y ≤ 1.006 := by dsimp [tmax, δ] at hy; linarith [hy.2, hy₀.2]
        have hy_pos : 0 ≤ y := by linarith [hy.1, hy₀.1]
        have h_abs : |1500 * β y 2| ≤ 274 := abs_le.mpr ⟨by linarith, hw_ub⟩
        have hwy : |1500 * β y 2 * y| ≤ 276 := by
          rw [abs_mul, abs_of_pos (by linarith [hy.1, hy₀.1] : 0 < y)]
          nlinarith [hy_ub, h_abs, abs_nonneg (1500 * β y 2), hy_pos]
        exact le_trans (by norm_num) (ceVF_P'_lower_ge hA (u_hi := -99.464) (by linarith [hu₀.2])
          hv_abs (by norm_num) (by norm_num) hwy (by norm_num) hvy2)
      intro y hy; rcases hy.1.eq_or_lt with rfl | hy_gt
      · dsimp [P]; rw [hβ_init]; linarith [hw₀.1]
      · have hsub : Set.Icc y₀ y ⊆ Set.Icc y₀ tmax := Set.Icc_subset_Icc_right hy.2
        have hm := mvt_Icc_ge 0 hy_gt (fun t ht ↦ (hP_deriv t (hsub ht)).mono hsub)
          (fun t ht ↦ hP'_pos t (hsub ht))
        have hPy₀ : 160 ≤ P y₀ := by dsimp [P]; rw [hβ_init]; linarith [hw₀.1]
        linarith
    · intro y hy; have hP0' : 220 < P y₀ := lt_of_not_ge hP0
      have h2 := abs_le.mp (h_on y hy 2); dsimp [P] at hP0' ⊢; rw [hβ_init] at hP0'; linarith
  have hP_end_le : P tmax ≤ 850 := by
    have h_bd_lo : ∀ t ∈ Set.Icc y₀ tmax, -(10 ^ 7 : ℝ) ≤ 1500 * ceVF A t (β t) 2 := by
      intro t ht
      have h_in : β t ∈ Metric.closedBall x₀ (0.06 : ℝ) :=
        (mem_closedBall_fin3 (by norm_num)).mpr fun i ↦ (h_on t ht i).trans (by norm_num)
      have h2n : |ceVF A t (β t) 2| ≤ 3600 := by
        simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (ceVF A t (β t)) 2).trans (hnorm t ht _ h_in)
      linarith [abs_le.mp h2n]
    by_cases hP0 : P y₀ ≤ 840
    · have hm := mvt_Icc_bounds (-10 ^ 7) 515900 (by norm_num [tmax, δ] : y₀ < tmax) hP_deriv
        (fun t ht ↦ ⟨h_bd_lo t ht, hP_upper t ht⟩)
      have hlen : tmax - y₀ = 0.00001 := by dsimp [tmax, δ]; ring
      linarith [hm.2]
    · have hP'_neg : ∀ y ∈ Set.Icc y₀ tmax, 1500 * ceVF A y (β y) 2 ≤ 0 := by
        intro y hy; obtain ⟨hv_abs, hvy_neg, hwy, hvy2_lb, hvy2_ub⟩ := hvy_bd y hy
        have h0 := abs_le.mp (h_on y hy 0); have h2 := abs_le.mp (h_on y hy 2)
        have hP_lb : 786 ≤ 1500 * β y 2 := by
          have : 840 < P y₀ := lt_of_not_ge hP0; dsimp [P] at this; rw [hβ_init] at this; linarith
        have hwy_lb : 786 ≤ 1500 * β y 2 * y := by nlinarith [hP_lb, hy.1, hy₀.1]
        exact le_trans (ceVF_P'_upper_le hA (u_lo := -102.536) (vy2_ub := 1.08)
          (by linarith [hu₀.1]) hv_abs (by norm_num) hvy_neg hwy
          (by nlinarith [hwy_lb] : 787 ^ 2 ≤ (1500 * β y 2 * y + 1) ^ 2)
          (by norm_num) hvy2_lb hvy2_ub (by norm_num)) (by norm_num)
      have hm := mvt_Icc_bounds (-10 ^ 7) 0 (by norm_num [tmax, δ] : y₀ < tmax) hP_deriv
        (fun t ht ↦ ⟨h_bd_lo t ht, hP'_neg t ht⟩)
      have hPy₀ : P y₀ ≤ 850 := by dsimp [P]; rw [hβ_init]; linarith [hw₀.2]
      linarith [hm.2]
  have hu_step : |β tmax 0 - x₀ 0| ≤ 235 * δ := by
    have hU_deriv : ∀ y ∈ Set.Icc y₀ tmax,
        HasDerivWithinAt (fun t ↦ β t 0) (ceVF A y (β y) 0) (Set.Icc y₀ tmax) y :=
      fun y hy ↦ hasDerivWithinAt_pi.1 (hβ_deriv y hy) 0
    have hU_bound : ∀ y ∈ Set.Ico y₀ tmax, ‖ceVF A y (β y) 0‖ ≤ 235 := by
      intro y hy; have hy' := Set.Ico_subset_Icc_self hy
      have h0 := abs_le.mp (h_on y hy' 0); have h1 := abs_le.mp (h_on y hy' 1)
      rw [Real.norm_eq_abs]
      exact ceVF_du_abs_le 1.0005 102.54 (-1.06) (-0.21) 2.1 235 (by norm_num)
        (by linarith [hy'.1, hy₀.1]) (abs_le.mpr ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩)
        (by norm_num) (by linarith [hv₀.1]) (by linarith [hv₀.2]) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hU_deriv hU_bound tmax
      ⟨by norm_num [tmax, δ], le_rfl⟩
    rw [Real.norm_eq_abs, hβ_init] at hmvt; simpa [tmax, δ] using hmvt
  have hW_step : x₀ 1 + 160 * δ ≤ β tmax 1 := by
    have hV_deriv : ∀ y ∈ Set.Icc y₀ tmax,
        HasDerivWithinAt (fun t ↦ β t 1) (P y) (Set.Icc y₀ tmax) y := fun y hy ↦ by
      simpa [P, ceVF] using hasDerivWithinAt_pi.1 (hβ_deriv y hy) 1
    have hV_mvt := mvt_Icc_ge 160 (by norm_num [tmax, δ] : y₀ < tmax) hV_deriv hP_ge_160
    have hVy₀ : β y₀ 1 = x₀ 1 := by rw [hβ_init]
    have hlen : tmax - y₀ = δ := by dsimp [tmax]; ring
    linarith
  refine ⟨β, hβ_init, hβ_deriv, ?_, hu_step, hW_step, ?_, ?_⟩
  · intro y hy; rcases le_or_gt (x₀ 1) (-0.32) with hle | hgt
    · left; have h1 := abs_le.mp (h_on y hy 1); linarith
    · exact Or.inr hgt
  · have h := hP_ge_160 tmax ⟨by norm_num [tmax, δ], le_rfl⟩; dsimp [P, tmax, δ] at h; linarith
  · have h := hP_end_le; dsimp [P, tmax, δ] at h; linarith

/-- Explicit Picard–Lindelöf counterexample showing that the global bound `W(y) < -1 / 3` and
monotonicity `R'(y) < 0` fail for both `A = 0` and `A = 1` when `-2 W(y) - R(y) > 0` (or
`d₁ ≤ (2 / 3) ε`) is not assumed. -/
theorem disproof_thm_main_anl {A : ℝ} (hA : A = 0 ∨ A = 1) :
    ∃ (y_final : ℝ) (R R' W W' W'' : ℝ → ℝ),
      1 < y_final ∧
      IsSelfSimilarODEOn A R R' W W' W'' (Set.Icc 1 y_final) ∧
      HasCollapseInitCond R W W' 1 (-0.01) (-0.02) 1000000 ∧
      ∃ y ∈ Set.Icc 1 y_final, -1 / 3 < W y ∧ 0 < R' y := by
  have hA_abs : |A| ≤ 1 := by rcases hA with rfl | rfl <;> norm_num
  let δ : ℝ := 0.00001
  let Done : (ℝ → Fin 3 → ℝ) → ℝ → ℝ → Prop := fun α y_hit y_hi ↦
    1 < y_hit ∧ y_hit < y_hi ∧ α 1 = ceX0 ∧
    (∀ y ∈ Set.Icc (0.99995 : ℝ) y_hi,
      HasDerivWithinAt α (ceVF A y (α y)) (Set.Icc (0.99995 : ℝ) y_hi) y) ∧
    (∀ y ∈ Set.Icc (1 : ℝ) y_hit, α y 1 ≤ -0.25) ∧ -1 / 3 < α y_hit 1 ∧
    α y_hit 0 < 0 ∧ α y_hit 1 < 0 ∧ 160 / 1500 ≤ α y_hit 2
  let StillInTrap : ℕ → (ℝ → Fin 3 → ℝ) → Prop := fun m α ↦
    let ym := 1.0005 + (m : ℝ) * δ
    α 1 = ceX0 ∧
    (∀ y ∈ Set.Icc (0.99995 : ℝ) ym,
      HasDerivWithinAt α (ceVF A y (α y)) (Set.Icc (0.99995 : ℝ) ym) y) ∧
    (∀ y ∈ Set.Icc (1 : ℝ) ym, α y 1 ≤ -0.25) ∧
    |α ym 0 + 101| ≤ 0.225 + 235 * ((m : ℝ) * δ) ∧
    -1.0101 + (m : ℝ) * (160 * δ) ≤ α ym 1 ∧ α ym 1 ≤ -0.32 ∧
    160 / 1500 ≤ α ym 2 ∧ α ym 2 ≤ 850 / 1500
  have h_ind : ∀ m : ℕ, m ≤ 450 →
      (∃ α y_hit y_hi, Done α y_hit y_hi) ∨ (∃ α, StillInTrap m α) := by
    intro m hm; induction m with
    | zero =>
      obtain ⟨α₀, h0, hderiv, hW_le, hu, hW_lb, hW_ub, hw_lb, hw_ub⟩ := ceVF_step1_picard hA_abs
      right; refine ⟨α₀, h0, ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero]
      exact ⟨hderiv, hW_le, hu, hW_lb, hW_ub, hw_lb, hw_ub⟩
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with
          hdone | ⟨α, h0, hderiv, hW_le, hu_bd, hW_lb, hW_ub, hw_lb, hw_ub⟩
      · exact Or.inl hdone
      · let ym : ℝ := 1.0005 + (m : ℝ) * δ
        have hm_lt : (m : ℝ) ≤ 449 := by exact_mod_cast Nat.le_of_lt_succ hm
        have hm_prod : (m : ℝ) * δ ≤ 0.0045 := by dsimp [δ]; nlinarith
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) * (160 * δ) := by dsimp [δ]; positivity
        change |α ym 0 + 101| ≤ 0.225 + 235 * ((m : ℝ) * δ) at hu_bd
        change -1.0101 + (m : ℝ) * (160 * δ) ≤ α ym 1 at hW_lb
        change α ym 1 ≤ -0.32 at hW_ub
        have hym_mem : ym ∈ Set.Icc (1.0005 : ℝ) 1.0055 := by
          dsimp [ym, δ]; constructor <;> nlinarith
        have hu_mem : α ym 0 ∈ Set.Icc (-102.5 : ℝ) (-99.5) := by
          have h1 : |α ym 0 + 101| ≤ 1.3 := by linarith
          rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
        have hv_mem : α ym 1 ∈ Set.Icc (-1.02 : ℝ) (-0.25) := ⟨by linarith, by linarith⟩
        obtain ⟨β, hβ_init, hβ_deriv, hβ_W, hβ_u, hβ_W_lb, hβ_w_lb, hβ_w_ub⟩ :=
          ceVF_step2_picard hA_abs hym_mem hu_mem hv_mem ⟨hw_lb, hw_ub⟩
        let γ : ℝ → Fin 3 → ℝ := fun t ↦ if t ≤ ym then α t else β t
        let ym1 : ℝ := ym + δ
        have hym1_eq : ym1 = 1.0005 + ((m + 1 : ℕ) : ℝ) * δ := by
          dsimp [ym1, ym, δ]; push_cast; ring
        have hγ_deriv : ∀ y ∈ Set.Icc (0.99995 : ℝ) ym1,
            HasDerivWithinAt γ (ceVF A y (γ y)) (Set.Icc (0.99995 : ℝ) ym1) y :=
          hasDerivWithinAt_piecewise_glue (by dsimp [ym, δ]; linarith [hym_mem.1])
            (by dsimp [ym1, δ]; norm_num) hβ_init.symm hderiv hβ_deriv
        have hγ_1 : γ 1 = ceX0 := by simp [γ, (by linarith [hym_mem.1] : (1 : ℝ) ≤ ym), h0]
        have hγ_ym1 : γ ym1 = β ym1 := by simp [γ, (by dsimp [ym1, δ]; norm_num : ¬ (ym1 ≤ ym))]
        have hγ_W_le : ∀ y ∈ Set.Icc (1 : ℝ) ym1, γ y 1 ≤ -0.25 := by
          intro y hy; by_cases hy_le : y ≤ ym
          · simp only [γ, hy_le, ↓reduceIte]; exact hW_le y ⟨hy.1, hy_le⟩
          · have hy_gt : ym < y := lt_of_not_ge hy_le; simp only [γ, hy_le, ↓reduceIte]
            rcases hβ_W y ⟨hy_gt.le, hy.2⟩ with h | h
            · exact h
            · exfalso; linarith
        by_cases hW_next : β ym1 1 ≤ -0.32
        · right; refine ⟨γ, hγ_1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hym1_eq]; exact hγ_deriv
          · rw [← hym1_eq]; exact hγ_W_le
          · rw [← hym1_eq, hγ_ym1]
            have h1 := abs_add_le (β ym1 0 - α ym 0) (α ym 0 + 101)
            have h2 : β ym1 0 + 101 = (β ym1 0 - α ym 0) + (α ym 0 + 101) := by ring
            have hu_d : |β ym1 0 - α ym 0| ≤ 235 * δ := by simpa [ym1, δ] using hβ_u
            calc |β ym1 0 + 101| = |(β ym1 0 - α ym 0) + (α ym 0 + 101)| := by rw [h2]
              _ ≤ |β ym1 0 - α ym 0| + |α ym 0 + 101| := h1
              _ ≤ 235 * δ + (0.225 + 235 * ((m : ℝ) * δ)) := add_le_add hu_d hu_bd
              _ = 0.225 + 235 * (((m + 1 : ℕ) : ℝ) * δ) := by push_cast; ring
          · rw [← hym1_eq, hγ_ym1]
            have hw_d : α ym 1 + 160 * δ ≤ β ym1 1 := by simpa [ym1, δ] using hβ_W_lb
            calc -1.0101 + ((m + 1 : ℕ) : ℝ) * (160 * δ)
                = (-1.0101 + (m : ℝ) * (160 * δ)) + 160 * δ := by push_cast; ring
              _ ≤ α ym 1 + 160 * δ := by linarith [hW_lb]
              _ ≤ β ym1 1 := hw_d
          · rw [← hym1_eq, hγ_ym1]; exact hW_next
          · rw [← hym1_eq, hγ_ym1]; exact hβ_w_lb
          · rw [← hym1_eq, hγ_ym1]; exact hβ_w_ub
        · have hW_gt : -0.32 < β ym1 1 := lt_of_not_ge hW_next
          have hym1_mem : ym1 ∈ Set.Icc (1.0005 : ℝ) 1.0055 := by
            dsimp [ym1, ym, δ]; constructor <;> nlinarith
          have hu1_mem : γ ym1 0 ∈ Set.Icc (-102.5 : ℝ) (-99.5) := by
            rw [hγ_ym1]
            have h1 := abs_add_le (β ym1 0 - α ym 0) (α ym 0 + 101)
            have h2 : β ym1 0 + 101 = (β ym1 0 - α ym 0) + (α ym 0 + 101) := by ring
            rw [← h2] at h1
            have hu_d : |β ym1 0 - α ym 0| ≤ 0.00235 := by dsimp [ym1, δ] at hβ_u ⊢; linarith
            have hbd_tot : |β ym1 0 + 101| ≤ 1.35 := by linarith [hu_bd, hm_prod]
            rw [abs_le] at hbd_tot; exact ⟨by linarith, by linarith⟩
          have hv1_mem : γ ym1 1 ∈ Set.Icc (-1.02 : ℝ) (-0.25) := by
            have h_ub := hγ_W_le ym1 ⟨by dsimp [ym1, ym, δ]; linarith [hym_mem.1], le_rfl⟩
            have hw_d : α ym 1 + 160 * δ ≤ β ym1 1 := by simpa [ym1, δ] using hβ_W_lb
            exact ⟨by rw [hγ_ym1]; linarith, h_ub⟩
          have hw1_mem : γ ym1 2 ∈ Set.Icc (160 / 1500 : ℝ) (850 / 1500) := by
            rw [hγ_ym1]; exact ⟨hβ_w_lb, hβ_w_ub⟩
          obtain ⟨β', hβ'_init, hβ'_deriv, _, _, _, _, _⟩ :=
            ceVF_step2_picard hA_abs hym1_mem hu1_mem hv1_mem hw1_mem
          let γ' : ℝ → Fin 3 → ℝ := fun t ↦ if t ≤ ym1 then γ t else β' t
          let ym2 : ℝ := ym1 + δ
          have hγ'_deriv : ∀ y ∈ Set.Icc (0.99995 : ℝ) ym2,
              HasDerivWithinAt γ' (ceVF A y (γ' y)) (Set.Icc (0.99995 : ℝ) ym2) y :=
            hasDerivWithinAt_piecewise_glue (by dsimp [ym1, ym, δ]; linarith [hym_mem.1])
              (by dsimp [ym2, δ]; norm_num) hβ'_init.symm hγ_deriv hβ'_deriv
          left; refine ⟨γ', ym1, ym2, by dsimp [ym1, ym, δ]; linarith [hym_mem.1],
            by dsimp [ym2, δ]; norm_num,
            by simp [γ', (by dsimp [ym1, ym, δ]; linarith [hym_mem.1] : (1 : ℝ) ≤ ym1), hγ_1],
            hγ'_deriv, fun y hy ↦ by simp only [γ', hy.2, ↓reduceIte]; exact hγ_W_le y hy,
            by simp only [γ', le_rfl, ↓reduceIte, hγ_ym1]; linarith,
            by simp only [γ', le_rfl, ↓reduceIte]; linarith [hu1_mem.2],
            by simp only [γ', le_rfl, ↓reduceIte]; linarith [hv1_mem.2],
            by simp only [γ', le_rfl, ↓reduceIte]; exact hw1_mem.1⟩
  rcases h_ind 450 le_rfl with ⟨α, y_final, y_hi, hy1, hy_hi, hα1, hα_deriv, hW_le, hW_hit,
      hu_hit, hv_hit, hw_hit⟩ | ⟨α, _, _, _, _, hW_lb, hW_ub, _, _⟩
  · let M : ℝ → ℝ := fun y ↦ 10000 * α y 0; let W : ℝ → ℝ := fun y ↦ α y 1
    let W' : ℝ → ℝ := fun y ↦ 1500 * α y 2; let R : ℝ → ℝ := fun y ↦ M y / W y
    let R' : ℝ → ℝ := fun y ↦ -(M y / (W y ^ 2 * y)) * (W' y * y + 3 * W y + 1)
    let W'' : ℝ → ℝ := fun y ↦ 1500 * ceVF A y (α y) 2
    refine ⟨y_final, R, R', W, W', W'', hy1, ?_, ?_, y_final, ⟨hy1.le, le_rfl⟩, hW_hit, ?_⟩
    · intro y hy
      have hy_int : y ∈ Set.Ioo (0.99995 : ℝ) y_hi := ⟨by linarith [hy.1], hy.2.trans_lt hy_hi⟩
      have hcoord := hasDerivAt_pi.1
        ((hα_deriv y ⟨hy_int.1.le, hy_int.2.le⟩).hasDerivAt (Icc_mem_nhds hy_int.1 hy_int.2))
      have hW_at : HasDerivAt W (W' y) y := by simpa [W, W', ceVF] using hcoord 1
      have hWy_ne : α y 1 ≠ 0 := by linarith [hW_le y hy]
      have hy_ne : y ≠ 0 := by linarith [hy.1]
      have hR_at : HasDerivAt R (R' y) y := by
        refine ((hcoord 0).const_mul 10000 |>.div hW_at hWy_ne).congr_deriv ?_
        dsimp [R', M, W, W', ceVF]; field_simp [hWy_ne, hy_ne]; ring
      refine ⟨hR_at, hW_at, (hcoord 2).const_mul 1500, ?_, ?_⟩
      · rw [ssODEMassRes_def]; dsimp [R, R', M, W, W']; field_simp [hWy_ne, hy_ne]; ring
      · rw [ssODEMomRes_def]; dsimp [R, M, W, W', W'', ceVF]; field_simp [hWy_ne, hy_ne]; ring
    · have hc0 : ceX0 0 = -101 := rfl; have hc1 : ceX0 1 = -1.01 := rfl
      have hc2 : ceX0 2 = -0.01 / 1500 := rfl
      refine ⟨by dsimp [W]; rw [hα1, hc1]; norm_num, by dsimp [W']; rw [hα1, hc2]; norm_num,
        by dsimp [R, M, W]; rw [hα1, hc0, hc1]; norm_num, by norm_num, by norm_num, by norm_num⟩
    · have hM_neg : M y_final < 0 := by dsimp [M]; linarith
      have hWy_neg : W y_final < 0 := by dsimp [W]; linarith
      have hy_pos : 0 < y_final := by linarith
      have hW'_ge : 160 ≤ W' y_final := by dsimp [W']; linarith
      have hWy_lb : -0.4 ≤ W y_final := by dsimp [W]; linarith
      exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos hM_neg
        (mul_pos (sq_pos_of_neg hWy_neg) hy_pos))) (by nlinarith)
  · exfalso; dsimp [δ] at hW_lb; linarith

end Counterexample

end Papers.arxiv_2508_12492

end

end
