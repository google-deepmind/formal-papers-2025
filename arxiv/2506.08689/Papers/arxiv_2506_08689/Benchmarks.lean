module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Figueiredo, Steven Adams, Peyman
   Mohajerin Esfahani, Luca Laurenti, "Efficient Uncertainty Propagation with Guarantees in
   Wasserstein Distance", arXiv:2506.08689 (v2), https://arxiv.org/abs/2506.08689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IntervalClamp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2506_08689.ErrorBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmark Models and Sigmoid Norm Linearizations

This module formalizes Example 2 (`\label{exampl:ImportanceOdAlphaBeta}`, Figure 2
`\label{fig:norm-linearization-representation}`) and all benchmark maps and transition operators in
Appendix B (`\label{appendix:functions}` Subsubsection B.0.1 and
`\label{subsection:further-details}` Subsection B.1) of *Efficient Uncertainty Propagation with
Guarantees in Wasserstein Distance* (`arXiv:2506.08689v2`). All results in this module are proved
under standard Lean axioms.

1. **Elementary activation, clamping, and Example 2 linearizations**:
   - Canonical logistic sigmoid `Real.sigmoid` ($x \mapsto (1 + e^{-x})^{-1}$) with global
     Lipschitz constant $1/4$ (`abs_sigmoid_sub_le`) and the three global $L_2$ norm-linearization
     pairs $(0.25^2, 0)$, $(0.13^2, 0)$, and $(0.09^2, 0.4)$ at location $c = 5$ from Example 2
     and Figure 2 (`sigmoid_c5_linearization_triples`).
   - Coordinatewise interval clamping `clampPiLp` built on canonical `Real.clampIcc` with
     nonexpansivity (`norm_clampPiLp_sub_le`).
2. **Benchmark dynamical systems and nonlinear maps (Appendix B: Subsubsection B.0.1 &
   Subsection B.1)**:
   - **Bounded Linear ($d = 2$)**: `boundedLinearMap` with global Lipschitz bound
     (`boundedLinear_lipschitz`), strict contraction factor $19/20 < 1$
     (`boundedLinear_contraction`), and uniform range bound (`boundedLinear_bounded`).
   - **Quadruple-Tank ($d = 4$)**: `quadTankMap` and additive-noise dynamics
     `quadTankAdditiveMap`, proven to be a global $L_2$-contraction with constant
     $\sqrt{3/5} < 1$ (`quadTank_lipschitz`, `quadTank_contraction`).
   - **Neural Network Layers ($d = 10$ and $d = 3$)**: `nnLayer10Map` and `nnLayer3Step` (defined
     directly via `Real.sigmoid`), proven to be global $L_2$-contractions with constants $3/4 < 1$
     and $\sqrt{37}/8 < 1$ (`nnLayer10_contraction`, `nnLayer3_contraction`), together with a
     uniform squared diameter bound for `nnLayer10Map` (`nnLayer10_bounded`).
   - **Mountain Car ($d = 2$)**: `mountainCarMap` and additive-noise dynamics
     `mountainCarAdditiveMap`, proven to be globally $2$-Lipschitz (`mountainCar_lipschitz`, and
     globally $3$-Lipschitz on the joint state-noise space via `mountainCarAdditive_lipschitz`),
     strictly non-contractive (`mountainCar_noncontractive_witness`, achieving expansion factor
     $\sqrt{2} > 1$), and uniformly bounded (`mountainCar_bounded`).
   - **Dubins Car ($d = 3$)**: `dubinsCarMap`, proven to be globally $\sqrt{10}$-Lipschitz
     (`dubinsCar_lipschitz`) and strictly expanding (`dubinsCar_expanding_witness`, mapping
     $(0, 0, 0)$ and $(0, 0, \pi)$ at distance $\pi$ to points at distance $\sqrt{\pi^2 + 9}$).
   - **Grid-comparison benchmarks ($d \in \{1, 2, 3, 4\}$, Subsection B.1)**: `gridBenchWeights`
     and `gridBenchMap` with global Lipschitz bound (`gridBenchMap_lipschitz`).

## Main declarations

- `Papers.«arxiv-2506.08689».abs_sigmoid_sub_le`,
  `Papers.«arxiv-2506.08689».sigmoid_c5_linearization_triples`,
  `Papers.«arxiv-2506.08689».clampPiLp`,
  `Papers.«arxiv-2506.08689».norm_clampPiLp_sub_le`.
- `Papers.«arxiv-2506.08689».boundedLinearMap`,
  `Papers.«arxiv-2506.08689».boundedLinear_lipschitz`,
  `Papers.«arxiv-2506.08689».boundedLinear_contraction`,
  `Papers.«arxiv-2506.08689».boundedLinear_bounded`,
  `Papers.«arxiv-2506.08689».quadTankMap`, `Papers.«arxiv-2506.08689».quadTank_lipschitz`,
  `Papers.«arxiv-2506.08689».quadTank_contraction`,
  `Papers.«arxiv-2506.08689».quadTankAdditiveMap`,
  `Papers.«arxiv-2506.08689».nnLayer10Map`, `Papers.«arxiv-2506.08689».nnLayer10_contraction`,
  `Papers.«arxiv-2506.08689».nnLayer10_bounded`,
  `Papers.«arxiv-2506.08689».nnLayer3Step`, `Papers.«arxiv-2506.08689».nnLayer3_contraction`,
  `Papers.«arxiv-2506.08689».mountainCarMap`, `Papers.«arxiv-2506.08689».mountainCar_lipschitz`,
  `Papers.«arxiv-2506.08689».mountainCar_noncontractive_witness`,
  `Papers.«arxiv-2506.08689».mountainCar_bounded`,
  `Papers.«arxiv-2506.08689».mountainCarAdditiveMap`,
  `Papers.«arxiv-2506.08689».mountainCarAdditiveMap_def`,
  `Papers.«arxiv-2506.08689».measurable_mountainCarAdditiveMap`,
  `Papers.«arxiv-2506.08689».mountainCarAdditive_lipschitz`,
  `Papers.«arxiv-2506.08689».dubinsCarMap`, `Papers.«arxiv-2506.08689».dubinsCar_lipschitz`,
  `Papers.«arxiv-2506.08689».dubinsCar_expanding_witness`,
  `Papers.«arxiv-2506.08689».gridBenchMap`, `Papers.«arxiv-2506.08689».gridBenchMap_lipschitz`.

## Source correspondence

- `method_error_bounds.tex`: Figure 2 (`\label{fig:norm-linearization-representation}`) and
  Example 2 (`\label{exampl:ImportanceOdAlphaBeta}`).
- `appendix_exp_details.tex`: Appendix B, Table 3 (`\label{table:details-summary}`),
  Subsubsection B.0.1 (`\label{appendix:functions}`), and Subsection B.1
  (`\label{subsection:further-details}`).

## Formalization notes

None for the results in this module.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_08689

/-- Euclidean exponent witness `1 ≤ ENNReal.ofReal 2` for `PiLp` and `WithLp` norm instances. -/
scoped instance instFactOneLeOfRealTwo : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨by norm_num⟩

private lemma piLp2_norm_sq_eq {d : ℕ} (z : PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)) :
    ‖z‖ ^ 2 = ∑ i : Fin d, (z i) ^ 2 := by
  have h2 : (ENNReal.ofReal 2).toReal = 2 := by norm_num
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (ENNReal.ofReal 2).toReal), h2, ← Real.rpow_two,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel (by norm_num), Real.rpow_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma piLp2_norm_le_of_sq_sum {d : ℕ} {z : PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)}
    {R : ℝ} (hR : 0 ≤ R) (hsum : ∑ i : Fin d, (z i) ^ 2 ≤ R ^ 2) :
    ‖z‖ ≤ R := by
  rw [← Real.sqrt_sq hR, ← Real.sqrt_sq (norm_nonneg z), piLp2_norm_sq_eq]
  exact Real.sqrt_le_sqrt hsum

/-! ### 1. Sigmoid Activation, Example 2 Linearizations, and Coordinatewise Clamping -/

section ElementaryMaps

private lemma real_sigmoid_eq_one_div (x : ℝ) :
    Real.sigmoid x = 1 / (1 + Real.exp (-x)) := by
  rw [Real.sigmoid_def, one_div]

private lemma real_sigmoid_deriv_eq (t : ℝ) :
    deriv Real.sigmoid t = Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 := by
  rw [(Real.hasDerivAt_sigmoid t).deriv, Real.sigmoid_def]
  have hpos : 0 < 1 + Real.exp (-t) := by positivity
  field_simp
  ring

/-- Global Lipschitz bound for `Real.sigmoid`:
`|Real.sigmoid x - Real.sigmoid y| ≤ (1 / 4) * |x - y|`. -/
theorem abs_sigmoid_sub_le (x y : ℝ) :
    |Real.sigmoid x - Real.sigmoid y| ≤ (1 / 4 : ℝ) * |x - y| := by
  have hlip := lipschitzWith_of_nnNorm_deriv_le (C := ⟨1 / 4, by norm_num⟩)
    differentiable_sigmoid fun t ↦ ?_
  · have h := hlip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h
  · rw [real_sigmoid_deriv_eq t]
    change |Real.exp (-t) / (1 + Real.exp (-t)) ^ 2| ≤ 1 / 4
    have hu : 0 < Real.exp (-t) := Real.exp_pos (-t)
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (1 - Real.exp (-t))]

private lemma sigmoid_deriv_mono_nonpos {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 ≤ Real.exp (-y) / (1 + Real.exp (-y)) ^ 2 := by
  set u := Real.exp (-x)
  set v := Real.exp (-y)
  have hu : 0 < u := Real.exp_pos (-x)
  have hv : 0 < v := Real.exp_pos (-y)
  have hv1 : 1 ≤ v := Real.one_le_exp (neg_nonneg.2 hy)
  have huv : v ≤ u := Real.exp_le_exp.2 (neg_le_neg hxy)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hid : v * (1 + u) ^ 2 - u * (1 + v) ^ 2 = (u - v) * (u * v - 1) := by ring
  have hmul : 1 ≤ u * v := by nlinarith
  nlinarith

private lemma sigmoid_tangent_le_of_nonpos {x t₀ : ℝ} (hx : x ≤ 0) (ht₀ : t₀ ≤ 0) :
    Real.sigmoid t₀ + (Real.exp (-t₀) / (1 + Real.exp (-t₀)) ^ 2) * (x - t₀) ≤
      Real.sigmoid x := by
  rcases lt_trichotomy x t₀ with hlt | rfl | hgt
  · obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope Real.sigmoid hlt
      continuous_sigmoid.continuousOn differentiable_sigmoid.differentiableOn
    rw [real_sigmoid_deriv_eq z] at hslope
    have hle := sigmoid_deriv_mono_nonpos hz.2.le ht₀
    rw [hslope, div_le_iff₀ (sub_pos.2 hlt)] at hle
    linarith
  · simp
  · obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope Real.sigmoid hgt
      continuous_sigmoid.continuousOn differentiable_sigmoid.differentiableOn
    rw [real_sigmoid_deriv_eq z] at hslope
    have hle := sigmoid_deriv_mono_nonpos hz.1.le (hz.2.le.trans hx)
    rw [hslope, le_div_iff₀ (sub_pos.2 hgt)] at hle
    linarith

private lemma exp_le_of_one_le_mul_pow {y C : ℝ} {n : ℕ} (hn : n ≠ 0) (hy : 0 ≤ 1 - y / n)
    (hC : 1 ≤ C * (1 - y / n) ^ n) : Real.exp y ≤ C := by
  have h1 : 1 - y / n ≤ Real.exp (-(y / n)) := by linarith [Real.add_one_le_exp (-(y / n))]
  have hpow : (1 - y / n) ^ n ≤ Real.exp (-y) := by
    refine (pow_le_pow_left₀ hy h1 n).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have hC0 : 0 ≤ C := by
    by_contra hneg
    have hpos : 0 ≤ (1 - y / n) ^ n := pow_nonneg hy n
    nlinarith
  have hmul : 1 ≤ C * Real.exp (-y) := hC.trans (mul_le_mul_of_nonneg_left hpow hC0)
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hprod : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_right hmul hexp_pos.le]

private lemma abs_sigmoid_sub_five_le (x : ℝ) :
    |Real.sigmoid x - Real.sigmoid 5| ≤ 0.13 * |x - 5| := by
  rcases le_total (9 / 4 : ℝ) x with hx94 | hx94
  · have hexp94 : Real.exp (-9 / 4) ≤ 0.13 := by
      have h1 : (73 / 64 : ℝ) ≤ Real.exp (9 / 64) := by linarith [Real.add_one_le_exp (9 / 64)]
      have hpow : (73 / 64 : ℝ) ^ 16 ≤ Real.exp (9 / 4) := by
        refine (pow_le_pow_left₀ (by norm_num) h1 16).trans_eq ?_
        rw [← Real.exp_nat_mul]; norm_num
      have hnum : (1 : ℝ) ≤ 0.13 * (73 / 64 : ℝ) ^ 16 := by norm_num
      have hmul : 1 ≤ 0.13 * Real.exp (9 / 4) :=
        hnum.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
      have hprod : Real.exp (9 / 4) * Real.exp (-9 / 4) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-9 / 4)]
    have hderiv_le : ∀ t ∈ Set.Ici (9 / 4 : ℝ), ‖deriv Real.sigmoid t‖ ≤ 0.13 := fun t ht ↦ by
      rw [real_sigmoid_deriv_eq t, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have ht_exp : Real.exp (-t) ≤ Real.exp (-9 / 4) := Real.exp_le_exp.2 (by linarith [ht.out])
      have hden : 1 ≤ (1 + Real.exp (-t)) ^ 2 := by
        nlinarith [Real.exp_pos (-t)]
      exact (div_le_self (Real.exp_pos (-t)).le hden).trans (ht_exp.trans hexp94)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ differentiable_sigmoid t) hderiv_le (convex_Ici (9 / 4))
      (by norm_num : (5 : ℝ) ∈ Set.Ici (9 / 4)) hx94
    simpa only [Real.norm_eq_abs] using hmvt
  · have hx5 : x < 5 := by linarith
    have hs5 : Real.sigmoid x < Real.sigmoid 5 := Real.sigmoid_strictMono hx5
    have hs5_lt : Real.sigmoid 5 < 1 := Real.sigmoid_lt_one 5
    rw [abs_of_neg (sub_neg.2 hs5), abs_of_neg (sub_neg.2 hx5), neg_sub, neg_sub]
    rcases le_total 1 x with hx1 | hx1
    · have hs1 : 2 / 3 ≤ Real.sigmoid 1 := by
        rw [real_sigmoid_eq_one_div]
        have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have he_neg : Real.exp (-1) ≤ 1 / 2 := by
          have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (-1)]
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsx : 2 / 3 ≤ Real.sigmoid x := hs1.trans (Real.sigmoid_monotone hx1)
      linarith
    · rcases le_total 0 x with hx0 | hx0
      · have hs0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero]; norm_num
        have hsx : 1 / 2 ≤ Real.sigmoid x := hs0 ▸ Real.sigmoid_monotone hx0
        linarith
      · let t₀ : ℝ := -Real.log (28 / 5)
        have ht₀_nonpos : t₀ ≤ 0 := neg_nonpos.2 (Real.log_nonneg (by norm_num))
        have hexp_t₀ : Real.exp (-t₀) = 28 / 5 := by
          dsimp only [t₀]; rw [neg_neg, Real.exp_log (by norm_num)]
        have htan := sigmoid_tangent_le_of_nonpos hx0 ht₀_nonpos
        rw [real_sigmoid_eq_one_div t₀, hexp_t₀] at htan
        have hexp85 : Real.exp (8 / 5) ≤ 28 / 5 :=
          exp_le_of_one_le_mul_pow (n := 16) (by norm_num) (by norm_num) (by norm_num)
        have hlog85 : (8 / 5 : ℝ) ≤ Real.log (28 / 5) := by
          rw [← Real.log_exp (8 / 5)]
          exact Real.log_le_log (Real.exp_pos _) hexp85
        have hxt₀ : x + 8 / 5 ≤ x - t₀ := by dsimp only [t₀]; linarith
        linarith

private lemma sq_sigmoid_sub_five_le_affine_bias (x : ℝ) :
    (Real.sigmoid x - Real.sigmoid 5) ^ 2 ≤ 0.09 ^ 2 * (x - 5) ^ 2 + 0.4 := by
  have hsx_pos := Real.sigmoid_pos x
  have hsx_lt := Real.sigmoid_lt_one x
  have hs5_lt := Real.sigmoid_lt_one 5
  have hexp5 : Real.exp 5 ≤ 230 :=
    exp_le_of_one_le_mul_pow (n := 32) (by norm_num) (by norm_num) (by norm_num)
  have hs5_le : Real.sigmoid 5 ≤ 230 / 231 := by
    rw [real_sigmoid_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hprod : Real.exp 5 * Real.exp (-5) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-5)]
  rcases le_total (-1 / 2 : ℝ) x with hx_half | hx_half
  · have hexp_half : Real.exp (1 / 2) ≤ 5 / 3 :=
      exp_le_of_one_le_mul_pow (n := 16) (by norm_num) (by norm_num) (by norm_num)
    have hshalf : 3 / 8 ≤ Real.sigmoid (-1 / 2) := by
      rw [real_sigmoid_eq_one_div, show -(-1 / 2 : ℝ) = 1 / 2 by norm_num,
        le_div_iff₀ (by positivity)]
      linarith
    have hsx_ge : 3 / 8 ≤ Real.sigmoid x := hshalf.trans (Real.sigmoid_monotone hx_half)
    have hs5_ge : 3 / 8 ≤ Real.sigmoid 5 :=
      hshalf.trans (Real.sigmoid_monotone (by norm_num : (-1 / 2 : ℝ) ≤ 5))
    have habs : |Real.sigmoid x - Real.sigmoid 5| ≤ 5 / 8 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (x - 5)]
  · have hs5_gt : Real.sigmoid x < Real.sigmoid 5 := Real.sigmoid_strictMono (by linarith)
    rcases le_total x (-93 / 26 : ℝ) with hx_far | hx_mid
    · have hsub : Real.sigmoid 5 - Real.sigmoid x ≤ 230 / 231 := by linarith
      have hsq : (Real.sigmoid x - Real.sigmoid 5) ^ 2 ≤ (230 / 231 : ℝ) ^ 2 := by
        rw [show (Real.sigmoid x - Real.sigmoid 5) ^ 2 =
            (Real.sigmoid 5 - Real.sigmoid x) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) hsub 2
      have hx_sq : (5 + 93 / 26 : ℝ) ^ 2 ≤ (x - 5) ^ 2 := by
        rw [show (x - 5) ^ 2 = (5 - x) ^ 2 by ring]
        exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith
    · have hx0 : x ≤ 0 := by linarith
      let t₂ : ℝ := -Real.log 13
      have ht₂_nonpos : t₂ ≤ 0 := neg_nonpos.2 (Real.log_nonneg (by norm_num))
      have hexp_t₂ : Real.exp (-t₂) = 13 := by
        dsimp only [t₂]; rw [neg_neg, Real.exp_log (by norm_num)]
      have htan := sigmoid_tangent_le_of_nonpos hx0 ht₂_nonpos
      rw [real_sigmoid_eq_one_div t₂, hexp_t₂] at htan
      have hexp52 : Real.exp (5 / 2) ≤ 13 :=
        exp_le_of_one_le_mul_pow (n := 64) (by norm_num) (by norm_num) (by norm_num)
      have hlog52 : (5 / 2 : ℝ) ≤ Real.log 13 := by
        rw [← Real.log_exp (5 / 2)]
        exact Real.log_le_log (Real.exp_pos _) hexp52
      have hxt₂ : x + 5 / 2 ≤ x - t₂ := by dsimp only [t₂]; linarith
      have hL_le : 1 / 14 + (13 / 196 : ℝ) * (x + 5 / 2) ≤ Real.sigmoid x := by linarith
      have hdiff_le : Real.sigmoid 5 - Real.sigmoid x ≤
          230 / 231 - (1 / 14 + (13 / 196 : ℝ) * (x + 5 / 2)) := by linarith
      have hsq : (Real.sigmoid x - Real.sigmoid 5) ^ 2 ≤
          (230 / 231 - (1 / 14 + (13 / 196 : ℝ) * (x + 5 / 2))) ^ 2 := by
        rw [show (Real.sigmoid x - Real.sigmoid 5) ^ 2 =
            (Real.sigmoid 5 - Real.sigmoid x) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) hdiff_le 2
      nlinarith [sq_nonneg (x + 53 / 20)]

/-- At location `c = 5` with exponent `ρ = 2` on `ℝ`, all three pairs `(0.25 ^ 2, 0)`,
`(0.13 ^ 2, 0)`, and `(0.09 ^ 2, 0.4)` form valid global norm linearizations of `Real.sigmoid`,
with strictly decreasing slopes `0.09 ^ 2 < 0.13 ^ 2 < 0.25 ^ 2`. -/
theorem sigmoid_c5_linearization_triples :
    HasGlobalNormLinearization 2 (Set.univ : Set ℝ) Real.sigmoid (fun _ : Fin 1 ↦ 5)
      (fun _ ↦ 0.25 ^ 2) (fun _ ↦ 0) ∧
    HasGlobalNormLinearization 2 (Set.univ : Set ℝ) Real.sigmoid (fun _ : Fin 1 ↦ 5)
      (fun _ ↦ 0.13 ^ 2) (fun _ ↦ 0) ∧
    HasGlobalNormLinearization 2 (Set.univ : Set ℝ) Real.sigmoid (fun _ : Fin 1 ↦ 5)
      (fun _ ↦ 0.09 ^ 2) (fun _ ↦ 0.4) ∧
    (0.09 : ℝ) ^ 2 < 0.13 ^ 2 ∧ (0.13 : ℝ) ^ 2 < 0.25 ^ 2 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [hasGlobalNormLinearization_def]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun _ x _ ↦ ?_⟩
    rw [Real.rpow_two, Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      add_zero]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sigmoid_sub_le x 5) 2
    rw [sq_abs] at h
    linarith [sq_abs (x - 5)]
  · rw [hasGlobalNormLinearization_def]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun _ x _ ↦ ?_⟩
    rw [Real.rpow_two, Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      add_zero]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sigmoid_sub_five_le x) 2
    rw [sq_abs] at h
    linarith [sq_abs (x - 5)]
  · rw [hasGlobalNormLinearization_def]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ x _ ↦ ?_⟩
    rw [Real.rpow_two, Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact sq_sigmoid_sub_five_le_affine_bias x

/-- Coordinatewise interval clamping on `PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)` via
`Real.clampIcc`. -/
def clampPiLp {d : ℕ} (lo hi : Fin d → ℝ)
    (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)) :
    PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal 2) fun i : Fin d ↦ Real.clampIcc (lo i) (hi i) (x i)

/-- Definitional equation for `clampPiLp`. -/
theorem clampPiLp_def {d : ℕ} (lo hi : Fin d → ℝ)
    (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)) :
    clampPiLp lo hi x =
      WithLp.toLp (ENNReal.ofReal 2) fun i : Fin d ↦ Real.clampIcc (lo i) (hi i) (x i) := by
  rfl

/-- Coordinatewise clamping is `1`-Lipschitz in the Euclidean $L_2$ norm. -/
theorem norm_clampPiLp_sub_le {d : ℕ} (lo hi : Fin d → ℝ)
    (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)) :
    ‖clampPiLp lo hi x - clampPiLp lo hi y‖ ≤ ‖x - y‖ := by
  refine piLp2_norm_le_of_sq_sum (norm_nonneg (x - y)) ?_
  rw [piLp2_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change (Real.clampIcc (lo i) (hi i) (x i) - Real.clampIcc (lo i) (hi i) (y i)) ^ 2 ≤
    (x i - y i) ^ 2
  rw [← sq_abs (Real.clampIcc (lo i) (hi i) (x i) - Real.clampIcc (lo i) (hi i) (y i)),
    ← sq_abs (x i - y i)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (Real.abs_clampIcc_sub_clampIcc_le (lo i) (hi i) (x i) (y i)) 2

end ElementaryMaps

/-! ### 2. Benchmark Functions and Dynamical Systems (Appendix B) -/

section BenchmarkSystems

/-- Two-dimensional clamped linear benchmark map
$f_{\mathrm{BoundLin}}(x) = \mathrm{clamp}\left(
\begin{bmatrix}0 & 0.4 \\ 0.3 & 0.8\end{bmatrix} x,
\begin{bmatrix}-2 \\ -2\end{bmatrix}, \begin{bmatrix}2 \\ 2\end{bmatrix}\right)$. -/
def boundedLinearMap (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) :=
  clampPiLp (fun _ ↦ -2) (fun _ ↦ 2)
    (WithLp.toLp (ENNReal.ofReal 2) ![0.4 * x 1, 0.3 * x 0 + 0.8 * x 1])

/-- Definitional equation for `boundedLinearMap`. -/
theorem boundedLinearMap_def (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    boundedLinearMap x = clampPiLp (fun _ ↦ -2) (fun _ ↦ 2)
      (WithLp.toLp (ENNReal.ofReal 2) ![0.4 * x 1, 0.3 * x 0 + 0.8 * x 1]) := by rfl

/-- Measurability of `boundedLinearMap`. -/
theorem measurable_boundedLinearMap : Measurable boundedLinearMap := by
  refine (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 2 → ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦ ?_)
  fin_cases i
  · exact (Real.measurable_clampIcc _ _).comp ((PiLp.continuous_apply _ _ 1).measurable.const_mul _)
  · exact (Real.measurable_clampIcc _ _).comp
      (((PiLp.continuous_apply _ _ 0).measurable.const_mul _).add
        ((PiLp.continuous_apply _ _ 1).measurable.const_mul _))

/-- Global Lipschitz bound for `boundedLinearMap`: `‖f x - f y‖ ≤ 1 * ‖x - y‖`. -/
theorem boundedLinear_lipschitz (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    ‖boundedLinearMap x - boundedLinearMap y‖ ≤ 1 * ‖x - y‖ := by
  rw [one_mul]
  let u : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) :=
    WithLp.toLp (ENNReal.ofReal 2) ![0.4 * x 1, 0.3 * x 0 + 0.8 * x 1]
  let v : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) :=
    WithLp.toLp (ENNReal.ofReal 2) ![0.4 * y 1, 0.3 * y 0 + 0.8 * y 1]
  refine (norm_clampPiLp_sub_le (fun _ ↦ -2) (fun _ ↦ 2) u v).trans ?_
  refine piLp2_norm_le_of_sq_sum (norm_nonneg (x - y)) ?_
  rw [piLp2_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change (0.4 * x 1 - 0.4 * y 1) ^ 2 + ((0.3 * x 0 + 0.8 * x 1) - (0.3 * y 0 + 0.8 * y 1)) ^ 2 ≤
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
    sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]

/-- Uniform norm bound for `boundedLinearMap`: `‖boundedLinearMap x‖ ≤ √8`. -/
theorem boundedLinear_bounded (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    ‖boundedLinearMap x‖ ≤ √8 := by
  refine piLp2_norm_le_of_sq_sum (Real.sqrt_nonneg 8) ?_
  rw [Real.sq_sqrt (by norm_num), Fin.sum_univ_two]
  have h0 := Real.clampIcc_mem_Icc (by norm_num : (-2 : ℝ) ≤ 2) (0.4 * x 1)
  have h1 := Real.clampIcc_mem_Icc (by norm_num : (-2 : ℝ) ≤ 2) (0.3 * x 0 + 0.8 * x 1)
  change (Real.clampIcc (-2) 2 (0.4 * x 1)) ^ 2 +
    (Real.clampIcc (-2) 2 (0.3 * x 0 + 0.8 * x 1)) ^ 2 ≤ 8
  nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- Global `(19 / 20)`-contraction bound for `boundedLinearMap`:
`‖boundedLinearMap x - boundedLinearMap y‖ ≤ (19 / 20 : ℝ) * ‖x - y‖`. -/
theorem boundedLinear_contraction (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    ‖boundedLinearMap x - boundedLinearMap y‖ ≤ (19 / 20 : ℝ) * ‖x - y‖ := by
  let u : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) :=
    WithLp.toLp (ENNReal.ofReal 2) ![0.4 * x 1, 0.3 * x 0 + 0.8 * x 1]
  let v : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) :=
    WithLp.toLp (ENNReal.ofReal 2) ![0.4 * y 1, 0.3 * y 0 + 0.8 * y 1]
  refine (norm_clampPiLp_sub_le (fun _ ↦ -2) (fun _ ↦ 2) u v).trans ?_
  refine piLp2_norm_le_of_sq_sum (by positivity) ?_
  rw [mul_pow, piLp2_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change (0.4 * x 1 - 0.4 * y 1) ^ 2 +
      ((0.3 * x 0 + 0.8 * x 1) - (0.3 * y 0 + 0.8 * y 1)) ^ 2 ≤
    (19 / 20 : ℝ) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
  nlinarith [sq_nonneg (0.8125 * (x 0 - y 0) - 0.24 * (x 1 - y 1)), sq_nonneg (x 1 - y 1)]

/-- Four-dimensional Quadruple-Tank linear transition map
$f_{\mathrm{QuadTank}}(x) = A_{\mathrm{QT}} x$. -/
def quadTankMap (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) :
    PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal 2)
    ![0.721 * x 0 + 0.041 * x 2, 0.718 * x 1 + 0.033 * x 3, 0.724 * x 2, 0.737 * x 3]

/-- Definitional equation for `quadTankMap`. -/
theorem quadTankMap_def (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) :
    quadTankMap x = WithLp.toLp (ENNReal.ofReal 2)
      ![0.721 * x 0 + 0.041 * x 2, 0.718 * x 1 + 0.033 * x 3, 0.724 * x 2, 0.737 * x 3] := by rfl

/-- Measurability of `quadTankMap`. -/
theorem measurable_quadTankMap : Measurable quadTankMap := by
  refine (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 4 → ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦ ?_)
  fin_cases i
  · exact ((PiLp.continuous_apply _ _ 0).measurable.const_mul _).add
      ((PiLp.continuous_apply _ _ 2).measurable.const_mul _)
  · exact ((PiLp.continuous_apply _ _ 1).measurable.const_mul _).add
      ((PiLp.continuous_apply _ _ 3).measurable.const_mul _)
  · exact (PiLp.continuous_apply _ _ 2).measurable.const_mul _
  · exact (PiLp.continuous_apply _ _ 3).measurable.const_mul _

/-- Quantitative Euclidean $L_2$-contraction bound for `quadTankMap` with Lipschitz constant
$\sqrt{3/5}$. -/
theorem quadTank_lipschitz (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) :
    ‖quadTankMap x - quadTankMap y‖ ≤ √(3 / 5) * ‖x - y‖ := by
  have hL : 0 ≤ √(3 / 5) * ‖x - y‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine piLp2_norm_le_of_sq_sum hL ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), piLp2_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  change ((0.721 * x 0 + 0.041 * x 2) - (0.721 * y 0 + 0.041 * y 2)) ^ 2 +
      ((0.718 * x 1 + 0.033 * x 3) - (0.718 * y 1 + 0.033 * y 3)) ^ 2 +
      (0.724 * x 2 - 0.724 * y 2) ^ 2 + (0.737 * x 3 - 0.737 * y 3) ^ 2 ≤
    (3 / 5 : ℝ) *
      ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2)
  nlinarith [sq_nonneg ((x 0 - y 0) - (x 2 - y 2)), sq_nonneg ((x 1 - y 1) - (x 3 - y 3)),
    sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]

/-- Global contraction witness for `quadTankMap` in the Euclidean $L_2$ norm with factor
$\sqrt{3/5} < 1$. -/
theorem quadTank_contraction :
    ∃ L : ℝ, 0 ≤ L ∧ L < 1 ∧
      ∀ x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ),
        ‖quadTankMap x - quadTankMap y‖ ≤ L * ‖x - y‖ :=
  ⟨√(3 / 5), Real.sqrt_nonneg _, (Real.sqrt_lt' zero_lt_one).2 (by norm_num), quadTank_lipschitz⟩

/-- Stochastic additive-noise Quadruple-Tank transition map
$(x, \omega) \mapsto f_{\mathrm{QuadTank}}(x) + \omega$ on the $L_2$ joint state-noise space. -/
def quadTankAdditiveMap :
    WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ)) →
    PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ) :=
  fun z ↦ quadTankMap z.ofLp.1 + z.ofLp.2

/-- Definitional equation for `quadTankAdditiveMap`. -/
theorem quadTankAdditiveMap_def
    (z : WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))) :
    quadTankAdditiveMap z = quadTankMap z.ofLp.1 + z.ofLp.2 := by
  rfl

/-- Measurability of `quadTankAdditiveMap`. -/
theorem measurable_quadTankAdditiveMap : Measurable quadTankAdditiveMap := by
  let eProd := (MeasurableEquiv.toLp (ENNReal.ofReal 2)
    (PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ) ×
     PiLp (ENNReal.ofReal 2) (fun _ : Fin 4 ↦ ℝ))).symm
  exact (measurable_quadTankMap.comp eProd.measurable.fst).add eProd.measurable.snd

/-- Diagonal weight vector $A_{10}$ for the `10`-dimensional sigmoid neural-network layer. -/
def nnLayer10Weights : Fin 10 → ℝ :=
  ![3, 1e-3, 5e-3, 7e-3, 3e-2, 1e-3, 1e-3, 1e-3, 1e-3, 1e-3]

/-- Definitional equation for `nnLayer10Weights`. -/
theorem nnLayer10Weights_def :
    nnLayer10Weights = ![3, 1e-3, 5e-3, 7e-3, 3e-2, 1e-3, 1e-3, 1e-3, 1e-3, 1e-3] := by rfl

/-- `10`-dimensional neural-network layer benchmark map $x \mapsto \sigma(A_{10} x)$ using
`Real.sigmoid`. -/
def nnLayer10Map (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ)) :
    PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal 2) fun i : Fin 10 ↦ Real.sigmoid (nnLayer10Weights i * x i)

/-- Definitional equation for `nnLayer10Map`. -/
theorem nnLayer10Map_def (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ)) :
    nnLayer10Map x =
      WithLp.toLp (ENNReal.ofReal 2) fun i : Fin 10 ↦ Real.sigmoid (nnLayer10Weights i * x i) := by
  rfl

/-- Measurability of `nnLayer10Map`. -/
theorem measurable_nnLayer10Map : Measurable nnLayer10Map :=
  (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 10 → ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦
      continuous_sigmoid.measurable.comp ((PiLp.continuous_apply _ _ i).measurable.const_mul _))

/-- Global contraction of `nnLayer10Map`: it is globally `(3 / 4)`-Lipschitz (`3 / 4 < 1`). -/
theorem nnLayer10_contraction (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ)) :
    ‖nnLayer10Map x - nnLayer10Map y‖ ≤ (3 / 4 : ℝ) * ‖x - y‖ := by
  refine piLp2_norm_le_of_sq_sum (by positivity) ?_
  rw [mul_pow, piLp2_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw : |nnLayer10Weights i| ≤ 3 := by
    fin_cases i <;> norm_num [nnLayer10Weights]
  have hstep : |Real.sigmoid (nnLayer10Weights i * x i) -
      Real.sigmoid (nnLayer10Weights i * y i)| ≤ (3 / 4 : ℝ) * |x i - y i| := by
    refine (abs_sigmoid_sub_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    nlinarith [abs_nonneg (x i - y i)]
  have hsq : |Real.sigmoid (nnLayer10Weights i * x i) -
      Real.sigmoid (nnLayer10Weights i * y i)| ^ 2 ≤ ((3 / 4 : ℝ) * |x i - y i|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hstep 2
  change (Real.sigmoid (nnLayer10Weights i * x i) -
      Real.sigmoid (nnLayer10Weights i * y i)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 * (x i - y i) ^ 2
  simpa [sq_abs, mul_pow] using hsq

/-- Uniform squared range diameter bound for `nnLayer10Map`:
for all $x, y \in \mathbb{R}^{10}$, `‖nnLayer10Map x - nnLayer10Map y‖ ^ 2 ≤ 10`. -/
theorem nnLayer10_bounded (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 10 ↦ ℝ)) :
    ‖nnLayer10Map x - nnLayer10Map y‖ ^ 2 ≤ 10 := by
  rw [piLp2_norm_sq_eq]
  calc ∑ i : Fin 10, (nnLayer10Map x - nnLayer10Map y) i ^ 2
      ≤ ∑ _i : Fin 10, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hx0 := Real.sigmoid_pos (nnLayer10Weights i * x i)
        have hx1 := Real.sigmoid_lt_one (nnLayer10Weights i * x i)
        have hy0 := Real.sigmoid_pos (nnLayer10Weights i * y i)
        have hy1 := Real.sigmoid_lt_one (nnLayer10Weights i * y i)
        have habs : |(nnLayer10Map x - nnLayer10Map y) i| ≤ 1 := by
          change |Real.sigmoid (nnLayer10Weights i * x i) -
            Real.sigmoid (nnLayer10Weights i * y i)| ≤ 1
          exact abs_le.2 ⟨by linarith, by linarith⟩
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)
    _ = 10 := by simp

/-- Diagonal state weight vector $A_3 = \mathrm{diag}(3.0, 1.5, 1.2)$ for the `3`-dimensional
stochastic neural-network layer dynamics. -/
def nnLayer3StateWeights : Fin 3 → ℝ := ![3.0, 1.5, 1.2]

/-- Definitional equation for `nnLayer3StateWeights`. -/
theorem nnLayer3StateWeights_def : nnLayer3StateWeights = ![3.0, 1.5, 1.2] := by rfl

/-- Diagonal noise weight vector $B_3 = \mathrm{diag}(0.5, 1.0, 0.9)$ for the `3`-dimensional
stochastic neural-network layer dynamics. -/
def nnLayer3NoiseWeights : Fin 3 → ℝ := ![0.5, 1.0, 0.9]

/-- Definitional equation for `nnLayer3NoiseWeights`. -/
theorem nnLayer3NoiseWeights_def : nnLayer3NoiseWeights = ![0.5, 1.0, 0.9] := by rfl

/-- Stochastic transition map $(x, \omega) \mapsto \sigma(A_3 x + B_3 \omega)$ for the
`3`-dimensional neural-network layer system using `Real.sigmoid`. -/
def nnLayer3Step
    (z : WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))) :
    PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal 2) fun i : Fin 3 ↦
    Real.sigmoid (nnLayer3StateWeights i * z.ofLp.1 i + nnLayer3NoiseWeights i * z.ofLp.2 i)

/-- Definitional equation for `nnLayer3Step`. -/
theorem nnLayer3Step_def
    (z : WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))) :
    nnLayer3Step z = WithLp.toLp (ENNReal.ofReal 2) fun i : Fin 3 ↦
      Real.sigmoid (nnLayer3StateWeights i * z.ofLp.1 i + nnLayer3NoiseWeights i * z.ofLp.2 i) := by
  rfl

/-- Measurability of `nnLayer3Step`. -/
theorem measurable_nnLayer3Step : Measurable nnLayer3Step := by
  let eProd := (MeasurableEquiv.toLp (ENNReal.ofReal 2)
    (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) ×
     PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))).symm
  refine (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 3 → ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦ continuous_sigmoid.measurable.comp ?_)
  exact (((PiLp.continuous_apply _ _ i).measurable.comp eProd.measurable.fst).const_mul _).add
    (((PiLp.continuous_apply _ _ i).measurable.comp eProd.measurable.snd).const_mul _)

/-- Global joint contraction of `nnLayer3Step` with constant $\sqrt{37}/8 < 1$. -/
theorem nnLayer3_contraction
    (z₁ z₂ : WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ))) :
    ‖nnLayer3Step z₁ - nnLayer3Step z₂‖ ≤ (√37 / 8 : ℝ) * ‖z₁ - z₂‖ := by
  refine piLp2_norm_le_of_sq_sum (by positivity) ?_
  have hz_sq : ‖z₁ - z₂‖ ^ 2 = ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 + ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2 := by
    have h2 : (ENNReal.ofReal 2).toReal = 2 := by norm_num
    rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (ENNReal.ofReal 2).toReal), h2,
      ← Real.rpow_two, ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
      one_div_mul_cancel (by norm_num), Real.rpow_one]
    norm_cast
  rw [mul_pow, hz_sq, piLp2_norm_sq_eq, piLp2_norm_sq_eq, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 :
      |Real.sigmoid
          (nnLayer3StateWeights i * z₁.ofLp.1 i + nnLayer3NoiseWeights i * z₁.ofLp.2 i) -
        Real.sigmoid
          (nnLayer3StateWeights i * z₂.ofLp.1 i + nnLayer3NoiseWeights i * z₂.ofLp.2 i)| ≤
      (1 / 4 : ℝ) * (|nnLayer3StateWeights i| * |z₁.ofLp.1 i - z₂.ofLp.1 i| +
        |nnLayer3NoiseWeights i| * |z₁.ofLp.2 i - z₂.ofLp.2 i|) := by
    refine (abs_sigmoid_sub_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hlin : (nnLayer3StateWeights i * z₁.ofLp.1 i + nnLayer3NoiseWeights i * z₁.ofLp.2 i) -
        (nnLayer3StateWeights i * z₂.ofLp.1 i + nnLayer3NoiseWeights i * z₂.ofLp.2 i) =
        nnLayer3StateWeights i * (z₁.ofLp.1 i - z₂.ofLp.1 i) +
        nnLayer3NoiseWeights i * (z₁.ofLp.2 i - z₂.ofLp.2 i) := by ring
    rw [hlin]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have h2 : ((1 / 4 : ℝ) * (|nnLayer3StateWeights i| * |z₁.ofLp.1 i - z₂.ofLp.1 i| +
      |nnLayer3NoiseWeights i| * |z₁.ofLp.2 i - z₂.ofLp.2 i|)) ^ 2 ≤
      (√37 / 8 : ℝ) ^ 2 * ((z₁.ofLp.1 i - z₂.ofLp.1 i) ^ 2 +
        (z₁.ofLp.2 i - z₂.ofLp.2 i) ^ 2) := by
    have hcoeff : nnLayer3StateWeights i ^ 2 + nnLayer3NoiseWeights i ^ 2 ≤ 37 / 4 := by
      fin_cases i <;> norm_num [nnLayer3StateWeights, nnLayer3NoiseWeights]
    have hcs : (|nnLayer3StateWeights i| * |z₁.ofLp.1 i - z₂.ofLp.1 i| +
        |nnLayer3NoiseWeights i| * |z₁.ofLp.2 i - z₂.ofLp.2 i|) ^ 2 ≤
        (nnLayer3StateWeights i ^ 2 + nnLayer3NoiseWeights i ^ 2) *
          ((z₁.ofLp.1 i - z₂.ofLp.1 i) ^ 2 + (z₁.ofLp.2 i - z₂.ofLp.2 i) ^ 2) := by
      rw [← sq_abs (nnLayer3StateWeights i), ← sq_abs (nnLayer3NoiseWeights i),
        ← sq_abs (z₁.ofLp.1 i - z₂.ofLp.1 i), ← sq_abs (z₁.ofLp.2 i - z₂.ofLp.2 i)]
      nlinarith [sq_nonneg (|nnLayer3StateWeights i| * |z₁.ofLp.2 i - z₂.ofLp.2 i| -
        |nnLayer3NoiseWeights i| * |z₁.ofLp.1 i - z₂.ofLp.1 i|)]
    calc ((1 / 4 : ℝ) * (|nnLayer3StateWeights i| * |z₁.ofLp.1 i - z₂.ofLp.1 i| +
          |nnLayer3NoiseWeights i| * |z₁.ofLp.2 i - z₂.ofLp.2 i|) ) ^ 2
        = (1 / 16 : ℝ) * (|nnLayer3StateWeights i| * |z₁.ofLp.1 i - z₂.ofLp.1 i| +
            |nnLayer3NoiseWeights i| * |z₁.ofLp.2 i - z₂.ofLp.2 i|) ^ 2 := by ring
      _ ≤ (1 / 16 : ℝ) * ((nnLayer3StateWeights i ^ 2 + nnLayer3NoiseWeights i ^ 2) *
            ((z₁.ofLp.1 i - z₂.ofLp.1 i) ^ 2 + (z₁.ofLp.2 i - z₂.ofLp.2 i) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ (1 / 16 : ℝ) * ((37 / 4 : ℝ) * ((z₁.ofLp.1 i - z₂.ofLp.1 i) ^ 2 +
            (z₁.ofLp.2 i - z₂.ofLp.2 i) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by norm_num)
      _ = (√37 / 8 : ℝ) ^ 2 * ((z₁.ofLp.1 i - z₂.ofLp.1 i) ^ 2 +
            (z₁.ofLp.2 i - z₂.ofLp.2 i) ^ 2) := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hsq1 := (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2
  change (Real.sigmoid
        (nnLayer3StateWeights i * z₁.ofLp.1 i + nnLayer3NoiseWeights i * z₁.ofLp.2 i) -
      Real.sigmoid
        (nnLayer3StateWeights i * z₂.ofLp.1 i + nnLayer3NoiseWeights i * z₂.ofLp.2 i)) ^ 2 ≤
    (√37 / 8 : ℝ) ^ 2 * ((z₁.ofLp.1 i - z₂.ofLp.1 i) ^ 2 + (z₁.ofLp.2 i - z₂.ofLp.2 i) ^ 2)
  rw [← sq_abs]
  exact hsq1

/-- Two-dimensional Mountain Car transition map
$f_{\mathrm{MountCar}}(x) = \mathrm{clamp}\left(\begin{bmatrix}1 & 0 \\ 1 & 1\end{bmatrix} x +
\begin{bmatrix}10^{-3} \\ 0\end{bmatrix}, \begin{bmatrix}-0.5 \\ -0.5\end{bmatrix},
\begin{bmatrix}1.2 \\ 1.2\end{bmatrix}\right) -
2.5 \times 10^{-3} \begin{bmatrix}\cos(3 x_1) \\ 0\end{bmatrix}$. -/
def mountainCarMap (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal 2)
    ![Real.clampIcc (-0.5) 1.2 (x 0 + 1e-3) - 2.5e-3 * Real.cos (3 * x 1),
      Real.clampIcc (-0.5) 1.2 (x 0 + x 1)]

/-- Definitional equation for `mountainCarMap`. -/
theorem mountainCarMap_def (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    mountainCarMap x = WithLp.toLp (ENNReal.ofReal 2)
      ![Real.clampIcc (-0.5) 1.2 (x 0 + 1e-3) - 2.5e-3 * Real.cos (3 * x 1),
        Real.clampIcc (-0.5) 1.2 (x 0 + x 1)] := by rfl

/-- Measurability of `mountainCarMap`. -/
theorem measurable_mountainCarMap : Measurable mountainCarMap := by
  refine (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 2 → ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦ ?_)
  fin_cases i
  · exact ((Real.measurable_clampIcc _ _).comp
      ((PiLp.continuous_apply _ _ 0).measurable.add_const _)).sub
      ((Real.measurable_cos.comp
        ((PiLp.continuous_apply _ _ 1).measurable.const_mul _)).const_mul _)
  · exact (Real.measurable_clampIcc _ _).comp
      ((PiLp.continuous_apply _ _ 0).measurable.add (PiLp.continuous_apply _ _ 1).measurable)

/-- Global `2`-Lipschitz bound for `mountainCarMap`. -/
theorem mountainCar_lipschitz (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    ‖mountainCarMap x - mountainCarMap y‖ ≤ 2 * ‖x - y‖ := by
  refine piLp2_norm_le_of_sq_sum (by positivity) ?_
  rw [mul_pow, piLp2_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have hc0 := Real.abs_clampIcc_sub_clampIcc_le (-0.5) 1.2 (x 0 + 1e-3) (y 0 + 1e-3)
  rw [show (x 0 + 1e-3) - (y 0 + 1e-3) = x 0 - y 0 by ring] at hc0
  have hc1 := Real.abs_clampIcc_sub_clampIcc_le (-0.5) 1.2 (x 0 + x 1) (y 0 + y 1)
  rw [show (x 0 + x 1) - (y 0 + y 1) = (x 0 - y 0) + (x 1 - y 1) by ring] at hc1
  have hcos : |2.5e-3 * Real.cos (3 * x 1) - 2.5e-3 * Real.cos (3 * y 1)| ≤
      7.5e-3 * |x 1 - y 1| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    calc (2.5e-3 : ℝ) * |Real.cos (3 * x 1) - Real.cos (3 * y 1)|
        ≤ (2.5e-3 : ℝ) * |3 * x 1 - 3 * y 1| :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (by norm_num)
      _ = 7.5e-3 * |x 1 - y 1| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]; ring
  have hd0 : |(mountainCarMap x - mountainCarMap y) 0| ≤
      |x 0 - y 0| + 7.5e-3 * |x 1 - y 1| := by
    change |(Real.clampIcc (-0.5) 1.2 (x 0 + 1e-3) - 2.5e-3 * Real.cos (3 * x 1)) -
        (Real.clampIcc (-0.5) 1.2 (y 0 + 1e-3) - 2.5e-3 * Real.cos (3 * y 1))| ≤
      |x 0 - y 0| + 7.5e-3 * |x 1 - y 1|
    rw [show (Real.clampIcc (-0.5) 1.2 (x 0 + 1e-3) - 2.5e-3 * Real.cos (3 * x 1)) -
        (Real.clampIcc (-0.5) 1.2 (y 0 + 1e-3) - 2.5e-3 * Real.cos (3 * y 1)) =
        (Real.clampIcc (-0.5) 1.2 (x 0 + 1e-3) - Real.clampIcc (-0.5) 1.2 (y 0 + 1e-3)) -
        (2.5e-3 * Real.cos (3 * x 1) - 2.5e-3 * Real.cos (3 * y 1)) by ring]
    exact (abs_sub _ _).trans (add_le_add hc0 hcos)
  have hd1 : |(mountainCarMap x - mountainCarMap y) 1| ≤ |x 0 - y 0| + |x 1 - y 1| := by
    change |Real.clampIcc (-0.5) 1.2 (x 0 + x 1) - Real.clampIcc (-0.5) 1.2 (y 0 + y 1)| ≤
      |x 0 - y 0| + |x 1 - y 1|
    exact hc1.trans (abs_add_le _ _)
  have hsq0 := pow_le_pow_left₀ (abs_nonneg _) hd0 2
  have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hd1 2
  rw [sq_abs] at hsq0 hsq1
  change (mountainCarMap x - mountainCarMap y) 0 ^ 2 +
      (mountainCarMap x - mountainCarMap y) 1 ^ 2 ≤
    2 ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
  nlinarith [sq_nonneg (|x 0 - y 0| - |x 1 - y 1|), sq_nonneg (|x 0 - y 0|),
    sq_nonneg (|x 1 - y 1|), sq_abs (x 0 - y 0), sq_abs (x 1 - y 1)]

/-- Non-contractivity witness for `mountainCarMap`: at $x = (0, 0)$ and $y = (0.1, 0)$,
$\|f_{\mathrm{MountCar}}(y) - f_{\mathrm{MountCar}}(x)\|_2 = \sqrt{2} \|y - x\|_2 > \|y - x\|_2$.
-/
theorem mountainCar_noncontractive_witness :
    let x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp (ENNReal.ofReal 2) ![0, 0]
    let y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp (ENNReal.ofReal 2) ![0.1, 0]
    ‖x - y‖ = 0.1 ∧
    ‖mountainCarMap x - mountainCarMap y‖ = √0.02 ∧
    ‖x - y‖ < ‖mountainCarMap x - mountainCarMap y‖ := by
  intro x y
  have hxy : ‖x - y‖ = 0.1 := by
    rw [← Real.sqrt_sq (norm_nonneg (x - y)), piLp2_norm_sq_eq, Fin.sum_univ_two]
    have hsq : (x - y) 0 ^ 2 + (x - y) 1 ^ 2 = (0.1 : ℝ) ^ 2 := by
      change (0 - 0.1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 = (0.1 : ℝ) ^ 2; norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hf : ‖mountainCarMap x - mountainCarMap y‖ = √0.02 := by
    rw [← Real.sqrt_sq (norm_nonneg _), piLp2_norm_sq_eq, Fin.sum_univ_two]
    have hsq : (mountainCarMap x - mountainCarMap y) 0 ^ 2 +
        (mountainCarMap x - mountainCarMap y) 1 ^ 2 = 0.02 := by
      change ((Real.clampIcc (-0.5) 1.2 (0 + 1e-3) - 2.5e-3 * Real.cos (3 * 0)) -
          (Real.clampIcc (-0.5) 1.2 (0.1 + 1e-3) - 2.5e-3 * Real.cos (3 * 0))) ^ 2 +
        (Real.clampIcc (-0.5) 1.2 (0 + 0) - Real.clampIcc (-0.5) 1.2 (0.1 + 0)) ^ 2 = 0.02
      norm_num [Real.clampIcc_def]
    rw [hsq]
  refine ⟨hxy, hf, ?_⟩
  rw [hxy, hf, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.1)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Uniform squared range diameter bound for `mountainCarMap`:
for all $x, y \in \mathbb{R}^2$, `‖mountainCarMap x - mountainCarMap y‖ ^ 2 ≤ 6`. -/
theorem mountainCar_bounded (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ)) :
    ‖mountainCarMap x - mountainCarMap y‖ ^ 2 ≤ 6 := by
  rw [piLp2_norm_sq_eq, Fin.sum_univ_two]
  have hx0 := Real.clampIcc_mem_Icc (by norm_num : (-0.5 : ℝ) ≤ 1.2) (x 0 + 1e-3)
  have hy0 := Real.clampIcc_mem_Icc (by norm_num : (-0.5 : ℝ) ≤ 1.2) (y 0 + 1e-3)
  have hx1 := Real.clampIcc_mem_Icc (by norm_num : (-0.5 : ℝ) ≤ 1.2) (x 0 + x 1)
  have hy1 := Real.clampIcc_mem_Icc (by norm_num : (-0.5 : ℝ) ≤ 1.2) (y 0 + y 1)
  have hcx := Real.abs_cos_le_one (3 * x 1)
  have hcy := Real.abs_cos_le_one (3 * y 1)
  have hd0 : |(mountainCarMap x - mountainCarMap y) 0| ≤ 1.705 := by
    change |(Real.clampIcc (-0.5) 1.2 (x 0 + 1e-3) - 2.5e-3 * Real.cos (3 * x 1)) -
        (Real.clampIcc (-0.5) 1.2 (y 0 + 1e-3) - 2.5e-3 * Real.cos (3 * y 1))| ≤ 1.705
    exact abs_le.2 ⟨by linarith [hx0.1, hy0.2, (abs_le.1 hcx).2, (abs_le.1 hcy).1],
      by linarith [hx0.2, hy0.1, (abs_le.1 hcx).1, (abs_le.1 hcy).2]⟩
  have hd1 : |(mountainCarMap x - mountainCarMap y) 1| ≤ 1.7 := by
    change |Real.clampIcc (-0.5) 1.2 (x 0 + x 1) - Real.clampIcc (-0.5) 1.2 (y 0 + y 1)| ≤ 1.7
    exact abs_le.2 ⟨by linarith [hx1.1, hy1.2], by linarith [hx1.2, hy1.1]⟩
  have hsq0 := pow_le_pow_left₀ (abs_nonneg _) hd0 2
  have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hd1 2
  rw [sq_abs] at hsq0 hsq1
  linarith

/-- Stochastic additive-noise Mountain Car transition map
$(x, \omega) \mapsto f_{\mathrm{MountCar}}(x) + \omega$ on the $L_2$ joint state-noise space. -/
def mountainCarAdditiveMap
    (z : WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))) :
    PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) :=
  mountainCarMap z.ofLp.1 + z.ofLp.2

/-- Definitional equation for `mountainCarAdditiveMap`. -/
theorem mountainCarAdditiveMap_def
    (z : WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))) :
    mountainCarAdditiveMap z = mountainCarMap z.ofLp.1 + z.ofLp.2 := by
  rfl

/-- Measurability of `mountainCarAdditiveMap`. -/
theorem measurable_mountainCarAdditiveMap : Measurable mountainCarAdditiveMap := by
  let eProd := (MeasurableEquiv.toLp (ENNReal.ofReal 2)
    (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) ×
     PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))).symm
  exact (measurable_mountainCarMap.comp eProd.measurable.fst).add eProd.measurable.snd

/-- Global `3`-Lipschitz bound for `mountainCarAdditiveMap` on the $L_2$ joint state-noise
space. -/
theorem mountainCarAdditive_lipschitz
    (z₁ z₂ : WithLp (ENNReal.ofReal 2)
      (PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ) ×
       PiLp (ENNReal.ofReal 2) (fun _ : Fin 2 ↦ ℝ))) :
    ‖mountainCarAdditiveMap z₁ - mountainCarAdditiveMap z₂‖ ≤ 3 * ‖z₁ - z₂‖ := by
  have hz_sq : ‖z₁ - z₂‖ ^ 2 = ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 + ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2 := by
    have h2 : (ENNReal.ofReal 2).toReal = 2 := by norm_num
    rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (ENNReal.ofReal 2).toReal), h2,
      ← Real.rpow_two, ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
      one_div_mul_cancel (by norm_num), Real.rpow_one]
    norm_cast
  have h1 : ‖z₁.ofLp.1 - z₂.ofLp.1‖ ≤ ‖z₁ - z₂‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (z₁ - z₂)), hz_sq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : ‖z₁.ofLp.2 - z₂.ofLp.2‖ ≤ ‖z₁ - z₂‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (z₁ - z₂)), hz_sq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  calc ‖mountainCarAdditiveMap z₁ - mountainCarAdditiveMap z₂‖
      = ‖(mountainCarMap z₁.ofLp.1 - mountainCarMap z₂.ofLp.1) + (z₁.ofLp.2 - z₂.ofLp.2)‖ := by
        rw [mountainCarAdditiveMap_def, mountainCarAdditiveMap_def, sub_add_sub_comm]
    _ ≤ ‖mountainCarMap z₁.ofLp.1 - mountainCarMap z₂.ofLp.1‖ + ‖z₁.ofLp.2 - z₂.ofLp.2‖ :=
        norm_add_le _ _
    _ ≤ 2 * ‖z₁.ofLp.1 - z₂.ofLp.1‖ + 1 * ‖z₁.ofLp.2 - z₂.ofLp.2‖ := by
        rw [one_mul]
        exact add_le_add (mountainCar_lipschitz _ _) le_rfl
    _ ≤ 2 * ‖z₁ - z₂‖ + 1 * ‖z₁ - z₂‖ := by
        linarith
    _ = 3 * ‖z₁ - z₂‖ := by ring

/-- Three-dimensional Dubins Car transition map
$f_{\mathrm{DubinsCar}}(x) = \begin{bmatrix} x_0 + 1.5 \sin(x_2) \\ x_1 + 1.5 \cos(x_2) \\
x_2 + 0.6 \end{bmatrix}$. -/
def dubinsCarMap (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)) :
    PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal 2)
    ![x 0 + 1.5 * Real.sin (x 2), x 1 + 1.5 * Real.cos (x 2), x 2 + 0.6]

/-- Definitional equation for `dubinsCarMap`. -/
theorem dubinsCarMap_def (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)) :
    dubinsCarMap x = WithLp.toLp (ENNReal.ofReal 2)
      ![x 0 + 1.5 * Real.sin (x 2), x 1 + 1.5 * Real.cos (x 2), x 2 + 0.6] := by rfl

/-- Measurability of `dubinsCarMap`. -/
theorem measurable_dubinsCarMap : Measurable dubinsCarMap := by
  refine (MeasurableEquiv.toLp (ENNReal.ofReal 2) (Fin 3 → ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply _ _ 0).measurable.add
      ((Real.measurable_sin.comp (PiLp.continuous_apply _ _ 2).measurable).const_mul _)
  · exact (PiLp.continuous_apply _ _ 1).measurable.add
      ((Real.measurable_cos.comp (PiLp.continuous_apply _ _ 2).measurable).const_mul _)
  · exact (PiLp.continuous_apply _ _ 2).measurable.add_const _

/-- Global `√10`-Lipschitz bound for `dubinsCarMap`. -/
theorem dubinsCar_lipschitz (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ)) :
    ‖dubinsCarMap x - dubinsCarMap y‖ ≤ √10 * ‖x - y‖ := by
  refine piLp2_norm_le_of_sq_sum (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), piLp2_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  have hsin : |1.5 * Real.sin (x 2) - 1.5 * Real.sin (y 2)| ≤ 1.5 * |x 2 - y 2| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by norm_num)
  have hcos : |1.5 * Real.cos (x 2) - 1.5 * Real.cos (y 2)| ≤ 1.5 * |x 2 - y 2| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (by norm_num)
  have hd0 : |(dubinsCarMap x - dubinsCarMap y) 0| ≤ |x 0 - y 0| + 1.5 * |x 2 - y 2| := by
    change |(x 0 + 1.5 * Real.sin (x 2)) - (y 0 + 1.5 * Real.sin (y 2))| ≤
      |x 0 - y 0| + 1.5 * |x 2 - y 2|
    rw [show (x 0 + 1.5 * Real.sin (x 2)) - (y 0 + 1.5 * Real.sin (y 2)) =
        (x 0 - y 0) + (1.5 * Real.sin (x 2) - 1.5 * Real.sin (y 2)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hsin)
  have hd1 : |(dubinsCarMap x - dubinsCarMap y) 1| ≤ |x 1 - y 1| + 1.5 * |x 2 - y 2| := by
    change |(x 1 + 1.5 * Real.cos (x 2)) - (y 1 + 1.5 * Real.cos (y 2))| ≤
      |x 1 - y 1| + 1.5 * |x 2 - y 2|
    rw [show (x 1 + 1.5 * Real.cos (x 2)) - (y 1 + 1.5 * Real.cos (y 2)) =
        (x 1 - y 1) + (1.5 * Real.cos (x 2) - 1.5 * Real.cos (y 2)) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hcos)
  have hd2 : (dubinsCarMap x - dubinsCarMap y) 2 ^ 2 = (x 2 - y 2) ^ 2 := by
    change ((x 2 + 0.6) - (y 2 + 0.6)) ^ 2 = (x 2 - y 2) ^ 2; ring
  have hsq0 := pow_le_pow_left₀ (abs_nonneg _) hd0 2
  have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hd1 2
  rw [sq_abs] at hsq0 hsq1
  change (dubinsCarMap x - dubinsCarMap y) 0 ^ 2 +
      (dubinsCarMap x - dubinsCarMap y) 1 ^ 2 +
      (dubinsCarMap x - dubinsCarMap y) 2 ^ 2 ≤
    10 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2)
  nlinarith [sq_nonneg (|x 0 - y 0| - 1.5 * |x 2 - y 2|),
    sq_nonneg (|x 1 - y 1| - 1.5 * |x 2 - y 2|),
    sq_abs (x 0 - y 0), sq_abs (x 1 - y 1), sq_abs (x 2 - y 2)]

/-- Expansion witness for `dubinsCarMap`: at $x = (0, 0, 0)$ and $y = (0, 0, \pi)$,
$\|x - y\|_2 = \pi$ whereas $\|f_{\mathrm{DubinsCar}}(x) - f_{\mathrm{DubinsCar}}(y)\|_2 =
\sqrt{\pi^2 + 9} > \pi$. -/
theorem dubinsCar_expanding_witness :
    let x : PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) :=
      WithLp.toLp (ENNReal.ofReal 2) ![0, 0, 0]
    let y : PiLp (ENNReal.ofReal 2) (fun _ : Fin 3 ↦ ℝ) :=
      WithLp.toLp (ENNReal.ofReal 2) ![0, 0, Real.pi]
    ‖x - y‖ = Real.pi ∧
    ‖dubinsCarMap x - dubinsCarMap y‖ = √(Real.pi ^ 2 + 9) ∧
    ‖x - y‖ < ‖dubinsCarMap x - dubinsCarMap y‖ := by
  intro x y
  have hxy : ‖x - y‖ = Real.pi := by
    rw [← Real.sqrt_sq (norm_nonneg (x - y)), piLp2_norm_sq_eq, Fin.sum_univ_three]
    have hsq : (x - y) 0 ^ 2 + (x - y) 1 ^ 2 + (x - y) 2 ^ 2 = Real.pi ^ 2 := by
      change (0 - 0 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 + (0 - Real.pi) ^ 2 = Real.pi ^ 2; ring
    rw [hsq, Real.sqrt_sq Real.pi_pos.le]
  have hf : ‖dubinsCarMap x - dubinsCarMap y‖ = √(Real.pi ^ 2 + 9) := by
    rw [← Real.sqrt_sq (norm_nonneg _), piLp2_norm_sq_eq, Fin.sum_univ_three]
    have hsq : (dubinsCarMap x - dubinsCarMap y) 0 ^ 2 +
        (dubinsCarMap x - dubinsCarMap y) 1 ^ 2 +
        (dubinsCarMap x - dubinsCarMap y) 2 ^ 2 = Real.pi ^ 2 + 9 := by
      change ((0 + 1.5 * Real.sin 0) - (0 + 1.5 * Real.sin Real.pi)) ^ 2 +
        ((0 + 1.5 * Real.cos 0) - (0 + 1.5 * Real.cos Real.pi)) ^ 2 +
        ((0 + 0.6) - (Real.pi + 0.6)) ^ 2 = Real.pi ^ 2 + 9
      rw [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]; ring
    rw [hsq]
  refine ⟨hxy, hf, ?_⟩
  rw [hxy, hf]
  calc Real.pi = √(Real.pi ^ 2) := (Real.sqrt_sq Real.pi_pos.le).symm
    _ < √(Real.pi ^ 2 + 9) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- Diagonal weight vectors $w_d$ for the clamped diagonal benchmark family across dimensions
$d \in \{1, 2, 3, 4\}$. -/
def gridBenchWeights : (d : ℕ) → Fin d → ℝ
  | 1 => ![3]
  | 2 => ![3, 1e-3]
  | 3 => ![3, 1e-3, 1.1]
  | 4 => ![3, 1e-3, 1.1, 2.2]
  | _ => fun _ ↦ 3

/-- Definitional equation for `gridBenchWeights`. -/
theorem gridBenchWeights_def (d : ℕ) :
    gridBenchWeights d = match d with
      | 1 => ![3]
      | 2 => ![3, 1e-3]
      | 3 => ![3, 1e-3, 1.1]
      | 4 => ![3, 1e-3, 1.1, 2.2]
      | _ => fun _ ↦ 3 := by rfl

/-- Clamped diagonal benchmark map $x \mapsto \mathrm{clamp}(\mathrm{diag}(w_d) x, -b, b)$ for
dimension `d`, with $b = 1$ for $d = 1$ and $b = 2$ otherwise. -/
def gridBenchMap (d : ℕ) (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)) :
    PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ) :=
  let b : ℝ := if d = 1 then 1 else 2
  clampPiLp (fun _ ↦ -b) (fun _ ↦ b)
    (WithLp.toLp (ENNReal.ofReal 2) fun i : Fin d ↦ gridBenchWeights d i * x i)

/-- Definitional equation for `gridBenchMap`. -/
theorem gridBenchMap_def (d : ℕ) (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)) :
    gridBenchMap d x =
      let b : ℝ := if d = 1 then 1 else 2
      clampPiLp (fun _ ↦ -b) (fun _ ↦ b)
        (WithLp.toLp (ENNReal.ofReal 2) fun i : Fin d ↦ gridBenchWeights d i * x i) := by rfl

/-- Global `3`-Lipschitz bound for `gridBenchMap d` across all `d ∈ {1, 2, 3, 4}`. -/
theorem gridBenchMap_lipschitz {d : ℕ} (hd : d ∈ ({1, 2, 3, 4} : Set ℕ))
    (x y : PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)) :
    ‖gridBenchMap d x - gridBenchMap d y‖ ≤ 3 * ‖x - y‖ := by
  let b : ℝ := if d = 1 then 1 else 2
  refine (norm_clampPiLp_sub_le (fun _ ↦ -b) (fun _ ↦ b) _ _).trans ?_
  refine piLp2_norm_le_of_sq_sum (by positivity) ?_
  rw [mul_pow, piLp2_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw : |gridBenchWeights d i| ≤ 3 := by
    rcases hd with rfl | rfl | rfl | rfl <;> fin_cases i <;> norm_num [gridBenchWeights]
  have hsq : (gridBenchWeights d i * x i - gridBenchWeights d i * y i) ^ 2 ≤
      (3 : ℝ) ^ 2 * (x i - y i) ^ 2 := by
    rw [← mul_sub, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (gridBenchWeights d i), ← sq_abs (3 : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hw) 2
  change (gridBenchWeights d i * x i - gridBenchWeights d i * y i) ^ 2 ≤ 3 ^ 2 * (x i - y i) ^ 2
  exact hsq

end BenchmarkSystems

end Papers.arxiv_2506_08689
