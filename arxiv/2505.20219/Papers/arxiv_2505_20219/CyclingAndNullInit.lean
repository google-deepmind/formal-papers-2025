module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Orabona, Ryan D'Orazio, "New
   Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results",
   arXiv:2505.20219 (v2), https://arxiv.org/abs/2505.20219v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2505_20219.CurvatureAndEquivalence
public import Papers.arxiv_2505_20219.NegativeResults
public import Papers.arxiv_2505_20219.StochasticPolyak

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Independence.InfinitePi

/-!
# Deterministic Cycling, Measure-Zero Initialization Sets, and Stochastic Non-Convergence

Formalizes the remaining negative results of Section 6 (`sec:negative`) and Appendix E
(`sec:proof_instability`) of Orabona and D'Orazio (`arXiv:2505.20219v2`):
* Proposition 2 (`thm:cycle` / `prop:cycle`, `main.tex:608-610, 1459-1493`): strict period-3
  trajectory `x_k = cot(2^k π / 7)` on the smooth, strongly convex objective `h(x) = x^2 + 1`
  whose ergodic average stays strictly bounded away from `h* = 1` (`≥ 7 / 9 > 0.77` for all `t`).
* Definition 6 (`def:lusin`), Lemma 5 (`thm:null-convergence`, `main.tex:1536-1565`), Remark
  (`main.tex:635-637`), and Proposition 4 (`thm:null-example`, `main.tex:624-634`): exact
  characterization of initializations converging to an unstable fixed point as the countable
  preimage union `⋃ k, (T^[k + 1]) ⁻¹' {xStar}`, measure-zero / probability-zero convergence,
  extension via Lusin `(N⁻¹)`, and verification on `h(x) = x^2 / 2 + a` (`a > 0`).
* Proposition 5 (`main.tex:654-665`): non-convergence of stochastic `SPS` (`E[F(x_t)] - min F ≥
  2 / 3` for all `t`) on 1-d quadratics, proved both for Loizou et al.'s `SPS` (`c = 1 / 2`,
  matching the paper's exact witness `f₁ = x^2 + 2x + 5`, `f₂ = 2x^2 - 4x + 10`, `x₁ = 1`) and
  for unit-relaxation Algorithm 1 (`c = 1`, `genPolyakIter`).

## Main declarations

* `Papers.arxiv_2505_20219.prop_cycle_cot_pi_div_seven`,
  `Papers.arxiv_2505_20219.exists_smooth_strongConvex_cycle_nonconvergent`:
  Proposition 2 constructive `cot(π / 7)` 3-cycle (`∑ x_i = √7`, average gap `≥ 7 / 9 > 0.77`) and
  existential headline.
* `Papers.arxiv_2505_20219.convergentInitSet_eq_iUnion_preimage`,
  `Papers.arxiv_2505_20219.measure_convergentInitSet_eq_zero`,
  `Papers.arxiv_2505_20219.volume_convergentInitSet_eq_zero`,
  `Papers.arxiv_2505_20219.prob_convergentInit_eq_zero`,
  `Papers.arxiv_2505_20219.volume_convergentInitSet_eq_zero_of_lusinNInv`:
  Lemma 5 (`thm:null-convergence`) and Lusin `(N⁻¹)` remark.
* `Papers.arxiv_2505_20219.null_init_quadratic_example`:
  Proposition 4 (`thm:null-example`) for `h(x) = x^2 / 2 + a`.
* `Papers.arxiv_2505_20219.stoch_quadratic_sps_nonconvergence_loizou`,
  `Papers.arxiv_2505_20219.stoch_quadratic_sps_nonconvergence_unit`:
  Proposition 5 (`main.tex:654-665`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_20219

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

/-! ### Proposition 2: Period-3 cycling and ergodic non-convergence (`cot(π / 7)`) -/

section CyclingWitness

private noncomputable def cotVal (θ : ℝ) : ℝ :=
  Real.cos θ / Real.sin θ

private lemma cotVal_two_mul {θ : ℝ} (hsin : Real.sin θ ≠ 0) (hsin2 : Real.sin (2 * θ) ≠ 0) :
    ((cotVal θ) ^ 2 - 1) / (2 * cotVal θ) = cotVal (2 * θ) := by
  have hcos : Real.cos θ ≠ 0 := fun hc ↦ by
    have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := by
      rw [show 2 * θ = θ + θ by ring, Real.sin_add]; ring
    exact hsin2 (by rw [hs2, hc, mul_zero])
  have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [show 2 * θ = θ + θ by ring, Real.cos_add]; ring
  have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := by
    rw [show 2 * θ = θ + θ by ring, Real.sin_add]; ring
  dsimp only [cotVal]
  rw [hc2, hs2]
  field_simp [hsin, hcos]

private lemma cotVal_add_pi (θ : ℝ) : cotVal (θ + Real.pi) = cotVal θ := by
  dsimp only [cotVal]
  rw [Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

private lemma sin_seven_mul (θ : ℝ) :
    Real.sin (7 * θ) =
      Real.sin θ * (7 * Real.cos θ ^ 6 - 35 * Real.cos θ ^ 4 * Real.sin θ ^ 2 +
        21 * Real.cos θ ^ 2 * Real.sin θ ^ 4 - Real.sin θ ^ 6) := by
  set s : ℝ := Real.sin θ
  set c : ℝ := Real.cos θ
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hs2 : Real.sin (2 * θ) = 2 * s * c := by
    rw [show 2 * θ = θ + θ by ring, Real.sin_add]; dsimp only [s, c]; ring
  have hc2 : Real.cos (2 * θ) = c ^ 2 - s ^ 2 := by
    rw [show 2 * θ = θ + θ by ring, Real.cos_add]; dsimp only [s, c]; ring
  have hs3 : Real.sin (3 * θ) = 3 * s * c ^ 2 - s ^ 3 := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, hs2, hc2]; dsimp only [s, c]; ring
  have hc3 : Real.cos (3 * θ) = c ^ 3 - 3 * c * s ^ 2 := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, hs2, hc2]; dsimp only [s, c]; ring
  have hs4 : Real.sin (4 * θ) = 4 * s * c ^ 3 - 4 * s ^ 3 * c := by
    rw [show 4 * θ = 2 * θ + 2 * θ by ring, Real.sin_add, hs2, hc2]; ring
  have hc4 : Real.cos (4 * θ) = c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4 := by
    rw [show 4 * θ = 2 * θ + 2 * θ by ring, Real.cos_add, hs2, hc2]; ring
  rw [show 7 * θ = 3 * θ + 4 * θ by ring, Real.sin_add, hs3, hc3, hs4, hc4]
  ring

private lemma detPolyakMap_sq_add_one {x : ℝ} (hx : x ≠ 0) :
    detPolyakMap (fun y : ℝ ↦ y ^ 2 + 1) (fun y : ℝ ↦ 2 * y) x = (x ^ 2 - 1) / (2 * x) := by
  have hgx : (2 : ℝ) * x ≠ 0 := mul_ne_zero two_ne_zero hx
  rw [detPolyakMap_of_ne_zero _ _ hgx, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  field_simp [hx]
  ring

private lemma cot_pi_div_seven_poly :
    let x₀ : ℝ := cotVal (Real.pi / 7)
    Real.sqrt 3 < x₀ ∧
      7 * x₀ ^ 6 - 35 * x₀ ^ 4 + 21 * x₀ ^ 2 - 1 = 0 := by
  intro x₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_gt : Real.sqrt 3 / 2 < Real.cos (Real.pi / 7) := by
    rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsin_lt : Real.sin (Real.pi / 7) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hx₀_gt : Real.sqrt 3 < x₀ := by
    dsimp only [x₀, cotVal]
    rw [lt_div_iff₀ hsin_pos]
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  refine ⟨hx₀_gt, ?_⟩
  have h7 : Real.sin (7 * (Real.pi / 7)) = 0 := by
    rw [show 7 * (Real.pi / 7) = Real.pi by ring, Real.sin_pi]
  rw [sin_seven_mul] at h7
  have hpoly_sc : 7 * Real.cos (Real.pi / 7) ^ 6 -
      35 * Real.cos (Real.pi / 7) ^ 4 * Real.sin (Real.pi / 7) ^ 2 +
      21 * Real.cos (Real.pi / 7) ^ 2 * Real.sin (Real.pi / 7) ^ 4 -
      Real.sin (Real.pi / 7) ^ 6 = 0 :=
    (mul_eq_zero.mp h7).resolve_left hsin_pos.ne'
  dsimp only [x₀, cotVal]
  have hs_ne : Real.sin (Real.pi / 7) ≠ 0 := hsin_pos.ne'
  have hs6_ne : Real.sin (Real.pi / 7) ^ 6 ≠ 0 := pow_ne_zero 6 hs_ne
  apply mul_right_cancel₀ hs6_ne
  rw [zero_mul]
  calc (7 * (Real.cos (Real.pi / 7) / Real.sin (Real.pi / 7)) ^ 6 -
        35 * (Real.cos (Real.pi / 7) / Real.sin (Real.pi / 7)) ^ 4 +
        21 * (Real.cos (Real.pi / 7) / Real.sin (Real.pi / 7)) ^ 2 - 1) *
        Real.sin (Real.pi / 7) ^ 6
      = 7 * Real.cos (Real.pi / 7) ^ 6 -
          35 * Real.cos (Real.pi / 7) ^ 4 * Real.sin (Real.pi / 7) ^ 2 +
          21 * Real.cos (Real.pi / 7) ^ 2 * Real.sin (Real.pi / 7) ^ 4 -
          Real.sin (Real.pi / 7) ^ 6 := by field_simp [hs_ne]
    _ = 0 := hpoly_sc

/-- **Proposition 2 constructive witness (`thm:cycle` / `prop:cycle`, `main.tex:608-610,
1459-1493`):** for `h(x) = x ^ 2 + 1` (`2`-smooth, `2`-strongly convex, `h* = 1`) and
`x₀ = cos(π / 7) / sin(π / 7)`, the deterministic Polyak map `T = detPolyakMap h (2 * ·)`
generates a strict period-3 cycle `(cot(π/7), cot(2π/7), cot(4π/7))` with exact period sum `√7`,
so every running average satisfies `h((1 / t) ∑_{i < t} x_i) - 1 ≥ 7 / 9 > 77 / 100`. -/
theorem prop_cycle_cot_pi_div_seven :
    let h : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    let G : ℝ → ℝ := fun x ↦ 2 * x
    let T : ℝ → ℝ := detPolyakMap h G
    let x₀ : ℝ := Real.cos (Real.pi / 7) / Real.sin (Real.pi / 7)
    let x : ℕ → ℝ := fun k ↦ T^[k] x₀
    (∀ y : ℝ, 0 < h y) ∧
    TauCeti.HasLipschitzGrad 2 h G ∧
    StrongConvexOn univ 2 h ∧
    IsMinOn h univ (0 : ℝ) ∧
    (∀ y : ℝ, G y ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (h z : EReal)) y) ∧
    x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 0 ≠ x 2 ∧
    (∀ k : ℕ, x (k + 3) = x k) ∧
    x 0 + x 1 + x 2 = Real.sqrt 7 ∧
    (∀ t : ℕ, 0 < t →
      h ((1 / (t : ℝ)) * ∑ i ∈ Finset.range t, x i) - h 0 ≥ 7 / 9 ∧
      h ((1 / (t : ℝ)) * ∑ i ∈ Finset.range t, x i) - h 0 > 77 / 100) := by
  intro h G T x₀ x
  have hpos : ∀ y : ℝ, 0 < h y := fun y ↦ by dsimp only [h]; positivity
  have hsmooth : TauCeti.HasLipschitzGrad 2 h G := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_two, fun y ↦ ?_, fun y z ↦ ?_⟩
    · have hd : HasDerivAt h (2 * y) y := by
        simpa [h] using (hasDerivAt_id y).pow 2 |>.add_const (1 : ℝ)
      refine hd.hasFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [G, innerSL_apply_apply, mul_comm]
    · dsimp only [G]
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg zero_le_two]
  have hsc : StrongConvexOn univ 2 h := by
    refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
    dsimp only [h]
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hident : a * (y ^ 2 + 1) + b * (z ^ 2 + 1) - ((a * y + b * z) ^ 2 + 1) =
        a * b * (y - z) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    linarith
  have hmin : IsMinOn h univ (0 : ℝ) := fun y _ ↦ by
    change h 0 ≤ h y; dsimp only [h]; linarith [sq_nonneg y]
  have hG_sub : ∀ y : ℝ, G y ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (h z : EReal)) y :=
    fun y ↦ by
      rw [TauCeti.mem_subdifferential_coe_iff]; intro z
      rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real]; dsimp only [h, G]
      nlinarith [sq_nonneg (z - y)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs1 : Real.sin (Real.pi / 7) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hs2 : Real.sin (2 * (Real.pi / 7)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hs4 : Real.sin (2 * (2 * (Real.pi / 7))) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hs8 : Real.sin (2 * (2 * (2 * (Real.pi / 7)))) ≠ 0 := by
    rw [show 2 * (2 * (2 * (Real.pi / 7))) = Real.pi / 7 + Real.pi by ring, Real.sin_add_pi]
    exact neg_ne_zero.mpr hs1
  obtain ⟨hx₀_gt, hpoly⟩ := cot_pi_div_seven_poly
  have hx₀_eq : x₀ = cotVal (Real.pi / 7) := rfl
  have hx₀_sq : 3 < x₀ ^ 2 := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hx₀_pos : 0 < x₀ := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hx₀_gt
  have hx1_eq : x 1 = (x₀ ^ 2 - 1) / (2 * x₀) := by
    change T x₀ = (x₀ ^ 2 - 1) / (2 * x₀)
    exact detPolyakMap_sq_add_one hx₀_pos.ne'
  have hx1_cot : x 1 = cotVal (2 * (Real.pi / 7)) := by
    rw [hx1_eq, hx₀_eq, cotVal_two_mul hs1 hs2]
  have hx1_pos : 0 < x 1 := by rw [hx1_eq]; exact div_pos (by linarith) (by positivity)
  have hx2_eq : x 2 = ((x 1) ^ 2 - 1) / (2 * x 1) := by
    change T (x 1) = ((x 1) ^ 2 - 1) / (2 * x 1)
    exact detPolyakMap_sq_add_one hx1_pos.ne'
  have hx2_cot : x 2 = cotVal (2 * (2 * (Real.pi / 7))) := by
    rw [hx2_eq, hx1_cot, cotVal_two_mul hs2 hs4]
  have hx2_neg : x 2 < 0 := by
    rw [hx2_cot]; dsimp only [cotVal]
    have hcos4_neg : Real.cos (2 * (2 * (Real.pi / 7))) < 0 := by
      have hc0 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
      rw [← hc0]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    have hsin4_pos : 0 < Real.sin (2 * (2 * (Real.pi / 7))) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact div_neg_of_neg_of_pos hcos4_neg hsin4_pos
  have hx3_eq : x 3 = x 0 := by
    change T (x 2) = x₀
    dsimp only [T]
    rw [detPolyakMap_sq_add_one hx2_neg.ne, hx2_cot, cotVal_two_mul hs4 hs8,
      show 2 * (2 * (2 * (Real.pi / 7))) = Real.pi / 7 + Real.pi by ring, cotVal_add_pi, ← hx₀_eq]
  have hperiod : ∀ k : ℕ, x (k + 3) = x k := fun k ↦ by
    induction k with
    | zero => exact hx3_eq
    | succ m ih =>
      dsimp only [x] at ih ⊢
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, Function.iterate_succ_apply' T (m + 3),
        Function.iterate_succ_apply' T m, ih]
  have hx0_ne_x1 : x 0 ≠ x 1 := by
    change x₀ ≠ x 1
    rw [hx1_eq]
    intro heq
    have hmul : x₀ * (2 * x₀) = x₀ ^ 2 - 1 :=
      (eq_div_iff (mul_ne_zero two_ne_zero hx₀_pos.ne')).mp heq
    nlinarith
  have hx1_ne_x2 : x 1 ≠ x 2 := by linarith
  have hx0_ne_x2 : x 0 ≠ x 2 := by change x₀ ≠ x 2; linarith
  have hsum3 : x 0 + x 1 + x 2 = Real.sqrt 7 := by
    have hx0_def : x 0 = x₀ := rfl
    have hx1_ne_one : x₀ ^ 2 - 1 ≠ 0 := by linarith
    have hx2_rat : x 2 = (x₀ ^ 4 - 6 * x₀ ^ 2 + 1) / (4 * x₀ * (x₀ ^ 2 - 1)) := by
      rw [hx2_eq, hx1_eq]
      field_simp [hx₀_pos.ne', hx1_ne_one]
      ring
    have hrat_sum : x 0 + x 1 + x 2 = (7 * x₀ ^ 4 - 14 * x₀ ^ 2 + 3) / (4 * x₀ * (x₀ ^ 2 - 1)) := by
      rw [hx0_def, hx1_eq, hx2_rat]
      field_simp [hx₀_pos.ne', hx1_ne_one]
      ring
    have hnum_pos : 0 < 7 * x₀ ^ 4 - 14 * x₀ ^ 2 + 3 := by
      have : 7 * x₀ ^ 4 - 14 * x₀ ^ 2 + 3 = 7 * x₀ ^ 2 * (x₀ ^ 2 - 2) + 3 := by ring
      nlinarith
    have hden_pos : 0 < 4 * x₀ * (x₀ ^ 2 - 1) := mul_pos (by positivity) (by linarith)
    have hsum_pos : 0 < x 0 + x 1 + x 2 := by rw [hrat_sum]; exact div_pos hnum_pos hden_pos
    have hsq_seven : (x 0 + x 1 + x 2) ^ 2 = 7 := by
      rw [hrat_sum, div_pow, div_eq_iff (pow_ne_zero 2 hden_pos.ne')]
      have hid : (7 * x₀ ^ 4 - 14 * x₀ ^ 2 + 3) ^ 2 - 7 * (4 * x₀ * (x₀ ^ 2 - 1)) ^ 2 =
          (7 * x₀ ^ 2 - 9) * (7 * x₀ ^ 6 - 35 * x₀ ^ 4 + 21 * x₀ ^ 2 - 1) := by ring
      have h0_poly : 7 * x₀ ^ 6 - 35 * x₀ ^ 4 + 21 * x₀ ^ 2 - 1 = 0 := hpoly
      rw [h0_poly, mul_zero] at hid
      linarith
    calc x 0 + x 1 + x 2 = Real.sqrt ((x 0 + x 1 + x 2) ^ 2) := (Real.sqrt_sq hsum_pos.le).symm
      _ = Real.sqrt 7 := by rw [hsq_seven]
  have hper_mul : ∀ (q r : ℕ), x (3 * q + r) = x r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ j ihj => rw [show 3 * (j + 1) + r = (3 * j + r) + 3 by omega, hperiod, ihj]
  have hper_mul0 : ∀ q : ℕ, x (3 * q) = x 0 := fun q ↦ by simpa using hper_mul q 0
  have hsum_mult3 : ∀ q : ℕ, ∑ i ∈ Finset.range (3 * q), x i = (q : ℝ) * Real.sqrt 7 := fun q ↦ by
    induction q with
    | zero => simp
    | succ m ih =>
      rw [show 3 * (m + 1) = 3 * m + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, hper_mul0 m, hper_mul m 1, hper_mul m 2,
        Nat.cast_add, Nat.cast_one]
      linarith [hsum3]
  have hx0_ge_third : Real.sqrt 7 / 3 ≤ x 0 := by
    change Real.sqrt 7 / 3 ≤ x₀
    have hsq : (Real.sqrt 7 / 3) ^ 2 < x₀ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    by_contra! hlt
    nlinarith [Real.sqrt_nonneg 7]
  have hx01_ge_twothirds : 2 * Real.sqrt 7 / 3 ≤ x 0 + x 1 := by
    have hx0_def : x 0 = x₀ := rfl
    rw [hx0_def, hx1_eq]
    have hsq7 : (2 * Real.sqrt 7 / 3) ^ 2 = 28 / 9 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcomb_eq : x₀ + (x₀ ^ 2 - 1) / (2 * x₀) = (3 * x₀ ^ 2 - 1) / (2 * x₀) := by
      field_simp [hx₀_pos.ne']; ring
    rw [hcomb_eq]
    have hpos_r : 0 < (3 * x₀ ^ 2 - 1) / (2 * x₀) := div_pos (by linarith) (by positivity)
    have hsq_r : (28 / 9 : ℝ) < ((3 * x₀ ^ 2 - 1) / (2 * x₀)) ^ 2 := by
      rw [div_pow, lt_div_iff₀ (by positivity)]
      have h3 : (3 : ℝ) < x₀ ^ 2 := hx₀_sq
      nlinarith [sq_nonneg (x₀ ^ 2 - 3)]
    by_contra! hlt
    nlinarith [Real.sqrt_nonneg 7]
  refine ⟨hpos, hsmooth, hsc, hmin, hG_sub, hx0_ne_x1, hx1_ne_x2, hx0_ne_x2, hperiod, hsum3,
    fun t ht ↦ ?_⟩
  have hsum_ge : (t : ℝ) * (Real.sqrt 7 / 3) ≤ ∑ i ∈ Finset.range t, x i := by
    set q : ℕ := t / 3
    set r : ℕ := t % 3
    have hdiv : 3 * q + r = t := Nat.div_add_mod t 3
    have hr_lt : r < 3 := Nat.mod_lt t (by omega)
    rw [← hdiv]
    interval_cases r
    · rw [Nat.add_zero, hsum_mult3 q, Nat.cast_mul, Nat.cast_ofNat]; ring_nf; exact le_rfl
    · rw [Finset.sum_range_succ, hsum_mult3 q, hper_mul0 q, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      linarith [hx0_ge_third]
    · rw [show 3 * q + 2 = (3 * q + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        hsum_mult3 q, hper_mul0 q, hper_mul q 1]
      push_cast
      linarith [hx01_ge_twothirds]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have havg_ge : Real.sqrt 7 / 3 ≤ (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, x i := by
    have hm := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (t : ℝ))
    rwa [show (1 / (t : ℝ)) * ((t : ℝ) * (Real.sqrt 7 / 3)) = Real.sqrt 7 / 3 by
      field_simp [ht_pos.ne']] at hm
  have hgap : (7 / 9 : ℝ) ≤ h ((1 / (t : ℝ)) * ∑ i ∈ Finset.range t, x i) - h 0 := by
    dsimp only [h]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt 7 / 3) havg_ge 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  exact ⟨hgap, by linarith⟩

/-- **Proposition 2 existential headline (`thm:cycle` / `prop:cycle`, `main.tex:608-610`):**
there exist a strictly positive `2`-smooth `2`-strongly convex objective `h : ℝ → ℝ`, its gradient
`G`, an initial point `x₀`, and `δ > 0` (`δ = 7 / 9`) such that `detPolyakMap h G` cycles with
period `3` and its ergodic average suboptimality stays `≥ δ > 0` for all `t ≥ 1`. -/
theorem exists_smooth_strongConvex_cycle_nonconvergent :
    ∃ (h G : ℝ → ℝ) (x₀ : ℝ) (δ : ℝ),
      0 < δ ∧ (∀ y : ℝ, 0 < h y) ∧ TauCeti.HasLipschitzGrad 2 h G ∧ StrongConvexOn univ 2 h ∧
      IsMinOn h univ (0 : ℝ) ∧
      (∀ y : ℝ, G y ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (h z : EReal)) y) ∧
      (let x := fun k ↦ (detPolyakMap h G)^[k] x₀
       x 0 ≠ x 1 ∧ (∀ k : ℕ, x (k + 3) = x k) ∧
       ∀ t : ℕ, 0 < t → h ((1 / (t : ℝ)) * ∑ i ∈ Finset.range t, x i) - h 0 ≥ δ) := by
  obtain ⟨hpos, hsm, hsc, hmin, hG, hne01, _, _, hper, _, havg⟩ := prop_cycle_cot_pi_div_seven
  exact ⟨fun x ↦ x ^ 2 + 1, fun x ↦ 2 * x, Real.cos (Real.pi / 7) / Real.sin (Real.pi / 7),
    7 / 9, by norm_num, hpos, hsm, hsc, hmin, hG, hne01, hper, fun t ht ↦ (havg t ht).1⟩

end CyclingWitness

/-! ### Lemma 5, Lusin `(N⁻¹)` remark, and Proposition 4: Measure-zero good initializations -/

section NullInitializations

/-- **Exact basin identity in Lemma 5 (`main.tex:1558-1564`):** for any operator `T : E → E` on a
normed group with fixed point `T xStar = xStar` that expands strictly (`‖x - xStar‖ <
‖T x - xStar‖`) on `{x | x ≠ xStar ∧ ‖x - xStar‖ ≤ δ}` (`0 < δ`), an initialization `x₀` satisfies
`T^[t] x₀ → xStar` if and only if `x₀ ∈ ⋃ k : ℕ, (T^[k + 1]) ⁻¹' {xStar}`. -/
theorem convergentInitSet_eq_iUnion_preimage {E : Type*} [NormedAddCommGroup E] {T : E → E}
    {xStar : E} {δ : ℝ} (hfix : T xStar = xStar) (hδ : 0 < δ)
    (hunstable : ∀ x : E, x ≠ xStar → ‖x - xStar‖ ≤ δ → ‖x - xStar‖ < ‖T x - xStar‖) :
    {x₀ : E | Tendsto (fun t : ℕ ↦ T^[t] x₀) atTop (𝓝 xStar)} =
      ⋃ k : ℕ, (T^[k + 1]) ⁻¹' {xStar} := by
  ext x₀
  simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_singleton_iff]
  constructor
  · intro hlim
    by_contra hnever
    push Not at hnever
    have hx_ne : ∀ t : ℕ, T^[t] x₀ ≠ xStar := fun t ht_eq ↦ by
      cases t with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at ht_eq
        apply hnever 0
        simpa [Function.iterate_one, ht_eq] using hfix
      | succ k => exact hnever k ht_eq
    have hnorm_zero : Tendsto (fun t : ℕ ↦ ‖T^[t] x₀ - xStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim
    have hev_δ : ∀ᶠ t : ℕ in atTop, ‖T^[t] x₀ - xStar‖ ≤ δ :=
      (hnorm_zero.eventually (gt_mem_nhds hδ)).mono fun t ht ↦ ht.le
    rw [Filter.eventually_atTop] at hev_δ
    obtain ⟨N, hN⟩ := hev_δ
    have hpos_N : 0 < ‖T^[N] x₀ - xStar‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne N))
    have hmono : ∀ m : ℕ, ‖T^[N] x₀ - xStar‖ ≤ ‖T^[N + m] x₀ - xStar‖ := fun m ↦ by
      induction m with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ, Function.iterate_succ_apply']
        exact ih.trans (hunstable (T^[N + j] x₀) (hx_ne (N + j)) (hN (N + j) (by omega))).le
    have hev_lt : ∀ᶠ t : ℕ in atTop, ‖T^[t] x₀ - xStar‖ < ‖T^[N] x₀ - xStar‖ :=
      hnorm_zero.eventually (gt_mem_nhds hpos_N)
    rw [Filter.eventually_atTop] at hev_lt
    obtain ⟨M, hM⟩ := hev_lt
    have h1 := hmono M
    have h2 := hM (N + M) (by omega)
    linarith
  · rintro ⟨k, hk⟩
    have heq_after : ∀ m : ℕ, T^[k + 1 + m] x₀ = xStar := fun m ↦ by
      induction m with
      | zero => simpa using hk
      | succ j ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun t ht ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact heq_after m

/-- **Lemma 5 general measure form (`thm:null-convergence`, `main.tex:1536-1565`):** if every
iterated preimage `(T^[k + 1]) ⁻¹' {xStar}` has `μ`-measure zero, then the set of initializations
converging to an unstable fixed point `xStar` has `μ`-measure zero. -/
theorem measure_convergentInitSet_eq_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) {T : E → E} {xStar : E} {δ : ℝ} (hfix : T xStar = xStar) (hδ : 0 < δ)
    (hunstable : ∀ x : E, x ≠ xStar → ‖x - xStar‖ ≤ δ → ‖x - xStar‖ < ‖T x - xStar‖)
    (hnull : ∀ k : ℕ, μ ((T^[k + 1]) ⁻¹' {xStar}) = 0) :
    μ {x₀ : E | Tendsto (fun t : ℕ ↦ T^[t] x₀) atTop (𝓝 xStar)} = 0 := by
  rw [convergentInitSet_eq_iUnion_preimage hfix hδ hunstable]
  exact measure_iUnion_null hnull

/-- **Lemma 5 volume form (`thm:null-convergence`, `main.tex:1545`):** Lebesgue/volume measure of
convergent initializations is zero whenever all iterated preimages of `{xStar}` are volume-null. -/
theorem volume_convergentInitSet_eq_zero {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    {T : E → E} {xStar : E} {δ : ℝ} (hfix : T xStar = xStar) (hδ : 0 < δ)
    (hunstable : ∀ x : E, x ≠ xStar → ‖x - xStar‖ ≤ δ → ‖x - xStar‖ < ‖T x - xStar‖)
    (hnull : ∀ k : ℕ, volume ((T^[k + 1]) ⁻¹' {xStar}) = 0) :
    volume {x₀ : E | Tendsto (fun t : ℕ ↦ T^[t] x₀) atTop (𝓝 xStar)} = 0 :=
  measure_convergentInitSet_eq_zero volume hfix hδ hunstable hnull

private lemma prob_preimage_eq_zero_of_map_eq_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure α} {X : α → β} {S : Set β} (hX : AEMeasurable X P)
    (hS : (P.map X) S = 0) : P (X ⁻¹' S) = 0 := by
  obtain ⟨U, hSU, hUm, hU0⟩ := exists_measurable_superset_of_null hS
  have hpre : P (X ⁻¹' U) = 0 := by
    rwa [← Measure.map_apply_of_aemeasurable hX hUm]
  exact measure_mono_null (Set.preimage_mono hSU) hpre

/-- **Lemma 5 probabilistic form (`thm:null-convergence`, `main.tex:1543`):** for any random
initialization `X₀ : Ω → E` whose law `P.map X₀` is absolutely continuous with respect to `volume`
(e.g., admitting a density), `P {ω | T^[t] (X₀ ω) → xStar} = 0`. -/
theorem prob_convergentInit_eq_zero {E Ω : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → E} {T : E → E} {xStar : E} {δ : ℝ}
    (hX₀ : AEMeasurable X₀ P) (hac : Measure.AbsolutelyContinuous (P.map X₀) volume)
    (hfix : T xStar = xStar) (hδ : 0 < δ)
    (hunstable : ∀ x : E, x ≠ xStar → ‖x - xStar‖ ≤ δ → ‖x - xStar‖ < ‖T x - xStar‖)
    (hnull : ∀ k : ℕ, volume ((T^[k + 1]) ⁻¹' {xStar}) = 0) :
    P {ω : Ω | Tendsto (fun t : ℕ ↦ T^[t] (X₀ ω)) atTop (𝓝 xStar)} = 0 := by
  have hvol := volume_convergentInitSet_eq_zero hfix hδ hunstable hnull
  have hmap_zero : (P.map X₀) {x₀ : E | Tendsto (fun t : ℕ ↦ T^[t] x₀) atTop (𝓝 xStar)} = 0 :=
    hac hvol
  exact prob_preimage_eq_zero_of_map_eq_zero hX₀ hmap_zero

/-- **Lusin `(N⁻¹)` remark (`main.tex:635-637`):** on any space whose volume measure assigns zero
mass to singletons (`[NullSingletonClass (volume : Measure E)]`, such as `ℝ` or `ℝ^n` for `n ≥ 1`),
if `T` satisfies `SatisfiesLusinNInv T` (`def:lusin`) and has an unstable fixed point `xStar`, then
every `(T^[k]) ⁻¹' {xStar}` is volume-null and the set of initializations converging to `xStar` has
volume zero. -/
theorem volume_convergentInitSet_eq_zero_of_lusinNInv {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [NullSingletonClass (volume : Measure E)] {T : E → E} {xStar : E} {δ : ℝ}
    (hlusin : SatisfiesLusinNInv T) (hfix : T xStar = xStar) (hδ : 0 < δ)
    (hunstable : ∀ x : E, x ≠ xStar → ‖x - xStar‖ ≤ δ → ‖x - xStar‖ < ‖T x - xStar‖) :
    (∀ k : ℕ, volume ((T^[k]) ⁻¹' {xStar}) = 0) ∧
      volume {x₀ : E | Tendsto (fun t : ℕ ↦ T^[t] x₀) atTop (𝓝 xStar)} = 0 := by
  rw [satisfiesLusinNInv_iff] at hlusin
  have hiter_null : ∀ k : ℕ, volume ((T^[k]) ⁻¹' {xStar}) = 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ, Set.preimage_comp]
      exact hlusin _ ih
  exact ⟨hiter_null, volume_convergentInitSet_eq_zero hfix hδ hunstable fun k ↦ hiter_null (k + 1)⟩

/-- **Proposition 4 (`thm:null-example`, `main.tex:624-634`):** for `h(x) = x ^ 2 / 2 + a`
(`0 < a`) and `T = detPolyakMap h id`, `h` is `1`-smooth, `1`-strongly convex, and `1`-self-bounded
with unique unstable fixed point `0`, every iterated preimage `(T^[k]) ⁻¹' {0}` is finite (hence
Lebesgue-null), the set of convergent initializations has Lebesgue measure zero, and `P(T^[t] X₀ →
0) = 0` for every random initialization `X₀` with `P.map X₀ ≪ volume`. -/
theorem null_init_quadratic_example {a : ℝ} (ha : 0 < a) :
    let h : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + a
    let T : ℝ → ℝ := detPolyakMap h id
    TauCeti.HasLipschitzGrad 1 h id ∧
    StrongConvexOn univ 1 h ∧
    IsSelfBounded h 1 ∧
    T 0 = 0 ∧
    (∀ x : ℝ, x ≠ 0 → T x = x * (1 / 2 - a / x ^ 2)) ∧
    (∀ k : ℕ, ((T^[k]) ⁻¹' {(0 : ℝ)}).Finite) ∧
    volume {x₀ : ℝ | Tendsto (fun t : ℕ ↦ T^[t] x₀) atTop (𝓝 (0 : ℝ))} = 0 ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X₀ : Ω → ℝ),
      AEMeasurable X₀ P → Measure.AbsolutelyContinuous (P.map X₀) volume →
      P {ω : Ω | Tendsto (fun t : ℕ ↦ T^[t] (X₀ ω)) atTop (𝓝 (0 : ℝ))} = 0) := by
  intro h T
  have hsmooth : TauCeti.HasLipschitzGrad 1 h id := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
    have hd : HasDerivAt h x x := by
      have hd2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
        simpa [show 2 * x / 2 = x by ring] using (((hasDerivAt_id x).pow 2).div_const 2)
      simpa [h] using hd2.add_const a
    refine hd.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [innerSL_apply_apply, mul_comm]
  have hsc : StrongConvexOn univ 1 h := by
    refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
    dsimp only [h]; simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hident : u * (x ^ 2 / 2 + a) + v * (y ^ 2 / 2 + a) - ((u * x + v * y) ^ 2 / 2 + a) =
        u * v * (x - y) ^ 2 / 2 := by
      rw [show v = 1 - u by linarith]; ring
    linarith
  have hbdd : BddBelow (range h) :=
    ⟨a, fun _ ⟨x, hx⟩ ↦ by subst hx; dsimp only [h]; linarith [sq_nonneg x]⟩
  have hsb : IsSelfBounded h 1 := isSelfBounded_of_hasLipschitzGrad hsmooth hbdd
  have hT0 : T 0 = 0 := detPolyakMap_of_eq_zero h id rfl
  have hT_nz : ∀ x : ℝ, x ≠ 0 → T x = x * (1 / 2 - a / x ^ 2) := fun x hx ↦ by
    dsimp only [T]
    rw [detPolyakMap_of_ne_zero h id hx, id_eq, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    dsimp only [h]
    field_simp [hx]
    ring
  have hpre_pt : ∀ y : ℝ, (T ⁻¹' {y}).Finite := fun y ↦ by
    let r₁ : ℝ := y + Real.sqrt (y ^ 2 + 2 * a)
    let r₂ : ℝ := y - Real.sqrt (y ^ 2 + 2 * a)
    have hsub : T ⁻¹' {y} ⊆ ({0, r₁, r₂} : Set ℝ) := fun x hx ↦ by
      rw [mem_preimage, mem_singleton_iff] at hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · rw [hT_nz x hx0] at hx
        have hquad : (x - y) ^ 2 = y ^ 2 + 2 * a := by
          have hm : 2 * x * (x * (1 / 2 - a / x ^ 2)) = 2 * x * y := by rw [hx]
          have hl : 2 * x * (x * (1 / 2 - a / x ^ 2)) = x ^ 2 - 2 * a := by
            field_simp [hx0]
          linarith
        have hsq_rt : (Real.sqrt (y ^ 2 + 2 * a)) ^ 2 = y ^ 2 + 2 * a :=
          Real.sq_sqrt (by positivity)
        have hprod : (x - r₁) * (x - r₂) = 0 := by
          dsimp only [r₁, r₂]
          calc (x - (y + Real.sqrt (y ^ 2 + 2 * a))) * (x - (y - Real.sqrt (y ^ 2 + 2 * a)))
              = (x - y) ^ 2 - (Real.sqrt (y ^ 2 + 2 * a)) ^ 2 := by ring
            _ = 0 := by rw [hquad, hsq_rt, sub_self]
        rcases mul_eq_zero.mp hprod with h1 | h2
        · simp [sub_eq_zero.mp h1]
        · simp [sub_eq_zero.mp h2]
    exact ((Set.finite_singleton r₂).insert r₁ |>.insert 0).subset hsub
  have hpre_fin : ∀ S : Set ℝ, S.Finite → (T ⁻¹' S).Finite := fun S hS ↦ by
    have heq : T ⁻¹' S = ⋃ y ∈ S, T ⁻¹' {y} := by ext x; simp
    rw [heq]
    exact hS.biUnion fun y _ ↦ hpre_pt y
  have hiter_fin : ∀ k : ℕ, ((T^[k]) ⁻¹' {(0 : ℝ)}).Finite := fun k ↦ by
    induction k with
    | zero => exact Set.finite_singleton 0
    | succ m ih =>
      rw [Function.iterate_succ, Set.preimage_comp]
      exact hpre_fin _ ih
  have hnull : ∀ k : ℕ, volume ((T^[k + 1]) ⁻¹' {(0 : ℝ)}) = 0 := fun k ↦
    (hiter_fin (k + 1)).countable.measure_zero volume
  set δ : ℝ := Real.sqrt (a / 7)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hunstable : ∀ x : ℝ, x ≠ 0 → ‖x - 0‖ ≤ δ → ‖x - 0‖ < ‖T x - 0‖ := fun x hxne hxδ ↦ by
    have hmin0 : IsMinOn h univ (0 : ℝ) := fun z _ ↦ by
      change h 0 ≤ h z; dsimp only [h]; linarith [sq_nonneg z]
    have hqg : ∀ z : ℝ, (1 / 2 : ℝ) * ‖z - 0‖ ^ 2 ≤ h z - h 0 := fun z ↦ by
      dsimp only [h]; rw [sub_zero, Real.norm_eq_abs, sq_abs]; linarith
    have hG_x : id x ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (h z : EReal)) x := by
      rw [TauCeti.mem_subdifferential_coe_iff]; intro z
      rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real]; dsimp only [h, id_eq]; nlinarith [sq_nonneg (z - x)]
    have hx_sq : x ^ 2 ≤ a / 7 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hxδ 2
      rwa [sub_zero, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)] at hsq
    have hS : h x - h 0 < h 0 * (1 / (8 * 1 - 1)) := by
      dsimp only [h]; linarith
    exact norm_detPolyakMap_sub_gt_of_quadGrowth (L := 1) (μ := 1) (by dsimp only [h]; linarith)
      hsb one_pos hqg hmin0 hG_x hxne hS
  have hvol_zero : volume {x₀ : ℝ | Tendsto (fun t : ℕ ↦ T^[t] x₀) atTop (𝓝 (0 : ℝ))} = 0 :=
    volume_convergentInitSet_eq_zero hT0 hδ_pos hunstable hnull
  refine ⟨hsmooth, hsc, hsb, hT0, hT_nz, hiter_fin, hvol_zero,
    fun P X₀ hX₀ hac ↦ prob_preimage_eq_zero_of_map_eq_zero hX₀ (hac hvol_zero)⟩

end NullInitializations

/-! ### Proposition 5: Stochastic 1-d quadratic non-convergence (`E[F(x_t)] - min F ≥ 2 / 3`) -/

section StochasticQuadraticFailure

/-- **Proposition 5, Loizou `SPS` (`c = 1 / 2`, `main.tex:654-665`):** exact verification of the
paper's quadratic pair `f₁(x) = x ^ 2 + 2 * x + 5`, `f₂(x) = 2 * x ^ 2 - 4 * x + 10`,
`F(x) = 0.5 * (f₁(x) + f₂(x))` (`min_x F(x) = 44 / 6 = 22 / 3`), starting at `x₀ = 1` under
`SPS` (`TauCeti.polyakStep 2 (inf f_i) f_i f_i'`) over i.i.d. uniform draws on `Measure.infinitePi`:
`E[F(x_0)] = 8`, `E[F(x_t)] = 9` for all `t ≥ 1`, and `E[F(x_t)] - min_x F(x) ≥ 2 / 3` for all
`t : ℕ`. -/
theorem stoch_quadratic_sps_nonconvergence_loizou :
    let f : ℝ → Bool → ℝ := fun x b ↦ if b then x ^ 2 + 2 * x + 5 else 2 * x ^ 2 - 4 * x + 10
    let G : ℝ → Bool → ℝ := fun x b ↦ if b then 2 * x + 2 else 4 * x - 4
    let fStar : Bool → ℝ := fun b ↦ sInf (range fun z ↦ f z b)
    let D : Measure Bool := (2⁻¹ : ENNReal) • Measure.dirac true +
      (2⁻¹ : ENNReal) • Measure.dirac false
    let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ D)
    let F : ℝ → ℝ := expectedObj f D
    let x : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦
      Nat.rec (1 : ℝ) (fun k cur ↦
        TauCeti.polyakStep 2 (fStar (ω k)) (fun z ↦ f z (ω k)) (G cur (ω k)) cur) t
    fStar true = 4 ∧ fStar false = 8 ∧
    (∀ y : ℝ, F y = (3 / 2 : ℝ) * y ^ 2 - y + 15 / 2) ∧
    sInf (range F) = 44 / 6 ∧
    IsMinOn F univ (1 / 3 : ℝ) ∧
    ∫ ω, F (x 0 ω) ∂P = 8 ∧
    (∀ t : ℕ, 0 < t → ∫ ω, F (x t ω) ∂P = 9) ∧
    (∀ t : ℕ, ∫ ω, F (x t ω) ∂P - sInf (range F) ≥ 2 / 3) := by
  intro f G fStar D P F x
  have hfStar_t : fStar true = 4 := by
    dsimp only [fStar, f]
    have hbdd : BddBelow (range fun z : ℝ ↦
        if true = true then z ^ 2 + 2 * z + 5 else 2 * z ^ 2 - 4 * z + 10) :=
      ⟨4, fun _ ⟨z, hz⟩ ↦ by subst hz; simp only [↓reduceIte]; nlinarith [sq_nonneg (z + 1)]⟩
    apply le_antisymm
    · exact (csInf_le hbdd (mem_range_self (-1 : ℝ))).trans_eq (by norm_num)
    · refine le_csInf (range_nonempty _) fun _ ⟨z, hz⟩ ↦ ?_
      subst hz; simp only [↓reduceIte]; nlinarith [sq_nonneg (z + 1)]
  have hfStar_f : fStar false = 8 := by
    dsimp only [fStar, f]
    have hbdd : BddBelow (range fun z : ℝ ↦
        if false = true then z ^ 2 + 2 * z + 5 else 2 * z ^ 2 - 4 * z + 10) :=
      ⟨8, fun _ ⟨z, hz⟩ ↦ by
        subst hz; simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith [sq_nonneg (z - 1)]⟩
    apply le_antisymm
    · exact (csInf_le hbdd (mem_range_self (1 : ℝ))).trans_eq (by norm_num)
    · refine le_csInf (range_nonempty _) fun _ ⟨z, hz⟩ ↦ ?_
      subst hz; simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith [sq_nonneg (z - 1)]
  have hD_prob : IsProbabilityMeasure D := by
    refine ⟨?_⟩; dsimp only [D]
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hint_D : ∀ g : Bool → ℝ, ∫ b, g b ∂D = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
    intro g
    have hfin_t : IsFiniteMeasure ((2⁻¹ : ENNReal) • Measure.dirac true) :=
      ⟨by simp [ENNReal.inv_lt_top]⟩
    have hfin_f : IsFiniteMeasure ((2⁻¹ : ENNReal) • Measure.dirac false) :=
      ⟨by simp [ENNReal.inv_lt_top]⟩
    dsimp only [D]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring
  have hF_eq : ∀ y : ℝ, F y = (3 / 2 : ℝ) * y ^ 2 - y + 15 / 2 := fun y ↦ by
    dsimp only [F]; rw [expectedObj_def, hint_D]
    have hft : f y true = y ^ 2 + 2 * y + 5 := rfl
    have hff : f y false = 2 * y ^ 2 - 4 * y + 10 := rfl
    rw [hft, hff]; ring
  have hF_min : IsMinOn F univ (1 / 3 : ℝ) := fun y _ ↦ by
    change F (1 / 3) ≤ F y
    rw [hF_eq, hF_eq]; nlinarith [sq_nonneg (y - 1 / 3)]
  have hF_inf : sInf (range F) = 44 / 6 := by
    have hbdd : BddBelow (range F) := ⟨22 / 3, fun _ ⟨y, hy⟩ ↦ by
      subst hy; rw [hF_eq]; nlinarith [sq_nonneg (y - 1 / 3)]⟩
    apply le_antisymm
    · exact (csInf_le hbdd (mem_range_self (1 / 3 : ℝ))).trans_eq (by rw [hF_eq]; norm_num)
    · refine le_csInf (range_nonempty _) fun _ ⟨y, hy⟩ ↦ ?_
      subst hy; rw [hF_eq]; nlinarith [sq_nonneg (y - 1 / 3)]
  have hstep_pm1 : ∀ (s : ℝ) (b : Bool), (s = 1 ∨ s = -1) →
      TauCeti.polyakStep 2 (fStar b) (fun z ↦ f z b) (G s b) s = if b then -1 else 1 := by
    intro s b hs
    rw [TauCeti.polyakStep_def, TauCeti.polyakStepsize_def, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    rcases hs with rfl | rfl <;> cases b
    · rw [hfStar_f]; simp only [f, G, Bool.false_eq_true, ↓reduceIte]; norm_num
    · rw [hfStar_t]; simp only [f, G, ↓reduceIte]; norm_num
    · rw [hfStar_f]; simp only [f, G, Bool.false_eq_true, ↓reduceIte]; norm_num
    · rw [hfStar_t]; simp only [f, G, ↓reduceIte]; norm_num
  have hx_closed : ∀ (k : ℕ) (ω : ℕ → Bool), x (k + 1) ω = if ω k then -1 else 1 := by
    intro k ω
    have hpm : ∀ m : ℕ, x m ω = 1 ∨ x m ω = -1 := fun m ↦ by
      induction m with
      | zero => exact Or.inl rfl
      | succ j ih =>
        have hstep_j : x (j + 1) ω = if ω j then -1 else 1 := by
          change TauCeti.polyakStep 2 (fStar (ω j)) (fun z ↦ f z (ω j)) (G (x j ω) (ω j))
              (x j ω) = _
          exact hstep_pm1 (x j ω) (ω j) ih
        rw [hstep_j]
        cases ω j <;> simp
    exact hstep_pm1 (x k ω) (ω k) (hpm k)
  have hexp0 : ∫ ω, F (x 0 ω) ∂P = 8 := by
    have hx0 : ∀ ω : ℕ → Bool, F (x 0 ω) = 8 := fun _ ↦ by
      change F 1 = 8; rw [hF_eq]; norm_num
    simp_rw [hx0]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hexp_pos : ∀ t : ℕ, 0 < t → ∫ ω, F (x t ω) ∂P = 9 := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have hlaw_k : HasLaw (fun ω : ℕ → Bool ↦ ω k) D P :=
      ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ D) k⟩
    let φ : Bool → ℝ := fun b ↦ F (if b then -1 else 1)
    have hφ_meas : AEStronglyMeasurable φ D := Measurable.of_discrete.aestronglyMeasurable
    have heq_fn : (fun ω : ℕ → Bool ↦ F (x (k + 1) ω)) = φ ∘ (fun ω : ℕ → Bool ↦ ω k) :=
      funext fun ω ↦ by dsimp only [φ, Function.comp_apply]; rw [hx_closed]
    rw [heq_fn, hlaw_k.integral_comp hφ_meas, hint_D]
    simp only [φ, ↓reduceIte, Bool.false_eq_true, hF_eq]; norm_num
  refine ⟨hfStar_t, hfStar_f, hF_eq, hF_inf, hF_min, hexp0, hexp_pos, fun t ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [hexp0, hF_inf]; norm_num
  · rw [hexp_pos t ht, hF_inf]; norm_num

/-- **Proposition 5, unit-relaxation Algorithm 1 (`c = 1`, `genPolyakIter`, `main.tex:654-659`):**
quadratic 1-d components `f₁(x) = (x + 2) ^ 2` and `f₂(x) = 5 * (x - 2) ^ 2` (`F(x) = 3 * x ^ 2 -
8 * x + 12`, `min_x F(x) = 20 / 3`) starting at `x₀ = 0` under Algorithm 1 (`genPolyakIter 1`)
satisfy `E[F(x_t)] - min_x F(x) ≥ 16 / 3 ≥ 2 / 3` for all `t : ℕ`. -/
theorem stoch_quadratic_sps_nonconvergence_unit :
    let h : ℝ → Bool → ℝ := fun x b ↦ if b then (x + 2) ^ 2 else 5 * (x - 2) ^ 2
    let G : ℝ → Bool → ℝ := fun x b ↦ if b then 2 * (x + 2) else 10 * (x - 2)
    let D : Measure Bool := (2⁻¹ : ENNReal) • Measure.dirac true +
      (2⁻¹ : ENNReal) • Measure.dirac false
    let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ D)
    let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
    let F : ℝ → ℝ := expectedObj h D
    let x : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦ genPolyakIter 1 h G (fun k ↦ ξ k ω) 0 t
    (∀ y : ℝ, F y = 3 * y ^ 2 - 8 * y + 12) ∧
    sInf (range F) = 20 / 3 ∧
    (∀ t : ℕ, ∫ ω, x t ω ∂P = 0) ∧
    (∀ t : ℕ, ∫ ω, F (x t ω) ∂P - sInf (range F) ≥ 16 / 3 ∧
      ∫ ω, F (x t ω) ∂P - sInf (range F) ≥ 2 / 3) := by
  intro h G D P ξ F x
  have hD_prob : IsProbabilityMeasure D := by
    refine ⟨?_⟩; dsimp only [D]
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hint_D : ∀ g : Bool → ℝ, ∫ b, g b ∂D = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
    intro g
    have hfin_t : IsFiniteMeasure ((2⁻¹ : ENNReal) • Measure.dirac true) :=
      ⟨by simp [ENNReal.inv_lt_top]⟩
    have hfin_f : IsFiniteMeasure ((2⁻¹ : ENNReal) • Measure.dirac false) :=
      ⟨by simp [ENNReal.inv_lt_top]⟩
    dsimp only [D]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring
  have hF_eq : ∀ y : ℝ, F y = 3 * y ^ 2 - 8 * y + 12 := fun y ↦ by
    dsimp only [F]; rw [expectedObj_def, hint_D]
    have ht : h y true = (y + 2) ^ 2 := rfl
    have hf : h y false = 5 * (y - 2) ^ 2 := rfl
    rw [ht, hf]; ring
  have hF_inf : sInf (range F) = 20 / 3 := by
    have hbdd : BddBelow (range F) := ⟨20 / 3, fun _ ⟨y, hy⟩ ↦ by
      subst hy; rw [hF_eq]; nlinarith [sq_nonneg (y - 4 / 3)]⟩
    apply le_antisymm
    · exact (csInf_le hbdd (mem_range_self (4 / 3 : ℝ))).trans_eq (by rw [hF_eq]; norm_num)
    · refine le_csInf (range_nonempty _) fun _ ⟨y, hy⟩ ↦ ?_
      subst hy; rw [hF_eq]; nlinarith [sq_nonneg (y - 4 / 3)]
  have hstep_aff : ∀ (y : ℝ) (b : Bool),
      genPolyakStep 1 (fun z ↦ h z b) (G y b) y = (y + if b then -2 else 2) / 2 := by
    intro y b
    cases b
    · by_cases hy : y = 2
      · subst hy; simp [G]
      · have hne : y - 2 ≠ 0 := sub_ne_zero.mpr hy
        have hgne : G y false ≠ 0 := by dsimp only [G]; simp [hne]
        rw [genPolyakStep_def, genPolyakStepsize_of_ne_zero _ _ _ hgne, smul_eq_mul,
          Real.norm_eq_abs, sq_abs]
        simp only [h, G, Bool.false_eq_true, ↓reduceIte]
        have hmin_eq : min (1 / (10 * (y - 2)) ^ 2) (1 / (5 * (y - 2) ^ 2)) =
            1 / (10 * (y - 2)) ^ 2 := by
          apply min_eq_left
          have hpos : 0 < 5 * (y - 2) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hne)
          exact one_div_le_one_div_of_le hpos (by nlinarith [sq_nonneg (y - 2)])
        rw [hmin_eq]; field_simp [hne]; ring
    · by_cases hy : y = -2
      · subst hy; simp [G]
      · have hne : y + 2 ≠ 0 := fun h0 ↦ hy (by linarith)
        have hgne : G y true ≠ 0 := by dsimp only [G]; simp [hne]
        rw [genPolyakStep_def, genPolyakStepsize_of_ne_zero _ _ _ hgne, smul_eq_mul,
          Real.norm_eq_abs, sq_abs]
        simp only [h, G, ↓reduceIte]
        have hmin_eq : min (1 / (2 * (y + 2)) ^ 2) (1 / (y + 2) ^ 2) =
            1 / (2 * (y + 2)) ^ 2 := by
          apply min_eq_left
          exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hne)
            (by nlinarith [sq_nonneg (y + 2)])
        rw [hmin_eq]; field_simp [hne]; ring
  have hh_meas : Measurable (Function.uncurry h) := by
    have heq : Function.uncurry h = fun p : ℝ × Bool ↦
        if p.2 then (p.1 + 2) ^ 2 else 5 * (p.1 - 2) ^ 2 := rfl
    rw [heq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      (((measurable_fst.add measurable_const).pow_const 2))
      (measurable_const.mul ((measurable_fst.sub measurable_const).pow_const 2))
  have hG_meas : Measurable (Function.uncurry G) := by
    have heq : Function.uncurry G = fun p : ℝ × Bool ↦
        if p.2 then 2 * (p.1 + 2) else 10 * (p.1 - 2) := rfl
    rw [heq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      (measurable_const.mul (measurable_fst.add measurable_const))
      (measurable_const.mul (measurable_fst.sub measurable_const))
  have hx_meas : ∀ t : ℕ, Measurable (x t) := fun t ↦
    genPolyakIter_measurable 1 hh_meas hG_meas (fun k ↦ measurable_pi_apply k) 0 t
  have hx_bdd : ∀ (t : ℕ) (ω : ℕ → Bool), |x t ω| ≤ 2 := fun t ↦ by
    induction t with
    | zero => intro _; simp [x]
    | succ k ih =>
      intro ω
      have hsucc : x (k + 1) ω = (x k ω + if ω k then -2 else 2) / 2 := by
        dsimp only [x]; rw [genPolyakIter_succ]; exact hstep_aff (x k ω) (ω k)
      rw [hsucc, abs_le]
      have hk := abs_le.mp (ih ω)
      cases ω k <;> simp <;> constructor <;> linarith
  have hx_int : ∀ t : ℕ, Integrable (x t) P := fun t ↦
    Integrable.mono' (integrable_const (2 : ℝ)) (hx_meas t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hx_bdd t ω)
  have hx_sq_int : ∀ t : ℕ, Integrable (fun ω ↦ (x t ω) ^ 2) P := fun t ↦ by
    refine Integrable.mono' (integrable_const (4 : ℝ))
      ((hx_meas t).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [hx_bdd t ω, abs_nonneg (x t ω)]
  have hexp_zero : ∀ t : ℕ, ∫ ω, x t ω ∂P = 0 := fun t ↦ by
    induction t with
    | zero => simp [x]
    | succ k ih =>
      let r : (ℕ → Bool) → ℝ := fun ω ↦ if ω k then -2 else 2
      have hlaw_k : HasLaw (fun ω : ℕ → Bool ↦ ω k) D P :=
        ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ D) k⟩
      have hr_meas : Measurable r :=
        (Measurable.of_discrete (f := fun b : Bool ↦ if b then (-2 : ℝ) else 2)).comp
          (measurable_pi_apply k)
      have hr_int : Integrable r P :=
        Integrable.mono' (integrable_const (2 : ℝ)) hr_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by dsimp only [r]; split_ifs <;> norm_num)
      have hr_exp : ∫ ω, r ω ∂P = 0 := by
        have heq_r : r = (fun b : Bool ↦ if b then (-2 : ℝ) else 2) ∘ (fun ω : ℕ → Bool ↦ ω k) :=
          rfl
        rw [heq_r, hlaw_k.integral_comp Measurable.of_discrete.aestronglyMeasurable, hint_D]
        norm_num
      have hsucc_eq : x (k + 1) = fun ω ↦ (1 / 2 : ℝ) * (x k ω + r ω) :=
        funext fun ω ↦ by
          dsimp only [x, r]; rw [genPolyakIter_succ, hstep_aff]; ring
      rw [hsucc_eq, integral_const_mul, integral_add (hx_int k) hr_int, ih, hr_exp]
      ring
  refine ⟨hF_eq, hF_inf, hexp_zero, fun t ↦ ?_⟩
  have hint_38 : Integrable (fun ω ↦ 3 * (x t ω) ^ 2 - 8 * x t ω) P :=
    ((hx_sq_int t).const_mul 3).sub ((hx_int t).const_mul 8)
  have hF_exp : ∫ ω, F (x t ω) ∂P = 3 * (∫ ω, (x t ω) ^ 2 ∂P) + 12 := by
    simp_rw [hF_eq]
    rw [integral_add hint_38 (integrable_const 12),
      integral_sub ((hx_sq_int t).const_mul 3) ((hx_int t).const_mul 8),
      integral_const_mul, integral_const_mul, hexp_zero t, integral_const, probReal_univ,
      smul_eq_mul]
    ring
  have hsq_nn : 0 ≤ ∫ ω, (x t ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hgap : ∫ ω, F (x t ω) ∂P - sInf (range F) ≥ 16 / 3 := by
    rw [hF_exp, hF_inf]; linarith
  exact ⟨hgap, by linarith⟩

end StochasticQuadraticFailure

end Papers.arxiv_2505_20219

end
