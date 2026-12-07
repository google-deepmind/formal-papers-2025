/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, Hiroshi Yanagihara, "Landau-type theorems for certain bounded poly-analytic and
   reduced poly-analytic functions", arXiv:2508.17020, https://arxiv.org/abs/2508.17020v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2508_17020.Defs

import PaperLib.Analysis.HarmonicMapping.Bloch
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2508_17020.LandauCoeff
import Papers.arxiv_2508_17020.Lemmas
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Sharp Landau-Type Theorem for Poly-Analytic Functions

This module formalizes Theorem 3.1, its sharpness via the extremal function `G_1`, and
Remarks 3.1–3.2 of Allu, Biswas, Mandal, and Yanagihara (`arXiv:2508.17020v2`) under standard Lean
axioms, establishing the sharp univalence radius `r_0` and schlicht-disk radius `r_1` (both as image
containment `ball 0 r_1 ⊆ F '' ball 0 r_0` and canonical `Complex.IsSchlichtDisk F 0 r_1`) for
poly-analytic functions with derivative bounds `|f_0'(z)| < M_0` and `|f_k^{(p_k)}(z)| ≤ M_k`.

## Main declarations

- `Papers.arxiv_2508_17020.extremalLogComponent`,
  `Papers.arxiv_2508_17020.extremalLogComponent_properties`: extremal holomorphic component
  `G_0(z) = M_0^2 z + (M_0^3 - M_0) log(1 - z / M_0)` and its analytic and boundary properties.
- `Papers.arxiv_2508_17020.theorem_3_1_polyAnalytic_landau`: sharp Landau-type theorem for
  poly-analytic functions with `|f_0'(z)| < M_0` and `|f_k^{(p_k)}(z)| ≤ M_k`.
- `Papers.arxiv_2508_17020.theorem_3_1_polyAnalytic_landau_sharp`: sharpness of the radii `r_0`
  and `r_1` via the extremal poly-analytic function `G_1`.
- `Papers.arxiv_2508_17020.theorem_3_1_remark_3_1`: bi-analytic specialization (`m = 2, p_1 = 1`).
- `Papers.arxiv_2508_17020.theorem_3_1_remark_3_2`: first-derivative specialization (`p_k = 1`).

## Source correspondence

Corresponds to Section 3 of `P9_Allu_Biswas_Mandal_Yanagihara.tex`
(`arXiv:2508.17020v2`):
- Theorem 3.1 (, lines 194–202) and extremal function `G_1` (, line 201):
  `theorem_3_1_polyAnalytic_landau`, `extremalLogComponent`, `extremalLogComponent_properties`,
  `theorem_3_1_polyAnalytic_landau_sharp`.
- Remark 3.1 (`m = 2, p_1 = 1`, line 253, recovering Theorem 2.1 of Liu and Ponnusamy 2024):
  `theorem_3_1_remark_3_1`.
- Remark 3.2 (`p_k = 1`, line 254, recovering Theorem 3.3 of Allu and Kumar 2024):
  `theorem_3_1_remark_3_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17020

open Complex ComplexConjugate Filter Finset Metric Set Topology
open scoped Nat

/-! ### Higher-order radial integral bounds -/

private lemma analyticOnNhd_iteratedDeriv_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∀ n : ℕ, AnalyticOnNhd ℂ (iteratedDeriv n f) (ball (0 : ℂ) 1)
  | 0 => by simpa [iteratedDeriv_zero] using hf.analyticOnNhd isOpen_ball
  | n + 1 => by
      simpa [iteratedDeriv_succ] using (analyticOnNhd_iteratedDeriv_ball hf n).deriv

private lemma norm_iteratedDeriv_sub_le_of_vanish {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p : ℕ}
    (hvanish : ∀ j < p, iteratedDeriv j f 0 = 0) {M : ℝ}
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖iteratedDeriv p f z‖ ≤ M) :
    ∀ d : ℕ, d ≤ p → ∀ z ∈ ball (0 : ℂ) 1,
      ‖iteratedDeriv (p - d) f z‖ ≤ M * ‖z‖ ^ d / (d.factorial : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro _ z hz
    simpa using hbound z hz
  | succ d ih =>
    intro hdp z hz
    have hdp' : d ≤ p := by omega
    set q : ℕ := p - (d + 1)
    have hq_lt : q < p := by dsimp [q]; omega
    have hq_succ : q + 1 = p - d := by dsimp [q]; omega
    have hq0 : iteratedDeriv q f 0 = 0 := hvanish q hq_lt
    have hq_diff : DifferentiableOn ℂ (iteratedDeriv q f) (ball (0 : ℂ) 1) :=
      (analyticOnNhd_iteratedDeriv_ball hf q).differentiableOn
    rw [mem_ball, dist_zero_right] at hz
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * z
    have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [mem_ball, dist_zero_right]
      dsimp [γ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc
        t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
        _ < 1 := by linarith
    have hderiv_comp : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt ((iteratedDeriv q f) ∘ γ) (iteratedDeriv (p - d) f (γ t) * z) t := by
      intro t ht
      have h1 : DifferentiableAt ℂ (iteratedDeriv q f) (γ t) :=
        hq_diff.differentiableAt (isOpen_ball.mem_nhds (hγ_mem t ht))
      have h2 : HasDerivAt (iteratedDeriv q f) (iteratedDeriv (p - d) f (γ t)) (γ t) := by
        convert h1.hasDerivAt using 1
        rw [← hq_succ, iteratedDeriv_succ]
      have hγ_at : HasDerivAt γ z t := by
        dsimp [γ]; simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      simpa [Function.comp_def] using h2.comp t hγ_at
    have hcont_int :
        ContinuousOn (fun t : ℝ ↦ iteratedDeriv (p - d) f (γ t) * z) (Set.uIcc (0 : ℝ) 1) := by
      have hd_diff : DifferentiableOn ℂ (iteratedDeriv (p - d) f) (ball (0 : ℂ) 1) :=
        (analyticOnNhd_iteratedDeriv_ball hf (p - d)).differentiableOn
      have hγ_cont : Continuous γ := by fun_prop
      exact (hd_diff.continuousOn.comp hγ_cont.continuousOn hγ_mem).mul continuousOn_const
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_comp hcont_int.intervalIntegrable
    simp only [Function.comp_apply, γ, Complex.ofReal_zero, zero_mul, hq0, sub_zero,
      Complex.ofReal_one, one_mul] at hftc
    rw [← hftc]
    have hnorm_le :
        ‖∫ t in (0 : ℝ)..1, iteratedDeriv (p - d) f ((t : ℂ) * z) * z‖ ≤
          ∫ t in (0 : ℝ)..1, (M * ‖z‖ ^ (d + 1) / (d.factorial : ℝ)) * t ^ d := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      refine intervalIntegral.integral_mono_on zero_le_one
        hcont_int.norm.intervalIntegrable
        ((by fun_prop : Continuous fun t : ℝ ↦
          (M * ‖z‖ ^ (d + 1) / (d.factorial : ℝ)) * t ^ d).intervalIntegrable 0 1) fun t ht ↦ ?_
      have ht_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := hγ_mem t (by rwa [Set.uIcc_of_le zero_le_one])
      have hih := ih hdp' ((t : ℂ) * z) ht_mem
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at hih
      calc
        ‖iteratedDeriv (p - d) f ((t : ℂ) * z) * z‖
          = ‖iteratedDeriv (p - d) f ((t : ℂ) * z)‖ * ‖z‖ := norm_mul _ _
        _ ≤ (M * (t * ‖z‖) ^ d / (d.factorial : ℝ)) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hih (norm_nonneg z)
        _ = (M * ‖z‖ ^ (d + 1) / (d.factorial : ℝ)) * t ^ d := by
            rw [mul_pow, pow_succ']; ring
    have hint_pow : ∫ t in (0 : ℝ)..1, t ^ d = 1 / ((d + 1 : ℕ) : ℝ) := by
      simp [integral_pow]
    rw [intervalIntegral.integral_const_mul, hint_pow] at hnorm_le
    refine hnorm_le.trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    field_simp [hfac_ne, hd1_ne]

private lemma norm_le_and_deriv_le_of_vanish {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p : ℕ} (hp : 1 ≤ p)
    (hvanish : ∀ j < p, iteratedDeriv j f 0 = 0) {M : ℝ}
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖iteratedDeriv p f z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖f z‖ ≤ M * ‖z‖ ^ p / (p.factorial : ℝ) ∧
        ‖deriv f z‖ ≤ M * ‖z‖ ^ (p - 1) / ((p - 1).factorial : ℝ) := by
  intro z hz
  refine ⟨?_, ?_⟩
  · simpa using norm_iteratedDeriv_sub_le_of_vanish hf hvanish hbound p le_rfl z hz
  · have h1 := norm_iteratedDeriv_sub_le_of_vanish hf hvanish hbound (p - 1) (by omega) z hz
    have hp_sub : p - (p - 1) = 1 := by omega
    rw [hp_sub, iteratedDeriv_one] at h1
    exact h1

/-! ### Extremal holomorphic component -/

/-- Extremal holomorphic component
`G_0(z) = M_0^2 z + (M_0^3 - M_0) log(1 - z / M_0)` (`M_0 > 1`) for derivative-bounded
poly-analytic Landau estimates. -/
noncomputable def extremalLogComponent (M₀ : ℝ) (z : ℂ) : ℂ :=
  (M₀ : ℂ) ^ 2 * z + ((M₀ ^ 3 - M₀ : ℝ) : ℂ) * Complex.log (1 - z / (M₀ : ℂ))

/-- Function-level unfolding of `extremalLogComponent`. -/
lemma extremalLogComponent_def (M₀ : ℝ) :
    extremalLogComponent M₀ = fun z ↦
      (M₀ : ℂ) ^ 2 * z + ((M₀ ^ 3 - M₀ : ℝ) : ℂ) * Complex.log (1 - z / (M₀ : ℂ)) := by
  rfl

/-- Pointwise evaluation of `extremalLogComponent`. -/
@[simp, grind =]
lemma extremalLogComponent_apply (M₀ : ℝ) (z : ℂ) :
    extremalLogComponent M₀ z =
      (M₀ : ℂ) ^ 2 * z + ((M₀ ^ 3 - M₀ : ℝ) : ℂ) * Complex.log (1 - z / (M₀ : ℂ)) := by
  rfl

/-- Analyticity, normalization, derivative bound `|G_0'(z)| < M_0`, and real-axis values of
`extremalLogComponent`. -/
lemma extremalLogComponent_properties {M₀ : ℝ} (hM₀ : 1 < M₀) :
    DifferentiableOn ℂ (extremalLogComponent M₀) (ball (0 : ℂ) 1) ∧
      extremalLogComponent M₀ 0 = 0 ∧
      deriv (extremalLogComponent M₀) 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv (extremalLogComponent M₀) z‖ < M₀) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        extremalLogComponent M₀ (x : ℂ) =
          ((M₀ ^ 2 * x + (M₀ ^ 3 - M₀) * Real.log (1 - x / M₀) : ℝ) : ℂ)) := by
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀
  have hM₀_ne : (M₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM₀_pos.ne'
  have hslit : ∀ z ∈ ball (0 : ℂ) 1, 1 - z / (M₀ : ℂ) ∈ Complex.slitPlane := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hnorm_div : ‖z / (M₀ : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM₀_pos.le, div_lt_one hM₀_pos]
      exact hz.trans hM₀
    have hre_le : (z / (M₀ : ℂ)).re ≤ ‖z / (M₀ : ℂ)‖ := Complex.re_le_norm _
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hderiv_eq : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (extremalLogComponent M₀)
        ((M₀ : ℂ) * (1 - (M₀ : ℂ) * z) / ((M₀ : ℂ) - z)) z := by
    intro z hz
    have h1 : HasDerivAt (fun w : ℂ ↦ (M₀ : ℂ) ^ 2 * w) ((M₀ : ℂ) ^ 2) z := by
      simpa using (hasDerivAt_id z).const_mul ((M₀ : ℂ) ^ 2)
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 - w / (M₀ : ℂ)) (-(1 / (M₀ : ℂ))) z := by
      have hd : HasDerivAt (fun w : ℂ ↦ w / (M₀ : ℂ)) (1 / (M₀ : ℂ)) z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const (M₀ : ℂ)⁻¹
      convert (hasDerivAt_const z (1 : ℂ)).sub hd using 1
      ring
    have h3 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w / (M₀ : ℂ)))
        ((1 - z / (M₀ : ℂ))⁻¹ * -(1 / (M₀ : ℂ))) z := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_log (hslit z hz)).comp z h2
    have h4 : HasDerivAt (fun w : ℂ ↦ ((M₀ ^ 3 - M₀ : ℝ) : ℂ) * Complex.log (1 - w / (M₀ : ℂ)))
        (((M₀ ^ 3 - M₀ : ℝ) : ℂ) * ((1 - z / (M₀ : ℂ))⁻¹ * -(1 / (M₀ : ℂ)))) z :=
      h3.const_mul _
    have hden1 : 1 - z / (M₀ : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz)
    have hden2 : (M₀ : ℂ) - z ≠ 0 := by
      intro h0
      have : (M₀ : ℂ) = z := sub_eq_zero.mp h0
      have hnorm : ‖(M₀ : ℂ)‖ = ‖z‖ := congrArg norm this
      rw [Complex.norm_real, Real.norm_of_nonneg hM₀_pos.le] at hnorm
      rw [mem_ball, dist_zero_right] at hz
      linarith
    refine (h1.add h4).congr_deriv ?_
    push_cast
    field_simp [hM₀_ne, hden1, hden2]
    ring
  refine ⟨fun z hz ↦ (hderiv_eq z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_, ?_⟩
  · simp [extremalLogComponent]
  · rw [(hderiv_eq 0 (mem_ball_self zero_lt_one)).deriv]
    simp only [mul_zero, sub_zero, mul_one]
    exact div_self hM₀_ne
  · intro z hz
    rw [(hderiv_eq z hz).deriv]
    have hz_norm : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
    have hden : (M₀ : ℂ) - z ≠ 0 := by
      intro h0
      have : (M₀ : ℂ) = z := sub_eq_zero.mp h0
      have hnorm : ‖(M₀ : ℂ)‖ = ‖z‖ := congrArg norm this
      rw [Complex.norm_real, Real.norm_of_nonneg hM₀_pos.le] at hnorm
      linarith
    have hblaschke : ‖(1 - (M₀ : ℂ) * z) / ((M₀ : ℂ) - z)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hden),
        ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im]
      have hz_sq : z.re ^ 2 + z.im ^ 2 < 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        exact (sq_lt_one_iff_abs_lt_one _).mpr
          (by rw [abs_of_nonneg (norm_nonneg _)]; exact hz_norm)
      have hdiff_sq :
          ((M₀ - z.re) ^ 2 + (-z.im) ^ 2) - ((1 - M₀ * z.re) ^ 2 + (-(M₀ * z.im)) ^ 2) =
          (M₀ ^ 2 - 1) * (1 - (z.re ^ 2 + z.im ^ 2)) := by ring
      have : 0 < (M₀ ^ 2 - 1) * (1 - (z.re ^ 2 + z.im ^ 2)) := by
        have : 0 < M₀ ^ 2 - 1 := by nlinarith
        nlinarith
      linarith
    have heq : (M₀ : ℂ) * (1 - (M₀ : ℂ) * z) / ((M₀ : ℂ) - z) =
        (M₀ : ℂ) * ((1 - (M₀ : ℂ) * z) / ((M₀ : ℂ) - z)) := by ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM₀_pos.le]
    nlinarith
  · intro x _ hx1
    have hpos : 0 < 1 - x / M₀ := sub_pos.mpr ((div_lt_one hM₀_pos).mpr (hx1.trans_lt hM₀))
    dsimp [extremalLogComponent]
    have harg : (1 : ℂ) - (x : ℂ) / (M₀ : ℂ) = ((1 - x / M₀ : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_log hpos.le]
    push_cast
    ring

/-! ### Sharp Landau-type theorem for derivative-bounded poly-analytic maps -/

/-- Let `F(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k(z)` (`m ≥ 1`) be a poly-analytic function in the open
unit disk `ball 0 1` with holomorphic components `f_k`, normalized by `F_z(0) = 1`, `f_0(0) = 0`,
and `f_k(0) = f_k'(0) = ⋯ = f_k^{(p_k - 1)}(0) = 0` (`1 ≤ k ≤ m - 1`, `p_k ≥ 1`). If
`|f_0'(z)| < M_0` (`M_0 > 0`) and `|f_k^{(p_k)}(z)| ≤ M_k` (`M_k ≥ 0`) on `ball 0 1`, then
`M_0 > 1`, the equation
`M_0 (1 - M_0 r) / (M_0 - r) - ∑_{k=1}^{m-1} (k + p_k) M_k r^{k + p_k - 1} / p_k! = 0`
has a unique root `r_0 ∈ (0, 1)`, `F` is injective on `ball 0 r_0`, and `F '' ball 0 r_0` contains
the schlicht disk `ball 0 r_1` of positive radius
`r_1 = M_0^2 r_0 + (M_0^3 - M_0) log(1 - r_0 / M_0) - ∑_{k=1}^{m-1} M_k r_0^{p_k + k} / p_k!`. -/
theorem theorem_3_1_polyAnalytic_landau {m : ℕ} (hm : 1 ≤ m) {p : ℕ → ℕ}
    (hp : ∀ k ∈ Finset.Ico 1 m, 1 ≤ p k) {M : ℕ → ℝ} (hM0 : 0 < M 0)
    (hMk : ∀ k ∈ Finset.Ico 1 m, 0 ≤ M k) {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1))
    (hFz0 : TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1)
    (hf0_0 : f 0 0 = 0)
    (hfk_vanish : ∀ k ∈ Finset.Ico 1 m, ∀ j < p k, iteratedDeriv j (f k) 0 = 0)
    (hf0'_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f 0) z‖ < M 0)
    (hfk_bound : ∀ k ∈ Finset.Ico 1 m, ∀ z ∈ ball (0 : ℂ) 1, ‖iteratedDeriv (p k) (f k) z‖ ≤ M k) :
    1 < M 0 ∧
      (∃! r₀ : ℝ, r₀ ∈ Ioo (0 : ℝ) 1 ∧
        M 0 * ((1 - M 0 * r₀) / (M 0 - r₀)) -
          (∑ k ∈ Finset.Ico 1 m,
            ((k + p k : ℕ) : ℝ) * M k * (r₀ ^ (k + p k - 1) / ((p k).factorial : ℝ))) = 0) ∧
      (∀ r₀ ∈ Ioo (0 : ℝ) 1,
        M 0 * ((1 - M 0 * r₀) / (M 0 - r₀)) -
          (∑ k ∈ Finset.Ico 1 m,
            ((k + p k : ℕ) : ℝ) * M k * (r₀ ^ (k + p k - 1) / ((p k).factorial : ℝ))) = 0 →
        let r₁ : ℝ :=
          M 0 ^ 2 * r₀ + (M 0 ^ 3 - M 0) * Real.log (1 - r₀ / M 0) -
            (∑ k ∈ Finset.Ico 1 m, M k * (r₀ ^ (p k + k) / ((p k).factorial : ℝ)))
        0 < r₁ ∧ InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₀) ∧
          ball (0 : ℂ) r₁ ⊆ polyAnalyticFun m f '' ball (0 : ℂ) r₀ ∧
          Complex.IsSchlichtDisk (polyAnalyticFun m f) 0 r₁) := by
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hf0'_0 : deriv (f 0) 0 = 1 := by
    rw [← wirtingerDeriv_polyAnalyticFun_zero hm (fun k hk ↦
      (hf k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))), hFz0]
  have hM0_gt1 : 1 < M 0 := by
    have := hf0'_bound 0 (mem_ball_self zero_lt_one)
    rw [hf0'_0, norm_one] at this
    exact this
  let G : ℝ → ℝ := fun r ↦
    M 0 * ((1 - M 0 * r) / (M 0 - r)) -
      (∑ k ∈ Finset.Ico 1 m,
        ((k + p k : ℕ) : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ)))
  have hG_0 : G 0 = 1 := by
    dsimp [G]
    have hs : ∑ k ∈ Finset.Ico 1 m,
        ((k + p k : ℕ) : ℝ) * M k * ((0 : ℝ) ^ (k + p k - 1) / ((p k).factorial : ℝ)) = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hp1 : 1 ≤ p k := hp k hk
      have hne : k + p k - 1 ≠ 0 := by omega
      simp [zero_pow hne]
    rw [hs]
    have hM0_ne : M 0 ≠ 0 := hM0.ne'
    field_simp [hM0_ne]
    ring
  have hG_1 : G 1 < 0 := by
    dsimp [G]
    have hs_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 m,
        ((k + p k : ℕ) : ℝ) * M k * ((1 : ℝ) ^ (k + p k - 1) / ((p k).factorial : ℝ)) :=
      sum_nonneg fun k hk ↦ mul_nonneg (mul_nonneg (by positivity) (hMk k hk)) (by positivity)
    have h1 : M 0 * ((1 - M 0 * 1) / (M 0 - 1)) = -M 0 := by
      have hne : M 0 - 1 ≠ 0 := sub_ne_zero.mpr hM0_gt1.ne'
      field_simp [hne]
      ring
    rw [h1]
    linarith
  have hG_anti : StrictAntiOn G (Icc (0 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    dsimp [G]
    have hM0r₁ : 0 < M 0 - r₁ := by linarith [hr₁.2]
    have hM0r₂ : 0 < M 0 - r₂ := by linarith [hr₂.2]
    have hfirst_lt :
        M 0 * ((1 - M 0 * r₂) / (M 0 - r₂)) < M 0 * ((1 - M 0 * r₁) / (M 0 - r₁)) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hM0r₂ hM0r₁]
      have hid :
          M 0 * (1 - M 0 * r₂) * (M 0 - r₁) - M 0 * (1 - M 0 * r₁) * (M 0 - r₂) =
            -(M 0 * (M 0 ^ 2 - 1) * (r₂ - r₁)) := by ring
      have hM0_sq : 0 < M 0 ^ 2 - 1 := by nlinarith
      have : 0 < M 0 * (M 0 ^ 2 - 1) * (r₂ - r₁) := by positivity
      linarith
    have hsum_le :
        (∑ k ∈ Finset.Ico 1 m,
          ((k + p k : ℕ) : ℝ) * M k * (r₁ ^ (k + p k - 1) / ((p k).factorial : ℝ))) ≤
        (∑ k ∈ Finset.Ico 1 m,
          ((k + p k : ℕ) : ℝ) * M k * (r₂ ^ (k + p k - 1) / ((p k).factorial : ℝ))) :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.1 hr₁₂.le _) (by positivity))
        (mul_nonneg (by positivity) (hMk k hk))
    linarith
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) := by
    dsimp [G]
    have hs_cont : ContinuousOn
        (fun r : ℝ ↦ ∑ k ∈ Finset.Ico 1 m,
          ((k + p k : ℕ) : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ)))
        (Icc (0 : ℝ) 1) := by
      refine Finset.induction_on (Finset.Ico 1 m) ?_ ?_
      · simp [continuousOn_const]
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        have hterm_cont : Continuous fun r : ℝ ↦
            ((a + p a : ℕ) : ℝ) * M a * (r ^ (a + p a - 1) / ((p a).factorial : ℝ)) := by
          fun_prop
        exact hterm_cont.continuousOn.add ih
    refine ContinuousOn.sub ?_ hs_cont
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun r hr ↦ by linarith [hr.2])
    · fun_prop
    · fun_prop
  have hex_unique : ∃! r₀ : ℝ, r₀ ∈ Ioo (0 : ℝ) 1 ∧ G r₀ = 0 := by
    obtain ⟨r₀, hr₀_icc, hGr₀⟩ := intermediate_value_Icc' zero_le_one hG_cont
      ⟨hG_1.le, by rw [hG_0]; exact zero_le_one⟩
    have hr₀_ne0 : r₀ ≠ 0 := fun h0 ↦ by rw [h0, hG_0] at hGr₀; norm_num at hGr₀
    have hr₀_ne1 : r₀ ≠ 1 := fun h1 ↦ by rw [h1] at hGr₀; linarith
    have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hr₀_icc.1 hr₀_ne0.symm, lt_of_le_of_ne hr₀_icc.2 hr₀_ne1⟩
    refine ⟨r₀, ⟨hr₀_mem, hGr₀⟩, ?_⟩
    intro r' ⟨hr'_mem, hGr'⟩
    exact hG_anti.injOn (Ioo_subset_Icc_self hr'_mem) (Ioo_subset_Icc_self hr₀_mem)
      (hGr'.trans hGr₀.symm)
  have hmain : ∀ r₀ ∈ Ioo (0 : ℝ) 1, G r₀ = 0 →
      let r₁ : ℝ :=
        M 0 ^ 2 * r₀ + (M 0 ^ 3 - M 0) * Real.log (1 - r₀ / M 0) -
          (∑ k ∈ Finset.Ico 1 m, M k * (r₀ ^ (p k + k) / ((p k).factorial : ℝ)))
      0 < r₁ ∧ InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₀) ∧
        ball (0 : ℂ) r₁ ⊆ polyAnalyticFun m f '' ball (0 : ℂ) r₀ ∧
        Complex.IsSchlichtDisk (polyAnalyticFun m f) 0 r₁ := by
    intro r₀ hr₀ hGr₀ r₁
    set F : ℂ → ℂ := polyAnalyticFun m f
    have hfk_est : ∀ k ∈ Finset.Ico 1 m, ∀ z ∈ ball (0 : ℂ) 1,
        ‖f k z‖ ≤ M k * ‖z‖ ^ p k / ((p k).factorial : ℝ) ∧
          ‖deriv (f k) z‖ ≤ M k * ‖z‖ ^ (p k - 1) / (((p k - 1).factorial : ℝ)) := by
      intro k hk z hz
      have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      exact norm_le_and_deriv_le_of_vanish (hf k hkm) (hp k hk) (hfk_vanish k hk)
        (hfk_bound k hk) z hz
    have hr₁_pos : 0 < r₁ := by
      let G₂ : ℝ → ℝ := fun x ↦
        M 0 ^ 2 * x + (M 0 ^ 3 - M 0) * Real.log (1 - x / M 0) -
          (∑ k ∈ Finset.Ico 1 m, M k * (x ^ (p k + k) / ((p k).factorial : ℝ)))
      have hG₂_deriv : ∀ x ∈ Icc (0 : ℝ) r₀, HasDerivAt G₂ (G x) x := by
        intro x hx
        have hx_lt_M₀ : x < M 0 := hx.2.trans_lt (hr₀.2.trans hM0_gt1)
        have h1x_pos : 0 < 1 - x / M 0 := sub_pos.mpr ((div_lt_one hM0).mpr hx_lt_M₀)
        have h1 : HasDerivAt (fun t : ℝ ↦ M 0 ^ 2 * t) (M 0 ^ 2) x := by
          simpa using (hasDerivAt_id x).const_mul (M 0 ^ 2)
        have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t / M 0) (-(1 / M 0)) x := by
          have hd : HasDerivAt (fun t : ℝ ↦ t / M 0) (1 / M 0) x := by
            simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (M 0)⁻¹
          convert (hasDerivAt_const x (1 : ℝ)).sub hd using 1
          ring
        have h3 : HasDerivAt (fun t : ℝ ↦ (M 0 ^ 3 - M 0) * Real.log (1 - t / M 0))
            ((M 0 ^ 3 - M 0) * ((-(1 / M 0)) / (1 - x / M 0))) x :=
          (h2.log h1x_pos.ne').const_mul _
        have hsum_d : HasDerivAt
            (fun t : ℝ ↦ ∑ k ∈ Finset.Ico 1 m, M k * (t ^ (p k + k) / ((p k).factorial : ℝ)))
            (∑ k ∈ Finset.Ico 1 m,
              ((k + p k : ℕ) : ℝ) * M k * (x ^ (k + p k - 1) / ((p k).factorial : ℝ))) x := by
          have hterm : ∀ k ∈ Finset.Ico 1 m,
              HasDerivAt (fun t : ℝ ↦ M k * (t ^ (p k + k) / ((p k).factorial : ℝ)))
                (((k + p k : ℕ) : ℝ) * M k * (x ^ (k + p k - 1) / ((p k).factorial : ℝ))) x := by
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hp1 : 1 ≤ p k := hp k hk
            have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (p k + k))
                (((p k + k : ℕ) : ℝ) * x ^ (p k + k - 1)) x := by
              simpa using hasDerivAt_pow (p k + k) x
            convert (hpow.div_const ((p k).factorial : ℝ)).const_mul (M k) using 1
            have hexp : p k + k - 1 = k + p k - 1 := by omega
            rw [hexp]
            push_cast
            ring
          convert HasDerivAt.sum hterm using 1
          ext t
          simp [Finset.sum_apply]
        convert (h1.add h3).sub hsum_d using 1
        dsimp [G]
        congr 1
        have hM0_ne : M 0 ≠ 0 := hM0.ne'
        have hM0x_ne : M 0 - x ≠ 0 := sub_ne_zero.mpr hx_lt_M₀.ne'
        field_simp [hM0_ne, hM0x_ne, h1x_pos.ne']
        ring
      have hG₂_cont : ContinuousOn G₂ (Icc (0 : ℝ) r₀) := fun x hx ↦
        (hG₂_deriv x hx).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope G₂ G hr₀.1 hG₂_cont
        (fun x hx ↦ hG₂_deriv x (Ioo_subset_Icc_self hx))
      have hG₂_0 : G₂ 0 = 0 := by
        dsimp [G₂]
        have hs : ∑ k ∈ Finset.Ico 1 m,
            M k * ((0 : ℝ) ^ (p k + k) / ((p k).factorial : ℝ)) = 0 := by
          refine sum_eq_zero fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          simp [zero_pow (by omega : p k + k ≠ 0)]
        rw [hs]
        simp
      have hGξ_pos : 0 < G ξ := by
        rw [← hGr₀]
        exact hG_anti ⟨hξ_mem.1.le, hξ_mem.2.le.trans hr₀.2.le⟩ (Ioo_subset_Icc_self hr₀) hξ_mem.2
      have hdiff_pos : 0 < G₂ r₀ - G₂ 0 := by
        rw [sub_zero] at hξ_eq
        have h1 := (div_eq_iff hr₀.1.ne').mp hξ_eq.symm
        nlinarith [hr₀.1]
      dsimp [r₁, G₂] at hdiff_pos ⊢
      linarith [hG₂_0]
    have hinj : InjOn F (ball (0 : ℂ) r₀) := by
      intro z₁ hz₁ z₂ hz₂ hFeq
      by_contra hne
      rw [mem_ball, dist_zero_right] at hz₁ hz₂
      set r : ℝ := (max ‖z₁‖ ‖z₂‖ + r₀) / 2
      have hr_pos : 0 < r := by
        dsimp [r]; linarith [hr₀.1, le_trans (norm_nonneg z₁) (le_max_left ‖z₁‖ ‖z₂‖)]
      have hr_lt_r₀ : r < r₀ := by
        dsimp [r]; linarith [max_lt hz₁ hz₂]
      have hr_lt1 : r < 1 := hr_lt_r₀.trans hr₀.2
      have hz₁_ball : z₁ ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right]
        dsimp [r]; linarith [le_max_left ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
      have hz₂_ball : z₂ ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right]
        dsimp [r]; linarith [le_max_right ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
      have hGr_pos : 0 < G r := by
        rw [← hGr₀]
        exact hG_anti ⟨hr_pos.le, hr_lt1.le⟩ (Ioo_subset_Icc_self hr₀) hr_lt_r₀
      let R : ℂ → ℂ := polyAnalyticFun m (fun k ↦ if k = 0 then fun _ ↦ 0 else f k)
      have hR_diff : ∀ k ∈ Finset.range m,
          DifferentiableOn ℂ (if k = 0 then fun _ : ℂ ↦ (0 : ℂ) else f k) (ball (0 : ℂ) 1) := by
        intro k hk
        split_ifs
        · exact differentiableOn_const 0
        · exact hf k hk
      have hR_c1 : ContDiffOn ℝ 1 R (ball (0 : ℂ) r) :=
        (contDiffOn_polyAnalyticFun isOpen_ball hR_diff).mono (ball_subset_ball hr_lt1.le)
      have hR_wirt_bound : ∀ z ∈ ball (0 : ℂ) r,
          ‖TauCeti.wirtingerDeriv R z 1‖ + ‖TauCeti.conjWirtingerDeriv R z 1‖ ≤
            ∑ k ∈ Finset.Ico 1 m,
              ((k + p k : ℕ) : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ)) := by
        intro z hz
        rw [mem_ball, dist_zero_right] at hz
        have hz1 : z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball, dist_zero_right]; exact hz.trans hr_lt1
        have hRw : ∀ k ∈ Finset.range m,
            DifferentiableAt ℂ (if k = 0 then fun _ : ℂ ↦ (0 : ℂ) else f k) z := fun k hk ↦
          (hR_diff k hk).differentiableAt (isOpen_ball.mem_nhds hz1)
        have hRz_le :
            ‖TauCeti.wirtingerDeriv R z 1‖ ≤
              ∑ k ∈ Finset.Ico 1 m,
                ((p k : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ))) := by
          dsimp [R]
          rw [wirtingerDeriv_polyAnalyticFun hRw, Finset.range_eq_Ico,
            Finset.sum_eq_sum_Ico_succ_bot hm]
          simp only [↓reduceIte, deriv_const, mul_zero, zero_add]
          refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
          have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
          have hp1 : 1 ≤ p k := hp k hk
          simp only [hk_ne, ↓reduceIte]
          have hd := (hfk_est k hk z hz1).2
          rw [norm_mul, norm_pow, Complex.norm_conj]
          have hpow_le : ‖z‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) hz.le _
          have hd_le : ‖deriv (f k) z‖ ≤
              M k * r ^ (p k - 1) / (((p k - 1).factorial : ℝ)) :=
            hd.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (hMk k hk))
              (by positivity))
          calc
            ‖z‖ ^ k * ‖deriv (f k) z‖
              ≤ r ^ k * (M k * r ^ (p k - 1) / (((p k - 1).factorial : ℝ))) :=
                mul_le_mul hpow_le hd_le (norm_nonneg _) (by positivity)
            _ = (p k : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ)) := by
                have hfac : ((p k).factorial : ℝ) =
                    (p k : ℝ) * (((p k - 1).factorial : ℝ)) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hp1, Nat.factorial_succ, Nat.cast_mul]
                  rw [Nat.sub_add_cancel hp1]
                have hp_ne : (p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hfac_ne : (((p k - 1).factorial : ℝ)) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                have hexp : r ^ k * r ^ (p k - 1) = r ^ (k + p k - 1) := by
                  rw [← pow_add]; congr 1; omega
                rw [hfac, ← hexp]
                field_simp [hp_ne, hfac_ne]
        have hRzb_le :
            ‖TauCeti.conjWirtingerDeriv R z 1‖ ≤
              ∑ k ∈ Finset.Ico 1 m,
                (k : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ)) := by
          dsimp [R]
          rw [conjWirtingerDeriv_polyAnalyticFun hRw]
          refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
          have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
          simp only [hk_ne, ↓reduceIte]
          have hf_le : ‖f k z‖ ≤ M k * r ^ p k / ((p k).factorial : ℝ) :=
            (hfk_est k hk z hz1).1.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (hMk k hk))
              (by positivity))
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_conj]
          have hpow_le : ‖z‖ ^ (k - 1) ≤ r ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg _) hz.le _
          calc
            (k : ℝ) * ‖z‖ ^ (k - 1) * ‖f k z‖
              ≤ (k : ℝ) * r ^ (k - 1) * (M k * r ^ p k / ((p k).factorial : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg k)) hf_le
                  (norm_nonneg _) (by positivity)
            _ = (k : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ)) := by
                have hexp : r ^ (k - 1) * r ^ p k = r ^ (k + p k - 1) := by
                  rw [← pow_add]; congr 1; omega
                rw [← hexp]
                ring
        have hsum_split :
            ∑ k ∈ Finset.Ico 1 m,
              ((k + p k : ℕ) : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ)) =
            (∑ k ∈ Finset.Ico 1 m,
              (p k : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ))) +
              (∑ k ∈ Finset.Ico 1 m,
                (k : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ))) := by
          rw [← Finset.sum_add_distrib]
          refine sum_congr rfl fun k _ ↦ ?_
          push_cast; ring
        linarith
      have hR_lip :
          ‖R z₂ - R z₁‖ ≤
            (∑ k ∈ Finset.Ico 1 m,
              ((k + p k : ℕ) : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ))) *
              ‖z₂ - z₁‖ := by
        rw [sub_eq_intervalIntegral_wirtinger hR_c1 hz₁_ball hz₂_ball]
        set K : ℝ := ∑ k ∈ Finset.Ico 1 m,
          ((k + p k : ℕ) : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ))
        have hcont_seg : ContinuousOn
            (fun t : ℝ ↦
              (z₂ - z₁) * TauCeti.wirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
                conj (z₂ - z₁) * TauCeti.conjWirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1)
            (Set.uIcc (0 : ℝ) 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          have hfderiv_cont : ContinuousOn (fun w : ℂ ↦ fderiv ℝ R w) (ball (0 : ℂ) r) :=
            hR_c1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
          have hγ_cont : Continuous fun s : ℝ ↦ z₁ + (s : ℂ) * (z₂ - z₁) := by fun_prop
          have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, z₁ + (s : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) r := by
            intro s hs
            have hconv := (convex_ball (0 : ℂ) r) hz₁_ball hz₂_ball
              (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
            convert hconv using 1
            simp only [Complex.real_smul]; push_cast; ring
          have hc := hfderiv_cont.comp hγ_cont.continuousOn hγ_mem
          have h1 : ContinuousOn
              (fun s : ℝ ↦ TauCeti.wirtingerDeriv R (z₁ + (s : ℂ) * (z₂ - z₁)) 1) (Icc 0 1) := by
            simp only [TauCeti.wirtingerDeriv_apply]
            exact ((hc.clm_apply continuousOn_const).sub
              ((hc.clm_apply continuousOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹
          have h2 : ContinuousOn
              (fun s : ℝ ↦ TauCeti.conjWirtingerDeriv R (z₁ + (s : ℂ) * (z₂ - z₁)) 1)
              (Icc 0 1) := by
            simp only [TauCeti.conjWirtingerDeriv_apply]
            exact ((hc.clm_apply continuousOn_const).add
              ((hc.clm_apply continuousOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹
          exact (continuousOn_const.mul h1).add (continuousOn_const.mul h2)
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
        have hconst_int :
            IntervalIntegrable (fun _ : ℝ ↦ K * ‖z₂ - z₁‖) MeasureTheory.volume 0 1 :=
          intervalIntegrable_const
        calc
          ∫ t in (0 : ℝ)..1,
              ‖(z₂ - z₁) * TauCeti.wirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
                conj (z₂ - z₁) * TauCeti.conjWirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1‖
            ≤ ∫ _ in (0 : ℝ)..1, K * ‖z₂ - z₁‖ := by
              refine intervalIntegral.integral_mono_on zero_le_one hcont_seg.norm.intervalIntegrable
                hconst_int fun t ht ↦ ?_
              have hmem : z₁ + (t : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) r := by
                have hconv := (convex_ball (0 : ℂ) r) hz₁_ball hz₂_ball
                  (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
                convert hconv using 1
                simp only [Complex.real_smul]; push_cast; ring
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, Complex.norm_conj]
              have hsum := hR_wirt_bound _ hmem
              nlinarith [norm_nonneg (z₂ - z₁),
                norm_nonneg (TauCeti.wirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1),
                norm_nonneg (TauCeti.conjWirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1)]
          _ = K * ‖z₂ - z₁‖ := by simp
      have hf0_low := lem_schwarz_pick_deriv_lower_bound (hf 0 h0_mem) hf0'_0 hM0_gt1 hf0'_bound
        ⟨hr_pos, hr_lt1⟩ hz₁_ball hz₂_ball
      have hF_split : ∀ w : ℂ, F w = f 0 w + R w := by
        intro w
        dsimp [F, R]
        rw [polyAnalyticFun_def, polyAnalyticFun_def, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot hm, Finset.sum_eq_sum_Ico_succ_bot hm]
        simp only [pow_zero, one_mul, ↓reduceIte, zero_add]
        congr 1
        refine sum_congr rfl fun k hk ↦ ?_
        have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
        simp [hk_ne]
      have htri : ‖f 0 z₂ - f 0 z₁‖ ≤ ‖F z₂ - F z₁‖ + ‖R z₂ - R z₁‖ := by
        have := norm_add_le (F z₂ - F z₁) (-(R z₂ - R z₁))
        rw [norm_neg] at this
        convert this using 2
        rw [hF_split z₂, hF_split z₁]; ring
      have hnorm_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hprod_pos : 0 < G r * ‖z₂ - z₁‖ := mul_pos hGr_pos hnorm_pos
      have hG_mul : G r * ‖z₂ - z₁‖ =
          M 0 * ((1 - M 0 * r) / (M 0 - r)) * ‖z₂ - z₁‖ -
            (∑ k ∈ Finset.Ico 1 m,
              ((k + p k : ℕ) : ℝ) * M k * (r ^ (k + p k - 1) / ((p k).factorial : ℝ))) *
              ‖z₂ - z₁‖ := by
        dsimp [G]; ring
      rw [hFeq, sub_self, norm_zero] at htri
      linarith
    have hF_cont : ContinuousOn F (closedBall (0 : ℂ) r₀) :=
      ((contDiffOn_polyAnalyticFun isOpen_ball hf).continuousOn).mono
        (closedBall_subset_ball hr₀.2)
    have hF0 : F 0 = 0 := (polyAnalyticFun_zero hm f).trans hf0_0
    have hbnd : ∀ z ∈ sphere (0 : ℂ) r₀, r₁ ≤ ‖F z‖ := by
      intro z hz
      have hz_norm : ‖z‖ = r₀ := mem_sphere_zero_iff_norm.mp hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right, hz_norm]; exact hr₀.2
      have hf0_low : M 0 ^ 2 * r₀ + (M 0 ^ 3 - M 0) * Real.log (1 - r₀ / M 0) ≤ ‖f 0 z‖ :=
        lem_schwarz_pick_radial_lower_bound (hf 0 h0_mem) hf0_0 hf0'_0 hM0_gt1 hf0'_bound
          hr₀ hz
      have htail_up :
          ‖∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z‖ ≤
            ∑ k ∈ Finset.Ico 1 m, M k * (r₀ ^ (p k + k) / ((p k).factorial : ℝ)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        rw [norm_mul, norm_pow, Complex.norm_conj, hz_norm]
        have hf_le : ‖f k z‖ ≤ M k * r₀ ^ p k / ((p k).factorial : ℝ) := by
          simpa [hz_norm] using (hfk_est k hk z hz1).1
        calc
          r₀ ^ k * ‖f k z‖ ≤ r₀ ^ k * (M k * r₀ ^ p k / ((p k).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hf_le (pow_nonneg hr₀.1.le k)
          _ = M k * (r₀ ^ (p k + k) / ((p k).factorial : ℝ)) := by
              rw [pow_add]; ring
      have hF_split : F z = f 0 z + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z := by
        dsimp [F]
        rw [polyAnalyticFun_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
        simp only [pow_zero, one_mul]
      have htri : ‖f 0 z‖ ≤ ‖F z‖ + ‖∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z‖ := by
        have := norm_add_le (F z) (-∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z)
        rw [norm_neg] at this
        convert this using 2
        rw [hF_split]; ring
      dsimp [r₁]
      linarith
    have hcontain : ball (0 : ℂ) r₁ ⊆ F '' ball (0 : ℂ) r₀ :=
      ball_subset_image_ball_of_injOn hr₀.1 hF_cont hinj hF0 hbnd
    have hschlicht : Complex.IsSchlichtDisk F 0 r₁ := by
      simpa only [hF0, sub_zero] using
        Complex.isSchlichtDisk_of_continuousOn_of_injOn_subdisc hr₀.1 hr₀.2.le hr₁_pos
          hF_cont hinj (fun z hz ↦ by simpa only [hF0, sub_zero] using hbnd z hz)
    exact ⟨hr₁_pos, hinj, hcontain, hschlicht⟩
  exact ⟨hM0_gt1, hex_unique, hmain⟩

/-! ### Sharpness of the derivative-bounded Landau radii -/

/-- Sharpness of the univalence radius `r_0` and schlicht-disk radius `r_1` for derivative-bounded
poly-analytic functions: for any `m ≥ 1`, `M_0 > 1`, `M_k ≥ 0`, and `p_k ≥ 1`, the poly-analytic
function
`G_1(z) = M_0^2 z + (M_0^3 - M_0) log(1 - z / M_0) - ∑_{k=1}^{m-1} M_k \bar{z}^k z^{p_k} / p_k!`
has holomorphic components on `ball 0 1` satisfying `G_{1,z}(0) = 1`, `f_0(0) = 0`,
`f_k^{(j)}(0) = 0` (`j < p_k`), `|f_0'(z)| < M_0`, and `|f_k^{(p_k)}(z)| ≤ M_k`, yet fails to be
injective on `ball 0 r` for every `r ∈ (r_0, 1]`, and its image `G_1 '' ball 0 r_0` contains no
strictly larger disk `ball 0 R` (`R > r_1`). -/
theorem theorem_3_1_polyAnalytic_landau_sharp {m : ℕ} (hm : 1 ≤ m) {p : ℕ → ℕ}
    (hp : ∀ k ∈ Finset.Ico 1 m, 1 ≤ p k) {M : ℕ → ℝ} (hM0 : 1 < M 0)
    (hMk : ∀ k ∈ Finset.Ico 1 m, 0 ≤ M k) :
    let f : ℕ → ℂ → ℂ := fun k z ↦
      if k = 0 then extremalLogComponent (M 0) z
      else -((M k : ℂ) * (z ^ p k / ((p k).factorial : ℂ)))
    (∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1)) ∧
      TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1 ∧
      f 0 0 = 0 ∧
      (∀ k ∈ Finset.Ico 1 m, ∀ j < p k, iteratedDeriv j (f k) 0 = 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f 0) z‖ < M 0) ∧
      (∀ k ∈ Finset.Ico 1 m, ∀ z ∈ ball (0 : ℂ) 1, ‖iteratedDeriv (p k) (f k) z‖ ≤ M k) ∧
      (∀ r₀ ∈ Ioo (0 : ℝ) 1,
        M 0 * ((1 - M 0 * r₀) / (M 0 - r₀)) -
          (∑ k ∈ Finset.Ico 1 m,
            ((k + p k : ℕ) : ℝ) * M k * (r₀ ^ (k + p k - 1) / ((p k).factorial : ℝ))) = 0 →
        let r₁ : ℝ :=
          M 0 ^ 2 * r₀ + (M 0 ^ 3 - M 0) * Real.log (1 - r₀ / M 0) -
            (∑ k ∈ Finset.Ico 1 m, M k * (r₀ ^ (p k + k) / ((p k).factorial : ℝ)))
        (∀ r ∈ Ioc r₀ 1, ¬ InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r)) ∧
          (∀ R : ℝ, r₁ < R → ¬ (ball (0 : ℂ) R ⊆ polyAnalyticFun m f '' ball (0 : ℂ) r₀))) := by
  intro f
  obtain ⟨hdiff0, hf0_0, hf0'_0, hf0'_bound, hf0_real⟩ := extremalLogComponent_properties hM0
  have hM0_pos : 0 < M 0 := zero_lt_one.trans hM0
  have hf_diff : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1) := by
    intro k _
    dsimp [f]
    split_ifs with hk0
    · exact hdiff0
    · fun_prop
  have hf0_eq : f 0 = extremalLogComponent (M 0) := by ext z; simp [f]
  have hFz0 : TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1 := by
    rw [wirtingerDeriv_polyAnalyticFun_zero hm (fun k hk ↦
      (hf_diff k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))),
      hf0_eq, hf0'_0]
  have hfk_iter : ∀ k ∈ Finset.Ico 1 m, ∀ j : ℕ,
      iteratedDeriv j (fun z : ℂ ↦ -((M k : ℂ) * (z ^ p k / ((p k).factorial : ℂ)))) 0 =
        if j = p k then -(M k : ℂ) else 0 := by
    intro k hk j
    have hfac_ne : ((p k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfun : (fun z : ℂ ↦ -((M k : ℂ) * (z ^ p k / ((p k).factorial : ℂ)))) =
        fun z : ℂ ↦ (-((M k : ℂ) / ((p k).factorial : ℂ))) • z ^ p k := by
      ext z; simp [smul_eq_mul, div_eq_mul_inv]; ring
    rw [hfun, iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_pow_zero]
    split_ifs with hjp
    · simp only [smul_eq_mul]
      field_simp [hfac_ne]
    · simp
  have hfk_vanish : ∀ k ∈ Finset.Ico 1 m, ∀ j < p k, iteratedDeriv j (f k) 0 = 0 := by
    intro k hk j hj
    have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    have hfk_eq : f k = fun z : ℂ ↦ -((M k : ℂ) * (z ^ p k / ((p k).factorial : ℂ))) := by
      ext z; simp [f, hk_ne]
    rw [hfk_eq, hfk_iter k hk j]
    simp [show j ≠ p k by omega]
  have hfk_bound : ∀ k ∈ Finset.Ico 1 m, ∀ z ∈ ball (0 : ℂ) 1,
      ‖iteratedDeriv (p k) (f k) z‖ ≤ M k := by
    intro k hk z _
    have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    have hfk_eq : f k = fun w : ℂ ↦ -((M k : ℂ) * (w ^ p k / ((p k).factorial : ℂ))) := by
      ext w; simp [f, hk_ne]
    have hfun : (fun w : ℂ ↦ -((M k : ℂ) * (w ^ p k / ((p k).factorial : ℂ)))) =
        fun w : ℂ ↦ (-((M k : ℂ) / ((p k).factorial : ℂ))) • w ^ p k := by
      ext w; simp [smul_eq_mul, div_eq_mul_inv]; ring
    rw [hfk_eq, hfun, iteratedDeriv_fun_const_smul_field, iteratedDeriv_pow,
      Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    simp only [smul_eq_mul, norm_mul, norm_neg, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hMk k hk), Complex.norm_natCast]
    have hfac_pos : (0 : ℝ) < ((p k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_mul_cancel₀ _ hfac_pos.ne']
  refine ⟨hf_diff, hFz0, by rw [hf0_eq]; exact hf0_0, hfk_vanish,
    by rw [hf0_eq]; exact hf0'_bound, hfk_bound, ?_⟩
  intro r₀ hr₀ hGr₀ r₁
  let G : ℝ → ℝ := fun x ↦
    M 0 * ((1 - M 0 * x) / (M 0 - x)) -
      (∑ k ∈ Finset.Ico 1 m,
        ((k + p k : ℕ) : ℝ) * M k * (x ^ (k + p k - 1) / ((p k).factorial : ℝ)))
  let G₂ : ℝ → ℝ := fun x ↦
    M 0 ^ 2 * x + (M 0 ^ 3 - M 0) * Real.log (1 - x / M 0) -
      (∑ k ∈ Finset.Ico 1 m, M k * (x ^ (p k + k) / ((p k).factorial : ℝ)))
  have hG_anti : StrictAntiOn G (Icc (0 : ℝ) 1) := by
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    dsimp [G]
    have hM0x₁ : 0 < M 0 - x₁ := by linarith [hx₁.2]
    have hM0x₂ : 0 < M 0 - x₂ := by linarith [hx₂.2]
    have hfirst_lt :
        M 0 * ((1 - M 0 * x₂) / (M 0 - x₂)) < M 0 * ((1 - M 0 * x₁) / (M 0 - x₁)) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hM0x₂ hM0x₁]
      have hid :
          M 0 * (1 - M 0 * x₂) * (M 0 - x₁) - M 0 * (1 - M 0 * x₁) * (M 0 - x₂) =
            -(M 0 * (M 0 ^ 2 - 1) * (x₂ - x₁)) := by ring
      have hM0_sq : 0 < M 0 ^ 2 - 1 := by nlinarith
      have : 0 < M 0 * (M 0 ^ 2 - 1) * (x₂ - x₁) := by positivity
      linarith
    have hsum_le :
        (∑ k ∈ Finset.Ico 1 m,
          ((k + p k : ℕ) : ℝ) * M k * (x₁ ^ (k + p k - 1) / ((p k).factorial : ℝ))) ≤
        (∑ k ∈ Finset.Ico 1 m,
          ((k + p k : ℕ) : ℝ) * M k * (x₂ ^ (k + p k - 1) / ((p k).factorial : ℝ))) :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx₁.1 hx₁₂.le _) (by positivity))
        (mul_nonneg (by positivity) (hMk k hk))
    linarith
  have hG₂_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt G₂ (G x) x := by
    intro x hx
    have hx_lt_M₀ : x < M 0 := hx.2.trans_lt hM0
    have h1x_pos : 0 < 1 - x / M 0 := sub_pos.mpr ((div_lt_one hM0_pos).mpr hx_lt_M₀)
    have h1 : HasDerivAt (fun t : ℝ ↦ M 0 ^ 2 * t) (M 0 ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (M 0 ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t / M 0) (-(1 / M 0)) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ t / M 0) (1 / M 0) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (M 0)⁻¹
      convert (hasDerivAt_const x (1 : ℝ)).sub hd using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ (M 0 ^ 3 - M 0) * Real.log (1 - t / M 0))
        ((M 0 ^ 3 - M 0) * ((-(1 / M 0)) / (1 - x / M 0))) x :=
      (h2.log h1x_pos.ne').const_mul _
    have hsum_d : HasDerivAt
        (fun t : ℝ ↦ ∑ k ∈ Finset.Ico 1 m, M k * (t ^ (p k + k) / ((p k).factorial : ℝ)))
        (∑ k ∈ Finset.Ico 1 m,
          ((k + p k : ℕ) : ℝ) * M k * (x ^ (k + p k - 1) / ((p k).factorial : ℝ))) x := by
      have hterm : ∀ k ∈ Finset.Ico 1 m,
          HasDerivAt (fun t : ℝ ↦ M k * (t ^ (p k + k) / ((p k).factorial : ℝ)))
            (((k + p k : ℕ) : ℝ) * M k * (x ^ (k + p k - 1) / ((p k).factorial : ℝ))) x := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hp1 : 1 ≤ p k := hp k hk
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (p k + k))
            (((p k + k : ℕ) : ℝ) * x ^ (p k + k - 1)) x := by
          simpa using hasDerivAt_pow (p k + k) x
        convert (hpow.div_const ((p k).factorial : ℝ)).const_mul (M k) using 1
        have hexp : p k + k - 1 = k + p k - 1 := by omega
        rw [hexp]; push_cast; ring
      convert HasDerivAt.sum hterm using 1
      ext t
      simp [Finset.sum_apply]
    convert (h1.add h3).sub hsum_d using 1
    dsimp [G]
    congr 1
    have hM0x_ne : M 0 - x ≠ 0 := sub_ne_zero.mpr hx_lt_M₀.ne'
    field_simp [hM0_pos.ne', hM0x_ne, h1x_pos.ne']
    ring
  have hG₂_cont : ContinuousOn G₂ (Icc (0 : ℝ) 1) := fun x hx ↦
    (hG₂_deriv x hx).continuousAt.continuousWithinAt
  have hG₂_0 : G₂ 0 = 0 := by
    dsimp [G₂]
    have hs : ∑ k ∈ Finset.Ico 1 m, M k * ((0 : ℝ) ^ (p k + k) / ((p k).factorial : ℝ)) = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      simp [zero_pow (by omega : p k + k ≠ 0)]
    rw [hs]; simp
  have hG₂_r₀ : G₂ r₀ = r₁ := rfl
  have hG₂_strictMono : StrictMonoOn G₂ (Icc (0 : ℝ) r₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
      (hG₂_cont.mono (Icc_subset_Icc_right hr₀.2.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hG₂_deriv x (Icc_subset_Icc_right hr₀.2.le (Ioo_subset_Icc_self hx))).deriv, ← hGr₀]
    exact hG_anti ⟨hx.1.le, hx.2.le.trans hr₀.2.le⟩ (Ioo_subset_Icc_self hr₀) hx.2
  have hG₂_strictAnti : StrictAntiOn G₂ (Icc r₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₀ 1)
      (hG₂_cont.mono (Icc_subset_Icc_left hr₀.1.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hG₂_deriv x (Icc_subset_Icc_left hr₀.1.le (Ioo_subset_Icc_self hx))).deriv, ← hGr₀]
    exact hG_anti (Ioo_subset_Icc_self hr₀) ⟨hr₀.1.le.trans hx.1.le, hx.2.le⟩ hx.1
  have hF_real : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → polyAnalyticFun m f (x : ℂ) = ((G₂ x : ℝ) : ℂ) := by
    intro x hx0 hx1
    rw [polyAnalyticFun_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
    simp only [pow_zero, one_mul, hf0_eq, hf0_real x hx0 hx1, Complex.conj_ofReal]
    have hsum_cast :
        ∑ k ∈ Finset.Ico 1 m, ((x : ℂ) ^ k * f k (x : ℂ)) =
          -((∑ k ∈ Finset.Ico 1 m, M k * (x ^ (p k + k) / ((p k).factorial : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp only [f, hk_ne, ↓reduceIte]
      push_cast
      rw [pow_add]
      ring
    rw [hsum_cast]
    dsimp [G₂]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · intro r hr hinj
    set x₁ : ℝ := (r₀ + r) / 2
    have hx₁_gt_r₀ : r₀ < x₁ := by dsimp [x₁]; linarith [hr.1]
    have hx₁_lt_r : x₁ < r := by dsimp [x₁]; linarith [hr.1]
    have hx₁_lt1 : x₁ < 1 := hx₁_lt_r.trans_le hr.2
    have hG₂_x₁_lt : G₂ x₁ < G₂ r₀ :=
      hG₂_strictAnti ⟨le_rfl, hr₀.2.le⟩ ⟨hx₁_gt_r₀.le, hx₁_lt1.le⟩ hx₁_gt_r₀
    have hr₁_pos : 0 < G₂ r₀ := by
      rw [← hG₂_0]
      exact hG₂_strictMono ⟨le_rfl, hr₀.1.le⟩ ⟨hr₀.1.le, le_rfl⟩ hr₀.1
    by_cases hsign : 0 ≤ G₂ x₁
    · obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc hr₀.1.le
        (hG₂_cont.mono (Icc_subset_Icc_right hr₀.2.le))
        ⟨by rw [hG₂_0]; exact hsign, hG₂_x₁_lt.le⟩
      have hx₂_ne_r₀ : x₂ ≠ r₀ := fun h ↦ by rw [h] at hx₂_eq; linarith
      have hx₂_lt_r : x₂ < r := lt_of_le_of_ne hx₂_mem.2 hx₂_ne_r₀ |>.trans hr.1
      have hz₁_mem : (x₁ : ℂ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₀.1])]
        exact hx₁_lt_r
      have hz₂_mem : (x₂ : ℂ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx₂_mem.1]
        exact hx₂_lt_r
      have hFeq : polyAnalyticFun m f (x₂ : ℂ) = polyAnalyticFun m f (x₁ : ℂ) := by
        rw [hF_real x₂ hx₂_mem.1 (hx₂_mem.2.trans hr₀.2.le),
          hF_real x₁ (by linarith [hr₀.1]) hx₁_lt1.le, hx₂_eq]
      have hxeq := Complex.ofReal_injective (hinj hz₂_mem hz₁_mem hFeq)
      linarith [hx₂_mem.2]
    · push Not at hsign
      obtain ⟨x₁', hx₁'_mem, hx₁'_eq⟩ := intermediate_value_Icc' hx₁_gt_r₀.le
        (hG₂_cont.mono (Icc_subset_Icc (hr₀.1.le) hx₁_lt1.le))
        ⟨hsign.le, hr₁_pos.le⟩
      have hx₁'_lt_r : x₁' < r := hx₁'_mem.2.trans_lt hx₁_lt_r
      have hz₀_mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self (hr₀.1.trans hr.1)
      have hz₁'_mem : (x₁' : ℂ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (hr₀.1.le.trans hx₁'_mem.1)]
        exact hx₁'_lt_r
      have hFeq : polyAnalyticFun m f (0 : ℂ) = polyAnalyticFun m f (x₁' : ℂ) := by
        have h0_cast : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
        rw [← h0_cast, hF_real 0 le_rfl zero_le_one,
          hF_real x₁' (hr₀.1.le.trans hx₁'_mem.1) (hx₁'_mem.2.trans hx₁_lt1.le), hG₂_0, hx₁'_eq]
      have hxeq := Complex.ofReal_injective (hinj hz₀_mem hz₁'_mem hFeq)
      linarith [hr₀.1, hx₁'_mem.1]
  · intro R hR hsub
    have hr₁_pos : 0 < r₁ := by
      rw [← hG₂_r₀, ← hG₂_0]
      exact hG₂_strictMono ⟨le_rfl, hr₀.1.le⟩ ⟨hr₀.1.le, le_rfl⟩ hr₀.1
    have hinj : InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₀) := by
      obtain ⟨_, _, hres⟩ := theorem_3_1_polyAnalytic_landau hm hp hM0_pos hMk hf_diff hFz0
        hf0_0 hfk_vanish (by rw [hf0_eq]; exact hf0'_bound) hfk_bound
      exact (hres r₀ hr₀ hGr₀).2.1
    have hcont : ContinuousOn (polyAnalyticFun m f) (ball (0 : ℂ) r₀) :=
      (contDiffOn_polyAnalyticFun isOpen_ball hf_diff).continuousOn.mono
        (ball_subset_ball hr₀.2.le)
    have hr₁_mem_R : ((r₁ : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
      exact hR
    obtain ⟨z₀, hz₀_mem, hFz₀⟩ := hsub hr₁_mem_R
    rw [mem_ball, dist_zero_right] at hz₀_mem
    set ε : ℝ := (r₀ - ‖z₀‖) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hball_sub : ball z₀ ε ⊆ ball (0 : ℂ) r₀ := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball, dist_zero_right]
      have htri : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_le_insert' w z₀
      dsimp [ε] at hw
      linarith
    have hopen : IsOpen (polyAnalyticFun m f '' ball z₀ ε) :=
      (isOpen_ball (x := z₀) (ε := ε)).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
        (hcont.mono hball_sub) (hinj.mono hball_sub) rfl
    have hr₁_img : ((r₁ : ℝ) : ℂ) ∈ polyAnalyticFun m f '' ball z₀ ε :=
      ⟨z₀, mem_ball_self hε_pos, hFz₀⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen _ hr₁_img
    have hG₂_cont_at : ContinuousAt G₂ r₀ :=
      hG₂_cont.continuousAt (Icc_mem_nhds hr₀.1 hr₀.2)
    obtain ⟨η, hη_pos, hη_spec⟩ := Metric.continuousAt_iff.mp hG₂_cont_at δ hδ_pos
    set d : ℝ := min (ε / 2) (η / 2)
    have hd_pos : 0 < d := lt_min (half_pos hε_pos) (half_pos hη_pos)
    set x : ℝ := r₀ - d
    have hx_nonneg : 0 ≤ x := by
      have : d ≤ ε / 2 := min_le_left _ _
      dsimp [x, ε] at this ⊢
      linarith [norm_nonneg z₀]
    have hx_lt_r₀ : x < r₀ := by dsimp [x]; linarith
    have hx_le1 : x ≤ 1 := hx_lt_r₀.le.trans hr₀.2.le
    have hdist_x : dist x r₀ < η := by
      rw [Real.dist_eq, abs_of_neg (by dsimp [x]; linarith)]
      have : d ≤ η / 2 := min_le_right _ _
      dsimp [x]
      linarith
    have hdist_G₂ : dist (G₂ x) r₁ < δ := by
      rw [← hG₂_r₀]
      exact hη_spec hdist_x
    have hGx_mem : ((G₂ x : ℝ) : ℂ) ∈ ball ((r₁ : ℝ) : ℂ) δ := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      exact hdist_G₂
    obtain ⟨z₁, hz₁_ball, hFz₁⟩ := hδ_sub hGx_mem
    have hFx_eq : polyAnalyticFun m f (x : ℂ) = ((G₂ x : ℝ) : ℂ) :=
      hF_real x hx_nonneg hx_le1
    have hx_mem_r₀ : (x : ℂ) ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_nonneg]
      exact hx_lt_r₀
    have hz₁_eq : z₁ = (x : ℂ) :=
      hinj (hball_sub hz₁_ball) hx_mem_r₀ (hFz₁.trans hFx_eq.symm)
    rw [hz₁_eq, mem_ball, dist_eq_norm] at hz₁_ball
    have htri_x : x ≤ ‖z₀‖ + ‖(x : ℂ) - z₀‖ := by
      have h1 : ‖(x : ℂ)‖ ≤ ‖z₀‖ + ‖(x : ℂ) - z₀‖ := norm_le_insert' (x : ℂ) z₀
      rwa [Complex.norm_real, Real.norm_of_nonneg hx_nonneg] at h1
    have hd_le_ε : d ≤ ε / 2 := min_le_left _ _
    dsimp [x, ε] at *
    linarith [hz₁_ball]

/-! ### Bi-analytic and first-derivative specializations -/

/-- Bi-analytic Landau-type theorem (`m = 2`, first-order vanishing on `f_1`): if `f_0, f_1` are
holomorphic on `ball 0 1` with `f_0(0) = f_1(0) = 0`, `(f_0 + \bar{z} f_1)_z(0) = 1`,
`|f_0'(z)| < M_0` (`M_0 > 0`), and `|f_1'(z)| ≤ M_1` (`M_1 ≥ 0`), then `M_0 > 1`, the equation
`M_0 (1 - M_0 r) / (M_0 - r) - 2 M_1 r = 0` has a unique root `r_0 ∈ (0, 1)`,
`z ↦ f_0(z) + \bar{z} f_1(z)` is injective on `ball 0 r_0`, and its image contains the schlicht
disk `ball 0 r_1` of positive radius
`r_1 = M_0^2 r_0 + (M_0^3 - M_0) log(1 - r_0 / M_0) - M_1 r_0^2`. -/
theorem theorem_3_1_remark_3_1 {M₀ M₁ : ℝ} (hM0 : 0 < M₀) (hM1 : 0 ≤ M₁)
    {f₀ f₁ : ℂ → ℂ} (hf₀ : DifferentiableOn ℂ f₀ (ball (0 : ℂ) 1))
    (hf₁ : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1))
    (hFz0 : TauCeti.wirtingerDeriv (fun z ↦ f₀ z + conj z * f₁ z) 0 1 = 1)
    (hf₀_0 : f₀ 0 = 0) (hf₁_0 : f₁ 0 = 0)
    (hf₀'_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f₀ z‖ < M₀)
    (hf₁'_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f₁ z‖ ≤ M₁) :
    1 < M₀ ∧
      (∃! r₀ : ℝ, r₀ ∈ Ioo (0 : ℝ) 1 ∧
        M₀ * ((1 - M₀ * r₀) / (M₀ - r₀)) - 2 * M₁ * r₀ = 0) ∧
      (∀ r₀ ∈ Ioo (0 : ℝ) 1,
        M₀ * ((1 - M₀ * r₀) / (M₀ - r₀)) - 2 * M₁ * r₀ = 0 →
        let r₁ : ℝ := M₀ ^ 2 * r₀ + (M₀ ^ 3 - M₀) * Real.log (1 - r₀ / M₀) - M₁ * r₀ ^ 2
        0 < r₁ ∧ InjOn (fun z ↦ f₀ z + conj z * f₁ z) (ball (0 : ℂ) r₀) ∧
          ball (0 : ℂ) r₁ ⊆ (fun z ↦ f₀ z + conj z * f₁ z) '' ball (0 : ℂ) r₀ ∧
          Complex.IsSchlichtDisk (fun z ↦ f₀ z + conj z * f₁ z) 0 r₁) := by
  let f : ℕ → ℂ → ℂ := fun k ↦ if k = 0 then f₀ else f₁
  let M : ℕ → ℝ := fun k ↦ if k = 0 then M₀ else M₁
  have hF_eq : polyAnalyticFun 2 f = fun z ↦ f₀ z + conj z * f₁ z := by
    ext z
    rw [polyAnalyticFun_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [f]
  have hIco : Finset.Ico 1 2 = {1} := rfl
  have hthm := theorem_3_1_polyAnalytic_landau (m := 2) (by omega) (p := fun _ ↦ 1)
    (by rw [hIco]; simp) (M := M) (by simp [M, hM0]) (by rw [hIco]; simp [M, hM1])
    (f := f) (fun k hk ↦ by
      fin_cases hk
      · simpa [f] using hf₀
      · simpa [f] using hf₁)
    (by rw [hF_eq]; exact hFz0) (by simp [f, hf₀_0])
    (by rw [hIco]; simp [f, hf₁_0]) (by simpa [f, M] using hf₀'_bound)
    (by
      rw [hIco]
      simp only [Finset.mem_singleton, forall_eq, f, M, one_ne_zero, ↓reduceIte, iteratedDeriv_one]
      exact hf₁'_bound)
  rw [hIco] at hthm
  simp only [Finset.sum_singleton, M, one_ne_zero, ↓reduceIte, hF_eq] at hthm
  norm_num at hthm
  simp only [Set.mem_Ioo] at hthm ⊢
  refine ⟨hthm.1, hthm.2.1, fun r₀ hr₀ h0 ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hthm.2.2 r₀ hr₀.1 hr₀.2 h0
  exact ⟨sub_pos.mpr h1, h2, h3, Complex.isSchlichtDisk_iff.mpr ⟨sub_pos.mpr h4.1, h4.2⟩⟩

/-- Poly-analytic Landau-type theorem under first-derivative bounds (`p_k = 1` for `1 ≤ k < m`):
if each `f_k` (`0 ≤ k < m`, `m ≥ 1`) is holomorphic on `ball 0 1` with `f_k(0) = 0`, `F_z(0) = 1`,
`|f_0'(z)| < M_0` (`M_0 > 0`), and `|f_k'(z)| ≤ M_k` (`M_k ≥ 0`, `1 ≤ k < m`), then `M_0 > 1`,
the equation `M_0 (1 - M_0 r) / (M_0 - r) - ∑_{k=1}^{m-1} (k + 1) M_k r^k = 0` has a unique root
`r_0 ∈ (0, 1)`, `polyAnalyticFun m f` is injective on `ball 0 r_0`, and its image contains the
schlicht disk `ball 0 r_1` of positive radius
`r_1 = M_0^2 r_0 + (M_0^3 - M_0) log(1 - r_0 / M_0) - ∑_{k=1}^{m-1} M_k r_0^{k + 1}`. -/
theorem theorem_3_1_remark_3_2 {m : ℕ} (hm : 1 ≤ m) {M : ℕ → ℝ} (hM0 : 0 < M 0)
    (hMk : ∀ k ∈ Finset.Ico 1 m, 0 ≤ M k) {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1))
    (hFz0 : TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1)
    (hf_0 : ∀ k ∈ Finset.range m, f k 0 = 0)
    (hf0'_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f 0) z‖ < M 0)
    (hfk'_bound : ∀ k ∈ Finset.Ico 1 m, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f k) z‖ ≤ M k) :
    1 < M 0 ∧
      (∃! r₀ : ℝ, r₀ ∈ Ioo (0 : ℝ) 1 ∧
        M 0 * ((1 - M 0 * r₀) / (M 0 - r₀)) -
          (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * M k * r₀ ^ k) = 0) ∧
      (∀ r₀ ∈ Ioo (0 : ℝ) 1,
        M 0 * ((1 - M 0 * r₀) / (M 0 - r₀)) -
          (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * M k * r₀ ^ k) = 0 →
        let r₁ : ℝ :=
          M 0 ^ 2 * r₀ + (M 0 ^ 3 - M 0) * Real.log (1 - r₀ / M 0) -
            (∑ k ∈ Finset.Ico 1 m, M k * r₀ ^ (k + 1))
        0 < r₁ ∧ InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₀) ∧
          ball (0 : ℂ) r₁ ⊆ polyAnalyticFun m f '' ball (0 : ℂ) r₀ ∧
          Complex.IsSchlichtDisk (polyAnalyticFun m f) 0 r₁) := by
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hthm := theorem_3_1_polyAnalytic_landau hm (p := fun _ ↦ 1) (fun _ _ ↦ le_rfl)
    hM0 hMk hf hFz0 (hf_0 0 h0_mem)
    (fun k hk j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hf_0 k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))
    hf0'_bound
    (fun k hk z hz ↦ by simpa using hfk'_bound k hk z hz)
  simpa [add_comm] using hthm

end Papers.arxiv_2508_17020
