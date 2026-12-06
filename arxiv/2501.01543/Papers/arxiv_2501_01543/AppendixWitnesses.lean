module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Tro, Ian Grooms, Keith Julien,
   "Asymptotic approximations for convection onset with Ekman pumping at low wavenumbers",
   arXiv:2501.01543 (v1), https://arxiv.org/abs/2501.01543v1, DOI:
   https://doi.org/10.1017/jfm.2024.1207. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2501_01543.AsymptoticJustification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses for the Appendix iNSE Asymptotic Hierarchy

Constructs explicit, unconditional analytic families of exact solutions to the linearized
incompressible Navier–Stokes normal-mode system (`IsINSENormalMode`, Eqs. (2.2), (2.6)) satisfying
the rescaling (`IsRescaledINSENormalMode`, Eqs. (A1)–(A4)) and two-scale asymptotic expansion
(`IsAppendixTwoScaleExpansion`, Eq. (A5)) for both Case (iii) (`k_⊥ / ε → 1`) and Case (iv)
(`k_⊥ / ε → 0`), with non-vanishing leading Rayleigh number `Ra_hat₀ = 1 ≠ 0` and everywhere-nonzero
interior vertical profiles `(w₀, p₀, θ_check₀)` on `Z ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2501_01543.exists_appendix_case3_witness`: unconditional non-vacuity witness for
  `Papers.arxiv_2501_01543.appendix_recovers_case3_ode`.
* `Papers.arxiv_2501_01543.exists_appendix_case4_witness`: unconditional non-vacuity witness for
  `Papers.arxiv_2501_01543.appendix_recovers_case4_ode`.
-/

public section

namespace Papers.arxiv_2501_01543

open Set Filter

/-! ### Taylor Remainder & Hyperbolic/Trigonometric Derivative Helpers -/

private lemma complex_exp_I_bound {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (Complex.I * x) -
        ∑ m ∈ Finset.range n, (Complex.I * (x : ℂ)) ^ m / m.factorial‖ ≤
      |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) := by
  have hx' : ‖Complex.I * (x : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hx
  have hb := Complex.exp_bound hx' hn
  have hcast : ((n : ℝ) + 1) * ((n : ℝ)⁻¹ * ((n.factorial : ℝ)⁻¹)) =
      ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) := by rw [Nat.cast_succ]; ring
  rw [← hcast]
  simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hb

private lemma exp_I_re_eq_cos (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring

private lemma exp_I_im_eq_sin (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring

private lemma cos_taylor4_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 / 16 := by
  have hb := complex_exp_I_bound (by norm_num : 0 < 4) hx
  have hpoly : (∑ m ∈ Finset.range 4, (Complex.I * (x : ℂ)) ^ m / m.factorial) =
      ((1 - x ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((x - x ^ 3 / 6 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, zero_add, pow_one, div_one]
    push_cast
    calc 1 + Complex.I * ↑x / 1 + (Complex.I * ↑x) ^ 2 / 2 + (Complex.I * ↑x) ^ 3 / 6
        = 1 + Complex.I * ↑x + Complex.I ^ 2 * ↑x ^ 2 / 2 +
            Complex.I ^ 2 * Complex.I * ↑x ^ 3 / 6 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hre : (∑ m ∈ Finset.range 4, (Complex.I * (x : ℂ)) ^ m / m.factorial).re =
      1 - x ^ 2 / 2 := by
    rw [hpoly, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im]; ring
  have h1 : |Real.cos x - (1 - x ^ 2 / 2)| ≤
      ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ m ∈ Finset.range 4, (Complex.I * (x : ℂ)) ^ m / m.factorial‖ := by
    rw [← exp_I_re_eq_cos x, ← hre, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hconst : ((Nat.succ 4 : ℕ) : ℝ) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℕ)) ≤
      (16 : ℝ)⁻¹ := by norm_num [Nat.factorial]
  rw [div_eq_mul_inv]
  exact h1.trans (hb.trans (mul_le_mul_of_nonneg_left hconst (pow_nonneg (abs_nonneg x) 4)))

private lemma sin_taylor3_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 20 := by
  have hb := complex_exp_I_bound (by norm_num : 0 < 5) hx
  have hpoly : (∑ m ∈ Finset.range 5, (Complex.I * (x : ℂ)) ^ m / m.factorial) =
      ((1 - x ^ 2 / 2 + x ^ 4 / 24 : ℝ) : ℂ) + Complex.I * ((x - x ^ 3 / 6 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, zero_add, pow_one, div_one]
    push_cast
    calc 1 + Complex.I * ↑x / 1 + (Complex.I * ↑x) ^ 2 / 2 + (Complex.I * ↑x) ^ 3 / 6 +
          (Complex.I * ↑x) ^ 4 / 24
        = 1 + Complex.I * ↑x + Complex.I ^ 2 * ↑x ^ 2 / 2 +
            Complex.I ^ 2 * Complex.I * ↑x ^ 3 / 6 + (Complex.I ^ 2) ^ 2 * ↑x ^ 4 / 24 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have him : (∑ m ∈ Finset.range 5, (Complex.I * (x : ℂ)) ^ m / m.factorial).im =
      x - x ^ 3 / 6 := by
    rw [hpoly, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re]; ring
  have h1 : |Real.sin x - (x - x ^ 3 / 6)| ≤
      ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ m ∈ Finset.range 5, (Complex.I * (x : ℂ)) ^ m / m.factorial‖ := by
    rw [← exp_I_im_eq_sin x, ← him, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hconst : ((Nat.succ 5 : ℕ) : ℝ) / (((Nat.factorial 5 : ℕ) : ℝ) * (5 : ℕ)) ≤
      (20 : ℝ)⁻¹ := by norm_num [Nat.factorial]
  rw [div_eq_mul_inv]
  exact h1.trans (hb.trans (mul_le_mul_of_nonneg_left hconst (pow_nonneg (abs_nonneg x) 5)))

private lemma sin_taylor5_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 6 / 600 := by
  have hb := complex_exp_I_bound (by norm_num : 0 < 6) hx
  have hpoly : (∑ m ∈ Finset.range 6, (Complex.I * (x : ℂ)) ^ m / m.factorial) =
      ((1 - x ^ 2 / 2 + x ^ 4 / 24 : ℝ) : ℂ) +
        Complex.I * ((x - x ^ 3 / 6 + x ^ 5 / 120 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, zero_add, pow_one, div_one]
    push_cast
    calc 1 + Complex.I * ↑x / 1 + (Complex.I * ↑x) ^ 2 / 2 + (Complex.I * ↑x) ^ 3 / 6 +
          (Complex.I * ↑x) ^ 4 / 24 + (Complex.I * ↑x) ^ 5 / 120
        = 1 + Complex.I * ↑x + Complex.I ^ 2 * ↑x ^ 2 / 2 +
            Complex.I ^ 2 * Complex.I * ↑x ^ 3 / 6 + (Complex.I ^ 2) ^ 2 * ↑x ^ 4 / 24 +
            (Complex.I ^ 2) ^ 2 * Complex.I * ↑x ^ 5 / 120 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have him : (∑ m ∈ Finset.range 6, (Complex.I * (x : ℂ)) ^ m / m.factorial).im =
      x - x ^ 3 / 6 + x ^ 5 / 120 := by
    rw [hpoly, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re]; ring
  have h1 : |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤
      ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ m ∈ Finset.range 6, (Complex.I * (x : ℂ)) ^ m / m.factorial‖ := by
    rw [← exp_I_im_eq_sin x, ← him, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hconst : ((Nat.succ 6 : ℕ) : ℝ) / (((Nat.factorial 6 : ℕ) : ℝ) * (6 : ℕ)) ≤
      (600 : ℝ)⁻¹ := by norm_num [Nat.factorial]
  rw [div_eq_mul_inv]
  exact h1.trans (hb.trans (mul_le_mul_of_nonneg_left hconst (pow_nonneg (abs_nonneg x) 6)))

private lemma cosh_taylor2_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - (1 + x ^ 2 / 2)| ≤ |x| ^ 4 / 16 := by
  have hx' : |-x| ≤ 1 := by simpa [abs_neg] using hx
  have hexp : ∀ y : ℝ, |y| ≤ 1 →
      |Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)| ≤ |y| ^ 4 / 16 := fun y hy ↦ by
    have hb := Real.exp_bound hy (by norm_num : 0 < 4)
    have hsum : (∑ m ∈ Finset.range 4, y ^ m / m.factorial) =
        1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hb
    have hconst : ((Nat.succ 4 : ℕ) : ℝ) / (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℕ)) ≤
        (16 : ℝ)⁻¹ := by norm_num [Nat.factorial]
    rw [div_eq_mul_inv]
    exact hb.trans (mul_le_mul_of_nonneg_left hconst (pow_nonneg (abs_nonneg y) 4))
  have hid : Real.cosh x - (1 + x ^ 2 / 2) =
      ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) +
        (Real.exp (-x) - (1 + (-x) + (-x) ^ 2 / 2 + (-x) ^ 3 / 6))) / 2 := by
    rw [Real.cosh_eq]; ring
  rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 := (abs_add_le _ _).trans (add_le_add (hexp x hx) (hexp (-x) hx'))
  rw [abs_neg] at h2; linarith

private lemma sinh_taylor3_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - (x + x ^ 3 / 6)| ≤ |x| ^ 5 / 30 := by
  have hx' : |-x| ≤ 1 := by simpa [abs_neg] using hx
  have hexp : ∀ y : ℝ, |y| ≤ 1 →
      |Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24)| ≤ |y| ^ 5 / 30 := fun y hy ↦ by
    have hb := Real.exp_bound hy (by norm_num : 0 < 5)
    have hsum : (∑ m ∈ Finset.range 5, y ^ m / m.factorial) =
        1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hb
    have hconst : ((Nat.succ 5 : ℕ) : ℝ) / (((Nat.factorial 5 : ℕ) : ℝ) * (5 : ℕ)) ≤
        (30 : ℝ)⁻¹ := by norm_num [Nat.factorial]
    rw [div_eq_mul_inv]
    exact hb.trans (mul_le_mul_of_nonneg_left hconst (pow_nonneg (abs_nonneg y) 5))
  have hid : Real.sinh x - (x + x ^ 3 / 6) =
      ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) -
        (Real.exp (-x) - (1 + (-x) + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24))) / 2 := by
    rw [Real.sinh_eq]; ring
  rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 := (abs_sub _ _).trans (add_le_add (hexp x hx) (hexp (-x) hx'))
  rw [abs_neg] at h2; linarith

private lemma deriv_ofReal_comp {f : ℝ → ℝ} {f' Z : ℝ} (h : HasDerivAt f f' Z) :
    deriv (fun t : ℝ ↦ ((f t : ℝ) : ℂ)) Z = (f' : ℂ) := by
  have hc : (fun t : ℝ ↦ ((f t : ℝ) : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  rw [hc, (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Z h).deriv, Complex.ofRealCLM_apply]

private lemma hasDerivAt_Real_sinh (Z : ℝ) : HasDerivAt Real.sinh (Real.cosh Z) Z := by
  have h1 := (Real.hasDerivAt_exp Z).sub ((Real.hasDerivAt_exp (-Z)).comp Z (hasDerivAt_id Z).neg)
  convert h1.div_const 2 using 1
  · funext t; simp [Real.sinh_eq]
  · rw [Real.cosh_eq]; ring

private lemma hasDerivAt_Real_cosh (Z : ℝ) : HasDerivAt Real.cosh (Real.sinh Z) Z := by
  have h1 := (Real.hasDerivAt_exp Z).add ((Real.hasDerivAt_exp (-Z)).comp Z (hasDerivAt_id Z).neg)
  convert h1.div_const 2 using 1
  · funext t; simp [Real.cosh_eq]
  · rw [Real.sinh_eq]; ring

private lemma hasDerivAt_ofReal_sin (a Z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.sin (a * t) : ℝ) : ℂ))
      ((a * Real.cos (a * Z) : ℝ) : ℂ) Z := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Z
    ((Real.hasDerivAt_sin (a * Z)).comp Z ((hasDerivAt_id Z).const_mul a))
  convert h using 1
  · ext t; rfl
  · rw [Complex.ofRealCLM_apply]; exact congrArg Complex.ofReal (by ring)

private lemma hasDerivAt_ofReal_cos (a Z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.cos (a * t) : ℝ) : ℂ))
      ((-(a * Real.sin (a * Z)) : ℝ) : ℂ) Z := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Z
    ((Real.hasDerivAt_cos (a * Z)).comp Z ((hasDerivAt_id Z).const_mul a))
  convert h using 1
  · ext t; rfl
  · rw [Complex.ofRealCLM_apply]; exact congrArg Complex.ofReal (by ring)

private lemma hasDerivAt_ofReal_sinh (a Z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.sinh (a * t) : ℝ) : ℂ))
      ((a * Real.cosh (a * Z) : ℝ) : ℂ) Z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a Z := by
    simpa using (hasDerivAt_id Z).const_mul a
  have h1 := ((Real.hasDerivAt_exp (a * Z)).comp Z hlin).sub
    ((Real.hasDerivAt_exp (-(a * Z))).comp Z hlin.neg)
  have hsinh : HasDerivAt (fun t : ℝ ↦ Real.sinh (a * t)) (a * Real.cosh (a * Z)) Z := by
    convert h1.div_const 2 using 1
    · funext t; simp [Real.sinh_eq]
    · rw [Real.cosh_eq]; ring
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Z hsinh

private lemma hasDerivAt_ofReal_cosh (a Z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.cosh (a * t) : ℝ) : ℂ))
      ((a * Real.sinh (a * Z) : ℝ) : ℂ) Z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a Z := by
    simpa using (hasDerivAt_id Z).const_mul a
  have h1 := ((Real.hasDerivAt_exp (a * Z)).comp Z hlin).add
    ((Real.hasDerivAt_exp (-(a * Z))).comp Z hlin.neg)
  have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (a * t)) (a * Real.sinh (a * Z)) Z := by
    convert h1.div_const 2 using 1
    · funext t; simp [Real.cosh_eq]
    · rw [Real.sinh_eq]; ring
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Z hcosh

private lemma one_lt_cosh_of_pos {Z : ℝ} (hZ : 0 < Z) : 1 < Real.cosh Z := by
  rw [Real.cosh_eq]
  have hexp : 1 < Real.exp Z := Real.one_lt_exp_iff.mpr hZ
  have hsq : 0 < (Real.exp Z - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp.ne')
  have hpos : 0 < Real.exp Z := Real.exp_pos Z
  have hmul : 2 < Real.exp Z + Real.exp (-Z) := by
    rw [Real.exp_neg]; nlinarith [mul_inv_cancel₀ hpos.ne']
  linarith

private lemma lt_sinh_of_pos {Z : ℝ} (hZ : 0 < Z) : Z < Real.sinh Z := by
  have hderiv_sinh : ∀ t : ℝ, HasDerivAt Real.sinh (Real.cosh t) t := fun t ↦ by
    have he := ((Real.hasDerivAt_exp t).sub
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)).div_const 2
    convert he using 1
    · funext s; simp [Real.sinh_eq]
    · rw [Real.cosh_eq]; ring
  have hf_diff : Differentiable ℝ (fun t : ℝ ↦ Real.sinh t - t) := fun t ↦
    ((hderiv_sinh t).sub (hasDerivAt_id t)).differentiableAt
  have hmono : StrictMonoOn (fun t : ℝ ↦ Real.sinh t - t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf_diff.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hsub := ((hderiv_sinh t).sub (hasDerivAt_id t)).deriv
    change deriv (fun t : ℝ ↦ Real.sinh t - t) t = Real.cosh t - 1 at hsub
    rw [hsub]; exact sub_pos.mpr (one_lt_cosh_of_pos ht)
  have h0 : Real.sinh 0 - 0 < Real.sinh Z - Z := hmono (le_refl 0) hZ.le hZ
  simp only [Real.sinh_zero, sub_zero] at h0; linarith

private lemma tendsto_rpow_zero_right (q : ℝ) (hq : 0 < q) :
    Tendsto (fun ε : ℝ ↦ ε ^ q) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h0 := (Real.continuous_rpow_const hq.le).tendsto 0
  rw [Real.zero_rpow hq.ne'] at h0; exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_zero_of_abs_le {f g : ℝ → ℝ}
    (hle : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), |f ε| ≤ g ε)
    (hg : Tendsto g (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0)) :
    Tendsto f (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hle.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h))

/-! ### Explicit 2-Mode Exact iNSE Witness Family -/

private noncomputable def witK (q : ℕ) (ε : ℝ) : ℝ := ε ^ q
private noncomputable def witOm (ε : ℝ) : ℝ := ε ^ ((3 : ℝ) / 4)
private noncomputable def witR4 (q : ℕ) (ε : ℝ) : ℝ := ε ^ (q - 1)
private noncomputable def witL1 (q : ℕ) (ε : ℝ) : ℝ := -(ε ^ (2 * q) + ε ^ ((7 : ℝ) / 2))
private noncomputable def witDenom (q : ℕ) (ε : ℝ) : ℝ := ε ^ ((3 : ℝ) / 2) + (witR4 q ε) ^ 2
private noncomputable def witRaHat (q : ℕ) (ε : ℝ) : ℝ := 1 - ε ^ (-(3 : ℝ) / 2) * (witL1 q ε) ^ 3

private noncomputable def witC1 (q : ℕ) (ε : ℝ) : ℝ :=
  witRaHat q ε / witDenom q ε + witK q ε ^ 2 * ε ^ ((1 : ℝ) / 2) * witL1 q ε

private noncomputable def witC4 (q : ℕ) (ε : ℝ) : ℝ := -(witRaHat q ε / witDenom q ε)
private noncomputable def witW (ε Z : ℝ) : ℂ := ((Real.cos (witOm ε * Z) : ℝ) : ℂ)

private noncomputable def witU (q : ℕ) (ε Z : ℝ) : ℂ :=
  -Complex.I * ((witK q ε * ε ^ ((3 : ℝ) / 2) * witOm ε * Real.sin (witOm ε * Z) : ℝ) : ℂ)

private noncomputable def witTheta (q : ℕ) (ε Z : ℝ) : ℂ :=
  (((Real.cos (witOm ε * Z) - Real.cosh (witR4 q ε * Z)) / witDenom q ε : ℝ) : ℂ)

private noncomputable def witP (q : ℕ) (ε Z : ℝ) : ℂ :=
  ((witC1 q ε * (Real.sin (witOm ε * Z) / witOm ε) +
      witC4 q ε * (Real.sinh (witR4 q ε * Z) / witR4 q ε) : ℝ) : ℂ)

private noncomputable def witV (q : ℕ) (ε Z : ℝ) : ℂ :=
  Complex.I * (witK q ε : ℂ) * witP q ε Z - ((ε * witL1 q ε : ℝ) : ℂ) * witU q ε Z

private lemma ofReal_alg_eq {a b : ℝ} (h : a = b) : (a : ℂ) = (b : ℂ) :=
  congrArg Complex.ofReal h

private lemma rpow_32_eq {ε : ℝ} (hε : 0 < ε) : ε ^ ((3 : ℝ) / 2) = ε * ε ^ ((1 : ℝ) / 2) := by
  calc ε ^ ((3 : ℝ) / 2) = ε ^ (1 + (1 : ℝ) / 2) := by norm_num
    _ = ε * ε ^ ((1 : ℝ) / 2) := by rw [Real.rpow_add hε, Real.rpow_one]

private lemma rpow_32_sq {ε : ℝ} (hε : 0 < ε) :
    ε ^ ((3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) = ε ^ 3 := by
  rw [← Real.rpow_add hε, show (3 : ℝ) / 2 + (3 : ℝ) / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]

private lemma wit_derivs (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Differentiable ℝ (witU q ε) ∧ Differentiable ℝ (deriv (witU q ε)) ∧
      Differentiable ℝ (witV q ε) ∧ Differentiable ℝ (deriv (witV q ε)) ∧
      Differentiable ℝ (witP q ε) ∧
      Differentiable ℝ (witTheta q ε) ∧ Differentiable ℝ (deriv (witTheta q ε))) ∧
    (∀ Z, deriv (witW ε) Z = ((-(witOm ε * Real.sin (witOm ε * Z)) : ℝ) : ℂ)) ∧
    (∀ Z, deriv (deriv (witW ε)) Z = (-((witOm ε) ^ 2 : ℝ) : ℂ) * witW ε Z) ∧
    (∀ Z, deriv (deriv (witU q ε)) Z = (-((witOm ε) ^ 2 : ℝ) : ℂ) * witU q ε Z) ∧
    (∀ Z, deriv (witP q ε) Z =
      ((witC1 q ε * Real.cos (witOm ε * Z) + witC4 q ε * Real.cosh (witR4 q ε * Z) : ℝ) : ℂ)) ∧
    (∀ Z, deriv (deriv (witP q ε)) Z =
      ((-(witC1 q ε * witOm ε * Real.sin (witOm ε * Z)) +
        witC4 q ε * witR4 q ε * Real.sinh (witR4 q ε * Z) : ℝ) : ℂ)) ∧
    (∀ Z, deriv (deriv (witTheta q ε)) Z =
      (((-(witOm ε) ^ 2 * Real.cos (witOm ε * Z) -
        (witR4 q ε) ^ 2 * Real.cosh (witR4 q ε * Z)) / witDenom q ε : ℝ) : ℂ)) ∧
    (∀ Z, deriv (deriv (witV q ε)) Z =
      Complex.I * (witK q ε : ℂ) * deriv (deriv (witP q ε)) Z -
        ((ε * witL1 q ε : ℝ) : ℂ) * deriv (deriv (witU q ε)) Z) := by
  have hom : witOm ε ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hr4 : witR4 q ε ≠ 0 := pow_ne_zero _ hε.ne'
  have hdW1 : ∀ Z, HasDerivAt (witW ε) ((-(witOm ε * Real.sin (witOm ε * Z)) : ℝ) : ℂ) Z :=
    hasDerivAt_ofReal_cos (witOm ε)
  have hW1 : deriv (witW ε) =
      fun Z ↦ -((witOm ε : ℂ)) * ((Real.sin (witOm ε * Z) : ℝ) : ℂ) := by
    funext Z; rw [(hdW1 Z).deriv, Complex.ofReal_neg, Complex.ofReal_mul]; ring
  have hdW2 : ∀ Z, HasDerivAt (deriv (witW ε))
      ((-((witOm ε) ^ 2 : ℝ) : ℂ) * witW ε Z) Z := fun Z ↦ by
    rw [hW1]; convert (hasDerivAt_ofReal_sin (witOm ε) Z).const_mul (-(witOm ε : ℂ)) using 1
    dsimp only [witW]; simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    exact ofReal_alg_eq (by ring)
  have hdU1 : ∀ Z, HasDerivAt (witU q ε)
      (-Complex.I * ((witK q ε * ε ^ ((3 : ℝ) / 2) * (witOm ε) ^ 2 : ℝ) : ℂ) *
        ((Real.cos (witOm ε * Z) : ℝ) : ℂ)) Z := fun Z ↦ by
    have h := (hasDerivAt_ofReal_sin (witOm ε) Z).const_mul
      (-Complex.I * ((witK q ε * ε ^ ((3 : ℝ) / 2) * witOm ε : ℝ) : ℂ))
    convert h using 1
    · funext t; dsimp only [witU]; simp only [Complex.ofReal_mul]; ring
    · simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have hU1 : deriv (witU q ε) = fun Z ↦
      -Complex.I * ((witK q ε * ε ^ ((3 : ℝ) / 2) * (witOm ε) ^ 2 : ℝ) : ℂ) *
        ((Real.cos (witOm ε * Z) : ℝ) : ℂ) := funext fun Z ↦ (hdU1 Z).deriv
  have hdU2 : ∀ Z, HasDerivAt (deriv (witU q ε))
      ((-((witOm ε) ^ 2 : ℝ) : ℂ) * witU q ε Z) Z := fun Z ↦ by
    rw [hU1]; convert (hasDerivAt_ofReal_cos (witOm ε) Z).const_mul
      (-Complex.I * ((witK q ε * ε ^ ((3 : ℝ) / 2) * (witOm ε) ^ 2 : ℝ) : ℂ)) using 1
    dsimp only [witU]; simp only [Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul]; ring
  have hdP1 : ∀ Z, HasDerivAt (witP q ε)
      ((witC1 q ε * Real.cos (witOm ε * Z) +
        witC4 q ε * Real.cosh (witR4 q ε * Z) : ℝ) : ℂ) Z := fun Z ↦ by
    have hs1 := (hasDerivAt_ofReal_sin (witOm ε) Z).const_mul ((witC1 q ε / witOm ε : ℝ) : ℂ)
    have hs2 := (hasDerivAt_ofReal_sinh (witR4 q ε) Z).const_mul
      ((witC4 q ε / witR4 q ε : ℝ) : ℂ)
    convert (hs1.add hs2) using 1
    · funext t; dsimp only [witP]
      simp only [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]; ring
    · simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
      have hhom : ((witOm ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom
      have hhr4 : ((witR4 q ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr4
      field_simp [hhom, hhr4]
  have hP1 : deriv (witP q ε) = fun Z ↦
      ((witC1 q ε : ℂ) * ((Real.cos (witOm ε * Z) : ℝ) : ℂ) +
        (witC4 q ε : ℂ) * ((Real.cosh (witR4 q ε * Z) : ℝ) : ℂ)) := by
    funext Z; rw [(hdP1 Z).deriv, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  have hdP2 : ∀ Z, HasDerivAt (deriv (witP q ε))
      ((-(witC1 q ε * witOm ε * Real.sin (witOm ε * Z)) +
        witC4 q ε * witR4 q ε * Real.sinh (witR4 q ε * Z) : ℝ) : ℂ) Z := fun Z ↦ by
    rw [hP1]
    have h1 := (hasDerivAt_ofReal_cos (witOm ε) Z).const_mul (witC1 q ε : ℂ)
    have h2 := (hasDerivAt_ofReal_cosh (witR4 q ε) Z).const_mul (witC4 q ε : ℂ)
    convert h1.add h2 using 1
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]; ring
  have hdT1 : ∀ Z, HasDerivAt (witTheta q ε)
      (((-(witOm ε * Real.sin (witOm ε * Z)) -
        witR4 q ε * Real.sinh (witR4 q ε * Z)) / witDenom q ε : ℝ) : ℂ) Z := fun Z ↦ by
    have h1 := ((hasDerivAt_ofReal_cos (witOm ε) Z).sub
      (hasDerivAt_ofReal_cosh (witR4 q ε) Z)).const_mul ((1 / witDenom q ε : ℝ) : ℂ)
    convert h1 using 1
    · funext t; dsimp only [witTheta]
      simp only [Pi.sub_apply, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]; ring
    · simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_one]; ring
  have hT1 : deriv (witTheta q ε) = fun Z ↦
      ((1 / witDenom q ε : ℝ) : ℂ) *
        (-((witOm ε : ℂ) * ((Real.sin (witOm ε * Z) : ℝ) : ℂ)) -
          (witR4 q ε : ℂ) * ((Real.sinh (witR4 q ε * Z) : ℝ) : ℂ)) := by
    funext Z; rw [(hdT1 Z).deriv]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_one]; ring
  have hdT2 : ∀ Z, HasDerivAt (deriv (witTheta q ε))
      (((-(witOm ε) ^ 2 * Real.cos (witOm ε * Z) -
        (witR4 q ε) ^ 2 * Real.cosh (witR4 q ε * Z)) / witDenom q ε : ℝ) : ℂ) Z := fun Z ↦ by
    rw [hT1]
    have h1 := (hasDerivAt_ofReal_sin (witOm ε) Z).const_mul (witOm ε : ℂ)
    have h2 := (hasDerivAt_ofReal_sinh (witR4 q ε) Z).const_mul (witR4 q ε : ℂ)
    convert (h1.neg.sub h2).const_mul ((1 / witDenom q ε : ℝ) : ℂ) using 1
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_one]; ring
  have hdV1 : ∀ Z, HasDerivAt (witV q ε)
      (Complex.I * (witK q ε : ℂ) * deriv (witP q ε) Z -
        ((ε * witL1 q ε : ℝ) : ℂ) * deriv (witU q ε) Z) Z := fun Z ↦
    (((hdP1 Z).const_mul (Complex.I * (witK q ε : ℂ))).sub
      ((hdU1 Z).const_mul ((ε * witL1 q ε : ℝ) : ℂ))).congr_deriv (by
        rw [(hdP1 Z).deriv, (hdU1 Z).deriv])
  have hV1 : deriv (witV q ε) = fun Z ↦
      Complex.I * (witK q ε : ℂ) * deriv (witP q ε) Z -
        ((ε * witL1 q ε : ℝ) : ℂ) * deriv (witU q ε) Z := funext fun Z ↦ (hdV1 Z).deriv
  have hdV2 : ∀ Z, HasDerivAt (deriv (witV q ε))
      (Complex.I * (witK q ε : ℂ) * deriv (deriv (witP q ε)) Z -
        ((ε * witL1 q ε : ℝ) : ℂ) * deriv (deriv (witU q ε)) Z) Z := fun Z ↦ by
    rw [hV1]
    exact (((hdP2 Z).differentiableAt.hasDerivAt.const_mul (Complex.I * (witK q ε : ℂ))).sub
      ((hdU2 Z).differentiableAt.hasDerivAt.const_mul ((ε * witL1 q ε : ℝ) : ℂ))).congr_deriv
      (by rw [(hdP2 Z).deriv, (hdU2 Z).deriv])
  refine ⟨⟨fun Z ↦ (hdU1 Z).differentiableAt, fun Z ↦ (hdU2 Z).differentiableAt,
      fun Z ↦ (hdV1 Z).differentiableAt, fun Z ↦ (hdV2 Z).differentiableAt,
      fun Z ↦ (hdP1 Z).differentiableAt,
      fun Z ↦ (hdT1 Z).differentiableAt, fun Z ↦ (hdT2 Z).differentiableAt⟩,
    fun Z ↦ (hdW1 Z).deriv, fun Z ↦ (hdW2 Z).deriv, fun Z ↦ (hdU2 Z).deriv,
    fun Z ↦ (hdP1 Z).deriv, fun Z ↦ (hdP2 Z).deriv, fun Z ↦ (hdT2 Z).deriv,
    fun Z ↦ (hdV2 Z).deriv⟩

private lemma wit_rescaled (q : ℕ) (hq : q = 1 ∨ q = 2) {ε : ℝ} (hε : 0 < ε) :
    IsRescaledINSENormalMode (decide (q = 2)) ε 1 (witK q ε * 1) (witK q ε * 0) (witRaHat q ε)
      (witU q ε) (witV q ε) (witW ε) (witP q ε) (witTheta q ε) := by
  have hk_pos : 0 < witK q ε := pow_pos hε q
  have hweq : horizontalWavenumber (witK q ε * 1) (witK q ε * 0) = witK q ε := by
    rw [horizontalWavenumber_apply, mul_one, mul_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq hk_pos.le]
  have hom2 : (witOm ε) ^ 2 = ε ^ ((3 : ℝ) / 2) := by
    dsimp only [witOm]; rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have he2_om2 : ε ^ 2 * (witOm ε) ^ 2 = ε ^ ((7 : ℝ) / 2) := by
    rw [hom2, ← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; norm_num
  have he72 : ε ^ ((7 : ℝ) / 2) = ε ^ 2 * ε ^ ((3 : ℝ) / 2) := by rw [← hom2, he2_om2]
  have hL1_eq : -(witK q ε) ^ 2 - ε ^ 2 * (witOm ε) ^ 2 = witL1 q ε := by
    dsimp only [witK, witL1]; rw [he2_om2, ← pow_mul, mul_comm q 2]; ring
  have hr4_sq : ε ^ 2 * (witR4 q ε) ^ 2 = (witK q ε) ^ 2 := by
    rcases hq with rfl | rfl
    · simp [witK, witR4]
    · simp [witK, witR4]; ring
  have hL1_den : witL1 q ε = -(ε ^ 2 * witDenom q ε) := by
    dsimp only [witDenom]; rw [mul_add, hr4_sq, ← he72]; dsimp only [witL1, witK]
    rw [← pow_mul, mul_comm q 2]; ring
  have hden_pos : 0 < witDenom q ε := by dsimp only [witDenom]; positivity
  have hden_ne : witDenom q ε ≠ 0 := hden_pos.ne'
  have hom_ne : witOm ε ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have he_ne : ε ≠ 0 := hε.ne'
  have hRa_eq : witRaHat q ε * ε ^ ((3 : ℝ) / 2) = ε ^ ((3 : ℝ) / 2) - (witL1 q ε) ^ 3 := by
    dsimp only [witRaHat]
    have h1 : ε ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hε]; norm_num
    linear_combination -(witL1 q ε) ^ 3 * h1
  obtain ⟨_, hdW1, hdW2, hdU2, hdP1, hdP2, hdT2, hdV2⟩ := wit_derivs q hε
  have hL1C : -((witK q ε : ℂ) ^ 2) - (ε : ℂ) ^ 2 * (witOm ε : ℂ) ^ 2 = (witL1 q ε : ℂ) := by
    exact_mod_cast hL1_eq
  have hlapU : ∀ Z, anisotropicLaplacian (witK q ε * 1) (witK q ε * 0) ε (witU q ε) Z =
      (witL1 q ε : ℂ) * witU q ε Z := fun Z ↦ by
    rw [anisotropicLaplacian_apply, hweq, hdU2 Z, Complex.ofReal_pow]
    linear_combination witU q ε Z * hL1C
  have hlapP : ∀ Z, anisotropicLaplacian (witK q ε * 1) (witK q ε * 0) ε (witP q ε) Z =
      ((witL1 q ε * witC1 q ε * (Real.sin (witOm ε * Z) / witOm ε) : ℝ) : ℂ) := fun Z ↦ by
    rw [anisotropicLaplacian_apply, hweq, hdP2 Z]
    have hreal : -(witK q ε ^ 2) *
          (witC1 q ε * (Real.sin (witOm ε * Z) / witOm ε) +
            witC4 q ε * (Real.sinh (witR4 q ε * Z) / witR4 q ε)) +
        ε ^ 2 *
          (-(witC1 q ε * witOm ε * Real.sin (witOm ε * Z)) +
            witC4 q ε * witR4 q ε * Real.sinh (witR4 q ε * Z)) =
        witL1 q ε * witC1 q ε * (Real.sin (witOm ε * Z) / witOm ε) := by
      have h1 : -(witK q ε ^ 2 * (witC1 q ε * (Real.sin (witOm ε * Z) / witOm ε))) +
          ε ^ 2 * -(witC1 q ε * witOm ε * Real.sin (witOm ε * Z)) =
          witL1 q ε * witC1 q ε * (Real.sin (witOm ε * Z) / witOm ε) := by
        field_simp [hom_ne]; linear_combination witC1 q ε * Real.sin (witOm ε * Z) * hL1_eq
      have h2 : -(witK q ε ^ 2 * (witC4 q ε * (Real.sinh (witR4 q ε * Z) / witR4 q ε))) +
          ε ^ 2 * (witC4 q ε * witR4 q ε * Real.sinh (witR4 q ε * Z)) = 0 := by
        have hr4_ne : witR4 q ε ≠ 0 := pow_ne_zero (q - 1) he_ne
        field_simp [hr4_ne]; linear_combination witC4 q ε * Real.sinh (witR4 q ε * Z) * hr4_sq
      linarith
    dsimp only [witP]
    simpa only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow] using ofReal_alg_eq hreal
  have hlapW : ∀ Z, anisotropicLaplacian (witK q ε * 1) (witK q ε * 0) ε (witW ε) Z =
      (witL1 q ε : ℂ) * witW ε Z := fun Z ↦ by
    rw [anisotropicLaplacian_apply, hweq, hdW2 Z, Complex.ofReal_pow]
    linear_combination witW ε Z * hL1C
  rw [isRescaledINSENormalMode_def]; dsimp only; rw [hweq]
  refine ⟨fun Z _ ↦ ?_, fun Z _ ↦ ?_, fun Z _ ↦ ?_, fun Z _ ↦ ?_, fun Z _ ↦ ?_⟩
  · rw [hlapU Z]; dsimp only [witV]; simp only [mul_one, Complex.ofReal_mul]; ring
  · rw [anisotropicLaplacian_apply, hweq, hdV2 Z]
    have hid : ∀ f g : ℝ → ℂ, -((witK q ε : ℂ) ^ 2) *
          (Complex.I * (witK q ε : ℂ) * f Z - ((ε * witL1 q ε : ℝ) : ℂ) * g Z) +
          (ε : ℂ) ^ 2 * (Complex.I * (witK q ε : ℂ) * deriv (deriv f) Z -
            ((ε * witL1 q ε : ℝ) : ℂ) * deriv (deriv g) Z) =
        Complex.I * (witK q ε : ℂ) *
          anisotropicLaplacian (witK q ε * 1) (witK q ε * 0) ε f Z -
        ((ε * witL1 q ε : ℝ) : ℂ) *
          anisotropicLaplacian (witK q ε * 1) (witK q ε * 0) ε g Z := fun f g ↦ by
      rw [anisotropicLaplacian_apply, anisotropicLaplacian_apply, hweq]; ring
    dsimp only [witV]
    rw [hid (witP q ε) (witU q ε), hlapP Z, hlapU Z]
    have hcoeff : ε * (witL1 q ε * witC1 q ε) +
        ε ^ 2 * (witL1 q ε) ^ 2 * (ε ^ ((3 : ℝ) / 2) * (witOm ε) ^ 2) =
        -(ε ^ ((3 : ℝ) / 2) * (witOm ε) ^ 2) := by
      have hterm1 : ε * (witL1 q ε * (witRaHat q ε / witDenom q ε)) =
          -(ε ^ ((3 : ℝ) / 2) * (witOm ε) ^ 2) + ε ^ ((3 : ℝ) / 2) * (witL1 q ε) ^ 3 := by
        have h1 : ε * (witL1 q ε / witDenom q ε) = -(ε ^ 3) := by
          rw [hL1_den]; field_simp [hden_ne]
        calc ε * (witL1 q ε * (witRaHat q ε / witDenom q ε))
            = (ε * (witL1 q ε / witDenom q ε)) * witRaHat q ε := by ring
          _ = -(ε ^ ((3 : ℝ) / 2) * (witRaHat q ε * ε ^ ((3 : ℝ) / 2))) := by
              rw [h1, ← rpow_32_sq hε]; ring
          _ = -(ε ^ ((3 : ℝ) / 2) * (witOm ε) ^ 2) + ε ^ ((3 : ℝ) / 2) * (witL1 q ε) ^ 3 := by
              rw [hRa_eq, hom2]; ring
      have hterm2 : ε ^ ((3 : ℝ) / 2) * (witL1 q ε) ^ 3 =
          -((ε * (witK q ε) ^ 2 * ε ^ ((1 : ℝ) / 2) * (witL1 q ε) ^ 2) +
            ε ^ 2 * (witL1 q ε) ^ 2 * (ε ^ ((3 : ℝ) / 2) * (witOm ε) ^ 2)) := by
        have hL1c : witL1 q ε = -((witK q ε) ^ 2 + ε ^ 2 * (witOm ε) ^ 2) := by
          rw [← hL1_eq]; ring
        calc ε ^ ((3 : ℝ) / 2) * (witL1 q ε) ^ 3
            = ε ^ ((3 : ℝ) / 2) * witL1 q ε * (witL1 q ε) ^ 2 := by ring
          _ = -(ε ^ ((3 : ℝ) / 2) * (witK q ε) ^ 2 * (witL1 q ε) ^ 2 +
              ε ^ ((3 : ℝ) / 2) * ε ^ 2 * (witOm ε) ^ 2 * (witL1 q ε) ^ 2) := by
              rw [hL1c]; ring
          _ = _ := by rw [rpow_32_eq hε]; ring
      dsimp only [witC1]; linear_combination hterm1 + hterm2
    have hcoeffC : (ε : ℂ) * ((witL1 q ε : ℂ) * (witC1 q ε : ℂ)) +
        (ε : ℂ) ^ 2 * (witL1 q ε : ℂ) ^ 2 *
          (((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (witOm ε : ℂ) ^ 2) =
        -(((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (witOm ε : ℂ) ^ 2) := by exact_mod_cast hcoeff
    dsimp only [witU]
    simp only [mul_zero, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_div] at hcoeffC ⊢
    have homC : (witOm ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom_ne
    field_simp [homC]
    linear_combination -(Complex.I * (witK q ε : ℂ) *
      ((Real.sin (witOm ε * Z) : ℝ) : ℂ)) * hcoeffC
  · rw [hlapW Z, hdP1 Z]
    have hreal : witK q ε ^ 2 * ε ^ ((1 : ℝ) / 2) * (witL1 q ε * Real.cos (witOm ε * Z)) +
        witRaHat q ε / 1 *
          ((Real.cos (witOm ε * Z) - Real.cosh (witR4 q ε * Z)) / witDenom q ε) -
        (witC1 q ε * Real.cos (witOm ε * Z) + witC4 q ε * Real.cosh (witR4 q ε * Z)) = 0 := by
      dsimp only [witC1, witC4]; field_simp [hden_ne]; ring
    have hcoeffP : ((witK q ε ^ 2 * ε ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ((witL1 q ε : ℂ) * witW ε Z) +
        ((witRaHat q ε / 1 : ℝ) : ℂ) * witTheta q ε Z -
        ((witC1 q ε * Real.cos (witOm ε * Z) +
          witC4 q ε * Real.cosh (witR4 q ε * Z) : ℝ) : ℂ) = 0 := by
      dsimp only [witW, witTheta]
      simpa only [Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_sub] using ofReal_alg_eq hreal
    rw [hcoeffP, mul_zero]
  · rw [hdT2 Z]
    rcases hq with rfl | rfl
    · have hbool : decide (1 = 2) = false := by decide
      rw [hbool]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hk1 : (ε ^ 2 * (witK 1 ε) ^ (-2 : ℤ) : ℝ) = 1 := by
        dsimp only [witK]; rw [pow_one]; field_simp [he_ne]
      have hd1 : witDenom 1 ε = (witOm ε) ^ 2 + 1 := by
        dsimp only [witDenom, witR4]; rw [hom2]; norm_num
      have h0 : witW ε Z + ((1 / 1 : ℝ) : ℂ) *
          (((ε ^ 2 * (witK 1 ε) ^ (-2 : ℤ) : ℝ) : ℂ) *
            (((-(witOm ε) ^ 2 * Real.cos (witOm ε * Z) -
              (witR4 1 ε) ^ 2 * Real.cosh (witR4 1 ε * Z)) / witDenom 1 ε : ℝ) : ℂ) -
            witTheta 1 ε Z) = 0 := by
        dsimp only [witW, witTheta]
        rw [hk1, show witR4 1 ε = 1 by simp [witR4]]
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one]
        have hdenC : (witDenom 1 ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne
        have hd1C : (witDenom 1 ε : ℂ) = (witOm ε : ℂ) ^ 2 + 1 := by exact_mod_cast hd1
        field_simp [hdenC]; linear_combination ((Real.cos (witOm ε * Z) : ℝ) : ℂ) * hd1C
      rw [h0, mul_zero]
    · have hbool : decide (2 = 2) = true := by decide
      rw [hbool]; simp only [↓reduceIte]
      have hk2 : (witK 2 ε) ^ 2 / ε ^ 2 = (witR4 2 ε) ^ 2 := by
        dsimp only [witK, witR4]; field_simp [he_ne]; ring
      have hd2 : witDenom 2 ε = (witOm ε) ^ 2 + (witR4 2 ε) ^ 2 := by
        dsimp only [witDenom]; rw [hom2]
      have h0 : witW ε Z + ((1 / 1 : ℝ) : ℂ) *
          ((((-(witOm ε) ^ 2 * Real.cos (witOm ε * Z) -
              (witR4 2 ε) ^ 2 * Real.cosh (witR4 2 ε * Z)) / witDenom 2 ε : ℝ) : ℂ) -
            (((witK 2 ε) ^ 2 / ε ^ 2 : ℝ) : ℂ) * witTheta 2 ε Z) = 0 := by
        rw [hk2]; dsimp only [witW, witTheta]
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one]
        have hdenC : (witDenom 2 ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne
        have hd2C : (witDenom 2 ε : ℂ) = (witOm ε : ℂ) ^ 2 + (witR4 2 ε : ℂ) ^ 2 := by
          exact_mod_cast hd2
        field_simp [hdenC]; linear_combination ((Real.cos (witOm ε * Z) : ℝ) : ℂ) * hd2C
      rw [h0, mul_zero]
  · rw [hdW1 Z]; dsimp only [witU]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one]
    linear_combination -((witK q ε : ℂ) ^ 2 * ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
      (witOm ε : ℂ) * ((Real.sin (witOm ε * Z) : ℝ) : ℂ)) * Complex.I_sq

private lemma wit_L1_tendsto (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Tendsto (witL1 q) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h2q : Tendsto (fun ε : ℝ ↦ ε ^ (2 * q)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hq0 : 0 < 2 * q := by rcases hq with rfl | rfl <;> norm_num
    simpa [zero_pow hq0.ne'] using
      ((continuous_pow (2 * q) : Continuous (fun ε : ℝ ↦ ε ^ (2 * q))).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have h := (h2q.add (tendsto_rpow_zero_right ((7 : ℝ) / 2) (by norm_num))).neg
  rw [add_zero, neg_zero] at h; exact h

private lemma wit_tendsto_common (q : ℕ) (hq : q = 1 ∨ q = 2) (Z : ℝ) :
    let F := nhdsWithin (0 : ℝ) (Ioi 0)
    Tendsto (witRaHat q) F (nhds 1) ∧
    Tendsto (fun ε ↦ (witRaHat q ε - 1) / ε ^ ((3 : ℝ) / 2)) F (nhds 0) ∧
    Tendsto (fun ε ↦ (witU q ε Z / (witK q ε : ℂ) - 0) / ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
      F (nhds 0) ∧
    Tendsto (fun ε ↦ witW ε Z) F (nhds 1) ∧
    Tendsto (fun ε ↦ deriv (witW ε) Z) F (nhds 0) ∧
    Tendsto (fun ε ↦ ((ε * witL1 q ε : ℝ) : ℂ) * (witU q ε Z / (witK q ε : ℂ)) /
      ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) F (nhds 0) ∧
    (∃ M : ℝ, ∀ᶠ ε in F,
      ‖deriv (deriv (witU q ε)) Z / (witK q ε : ℂ)‖ ≤ M ∧
      ‖deriv (deriv (witW ε)) Z‖ ≤ M) ∧
    Tendsto (fun ε ↦ ((ε * witL1 q ε : ℝ) : ℂ) *
      (deriv (deriv (witU q ε)) Z / (witK q ε : ℂ))) F (nhds 0) := by
  intro F
  have hL1 := wit_L1_tendsto q hq
  have hL1_div : Tendsto (fun ε ↦ witL1 q ε / ε) F (nhds 0) := by
    have hq1 : 0 < 2 * q - 1 := by rcases hq with rfl | rfl <;> norm_num
    have hp : Tendsto (fun ε : ℝ ↦ ε ^ (2 * q - 1)) F (nhds 0) := by
      simpa [zero_pow hq1.ne'] using
        ((continuous_pow (2 * q - 1) : Continuous (fun ε : ℝ ↦ ε ^ (2 * q - 1))).tendsto
          0).mono_left nhdsWithin_le_nhds
    have h1 := (hp.add (tendsto_rpow_zero_right ((5 : ℝ) / 2) (by norm_num))).neg
    rw [add_zero, neg_zero] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    dsimp only [witL1]
    have h1a : ε ^ (2 * q) / ε = ε ^ (2 * q - 1) := by
      rcases hq with rfl | rfl <;> (norm_num; field_simp [he.ne'])
    have h1b : ε ^ ((7 : ℝ) / 2) / ε = ε ^ ((5 : ℝ) / 2) := by
      rw [div_eq_iff he.ne', show (7 : ℝ) / 2 = (5 : ℝ) / 2 + 1 by norm_num, Real.rpow_add he,
        Real.rpow_one]
    rw [neg_div, add_div, h1a, h1b]
  have hRa_sub : Tendsto (fun ε ↦ (witRaHat q ε - 1) / ε ^ ((3 : ℝ) / 2)) F (nhds 0) := by
    have h0 : Tendsto (fun ε ↦ -(witL1 q ε / ε) ^ 3) F (nhds 0) := by
      have h := (hL1_div.pow 3).neg; simpa using h
    refine h0.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    dsimp only [witRaHat]
    have he3' : ε ^ (-(3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add he]; norm_num
    rw [sub_sub_cancel_left, div_pow]
    have h1 : witL1 q ε ^ 3 / ε ^ 3 =
        ε ^ (-(3 : ℝ) / 2) * witL1 q ε ^ 3 / ε ^ ((3 : ℝ) / 2) := by
      rw [div_eq_div_iff (pow_ne_zero 3 he.ne') (Real.rpow_pos_of_pos he _).ne']
      calc witL1 q ε ^ 3 * ε ^ ((3 : ℝ) / 2)
          = (ε ^ (-(3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2)) * witL1 q ε ^ 3 * ε ^ ((3 : ℝ) / 2) := by
            rw [he3', one_mul]
        _ = ε ^ (-(3 : ℝ) / 2) * witL1 q ε ^ 3 * ε ^ 3 := by rw [← rpow_32_sq he]; ring
    rw [h1]; simp only [neg_div]
  have hRa : Tendsto (witRaHat q) F (nhds 1) := by
    have h := (hRa_sub.mul (tendsto_rpow_zero_right ((3 : ℝ) / 2) (by norm_num))).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_mul, zero_add] at h
    exact h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ by
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne', sub_add_cancel])
  have hom_lim : Tendsto witOm F (nhds 0) := tendsto_rpow_zero_right ((3 : ℝ) / 4) (by norm_num)
  have hsin_lim : Tendsto (fun ε ↦ Real.sin (witOm ε * Z)) F (nhds 0) := by
    have h := (Real.continuous_sin.tendsto (0 * Z)).comp (hom_lim.mul_const Z)
    rwa [zero_mul, Real.sin_zero] at h
  have hcos_lim : Tendsto (fun ε ↦ Real.cos (witOm ε * Z)) F (nhds 1) := by
    have h := (Real.continuous_cos.tendsto (0 * Z)).comp (hom_lim.mul_const Z)
    rwa [zero_mul, Real.cos_zero] at h
  have hu_exp : Tendsto (fun ε ↦ (witU q ε Z / (witK q ε : ℂ) - 0) /
      ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) F (nhds 0) := by
    have hprod := hom_lim.mul hsin_lim; rw [mul_zero] at hprod
    have hlim := (tendsto_const_nhds (x := -Complex.I)).mul
      ((Complex.continuous_ofReal.tendsto 0).comp hprod)
    rw [Complex.ofReal_zero, mul_zero] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    have hkC : (witK q ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos he q).ne'
    have he32 : ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos he _).ne'
    dsimp only [Function.comp_apply, witU]; simp only [sub_zero, Complex.ofReal_mul]
    rw [mul_comm (witOm ε) Z]; field_simp [hkC, he32]
  have hw_lim : Tendsto (fun ε ↦ witW ε Z) F (nhds 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp hcos_lim
    rwa [Complex.ofReal_one] at h
  have hdw_lim : Tendsto (fun ε ↦ deriv (witW ε) Z) F (nhds 0) := by
    have hprod := (hom_lim.mul hsin_lim).neg; rw [mul_zero, neg_zero] at hprod
    have hlim := (Complex.continuous_ofReal.tendsto 0).comp hprod
    rw [Complex.ofReal_zero] at hlim
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦
      ((wit_derivs q (mem_Ioi.mp hε)).2.1 Z).symm)
  have hu_d2 : Tendsto (fun ε ↦ deriv (deriv (witU q ε)) Z / (witK q ε : ℂ)) F (nhds 0) := by
    have h0 : Tendsto (fun ε ↦ -(witOm ε) ^ 2 *
        (ε ^ ((3 : ℝ) / 2) * witOm ε * Real.sin (witOm ε * Z))) F (nhds 0) := by
      have h := (hom_lim.pow 2).neg.mul
        (((tendsto_rpow_zero_right ((3 : ℝ) / 2) (by norm_num)).mul hom_lim).mul hsin_lim)
      simpa using h
    have hlim := (tendsto_const_nhds (x := -Complex.I)).mul
      ((Complex.continuous_ofReal.tendsto 0).comp h0)
    rw [Complex.ofReal_zero, mul_zero] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    have hkC : (witK q ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos he q).ne'
    dsimp only [Function.comp_apply]; rw [(wit_derivs q he).2.2.2.1 Z]; dsimp only [witU]
    simp only [Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul]
    rw [mul_comm (witOm ε) Z]; field_simp [hkC]
  have hw_d2 : Tendsto (fun ε ↦ deriv (deriv (witW ε)) Z) F (nhds 0) := by
    have h0' : Tendsto (fun ε ↦ -(witOm ε) ^ 2) F (nhds 0) := by simpa using (hom_lim.pow 2).neg
    have h0 : Tendsto (fun ε ↦ -((witOm ε ^ 2 : ℝ) : ℂ)) F (nhds 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp h0').congr fun ε ↦ by
        dsimp only [Function.comp_apply]; rw [Complex.ofReal_neg]
    have hlim := h0.mul hw_lim; rw [zero_mul] at hlim
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦
      ((wit_derivs q (mem_Ioi.mp hε)).2.2.1 Z).symm)
  have heL1 : Tendsto (fun ε ↦ ((ε * witL1 q ε : ℝ) : ℂ)) F (nhds 0) := by
    have hprod := (tendsto_id.mono_left nhdsWithin_le_nhds).mul hL1; rw [mul_zero] at hprod
    have h := (Complex.continuous_ofReal.tendsto 0).comp hprod; rwa [Complex.ofReal_zero] at h
  have hv_corr : Tendsto (fun ε ↦ ((ε * witL1 q ε : ℝ) : ℂ) * (witU q ε Z / (witK q ε : ℂ)) /
      ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) F (nhds 0) := by
    have h := heL1.mul hu_exp; rw [zero_mul] at h
    exact h.congr fun ε ↦ by rw [sub_zero, mul_div_assoc]
  have hbound : ∃ M : ℝ, ∀ᶠ ε in F,
      ‖deriv (deriv (witU q ε)) Z / (witK q ε : ℂ)‖ ≤ M ∧ ‖deriv (deriv (witW ε)) Z‖ ≤ M := by
    refine ⟨1, ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp hu_d2) 1 zero_lt_one,
      (Metric.tendsto_nhds.mp hw_d2) 1 zero_lt_one] with ε h1 h2
    rw [dist_zero_right] at h1 h2; exact ⟨h1.le, h2.le⟩
  refine ⟨hRa, hRa_sub, hu_exp, hw_lim, hdw_lim, hv_corr, hbound, ?_⟩
  have h := heL1.mul hu_d2; rwa [zero_mul] at h

/-! ### Case (iii) & Case (iv) Two-Scale Expansion Verification -/

private lemma wit_small_nhds : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), ε < 1 :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)

private lemma wit_small_om_eps (Z : ℝ) :
    (∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), |witOm ε * Z| ≤ 1) ∧
    (∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), |ε * Z| ≤ 1) := by
  have hom_lim : Tendsto witOm (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_rpow_zero_right ((3 : ℝ) / 4) (by norm_num)
  have hid_lim : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [(Metric.tendsto_nhds.mp hom_lim) (1 / (|Z| + 1)) (by positivity)] with ε hr
    rw [dist_zero_right, Real.norm_eq_abs] at hr; rw [abs_mul]
    calc |witOm ε| * |Z| ≤ (1 / (|Z| + 1)) * |Z| := mul_le_mul_of_nonneg_right hr.le (abs_nonneg _)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith [abs_nonneg Z]
  · filter_upwards [(Metric.tendsto_nhds.mp hid_lim) (1 / (|Z| + 1)) (by positivity)] with ε hr
    rw [dist_zero_right, Real.norm_eq_abs] at hr; rw [abs_mul]
    calc |ε| * |Z| ≤ (1 / (|Z| + 1)) * |Z| := mul_le_mul_of_nonneg_right hr.le (abs_nonneg _)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith [abs_nonneg Z]

private lemma wit_sinc_taylor3_tendsto (Z : ℝ) :
    let F := nhdsWithin (0 : ℝ) (Ioi 0)
    Tendsto (fun ε ↦ (Real.sin (witOm ε * Z) / witOm ε - Z) / ε ^ ((3 : ℝ) / 2))
      F (nhds (-(Z ^ 3 / 6))) ∧
    Tendsto (fun ε ↦ Real.sin (witOm ε * Z) / witOm ε) F (nhds Z) := by
  intro F
  have hsmall_om := (wit_small_om_eps Z).1
  have hrem_zero : Tendsto (fun ε ↦
      (Real.sin (witOm ε * Z) / witOm ε - Z) / ε ^ ((3 : ℝ) / 2) + Z ^ 3 / 6) F (nhds 0) := by
    refine tendsto_zero_of_abs_le
        (g := fun ε ↦ ε ^ ((3 : ℝ) / 2) * |Z| ^ 5 / 20) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hsmall_om] with ε hε hx1
      have he : 0 < ε := mem_Ioi.mp hε
      have hom_pos : 0 < witOm ε := Real.rpow_pos_of_pos he _
      have he32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos he _
      have hom2 : (witOm ε) ^ 2 = ε ^ ((3 : ℝ) / 2) := by
        dsimp only [witOm]; rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
      have hid : (Real.sin (witOm ε * Z) / witOm ε - Z) / ε ^ ((3 : ℝ) / 2) + Z ^ 3 / 6 =
          (Real.sin (witOm ε * Z) - (witOm ε * Z - (witOm ε * Z) ^ 3 / 6)) /
            (witOm ε * ε ^ ((3 : ℝ) / 2)) := by
        field_simp [hom_pos.ne', he32_pos.ne']; rw [← hom2]; ring
      rw [hid, abs_div, abs_of_pos (mul_pos hom_pos he32_pos)]
      calc |Real.sin (witOm ε * Z) - (witOm ε * Z - (witOm ε * Z) ^ 3 / 6)| /
            (witOm ε * ε ^ ((3 : ℝ) / 2))
          ≤ (|witOm ε * Z| ^ 5 / 20) / (witOm ε * ε ^ ((3 : ℝ) / 2)) :=
            div_le_div_of_nonneg_right (sin_taylor3_bound hx1) (by positivity)
        _ = ε ^ ((3 : ℝ) / 2) * |Z| ^ 5 / 20 := by
            rw [abs_mul, abs_of_pos hom_pos, mul_pow, ← hom2]
            field_simp [hom_pos.ne']
    · simpa using ((tendsto_rpow_zero_right ((3 : ℝ) / 2) (by norm_num)).mul_const
        (|Z| ^ 5)).div_const 20
  have h1 : Tendsto (fun ε ↦ (Real.sin (witOm ε * Z) / witOm ε - Z) / ε ^ ((3 : ℝ) / 2))
      F (nhds (-(Z ^ 3 / 6))) := by
    have h := hrem_zero.sub (tendsto_const_nhds (x := Z ^ 3 / 6)); rw [zero_sub] at h
    exact h.congr fun ε ↦ by ring
  refine ⟨h1, ?_⟩
  have h2 := (h1.mul (tendsto_rpow_zero_right ((3 : ℝ) / 2) (by norm_num))).add
    (tendsto_const_nhds (x := Z))
  rw [mul_zero, zero_add] at h2
  exact h2.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ by
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne', sub_add_cancel])

private lemma wit_expansion_case3 (Z : ℝ) :
    let F := nhdsWithin (0 : ℝ) (Ioi 0)
    let p₀ : ℝ → ℂ := fun t ↦ ((t - Real.sinh t : ℝ) : ℂ)
    let p₁ : ℝ → ℂ := fun t ↦ ((-(t - Real.sinh t) - t ^ 3 / 6 : ℝ) : ℂ)
    let θ₀ : ℝ → ℂ := fun t ↦ ((1 - Real.cosh t : ℝ) : ℂ)
    Tendsto (fun ε ↦ (witP 1 ε Z - p₀ Z) / ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) F (nhds (p₁ Z)) ∧
    Tendsto (fun ε ↦ (witV 1 ε Z / (witK 1 ε : ℂ) - Complex.I * p₀ Z) /
      ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) F (nhds (Complex.I * p₁ Z)) ∧
    Tendsto (fun ε ↦ deriv (witP 1 ε) Z) F (nhds (deriv p₀ Z)) ∧
    Tendsto (fun ε ↦ witTheta 1 ε Z) F (nhds (θ₀ Z)) ∧
    Tendsto (fun ε ↦ deriv (deriv (witTheta 1 ε)) Z) F (nhds (deriv (deriv θ₀) Z)) ∧
    (∃ M : ℝ, ∀ᶠ ε in F, ‖deriv (deriv (witV 1 ε)) Z / (witK 1 ε : ℂ)‖ ≤ M) := by
  intro F p₀ p₁ θ₀
  obtain ⟨hRa, hRa_sub, _, _, _, hv_corr, _, hv_d2_corr⟩ := wit_tendsto_common 1 (Or.inl rfl) Z
  obtain ⟨hsinc_sub, hsinc⟩ := wit_sinc_taylor3_tendsto Z
  have hom_lim : Tendsto witOm F (nhds 0) := tendsto_rpow_zero_right ((3 : ℝ) / 4) (by norm_num)
  have he32 : Tendsto (fun ε : ℝ ↦ ε ^ ((3 : ℝ) / 2)) F (nhds 0) :=
    tendsto_rpow_zero_right ((3 : ℝ) / 2) (by norm_num)
  have hden1 : Tendsto (witDenom 1) F (nhds 1) := by
    have h := he32.add (tendsto_const_nhds (x := (1 : ℝ))); rw [zero_add] at h
    exact h.congr fun ε ↦ by simp [witDenom, witR4]
  have hL1 := wit_L1_tendsto 1 (Or.inl rfl)
  have hdelta_sub : Tendsto (fun ε ↦ (witK 1 ε ^ 2 * ε ^ ((1 : ℝ) / 2) * witL1 1 ε) /
      ε ^ ((3 : ℝ) / 2)) F (nhds 0) := by
    have h1 := (tendsto_id.mono_left nhdsWithin_le_nhds).mul hL1; rw [mul_zero] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    dsimp only [id_eq, witK]; rw [pow_one]; field_simp [(Real.rpow_pos_of_pos he _).ne']
    rw [rpow_32_eq he]; ring
  have hc4_sub : Tendsto (fun ε ↦ (witC4 1 ε + 1) / ε ^ ((3 : ℝ) / 2)) F (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hRa_sub).div hden1 (by norm_num)
    rw [sub_zero, div_one] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    have he32_ne : ε ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos he _).ne'
    have hden_ne : witDenom 1 ε ≠ 0 := (by dsimp only [witDenom]; positivity : 0 < witDenom 1 ε).ne'
    have hd1 : witDenom 1 ε = ε ^ ((3 : ℝ) / 2) + 1 := by simp [witDenom, witR4]
    dsimp only [Pi.div_apply, Pi.sub_apply, witC4]; field_simp [he32_ne, hden_ne]
    linear_combination -hd1
  have hc1_sub : Tendsto (fun ε ↦ (witC1 1 ε - 1) / ε ^ ((3 : ℝ) / 2)) F (nhds (-1)) := by
    have h := hc4_sub.neg.add hdelta_sub; rw [add_zero] at h
    exact h.congr fun ε ↦ by dsimp only [witC1, witC4]; ring
  have hp_expR : Tendsto (fun ε ↦ ((witP 1 ε Z).re - (Z - Real.sinh Z)) / ε ^ ((3 : ℝ) / 2))
      F (nhds (-(Z - Real.sinh Z) - Z ^ 3 / 6)) := by
    have h := ((hc1_sub.mul hsinc).add hsinc_sub).add (hc4_sub.mul_const (Real.sinh Z))
    rw [show -1 * Z + -(Z ^ 3 / 6) + 1 * Real.sinh Z = -(Z - Real.sinh Z) - Z ^ 3 / 6 by ring] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he32_ne : ε ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne'
    have hr1 : witR4 1 ε = 1 := by simp [witR4]
    dsimp only [witP]; rw [Complex.ofReal_re, hr1, div_one]; field_simp [he32_ne]; ring
  have hp_exp : Tendsto (fun ε ↦ (witP 1 ε Z - p₀ Z) / ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
      F (nhds (p₁ Z)) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp hp_expR).congr fun ε ↦ ?_
    dsimp only [Function.comp_apply, p₀, p₁, witP]
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_re]
  have hv_exp : Tendsto (fun ε ↦ (witV 1 ε Z / (witK 1 ε : ℂ) - Complex.I * p₀ Z) /
      ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) F (nhds (Complex.I * p₁ Z)) := by
    have h := ((tendsto_const_nhds (x := Complex.I)).mul hp_exp).sub hv_corr; rw [sub_zero] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hkC : (witK 1 ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (mem_Ioi.mp hε) 1).ne'
    dsimp only [witV]; field_simp [hkC]; ring
  have hc4_lim : Tendsto (witC4 1) F (nhds (-1)) := by
    have h := hRa.neg.div hden1 (by norm_num); rw [div_one] at h
    exact h.congr fun ε ↦ by simp [witC4, neg_div]
  have hc1_lim : Tendsto (witC1 1) F (nhds 1) := by
    have h := ((hc1_sub.mul he32).add (tendsto_const_nhds (x := (1 : ℝ))))
    rw [mul_zero, zero_add] at h
    exact h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ by
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (mem_Ioi.mp hε) _).ne', sub_add_cancel])
  have hcos_lim : Tendsto (fun ε ↦ Real.cos (witOm ε * Z)) F (nhds 1) := by
    have h := (Real.continuous_cos.tendsto (0 * Z)).comp (hom_lim.mul_const Z)
    rwa [zero_mul, Real.cos_zero] at h
  have hsin_lim : Tendsto (fun ε ↦ Real.sin (witOm ε * Z)) F (nhds 0) := by
    have h := (Real.continuous_sin.tendsto (0 * Z)).comp (hom_lim.mul_const Z)
    rwa [zero_mul, Real.sin_zero] at h
  have hdp_deriv : deriv p₀ Z = ((1 - Real.cosh Z : ℝ) : ℂ) := by
    have hder := deriv_ofReal_comp ((hasDerivAt_id Z).sub (hasDerivAt_Real_sinh Z))
    exact hder
  have hdp_lim : Tendsto (fun ε ↦ deriv (witP 1 ε) Z) F (nhds (deriv p₀ Z)) := by
    rw [hdp_deriv]
    have hr := (hc1_lim.mul hcos_lim).add (hc4_lim.mul_const (Real.cosh Z))
    rw [mul_one, show 1 + -1 * Real.cosh Z = 1 - Real.cosh Z by ring] at hr
    refine ((Complex.continuous_ofReal.tendsto _).comp hr).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    dsimp only [Function.comp_apply]; rw [(wit_derivs 1 (mem_Ioi.mp hε)).2.2.2.2.1 Z]
    exact ofReal_alg_eq (by simp [witR4])
  have hθ_lim : Tendsto (fun ε ↦ witTheta 1 ε Z) F (nhds (θ₀ Z)) := by
    have hr := (hcos_lim.sub (tendsto_const_nhds (x := Real.cosh Z))).div hden1 (by norm_num)
    rw [div_one] at hr
    exact ((Complex.continuous_ofReal.tendsto _).comp hr).congr fun ε ↦
      ofReal_alg_eq (by simp [witR4])
  have hd2θ_deriv : deriv (deriv θ₀) Z = ((-Real.cosh Z : ℝ) : ℂ) := by
    have hd1 : deriv θ₀ = fun t ↦ ((-Real.sinh t : ℝ) : ℂ) := funext fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.cosh s) (-Real.sinh t) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_Real_cosh t)).congr_deriv (zero_sub _)
      exact deriv_ofReal_comp hd
    rw [hd1]
    have hd2 : HasDerivAt (fun s : ℝ ↦ -Real.sinh s) (-Real.cosh Z) Z :=
      (hasDerivAt_Real_sinh Z).neg
    exact deriv_ofReal_comp hd2
  have hd2θ_lim :
      Tendsto (fun ε ↦ deriv (deriv (witTheta 1 ε)) Z) F (nhds (deriv (deriv θ₀) Z)) := by
    rw [hd2θ_deriv]
    have hom2_lim : Tendsto (fun ε ↦ (witOm ε) ^ 2) F (nhds 0) := by simpa using hom_lim.pow 2
    have hr := ((hom2_lim.neg.mul hcos_lim).sub (tendsto_const_nhds (x := Real.cosh Z))).div
      hden1 (by norm_num)
    rw [neg_zero, zero_mul, zero_sub, div_one] at hr
    refine ((Complex.continuous_ofReal.tendsto _).comp hr).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    dsimp only [Function.comp_apply]; rw [(wit_derivs 1 (mem_Ioi.mp hε)).2.2.2.2.2.2.1 Z]
    exact ofReal_alg_eq (by simp [witR4])
  have hd2p_lim : Tendsto (fun ε ↦ deriv (deriv (witP 1 ε)) Z)
      F (nhds ((-Real.sinh Z : ℝ) : ℂ)) := by
    have hr := (((hc1_lim.mul hom_lim).mul hsin_lim).neg).add (hc4_lim.mul_const (Real.sinh Z))
    simp only [mul_zero, neg_zero, zero_add, neg_one_mul] at hr
    refine ((Complex.continuous_ofReal.tendsto _).comp hr).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    dsimp only [Function.comp_apply]; rw [(wit_derivs 1 (mem_Ioi.mp hε)).2.2.2.2.2.1 Z]
    exact ofReal_alg_eq (by simp [witR4])
  have hd2v_bound : ∃ M : ℝ, ∀ᶠ ε in F, ‖deriv (deriv (witV 1 ε)) Z / (witK 1 ε : ℂ)‖ ≤ M := by
    have hv_lim : Tendsto (fun ε ↦ deriv (deriv (witV 1 ε)) Z / (witK 1 ε : ℂ)) F
        (nhds (Complex.I * ((-Real.sinh Z : ℝ) : ℂ))) := by
      have h := ((tendsto_const_nhds (x := Complex.I)).mul hd2p_lim).sub hv_d2_corr
      rw [sub_zero] at h
      refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      have he : 0 < ε := mem_Ioi.mp hε
      have hkC : (witK 1 ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos he 1).ne'
      dsimp only; rw [(wit_derivs 1 he).2.2.2.2.2.2.2 Z]; field_simp [hkC]
    refine ⟨‖Complex.I * ((-Real.sinh Z : ℝ) : ℂ)‖ + 1, ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp hv_lim) 1 zero_lt_one] with ε h1
    rw [dist_eq_norm] at h1
    linarith [norm_le_norm_sub_add (deriv (deriv (witV 1 ε)) Z / (witK 1 ε : ℂ))
      (Complex.I * ((-Real.sinh Z : ℝ) : ℂ)), h1.le]
  exact ⟨hp_exp, hv_exp, hdp_lim, hθ_lim, hd2θ_lim, hd2v_bound⟩

private lemma wit_expansion_case4 (Z : ℝ) :
    let F := nhdsWithin (0 : ℝ) (Ioi 0)
    let p₀ : ℝ → ℂ := fun t ↦ ((-(t ^ 3 / 6) : ℝ) : ℂ)
    let p₁ : ℝ → ℂ := fun t ↦ ((t ^ 5 / 120 : ℝ) : ℂ)
    let θ₀ : ℝ → ℂ := fun t ↦ ((-(t ^ 2 / 2) : ℝ) : ℂ)
    Tendsto (fun ε ↦ (witP 2 ε Z - p₀ Z) / ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) F (nhds (p₁ Z)) ∧
    Tendsto (fun ε ↦ (witV 2 ε Z / (witK 2 ε : ℂ) - Complex.I * p₀ Z) /
      ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) F (nhds (Complex.I * p₁ Z)) ∧
    Tendsto (fun ε ↦ deriv (witP 2 ε) Z) F (nhds (deriv p₀ Z)) ∧
    Tendsto (fun ε ↦ witTheta 2 ε Z) F (nhds (θ₀ Z)) ∧
    Tendsto (fun ε ↦ deriv (deriv (witTheta 2 ε)) Z) F (nhds (deriv (deriv θ₀) Z)) ∧
    (∃ M : ℝ, ∀ᶠ ε in F, ‖deriv (deriv (witV 2 ε)) Z / (witK 2 ε : ℂ)‖ ≤ M) := by
  intro F p₀ p₁ θ₀
  obtain ⟨hRa, hRa_sub, _, _, _, hv_corr, _, hv_d2_corr⟩ := wit_tendsto_common 2 (Or.inr rfl) Z
  obtain ⟨_, hsinc⟩ := wit_sinc_taylor3_tendsto Z
  have hom_lim : Tendsto witOm F (nhds 0) := tendsto_rpow_zero_right ((3 : ℝ) / 4) (by norm_num)
  have he12 : Tendsto (fun ε : ℝ ↦ ε ^ ((1 : ℝ) / 2)) F (nhds 0) :=
    tendsto_rpow_zero_right ((1 : ℝ) / 2) (by norm_num)
  have he32 : Tendsto (fun ε : ℝ ↦ ε ^ ((3 : ℝ) / 2)) F (nhds 0) :=
    tendsto_rpow_zero_right ((3 : ℝ) / 2) (by norm_num)
  have hid_lim : Tendsto (fun ε : ℝ ↦ ε) F (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨hsmall_om, hsmall_eps⟩ := wit_small_om_eps Z
  have hL1 := wit_L1_tendsto 2 (Or.inr rfl)
  have hratio_den : Tendsto (fun ε ↦ ε ^ ((3 : ℝ) / 2) / witDenom 2 ε) F (nhds 1) := by
    have h1p : Tendsto (fun ε ↦ 1 + ε ^ ((1 : ℝ) / 2)) F (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add he12; rwa [add_zero] at h
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div h1p (by norm_num); rw [div_one] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    have he32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos he _
    have he2_eq : ε ^ 2 = ε ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add he, ← Real.rpow_natCast ε 2]; norm_num
    dsimp only [Pi.div_apply, witDenom]; rw [show witR4 2 ε = ε by simp [witR4], he2_eq]
    field_simp [he32_pos.ne']
  have hθ_err : Tendsto (fun ε ↦ (witTheta 2 ε Z).re + Z ^ 2 / 2) F (nhds 0) := by
    refine tendsto_zero_of_abs_le
        (g := fun ε ↦ ε ^ ((3 : ℝ) / 2) * Z ^ 4 / 16 +
          ε ^ ((5 : ℝ) / 2) * Z ^ 4 / 16) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hsmall_om, hsmall_eps] with ε hε hxom hxeps
      have he : 0 < ε := mem_Ioi.mp hε
      have hom_pos : 0 < witOm ε := Real.rpow_pos_of_pos he _
      have he32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos he _
      have hden_ge : ε ^ ((3 : ℝ) / 2) ≤ witDenom 2 ε := by
        dsimp only [witDenom]; linarith [sq_nonneg (witR4 2 ε)]
      have hden_pos : 0 < witDenom 2 ε := lt_of_lt_of_le he32_pos hden_ge
      have hom2 : (witOm ε) ^ 2 = ε ^ ((3 : ℝ) / 2) := by
        dsimp only [witOm]; rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
      have hd2 : witDenom 2 ε = ε ^ ((3 : ℝ) / 2) + ε ^ 2 := by
        dsimp only [witDenom, witR4]; norm_num
      have hid : (witTheta 2 ε Z).re + Z ^ 2 / 2 =
          ((Real.cos (witOm ε * Z) - (1 - (witOm ε * Z) ^ 2 / 2)) -
            (Real.cosh (ε * Z) - (1 + (ε * Z) ^ 2 / 2))) / witDenom 2 ε := by
        dsimp only [witTheta]; rw [Complex.ofReal_re, show witR4 2 ε = ε by simp [witR4]]
        field_simp [hden_pos.ne']; rw [hd2, ← hom2]; ring
      rw [hid, abs_div, abs_of_pos hden_pos]
      have hnum : |Real.cos (witOm ε * Z) - (1 - (witOm ε * Z) ^ 2 / 2) -
            (Real.cosh (ε * Z) - (1 + (ε * Z) ^ 2 / 2))| ≤
          |witOm ε * Z| ^ 4 / 16 + |ε * Z| ^ 4 / 16 :=
        (abs_sub _ _).trans (add_le_add (cos_taylor4_bound hxom) (cosh_taylor2_bound hxeps))
      calc |Real.cos (witOm ε * Z) - (1 - (witOm ε * Z) ^ 2 / 2) -
              (Real.cosh (ε * Z) - (1 + (ε * Z) ^ 2 / 2))| / witDenom 2 ε
          ≤ (|witOm ε * Z| ^ 4 / 16 + |ε * Z| ^ 4 / 16) / ε ^ ((3 : ℝ) / 2) :=
            div_le_div₀ (by positivity) hnum he32_pos hden_ge
        _ = ε ^ ((3 : ℝ) / 2) * Z ^ 4 / 16 + ε ^ ((5 : ℝ) / 2) * Z ^ 4 / 16 := by
            have hom4 : (witOm ε) ^ 4 = ε ^ ((3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) := by
              rw [show (witOm ε) ^ 4 = ((witOm ε) ^ 2) ^ 2 by ring, hom2]; ring
            have he4 : ε ^ 4 = ε ^ ((3 : ℝ) / 2) * ε ^ ((5 : ℝ) / 2) := by
              rw [← Real.rpow_natCast ε 4, ← Real.rpow_add he]; norm_num
            rw [abs_mul, abs_mul, abs_of_pos hom_pos, abs_of_pos he, mul_pow, mul_pow,
              show |Z| ^ 4 = Z ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)], hom4, he4]
            field_simp [he32_pos.ne']
    · simpa using ((he32.mul_const (Z ^ 4)).div_const 16).add
        (((tendsto_rpow_zero_right ((5 : ℝ) / 2) (by norm_num)).mul_const (Z ^ 4)).div_const 16)
  have hθ_re_lim : Tendsto (fun ε ↦ (witTheta 2 ε Z).re) F (nhds (-(Z ^ 2 / 2))) := by
    have h := hθ_err.sub (tendsto_const_nhds (x := Z ^ 2 / 2)); rw [zero_sub] at h
    exact h.congr fun ε ↦ by ring
  have hθ_lim : Tendsto (fun ε ↦ witTheta 2 ε Z) F (nhds (θ₀ Z)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hθ_re_lim).congr fun ε ↦ by
      dsimp only [witTheta]; rw [Function.comp_apply, Complex.ofReal_re]
  have hd2θ_deriv : deriv (deriv θ₀) Z = -1 := by
    have hd1 : deriv θ₀ = fun t : ℝ ↦ ((-t : ℝ) : ℂ) := funext fun t ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-t) t :=
        (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
      exact deriv_ofReal_comp hd
    rw [hd1]
    have hd2 : HasDerivAt (fun x : ℝ ↦ -x) (-1) Z := (hasDerivAt_id Z).neg
    simpa using deriv_ofReal_comp hd2
  have hd2θ_lim :
      Tendsto (fun ε ↦ deriv (deriv (witTheta 2 ε)) Z) F (nhds (deriv (deriv θ₀) Z)) := by
    rw [hd2θ_deriv]
    have hcos_lim : Tendsto (fun ε ↦ Real.cos (witOm ε * Z)) F (nhds 1) := by
      have h := (Real.continuous_cos.tendsto (0 * Z)).comp (hom_lim.mul_const Z)
      rwa [zero_mul, Real.cos_zero] at h
    have hcosh_lim : Tendsto (fun ε : ℝ ↦ Real.cosh (ε * Z)) F (nhds 1) := by
      have h := (Real.continuous_cosh.tendsto (0 * Z)).comp (hid_lim.mul_const Z)
      rwa [zero_mul, Real.cosh_zero] at h
    have h1p : Tendsto (fun ε ↦ 1 + ε ^ ((1 : ℝ) / 2)) F (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add he12; rwa [add_zero] at h
    have hr := (hcos_lim.neg.sub (he12.mul hcosh_lim)).div h1p (by norm_num)
    rw [zero_mul, sub_zero, div_one] at hr
    have hC := (Complex.continuous_ofReal.tendsto (-1)).comp hr
    rw [Complex.ofReal_neg, Complex.ofReal_one] at hC
    refine hC.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    have he32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos he _
    have hom2 : (witOm ε) ^ 2 = ε ^ ((3 : ℝ) / 2) := by
      dsimp only [witOm]; rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
    have he2_eq : ε ^ 2 = ε ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add he, ← Real.rpow_natCast ε 2]; norm_num
    dsimp only [Function.comp_apply, Pi.div_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
    rw [(wit_derivs 2 he).2.2.2.2.2.2.1 Z]
    refine ofReal_alg_eq ?_
    dsimp only [witDenom]; rw [show witR4 2 ε = ε by simp [witR4], hom2, he2_eq]
    field_simp [he32_pos.ne', show 1 + ε ^ ((1 : ℝ) / 2) ≠ 0 by positivity]
  have hdp_deriv : deriv p₀ Z = ((-(Z ^ 2 / 2) : ℝ) : ℂ) := by
    have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 3 / 6)) (-(Z ^ 2 / 2)) Z :=
      (((hasDerivAt_pow 3 Z).div_const 6).neg).congr_deriv (by ring)
    exact deriv_ofReal_comp hd
  have hdp_lim : Tendsto (fun ε ↦ deriv (witP 2 ε) Z) F (nhds (deriv p₀ Z)) := by
    rw [hdp_deriv]
    have hcos_lim : Tendsto (fun ε ↦ Real.cos (witOm ε * Z)) F (nhds 1) := by
      have h := (Real.continuous_cos.tendsto (0 * Z)).comp (hom_lim.mul_const Z)
      rwa [zero_mul, Real.cos_zero] at h
    have h4 : Tendsto (fun ε : ℝ ↦ witK 2 ε ^ 2) F (nhds 0) := by
      have h : Tendsto (fun ε : ℝ ↦ ε ^ 4) F (nhds 0) := by
        simpa using ((continuous_pow 4 : Continuous (fun ε : ℝ ↦ ε ^ 4)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact h.congr fun ε ↦ by dsimp only [witK]; ring
    have hdelta_lim : Tendsto (fun ε ↦ (witK 2 ε ^ 2 * ε ^ ((1 : ℝ) / 2) * witL1 2 ε) *
        Real.cos (witOm ε * Z)) F (nhds 0) := by
      simpa using ((h4.mul he12).mul hL1).mul hcos_lim
    have hr := (hRa.mul hθ_re_lim).add hdelta_lim; rw [one_mul, add_zero] at hr
    refine ((Complex.continuous_ofReal.tendsto _).comp hr).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    have hden_pos : 0 < witDenom 2 ε := by dsimp only [witDenom]; positivity
    dsimp only [Function.comp_apply]; rw [(wit_derivs 2 he).2.2.2.2.1 Z]
    refine ofReal_alg_eq ?_
    dsimp only [witTheta, witC1, witC4]; rw [Complex.ofReal_re, show witR4 2 ε = ε by simp [witR4]]
    field_simp [hden_pos.ne']; ring
  have hrem_zero : Tendsto (fun ε ↦
      ((Real.sin (witOm ε * Z) / witOm ε - Real.sinh (ε * Z) / ε) -
        (-witDenom 2 ε * (Z ^ 3 / 6) + ε ^ 3 * (Z ^ 5 / 120))) /
        (witDenom 2 ε * ε ^ ((3 : ℝ) / 2))) F (nhds 0) := by
    refine tendsto_zero_of_abs_le
        (g := fun ε ↦ witOm ε * |Z| ^ 6 / 600 + ε * |Z| ^ 5 / 30) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hsmall_om, hsmall_eps] with ε hε hxom hxeps
      have he : 0 < ε := mem_Ioi.mp hε
      have hom_pos : 0 < witOm ε := Real.rpow_pos_of_pos he _
      have he32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos he _
      have hden_ge : ε ^ ((3 : ℝ) / 2) ≤ witDenom 2 ε := by
        dsimp only [witDenom]; linarith [sq_nonneg (witR4 2 ε)]
      have hden_pos : 0 < witDenom 2 ε := lt_of_lt_of_le he32_pos hden_ge
      have hom2 : (witOm ε) ^ 2 = ε ^ ((3 : ℝ) / 2) := by
        dsimp only [witOm]; rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
      have hom4 : (witOm ε) ^ 4 = ε ^ 3 := by
        calc (witOm ε) ^ 4 = ((witOm ε) ^ 2) ^ 2 := by ring
          _ = ε ^ ((3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) := by rw [hom2, sq]
          _ = ε ^ 3 := rpow_32_sq he
      have hd2 : witDenom 2 ε = ε ^ ((3 : ℝ) / 2) + ε ^ 2 := by
        dsimp only [witDenom, witR4]; norm_num
      have hid : (Real.sin (witOm ε * Z) / witOm ε - Real.sinh (ε * Z) / ε) -
            (-witDenom 2 ε * (Z ^ 3 / 6) + ε ^ 3 * (Z ^ 5 / 120)) =
          (Real.sin (witOm ε * Z) - (witOm ε * Z - (witOm ε * Z) ^ 3 / 6 +
              (witOm ε * Z) ^ 5 / 120)) / witOm ε -
            (Real.sinh (ε * Z) - (ε * Z + (ε * Z) ^ 3 / 6)) / ε := by
        field_simp [hom_pos.ne', he.ne']; rw [hd2, ← hom2, ← hom4]; ring
      rw [hid, abs_div, abs_of_pos (mul_pos hden_pos he32_pos)]
      have hnum : |(Real.sin (witOm ε * Z) - (witOm ε * Z - (witOm ε * Z) ^ 3 / 6 +
              (witOm ε * Z) ^ 5 / 120)) / witOm ε -
            (Real.sinh (ε * Z) - (ε * Z + (ε * Z) ^ 3 / 6)) / ε| ≤
          (|witOm ε * Z| ^ 6 / 600) / witOm ε + (|ε * Z| ^ 5 / 30) / ε := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos hom_pos]
          exact div_le_div_of_nonneg_right (sin_taylor5_bound hxom) hom_pos.le
        · rw [abs_div, abs_of_pos he]
          exact div_le_div_of_nonneg_right (sinh_taylor3_bound hxeps) he.le
      calc |(Real.sin (witOm ε * Z) - (witOm ε * Z - (witOm ε * Z) ^ 3 / 6 +
              (witOm ε * Z) ^ 5 / 120)) / witOm ε -
            (Real.sinh (ε * Z) - (ε * Z + (ε * Z) ^ 3 / 6)) / ε| /
              (witDenom 2 ε * ε ^ ((3 : ℝ) / 2))
          ≤ ((|witOm ε * Z| ^ 6 / 600) / witOm ε + (|ε * Z| ^ 5 / 30) / ε) /
              (ε ^ ((3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2)) :=
            div_le_div₀ (by positivity) hnum (mul_pos he32_pos he32_pos)
              (mul_le_mul_of_nonneg_right hden_ge he32_pos.le)
        _ = witOm ε * |Z| ^ 6 / 600 + ε * |Z| ^ 5 / 30 := by
            have hom5 : (witOm ε) ^ 5 = ε ^ 3 * witOm ε := by
              rw [show (witOm ε) ^ 5 = (witOm ε) ^ 4 * witOm ε by ring, hom4]
            rw [abs_mul, abs_mul, abs_of_pos hom_pos, abs_of_pos he,
              mul_pow, mul_pow, rpow_32_sq he]
            field_simp [hom_pos.ne', he.ne']; rw [hom5]; ring
    · simpa using ((hom_lim.mul_const (|Z| ^ 6)).div_const 600).add
        ((hid_lim.mul_const (|Z| ^ 5)).div_const 30)
  have hp_expR : Tendsto (fun ε ↦ ((witP 2 ε Z).re - (-(Z ^ 3 / 6))) / ε ^ ((3 : ℝ) / 2))
      F (nhds (Z ^ 5 / 120)) := by
    have hdelta_p : Tendsto (fun ε ↦
        ((witK 2 ε ^ 2 * ε ^ ((1 : ℝ) / 2) * witL1 2 ε) / ε ^ ((3 : ℝ) / 2)) *
          (Real.sin (witOm ε * Z) / witOm ε)) F (nhds 0) := by
      have hcoeff : Tendsto (fun ε ↦ (witK 2 ε ^ 2 * ε ^ ((1 : ℝ) / 2) * witL1 2 ε) /
          ε ^ ((3 : ℝ) / 2)) F (nhds 0) := by
        have h3 : Tendsto (fun ε : ℝ ↦ ε ^ 3) F (nhds 0) := by
          simpa using ((continuous_pow 3 : Continuous (fun ε : ℝ ↦ ε ^ 3)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        have h1 := h3.mul hL1; rw [mul_zero] at h1
        refine h1.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
        have he : 0 < ε := mem_Ioi.mp hε
        dsimp only [witK]; field_simp [(Real.rpow_pos_of_pos he _).ne']
        rw [rpow_32_eq he]; ring
      have h := hcoeff.mul hsinc; rwa [zero_mul] at h
    have h := ((((hRa_sub.neg.mul_const (Z ^ 3 / 6)).add
        ((hRa.mul hratio_den).mul_const (Z ^ 5 / 120))).add (hRa.mul hrem_zero)).add hdelta_p)
    rw [neg_zero, zero_mul, one_mul, one_mul, mul_zero, zero_add, add_zero, add_zero] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    have he32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos he _
    have hden_pos : 0 < witDenom 2 ε := by dsimp only [witDenom]; positivity
    dsimp only [witP, witC1, witC4]; rw [Complex.ofReal_re, show witR4 2 ε = ε by simp [witR4]]
    field_simp [he32_pos.ne', hden_pos.ne']; rw [← rpow_32_sq he]; ring
  have hp_exp : Tendsto (fun ε ↦ (witP 2 ε Z - p₀ Z) / ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
      F (nhds (p₁ Z)) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp hp_expR).congr fun ε ↦ ?_
    dsimp only [Function.comp_apply, p₀, p₁, witP]
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_re]
  have hv_exp : Tendsto (fun ε ↦ (witV 2 ε Z / (witK 2 ε : ℂ) - Complex.I * p₀ Z) /
      ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) F (nhds (Complex.I * p₁ Z)) := by
    have h := ((tendsto_const_nhds (x := Complex.I)).mul hp_exp).sub hv_corr; rw [sub_zero] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hkC : (witK 2 ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (mem_Ioi.mp hε) 2).ne'
    dsimp only [witV]; field_simp [hkC]; ring
  have hd2p_bound : ∃ M : ℝ, ∀ᶠ ε in F, ‖deriv (deriv (witP 2 ε)) Z‖ ≤ M := by
    refine ⟨8 * |Z| + 6 * |Z|, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp hRa) 1 zero_lt_one,
      (Metric.tendsto_nhds.mp hL1) 1 zero_lt_one, hsmall_om, hsmall_eps,
      wit_small_nhds] with ε hε hRa1 hL1_1 hxom hxeps hε1
    have he : 0 < ε := mem_Ioi.mp hε
    have he32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos he _
    have hom_pos : 0 < witOm ε := Real.rpow_pos_of_pos he _
    have hden_ge : ε ^ ((3 : ℝ) / 2) ≤ witDenom 2 ε := by
      dsimp only [witDenom]; linarith [sq_nonneg (witR4 2 ε)]
    have hden_pos : 0 < witDenom 2 ε := lt_of_lt_of_le he32_pos hden_ge
    rw [dist_eq_norm, Real.norm_eq_abs] at hRa1
    rw [dist_zero_right, Real.norm_eq_abs] at hL1_1
    have hRa_abs : |witRaHat 2 ε| ≤ 2 := by
      have htri := abs_add_le (witRaHat 2 ε - 1) 1
      rw [sub_add_cancel, abs_one] at htri; linarith
    have hC4_abs : |witC4 2 ε| ≤ 2 / ε ^ ((3 : ℝ) / 2) := by
      dsimp only [witC4]; rw [abs_neg, abs_div, abs_of_pos hden_pos]
      exact div_le_div₀ (by positivity) hRa_abs he32_pos hden_ge
    have hdelta_abs : |witK 2 ε ^ 2 * ε ^ ((1 : ℝ) / 2) * witL1 2 ε| ≤ 2 := by
      have hk1 : witK 2 ε ≤ 1 := pow_le_one₀ he.le hε1.le
      have hk0 : 0 ≤ witK 2 ε := pow_nonneg he.le 2
      have he12_1 : ε ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one he.le hε1.le (by norm_num)
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hk0,
        abs_of_nonneg (Real.rpow_nonneg he.le _)]
      calc witK 2 ε ^ 2 * ε ^ ((1 : ℝ) / 2) * |witL1 2 ε|
          ≤ 1 ^ 2 * 1 * 1 := by gcongr
        _ ≤ 2 := by norm_num
    have hC1_abs : |witC1 2 ε| ≤ 2 / ε ^ ((3 : ℝ) / 2) + 2 := by
      dsimp only [witC1]
      have h1 : |witRaHat 2 ε / witDenom 2 ε| ≤ 2 / ε ^ ((3 : ℝ) / 2) := by
        simpa [witC4, abs_neg] using hC4_abs
      exact (abs_add_le _ _).trans (add_le_add h1 hdelta_abs)
    have hsin_le : |Real.sin (witOm ε * Z)| ≤ 2 * (witOm ε * |Z|) := by
      have hb := sin_taylor3_bound hxom
      have ha : 0 ≤ |witOm ε * Z| := abs_nonneg _
      have h3 : |witOm ε * Z| ^ 3 ≤ |witOm ε * Z| := by
        calc |witOm ε * Z| ^ 3 = |witOm ε * Z| * |witOm ε * Z| ^ 2 := by ring
          _ ≤ |witOm ε * Z| * 1 := by gcongr; exact pow_le_one₀ ha hxom
          _ = |witOm ε * Z| := mul_one _
      have h5 : |witOm ε * Z| ^ 5 ≤ |witOm ε * Z| := by
        calc |witOm ε * Z| ^ 5 = |witOm ε * Z| * |witOm ε * Z| ^ 4 := by ring
          _ ≤ |witOm ε * Z| * 1 := by gcongr; exact pow_le_one₀ ha hxom
          _ = |witOm ε * Z| := mul_one _
      have htri := abs_sub_le (Real.sin (witOm ε * Z)) (witOm ε * Z - (witOm ε * Z) ^ 3 / 6) 0
      simp only [sub_zero] at htri
      have htri2 := abs_sub (witOm ε * Z) ((witOm ε * Z) ^ 3 / 6)
      have hdiv6 : |(witOm ε * Z) ^ 3 / 6| = |witOm ε * Z| ^ 3 / 6 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      rw [abs_mul, abs_of_pos hom_pos] at ha hb h3 h5 htri2 hdiv6; linarith
    have hsinh_le : |Real.sinh (ε * Z)| ≤ 3 * (ε * |Z|) := by
      have hb := sinh_taylor3_bound hxeps
      have ha : 0 ≤ |ε * Z| := abs_nonneg _
      have h3 : |ε * Z| ^ 3 ≤ |ε * Z| := by
        calc |ε * Z| ^ 3 = |ε * Z| * |ε * Z| ^ 2 := by ring
          _ ≤ |ε * Z| * 1 := by gcongr; exact pow_le_one₀ ha hxeps
          _ = |ε * Z| := mul_one _
      have h5 : |ε * Z| ^ 5 ≤ |ε * Z| := by
        calc |ε * Z| ^ 5 = |ε * Z| * |ε * Z| ^ 4 := by ring
          _ ≤ |ε * Z| * 1 := by gcongr; exact pow_le_one₀ ha hxeps
          _ = |ε * Z| := mul_one _
      have htri := abs_sub_le (Real.sinh (ε * Z)) (ε * Z + (ε * Z) ^ 3 / 6) 0
      simp only [sub_zero] at htri
      have htri2 := abs_add_le (ε * Z) ((ε * Z) ^ 3 / 6)
      have hdiv6 : |(ε * Z) ^ 3 / 6| = |ε * Z| ^ 3 / 6 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      rw [abs_mul, abs_of_pos he] at ha hb h3 h5 htri2 hdiv6; linarith
    have hom2 : (witOm ε) ^ 2 = ε ^ ((3 : ℝ) / 2) := by
      dsimp only [witOm]; rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
    have hterm1 : |witC1 2 ε * witOm ε * Real.sin (witOm ε * Z)| ≤ 8 * |Z| := by
      rw [abs_mul, abs_mul, abs_of_pos hom_pos]
      have he32_1 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one he.le hε1.le (by norm_num)
      calc |witC1 2 ε| * witOm ε * |Real.sin (witOm ε * Z)|
          ≤ (2 / ε ^ ((3 : ℝ) / 2) + 2) * witOm ε * (2 * (witOm ε * |Z|)) := by gcongr
        _ = 2 * ((2 / ε ^ ((3 : ℝ) / 2) + 2) * (witOm ε) ^ 2) * |Z| := by ring
        _ = 2 * (2 + 2 * ε ^ ((3 : ℝ) / 2)) * |Z| := by rw [hom2]; field_simp [he32_pos.ne']
        _ ≤ 8 * |Z| := by gcongr; linarith
    have hterm2 : |witC4 2 ε * witR4 2 ε * Real.sinh (witR4 2 ε * Z)| ≤ 6 * |Z| := by
      rw [show witR4 2 ε = ε by simp [witR4], abs_mul, abs_mul, abs_of_pos he]
      have he12_1 : ε ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one he.le hε1.le (by norm_num)
      have he2_eq : ε * ε = ε ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add he, ← sq, ← Real.rpow_natCast ε 2]; norm_num
      calc |witC4 2 ε| * ε * |Real.sinh (ε * Z)|
          ≤ (2 / ε ^ ((3 : ℝ) / 2)) * ε * (3 * (ε * |Z|)) := by gcongr
        _ = 6 * (ε * ε / ε ^ ((3 : ℝ) / 2)) * |Z| := by ring
        _ = 6 * ε ^ ((1 : ℝ) / 2) * |Z| := by rw [he2_eq]; field_simp [he32_pos.ne']
        _ ≤ 6 * |Z| := by gcongr; linarith
    rw [(wit_derivs 2 he).2.2.2.2.2.1 Z, Complex.norm_real, Real.norm_eq_abs]
    have hadd := abs_add_le (-(witC1 2 ε * witOm ε * Real.sin (witOm ε * Z)))
      (witC4 2 ε * witR4 2 ε * Real.sinh (witR4 2 ε * Z))
    rw [abs_neg] at hadd; exact hadd.trans (add_le_add hterm1 hterm2)
  have hd2v_bound : ∃ M : ℝ, ∀ᶠ ε in F, ‖deriv (deriv (witV 2 ε)) Z / (witK 2 ε : ℂ)‖ ≤ M := by
    obtain ⟨M₀, hM₀⟩ := hd2p_bound
    refine ⟨M₀ + 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hM₀,
      (Metric.tendsto_nhds.mp hv_d2_corr) 1 zero_lt_one] with ε hε hMp hcorr
    have he : 0 < ε := mem_Ioi.mp hε
    have hkC : (witK 2 ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos he 2).ne'
    rw [dist_zero_right] at hcorr
    rw [(wit_derivs 2 he).2.2.2.2.2.2.2 Z]
    have hid : (Complex.I * (witK 2 ε : ℂ) * deriv (deriv (witP 2 ε)) Z -
          ((ε * witL1 2 ε : ℝ) : ℂ) * deriv (deriv (witU 2 ε)) Z) / (witK 2 ε : ℂ) =
        Complex.I * deriv (deriv (witP 2 ε)) Z -
          ((ε * witL1 2 ε : ℝ) : ℂ) * (deriv (deriv (witU 2 ε)) Z / (witK 2 ε : ℂ)) := by
      field_simp [hkC]
    rw [hid]
    calc ‖Complex.I * deriv (deriv (witP 2 ε)) Z -
          ((ε * witL1 2 ε : ℝ) : ℂ) * (deriv (deriv (witU 2 ε)) Z / (witK 2 ε : ℂ))‖
        ≤ ‖Complex.I * deriv (deriv (witP 2 ε)) Z‖ +
          ‖((ε * witL1 2 ε : ℝ) : ℂ) * (deriv (deriv (witU 2 ε)) Z / (witK 2 ε : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ M₀ + 1 := by
          rw [norm_mul, Complex.norm_I, one_mul]; exact add_le_add hMp hcorr.le
  exact ⟨hp_exp, hv_exp, hdp_lim, hθ_lim, hd2θ_lim, hd2v_bound⟩

/-- Unconditional non-vacuity witness for `appendix_recovers_case3_ode`: constructs an explicit
analytic 2-mode family of exact solutions to `IsINSENormalMode` (Eqs. (2.2), (2.6)) with
`k_⊥ / ε → 1`, `Ra_hat₀ = 1 ≠ 0`, everywhere-nonzero leading-order profiles `(w₀, p₀, θ_check₀)`
on `Z ∈ (0, 1)`, and verified `IsAppendixTwoScaleExpansion` (Eq. (A5)). -/
theorem exists_appendix_case3_witness :
    ∃ (α σ kx_hat ky_hat Ra_hat₀ : ℝ) (k_perp Ra_hat : ℝ → ℝ)
      (u_check v_check w p_check θ_check : ℝ → ℝ → ℂ)
      (u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ),
      0 < α ∧ kx_hat ^ 2 + ky_hat ^ 2 = 1 ∧ Ra_hat₀ ≠ 0 ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, w₀ Z ≠ 0 ∧ p₀ Z ≠ 0 ∧ θ_check₀ Z ≠ 0) ∧
      Tendsto (fun ε ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds α) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        Differentiable ℝ (u_check ε) ∧ Differentiable ℝ (deriv (u_check ε)) ∧
        Differentiable ℝ (v_check ε) ∧ Differentiable ℝ (deriv (v_check ε)) ∧
        Differentiable ℝ (p_check ε) ∧
        Differentiable ℝ (θ_check ε) ∧ Differentiable ℝ (deriv (θ_check ε))) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        0 < k_perp ε ∧
        let c_uvp := k_perp ε ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
        let c_θ := k_perp ε ^ (-2 : ℤ)
        let Ra_tilde := ε ^ (-(1 : ℝ) / 2) * Ra_hat ε
        IsINSENormalMode ε σ (k_perp ε * kx_hat) (k_perp ε * ky_hat) Ra_tilde
          (fun Z ↦ (c_uvp : ℂ) * u_check ε Z) (fun Z ↦ (c_uvp : ℂ) * v_check ε Z) (w ε)
          (fun Z ↦ (c_uvp : ℂ) * p_check ε Z) (fun Z ↦ (c_θ : ℂ) * θ_check ε Z)) ∧
      IsAppendixTwoScaleExpansion k_perp Ra_hat u_check v_check w p_check θ_check
        Ra_hat₀ u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ := by
  refine ⟨1, 1, 1, 0, 1, witK 1, witRaHat 1, witU 1, witV 1, witW, witP 1, witTheta 1,
    fun _ ↦ 0, fun Z ↦ Complex.I * ((Z - Real.sinh Z : ℝ) : ℂ),
    fun Z ↦ ((Z - Real.sinh Z : ℝ) : ℂ),
    fun _ ↦ 0, fun Z ↦ Complex.I * ((-(Z - Real.sinh Z) - Z ^ 3 / 6 : ℝ) : ℂ),
    fun Z ↦ ((-(Z - Real.sinh Z) - Z ^ 3 / 6 : ℝ) : ℂ),
    fun _ ↦ 1, fun Z ↦ ((1 - Real.cosh Z : ℝ) : ℂ),
    zero_lt_one, by norm_num, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    exact ⟨one_ne_zero,
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (lt_sinh_of_pos hZ.1).ne),
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (one_lt_cosh_of_pos hZ.1).ne)⟩
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    simp [witK, div_self he.ne']
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (wit_derivs 1 (mem_Ioi.mp hε)).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have he : 0 < ε := mem_Ioi.mp hε
    have hk_pos : 0 < witK 1 ε := pow_pos he 1
    have hd := (wit_derivs 1 he).1
    have hiff := isINSENormalMode_iff_rescaled false (σ := 1)
      (kx := witK 1 ε * 1) (ky := witK 1 ε * 0) (Ra_hat := witRaHat 1 ε)
      (w := witW ε) he (fun h ↦ hk_pos.ne' (by simpa using congrArg Prod.fst h))
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2
    dsimp only at hiff
    rw [horizontalWavenumber_apply,
      show (witK 1 ε * 1) ^ 2 + (witK 1 ε * 0) ^ 2 = witK 1 ε ^ 2 by ring,
      Real.sqrt_sq hk_pos.le] at hiff
    have hres := wit_rescaled 1 (Or.inl rfl) he
    change IsRescaledINSENormalMode false _ _ _ _ _ _ _ _ _ _ at hres
    exact ⟨hk_pos, hiff.mpr hres⟩
  · refine ⟨(wit_tendsto_common 1 (Or.inl rfl) 0).1, fun Z _ ↦ ?_⟩
    obtain ⟨_, _, hu_exp, hw_lim, hdw_lim, _, hbound, _⟩ := wit_tendsto_common 1 (Or.inl rfl) Z
    obtain ⟨hp_exp, hv_exp, hdp_lim, hθ_lim, hd2θ_lim, ⟨Mv, hMv⟩⟩ := wit_expansion_case3 Z
    refine ⟨hu_exp, hv_exp, hp_exp, hdp_lim, hw_lim, ?_, hθ_lim, hd2θ_lim, ?_⟩
    · simpa [deriv_const] using hdw_lim
    · obtain ⟨Muw, hMuw⟩ := hbound
      refine ⟨max Muw Mv, ?_⟩
      filter_upwards [hMuw, hMv] with ε ⟨hu, hw⟩ hv
      exact ⟨hu.trans (le_max_left _ _), hv.trans (le_max_right _ _), hw.trans (le_max_left _ _)⟩

/-- Unconditional non-vacuity witness for `appendix_recovers_case4_ode`: constructs an explicit
analytic 2-mode family of exact solutions to `IsINSENormalMode` (Eqs. (2.2), (2.6)) with
`k_⊥ / ε → 0`, `Ra_hat₀ = 1 ≠ 0`, everywhere-nonzero leading-order profiles `(w₀, p₀, θ_check₀)`
on `Z ∈ (0, 1)`, and verified `IsAppendixTwoScaleExpansion` (Eq. (A5)). -/
theorem exists_appendix_case4_witness :
    ∃ (σ kx_hat ky_hat Ra_hat₀ : ℝ) (k_perp Ra_hat : ℝ → ℝ)
      (u_check v_check w p_check θ_check : ℝ → ℝ → ℂ)
      (u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ : ℝ → ℂ),
      kx_hat ^ 2 + ky_hat ^ 2 = 1 ∧ Ra_hat₀ ≠ 0 ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, w₀ Z ≠ 0 ∧ p₀ Z ≠ 0 ∧ θ_check₀ Z ≠ 0) ∧
      Tendsto (fun ε ↦ k_perp ε / ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        Differentiable ℝ (u_check ε) ∧ Differentiable ℝ (deriv (u_check ε)) ∧
        Differentiable ℝ (v_check ε) ∧ Differentiable ℝ (deriv (v_check ε)) ∧
        Differentiable ℝ (p_check ε) ∧
        Differentiable ℝ (θ_check ε) ∧ Differentiable ℝ (deriv (θ_check ε))) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        0 < k_perp ε ∧
        let c_uvp := k_perp ε ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
        let c_θ := ε ^ (-2 : ℤ)
        let Ra_tilde := ε ^ ((3 : ℝ) / 2) * k_perp ε ^ (-2 : ℤ) * Ra_hat ε
        IsINSENormalMode ε σ (k_perp ε * kx_hat) (k_perp ε * ky_hat) Ra_tilde
          (fun Z ↦ (c_uvp : ℂ) * u_check ε Z) (fun Z ↦ (c_uvp : ℂ) * v_check ε Z) (w ε)
          (fun Z ↦ (c_uvp : ℂ) * p_check ε Z) (fun Z ↦ (c_θ : ℂ) * θ_check ε Z)) ∧
      IsAppendixTwoScaleExpansion k_perp Ra_hat u_check v_check w p_check θ_check
        Ra_hat₀ u₀_hat v₀_hat p₀ u₁_hat v₁_hat p₁ w₀ θ_check₀ := by
  refine ⟨1, 1, 0, 1, witK 2, witRaHat 2, witU 2, witV 2, witW, witP 2, witTheta 2,
    fun _ ↦ 0, fun Z ↦ Complex.I * ((-(Z ^ 3 / 6) : ℝ) : ℂ),
    fun Z ↦ ((-(Z ^ 3 / 6) : ℝ) : ℂ),
    fun _ ↦ 0, fun Z ↦ Complex.I * ((Z ^ 5 / 120 : ℝ) : ℂ),
    fun Z ↦ ((Z ^ 5 / 120 : ℝ) : ℂ),
    fun _ ↦ 1, fun Z ↦ ((-(Z ^ 2 / 2) : ℝ) : ℂ),
    by norm_num, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    exact ⟨one_ne_zero,
      Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr
        (div_ne_zero (pow_ne_zero 3 hZ.1.ne') (by norm_num))),
      Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr
        (div_ne_zero (pow_ne_zero 2 hZ.1.ne') (by norm_num)))⟩
  · refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have he : 0 < ε := mem_Ioi.mp hε
    dsimp only [id_eq, witK]; rw [sq, mul_div_cancel_right₀ _ he.ne']
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (wit_derivs 2 (mem_Ioi.mp hε)).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have he : 0 < ε := mem_Ioi.mp hε
    have hk_pos : 0 < witK 2 ε := pow_pos he 2
    have hd := (wit_derivs 2 he).1
    have hiff := isINSENormalMode_iff_rescaled true (σ := 1)
      (kx := witK 2 ε * 1) (ky := witK 2 ε * 0) (Ra_hat := witRaHat 2 ε)
      (w := witW ε) he (fun h ↦ hk_pos.ne' (by simpa using congrArg Prod.fst h))
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2
    dsimp only at hiff
    rw [horizontalWavenumber_apply,
      show (witK 2 ε * 1) ^ 2 + (witK 2 ε * 0) ^ 2 = witK 2 ε ^ 2 by ring,
      Real.sqrt_sq hk_pos.le] at hiff
    have hres := wit_rescaled 2 (Or.inr rfl) he
    change IsRescaledINSENormalMode true _ _ _ _ _ _ _ _ _ _ at hres
    exact ⟨hk_pos, hiff.mpr hres⟩
  · refine ⟨(wit_tendsto_common 2 (Or.inr rfl) 0).1, fun Z _ ↦ ?_⟩
    obtain ⟨_, _, hu_exp, hw_lim, hdw_lim, _, hbound, _⟩ := wit_tendsto_common 2 (Or.inr rfl) Z
    obtain ⟨hp_exp, hv_exp, hdp_lim, hθ_lim, hd2θ_lim, ⟨Mv, hMv⟩⟩ := wit_expansion_case4 Z
    refine ⟨hu_exp, hv_exp, hp_exp, hdp_lim, hw_lim, ?_, hθ_lim, hd2θ_lim, ?_⟩
    · simpa [deriv_const] using hdw_lim
    · obtain ⟨Muw, hMuw⟩ := hbound
      refine ⟨max Muw Mv, ?_⟩
      filter_upwards [hMuw, hMv] with ε ⟨hu, hw⟩ hv
      exact ⟨hu.trans (le_max_left _ _), hv.trans (le_max_right _ _), hw.trans (le_max_left _ _)⟩

end Papers.arxiv_2501_01543

end
