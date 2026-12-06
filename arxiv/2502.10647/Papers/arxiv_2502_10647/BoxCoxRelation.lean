module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan T. Barron, "A Power Transform",
   arXiv:2502.10647 (v1), https://arxiv.org/abs/2502.10647. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10647.Defs
public import Papers.arxiv_2502_10647.PowerTransform
public import Papers.arxiv_2502_10647.PowerTransformLimits

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Relationship to the Box-Cox Transform (`arXiv:2502.10647v1`, Section 7)

Formalizes Section 7 (`sec:boxcox`, L319–365) of Jonathan T. Barron's *A Power Transform* under
standard Lean axioms:

1. **Box-Cox `boxCoxOfPower` (`h`) and normalized `normBoxCox` (`\hat{h}`) (L322–335, L346)**:
   zero-point values and first/second derivatives (`1` and `λ - 1` for `h`; `1` and
   `Real.sign (λ - 1)` for `\hat{h}`), large-`|λ|` explosion/flattening of `h`, exact
   piecewise identities linking `powerTransform` and `normBoxCox`, `λ → ±∞` limits of
   `normBoxCox`, and the inverse relation for `λ < 1`.
2. **Yellow-region unattainability and attainment (`boxcox_norm.pdf`, L347)**: proof that
   `normBoxCox x λ < exp x - 1` for all `x > 0` and `λ : ℝ`, rendering the yellow region
   unattainable by `normBoxCox`, contrasted with unique attainment by `powerTransform` for
   `1 < λ` on `MemNonnegDom` (both for `0 < x < 1` with `exp x - 1 < y < -log (1 - x)` and
   for `1 ≤ x` with `exp x - 1 < y`).
3. **Counterexamples and sharp repairs for Equation (31) (L350–362)**:
   - Left equation (`if λ > 0`): fails at `λ = 1` where `1 - λ = 0`
     (`not_powerTransform_eq_boxCox_at_one`); repaired by separating `λ = 1 ↦ exp x - 1`
     (`powerTransform_eq_boxCoxOfPower`).
   - Right equation (`if λ < 0`, `if λ = 1`, `if λ > 0`): omits `λ = 0`
     (`not_boxCoxOfPower_eq_right_at_zero`) and fails for `0 < λ < 1` at `λ = 1/2, x = 1`
     (`not_boxCoxOfPower_eq_of_Ioo`); repaired with thresholds `λ < 1`, `λ = 1`, `1 < λ`
     (`boxCoxOfPower_eq_powerTransform`).
4. **Scaled negative-exponent Box-Cox reduction (L363)**: algebraic form
   `a * ((b * x + 1)^q - 1) / q` for `1 < λ`, counterexample to `q ∈ [-1, 0)` at `λ = 3/2`
   (`not_boxCox_exponent_in_Ico_neg_one_zero`), sharp characterization `q ∈ [-1, 0) ↔ 2 ≤ λ`,
   and the blowup limit as `x → (-b⁻¹)⁻ = (λ / (λ - 1))⁻`.

## Source correspondence

* `main.tex` (`arXiv:2502.10647v1`), Section 7
  (`sec:boxcox`, L319–365).

## Formalization notes

* `not_powerTransform_eq_boxCox_at_one`: Equation (31) left (`λ > 0`) divides by `1 - λ = 0` at
  `λ = 1`.
* `not_boxCoxOfPower_eq_right_at_zero`, `not_boxCoxOfPower_eq_of_Ioo`: Equation (31) right omits
  `λ = 0` and uses `λ < 0` / `λ > 0` instead of `λ < 1` / `λ > 1`.
* `not_boxCox_exponent_in_Ico_neg_one_zero`: L363 claims `q ∈ [-1, 0)` for all `λ > 1`, whereas
  `1 < λ < 2` yields `q < -1` (and the blowup endpoint is `-b⁻¹ = λ / (λ - 1) > 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real Set Filter
open scoped Topology

/-! ### 1. Derivatives, Asymptotics, and Normalized Box-Cox Correspondence -/

/-- At `x = 0`, the Box-Cox transform vanishes: `h(0, λ) = 0`. -/
@[simp]
theorem boxCoxOfPower_zero_left (lam : ℝ) : boxCoxOfPower 0 lam = 0 := by
  rw [boxCoxOfPower_def]
  split_ifs <;> simp [Statistics.boxCox_apply]

/-- First derivative of `x ↦ h(x, λ)` on `-1 < x` equals `(1 + x) ^ (λ - 1)`. -/
theorem hasDerivAt_boxCoxOfPower {x : ℝ} (hx : -1 < x) (lam : ℝ) :
    HasDerivAt (fun z ↦ boxCoxOfPower z lam) ((1 + x) ^ (lam - 1)) x := by
  have hx1 : 0 < 1 + x := by linarith
  by_cases hlam : lam = 0
  · subst hlam
    have hd := ((hasDerivAt_id' x).const_add 1).log hx1.ne'
    have hfun : (fun z ↦ boxCoxOfPower z 0) = fun z ↦ Real.log (1 + z) :=
      funext fun z ↦ boxCoxOfPower_zero z
    rw [hfun]
    exact hd.congr_deriv (by rw [zero_sub, Real.rpow_neg_one, one_div])
  · have hpow := ((hasDerivAt_id' x).const_add 1).rpow_const (p := lam) (Or.inl hx1.ne')
    have hd : HasDerivAt (fun z ↦ ((1 + z) ^ lam - 1) / lam) ((1 + x) ^ (lam - 1)) x :=
      ((hpow.sub_const 1).div_const lam).congr_deriv (by field_simp [hlam])
    have hfun : (fun z ↦ boxCoxOfPower z lam) = fun z ↦ ((1 + z) ^ lam - 1) / lam := by
      ext z; rw [boxCoxOfPower_of_ne_zero hlam, Statistics.boxCox_apply]
    rwa [hfun]

/-- At `x = 0`, the Box-Cox transform has derivative `1` (`h'(0, λ) = 1`). -/
theorem hasDerivAt_boxCoxOfPower_zero (lam : ℝ) :
    HasDerivAt (fun x ↦ boxCoxOfPower x lam) 1 0 := by
  simpa using hasDerivAt_boxCoxOfPower (by norm_num : (-1 : ℝ) < 0) lam

/-- At `x = 0`, `deriv (fun x ↦ boxCoxOfPower x lam) 0 = 1`. -/
@[simp]
theorem deriv_boxCoxOfPower_zero (lam : ℝ) :
    deriv (fun x ↦ boxCoxOfPower x lam) 0 = 1 :=
  (hasDerivAt_boxCoxOfPower_zero lam).deriv

/-- At `x = 0`, `h''(0, λ) = λ - 1` (showing explosion/flattening as `|λ|` grows, L346). -/
@[simp]
theorem secondDeriv_boxCoxOfPower_zero (lam : ℝ) :
    deriv (deriv (fun x ↦ boxCoxOfPower x lam)) 0 = lam - 1 := by
  have heq : deriv (fun z ↦ boxCoxOfPower z lam) =ᶠ[𝓝 (0 : ℝ)]
      fun z ↦ (1 + z) ^ (lam - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioi (-1))] with z hz
    exact (hasDerivAt_boxCoxOfPower hz lam).deriv
  rw [heq.deriv_eq]
  have hd := ((hasDerivAt_id' 0).const_add 1).rpow_const (p := lam - 1) (Or.inl (by norm_num))
  simpa using hd.deriv

/-- For `0 < x`, `boxCoxOfPower x lam → +∞` as `lam → +∞` (L346). -/
theorem tendsto_boxCoxOfPower_atTop_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun lam ↦ boxCoxOfPower x lam) atTop atTop := by
  have hx1 : 1 < 1 + x := by linarith
  have hc : 0 < Real.log (1 + x) := Real.log_pos hx1
  have hle : ∀ᶠ lam : ℝ in atTop,
      Real.log (1 + x) ^ 2 / 2 * lam ≤ boxCoxOfPower x lam := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hl0
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hl0.le) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    rw [boxCoxOfPower_of_ne_zero hl0.ne', Statistics.boxCox_apply,
      Real.rpow_def_of_pos (by linarith : 0 < 1 + x), le_div_iff₀ hl0]
    nlinarith
  have hpos : 0 < Real.log (1 + x) ^ 2 / 2 := by positivity
  exact tendsto_atTop_mono' atTop hle ((tendsto_id (α := ℝ)).const_mul_atTop hpos)

/-- For `0 < x`, `boxCoxOfPower x lam → 0` as `lam → -∞` (L346). -/
theorem tendsto_boxCoxOfPower_atBot_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun lam ↦ boxCoxOfPower x lam) atBot (𝓝 0) := by
  have hc : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  have hev : (fun lam ↦ boxCoxOfPower x lam) =ᶠ[atBot]
      fun lam ↦ (Real.exp (Real.log (1 + x) * lam) - 1) / lam := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with lam hl0
    rw [boxCoxOfPower_of_ne_zero hl0.ne, Statistics.boxCox_apply,
      Real.rpow_def_of_pos (by linarith : 0 < 1 + x)]
  refine Tendsto.congr' hev.symm ?_
  have hexp : Tendsto (fun lam ↦ Real.exp (Real.log (1 + x) * lam)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atBot hc)
  simpa using (hexp.sub tendsto_const_nhds).div_atBot tendsto_id

/-- At `x = 0`, the normalized Box-Cox transform vanishes: `\hat{h}(0, λ) = 0`. -/
@[simp]
theorem normBoxCox_zero_left (lam : ℝ) : normBoxCox 0 lam = 0 := by
  rw [normBoxCox_def]; split_ifs <;> simp

/-- For `λ ≠ 1`, `\hat{h}(x, λ) = |λ - 1| * h(x / |λ - 1|, λ)`. -/
theorem normBoxCox_eq_abs_mul_boxCoxOfPower {lam : ℝ} (hlam : lam ≠ 1) (x : ℝ) :
    normBoxCox x lam = |lam - 1| * boxCoxOfPower (x / |lam - 1|) lam := by
  rcases lt_or_gt_of_ne hlam with hlt | hgt
  · have habs : |lam - 1| = 1 - lam := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [habs]
    by_cases h0 : lam = 0
    · subst h0; simp
    · rw [normBoxCox_of_lt_one_ne_zero h0 hlt, boxCoxOfPower_of_ne_zero h0,
        Statistics.boxCox_apply]
      field_simp [h0, (sub_pos.mpr hlt).ne']
  · have habs : |lam - 1| = lam - 1 := abs_of_pos (sub_pos.mpr hgt)
    have h0 : lam ≠ 0 := by linarith
    rw [habs, normBoxCox_of_gt_one hgt, boxCoxOfPower_of_ne_zero h0, Statistics.boxCox_apply]
    field_simp [h0, (sub_pos.mpr hgt).ne']

private lemma hasDerivAt_normBoxCox_near_zero {lam x : ℝ} (hlam : lam ≠ 1)
    (hx : -|lam - 1| < x) :
    HasDerivAt (fun z ↦ normBoxCox z lam) ((1 + x / |lam - 1|) ^ (lam - 1)) x := by
  have hc : 0 < |lam - 1| := abs_pos.mpr (sub_ne_zero.mpr hlam)
  have harg : -1 < x / |lam - 1| := by rw [lt_div_iff₀ hc]; linarith
  have hdiv : HasDerivAt (fun z ↦ z / |lam - 1|) (1 / |lam - 1|) x := by
    simpa [one_div] using (hasDerivAt_id' x).div_const |lam - 1|
  have hcomp := (hasDerivAt_boxCoxOfPower harg lam).comp x hdiv
  dsimp only [Function.comp_def] at hcomp
  have hd : HasDerivAt (fun z ↦ |lam - 1| * boxCoxOfPower (z / |lam - 1|) lam)
      ((1 + x / |lam - 1|) ^ (lam - 1)) x :=
    (hcomp.const_mul |lam - 1|).congr_deriv (by field_simp [hc.ne'])
  have hfun : (fun z ↦ normBoxCox z lam) =
      fun z ↦ |lam - 1| * boxCoxOfPower (z / |lam - 1|) lam :=
    funext (normBoxCox_eq_abs_mul_boxCoxOfPower hlam)
  rwa [hfun]

/-- At `x = 0`, the normalized Box-Cox transform has derivative `1` (`\hat{h}'(0, λ) = 1`,
L325). -/
theorem hasDerivAt_normBoxCox_zero (lam : ℝ) :
    HasDerivAt (fun x ↦ normBoxCox x lam) 1 0 := by
  by_cases h1 : lam = 1
  · subst h1
    rw [show (fun z ↦ normBoxCox z 1) = id from funext normBoxCox_one]
    exact hasDerivAt_id 0
  · simpa using hasDerivAt_normBoxCox_near_zero h1
      (neg_lt_zero.mpr (abs_pos.mpr (sub_ne_zero.mpr h1)))

/-- At `x = 0`, `deriv (fun x ↦ normBoxCox x lam) 0 = 1`. -/
@[simp]
theorem deriv_normBoxCox_zero (lam : ℝ) : deriv (fun x ↦ normBoxCox x lam) 0 = 1 :=
  (hasDerivAt_normBoxCox_zero lam).deriv

/-- At `x = 0`, `\hat{h}''(0, λ) = Real.sign (λ - 1)` for all `λ : ℝ` (L325). -/
@[simp]
theorem secondDeriv_normBoxCox_zero (lam : ℝ) :
    deriv (deriv (fun x ↦ normBoxCox x lam)) 0 = Real.sign (lam - 1) := by
  by_cases h1 : lam = 1
  · subst h1
    have heq : deriv (fun z ↦ normBoxCox z 1) = fun _ ↦ (1 : ℝ) := by
      ext z; rw [show (fun t ↦ normBoxCox t 1) = id from funext normBoxCox_one]; simp
    rw [heq]; simp
  · have hc : 0 < |lam - 1| := abs_pos.mpr (sub_ne_zero.mpr h1)
    have heq : deriv (fun z ↦ normBoxCox z lam) =ᶠ[𝓝 (0 : ℝ)]
        fun z ↦ (1 + z / |lam - 1|) ^ (lam - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr (neg_lt_zero.mpr hc))] with z hz
      exact (hasDerivAt_normBoxCox_near_zero h1 hz).deriv
    rw [heq.deriv_eq]
    have hlin : HasDerivAt (fun z ↦ 1 + z / |lam - 1|) (1 / |lam - 1|) 0 := by
      simpa using ((hasDerivAt_id' 0).div_const |lam - 1|).const_add 1
    rw [(hlin.rpow_const (p := lam - 1) (Or.inl (by norm_num))).deriv]
    simp only [zero_div, add_zero, Real.one_rpow, mul_one]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt), Real.sign_of_neg (sub_neg.mpr hlt)]
      field_simp [sub_ne_zero.mpr h1]
    · rw [abs_of_pos (sub_pos.mpr hgt), Real.sign_of_pos (sub_pos.mpr hgt)]
      field_simp [sub_ne_zero.mpr h1]

/-- For `λ ≤ 0`, `f(x, λ) = \hat{h}(x, λ + 1)` for all `x : ℝ` (L335). -/
theorem powerTransform_eq_normBoxCox_of_le_zero {lam : ℝ} (hlam : lam ≤ 0) (x : ℝ) :
    powerTransform x (lam : EReal) = normBoxCox x (lam + 1) := by
  rcases eq_or_lt_of_le hlam with rfl | hneg
  · simp
  · by_cases hln1 : lam = -1
    · subst hln1
      rw [show ((-1 : ℝ) : EReal) = (-1 : EReal) by rw [EReal.coe_neg, EReal.coe_one],
        powerTransform_neg_one]
      norm_num
    · have hl1_ne : lam + 1 ≠ 0 := fun h ↦ hln1 (by linarith)
      rw [powerTransform_coe_neg_ne_neg_one hneg hln1,
        normBoxCox_of_lt_one_ne_zero hl1_ne (by linarith)]
      rw [show -(lam / (lam + 1)) = 1 / (lam + 1) - 1 by field_simp [hl1_ne]; ring,
        show 1 - x / lam = 1 + x / (1 - (lam + 1)) by field_simp [hneg.ne]; ring]

/-- For `0 < λ < 1`, `f(x, λ) = \hat{h}(x, 1 / (1 - λ))` for all `x : ℝ` (L335). -/
theorem powerTransform_eq_normBoxCox_of_Ioo {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (x : ℝ) :
    powerTransform x (lam : EReal) = normBoxCox x (1 / (1 - lam)) := by
  have h1l : 0 < 1 - lam := sub_pos.mpr h1
  have hq : 1 < 1 / (1 - lam) := (one_lt_div h1l).mpr (by linarith)
  rw [powerTransform_coe_pos_ne_one h0 h1.ne, normBoxCox_of_gt_one hq,
    show (1 / (1 - lam) - 1) / (1 / (1 - lam)) = lam by field_simp [h1l.ne']; ring,
    show x / (1 / (1 - lam) - 1) = (1 - lam) / lam * x by field_simp [h0.ne', h1l.ne']; ring]

/-- For `λ < 1`, `\hat{h}(x, λ) = f(x, λ - 1)` for all `x : ℝ` (L335). -/
theorem normBoxCox_of_lt_one_eq {lam : ℝ} (hlam : lam < 1) (x : ℝ) :
    normBoxCox x lam = powerTransform x ((lam - 1 : ℝ) : EReal) := by
  simpa using (powerTransform_eq_normBoxCox_of_le_zero (by linarith : lam - 1 ≤ 0) x).symm

/-- For `1 < λ`, `\hat{h}(x, λ) = f(x, 1 - 1 / λ)` for all `x : ℝ` (L335). -/
theorem normBoxCox_of_one_lt_eq {lam : ℝ} (hlam : 1 < lam) (x : ℝ) :
    normBoxCox x lam = powerTransform x ((1 - 1 / lam : ℝ) : EReal) := by
  have h0 : 0 < 1 - 1 / lam := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hlam)).mpr hlam)
  have h1 : 1 - 1 / lam < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hlam))
  have heq : 1 / (1 - (1 - 1 / lam)) = lam := by
    field_simp [(zero_lt_one.trans hlam).ne']; ring
  simpa [heq] using (powerTransform_eq_normBoxCox_of_Ioo h0 h1 x).symm

/-- At `λ = 1`, `\hat{h}(x, 1) = f(x, 0) = x`. -/
theorem normBoxCox_one_eq (x : ℝ) :
    normBoxCox x 1 = powerTransform x (0 : EReal) := by simp

/-- Inverse relation (L335): for `0 < μ < 1`, `\hat{h}(\hat{h}(x, μ), 1 / μ) = x` on
`MemDomain x (μ - 1)`. -/
theorem normBoxCox_inv_of_Ioo {x μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hx : MemDomain x ((μ - 1 : ℝ) : EReal)) :
    normBoxCox (normBoxCox x μ) (1 / μ) = x := by
  rw [normBoxCox_of_lt_one_eq h1, normBoxCox_of_one_lt_eq ((one_lt_div h0).mpr h1),
    show (1 - 1 / (1 / μ) : ℝ) = -(μ - 1) by field_simp [h0.ne']; ring, EReal.coe_neg]
  exact powerTransform_powerTransform_neg hx

/-- Inverse relation (L335): for `μ < 1`, `f(\hat{h}(x, μ), 1 - μ) = x` on `MemDomain x (μ - 1)`. -/
theorem powerTransform_normBoxCox_eq_self {x μ : ℝ} (h1 : μ < 1)
    (hx : MemDomain x ((μ - 1 : ℝ) : EReal)) :
    powerTransform (normBoxCox x μ) ((1 - μ : ℝ) : EReal) = x := by
  rw [normBoxCox_of_lt_one_eq h1, show (1 - μ : ℝ) = -(μ - 1) by ring, EReal.coe_neg]
  exact powerTransform_powerTransform_neg hx

/-- As `λ → +∞`, `\hat{h}(x, λ) → exp x - 1 = f(x, 1)` for all `x : ℝ`. -/
theorem tendsto_normBoxCox_atTop (x : ℝ) :
    Tendsto (fun lam ↦ normBoxCox x lam) atTop (𝓝 (powerTransform x (1 : EReal))) := by
  have hev : (fun lam ↦ normBoxCox x lam) =ᶠ[atTop]
      fun lam ↦ powerTransform x ((1 - 1 / lam : ℝ) : EReal) :=
    (eventually_gt_atTop 1).mono fun _ hl ↦ normBoxCox_of_one_lt_eq hl x
  refine Tendsto.congr' hev.symm ((tendsto_powerTransform_one x).comp ?_)
  simpa [one_div] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))

/-- As `λ → -∞`, `\hat{h}(x, λ) → 1 - exp (-x) = f(x, -∞)` for all `x : ℝ`. -/
theorem tendsto_normBoxCox_atBot (x : ℝ) :
    Tendsto (fun lam ↦ normBoxCox x lam) atBot (𝓝 (powerTransform x ⊥)) := by
  have hev : (fun lam ↦ normBoxCox x lam) =ᶠ[atBot]
      fun lam ↦ powerTransform x ((lam - 1 : ℝ) : EReal) :=
    (eventually_lt_atBot 1).mono fun _ hl ↦ normBoxCox_of_lt_one_eq hl x
  have hsub : Tendsto (fun lam : ℝ ↦ lam - 1) atBot atBot := by
    simpa [sub_eq_add_neg, add_comm] using
      (tendsto_const_nhds (x := (-1 : ℝ))).add_atBot (tendsto_id : Tendsto id atBot atBot)
  exact Tendsto.congr' hev.symm ((tendsto_powerTransform_atBot x).comp hsub)

/-! ### 2. Yellow-Region Unattainability and Attainment (`boxcox_norm.pdf`, L347) -/

private lemma normBoxCox_eq_powerTransform_lt_one (x lam : ℝ) :
    ∃ p : ℝ, p < 1 ∧ normBoxCox x lam = powerTransform x (p : EReal) := by
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · exact ⟨lam - 1, by linarith, normBoxCox_of_lt_one_eq hlt x⟩
  · exact ⟨0, zero_lt_one, by simp⟩
  · exact ⟨1 - 1 / lam, sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hgt)),
      normBoxCox_of_one_lt_eq hgt x⟩

/-- For every `x > 0` and every `λ : ℝ`, `\hat{h}(x, λ) < exp x - 1` (L347). -/
theorem normBoxCox_lt_exp_sub_one {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    normBoxCox x lam < Real.exp x - 1 := by
  obtain ⟨p, hp1, heq⟩ := normBoxCox_eq_powerTransform_lt_one x lam
  rw [heq, ← powerTransform_one x]
  exact powerTransform_strictMono_param_of_pos hx
    (by rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; exact hp1) (by simp [hx.le, EReal.coe_lt_top x])

/-- For every `x > 0` and every `λ : ℝ`, `1 - exp (-x) < \hat{h}(x, λ)`. -/
theorem one_sub_exp_neg_lt_normBoxCox {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    1 - Real.exp (-x) < normBoxCox x lam := by
  obtain ⟨p, hp1, heq⟩ := normBoxCox_eq_powerTransform_lt_one x lam
  rw [heq, ← powerTransform_bot x]
  have hdom : MemNonnegDom x (p : EReal) := by
    rw [memNonnegDom_iff, nonnegUpperBound_of_le_one
      (by rw [← EReal.coe_one, EReal.coe_le_coe_iff]; exact hp1.le)]
    exact ⟨hx.le, EReal.coe_lt_top x⟩
  exact powerTransform_strictMono_param_of_pos hx (EReal.bot_lt_coe _) hdom

/-- The open yellow region above `\hat{h}(x, +∞) = exp x - 1` and below `f(x, +∞) = -log(1 - x)`
(when `x < 1`) in `boxcox_norm.pdf` (L347). -/
@[nolint defsWithUnderscore]
def MemYellowRegion (x y : ℝ) : Prop :=
  0 < x ∧ Real.exp x - 1 < y ∧ (x < 1 → y < -Real.log (1 - x))

/-- Characterization of `MemYellowRegion`. -/
@[simp, grind =]
theorem memYellowRegion_iff (x y : ℝ) :
    MemYellowRegion x y ↔ 0 < x ∧ Real.exp x - 1 < y ∧ (x < 1 → y < -Real.log (1 - x)) := by rfl

/-- Unattainability (L347): no `(x, y)` with `0 < x` and `exp x - 1 ≤ y` is attained by
`normBoxCox`. -/
theorem yellowRegion_unattainable {x y : ℝ} (hx : 0 < x) (hy : Real.exp x - 1 ≤ y) :
    ¬ ∃ lam : ℝ, normBoxCox x lam = y := by
  rintro ⟨lam, rfl⟩
  exact not_lt_of_ge hy (normBoxCox_lt_exp_sub_one hx lam)

private lemma memNonnegDom_of_one_le {x l : ℝ} (hx0 : 0 ≤ x) (hl1 : 1 ≤ l)
    (hlb : ∀ _ : 1 < x, l < x / (x - 1)) : MemNonnegDom x (l : EReal) := by
  rcases eq_or_lt_of_le hl1 with rfl | hgt
  · rw [EReal.coe_one, memNonnegDom_iff, nonnegUpperBound_of_le_one le_rfl]
    exact ⟨hx0, EReal.coe_lt_top x⟩
  · rw [memNonnegDom_iff]
    refine ⟨hx0, ?_⟩
    rw [nonnegUpperBound_of_one_lt_coe hgt, EReal.coe_lt_coe_iff, lt_div_iff₀ (sub_pos.mpr hgt)]
    rcases lt_trichotomy x 1 with hxlt | rfl | hxgt
    · nlinarith [mul_le_mul_of_nonneg_right hxlt.le (sub_pos.mpr hgt).le]
    · linarith
    · have hlt := (lt_div_iff₀ (sub_pos.mpr hxgt)).mp (hlb hxgt); linarith

private lemma continuousAt_powerTransform_param {x l : ℝ} (hl1 : 1 ≤ l)
    (hx : MemNonnegDom x (l : EReal)) :
    ContinuousAt (fun t : ℝ ↦ powerTransform x (t : EReal)) l := by
  rcases eq_or_lt_of_le hl1 with rfl | hgt
  · exact tendsto_powerTransform_one x
  · have hl0 : 0 < l := zero_lt_one.trans hgt
    have hdom := (memDomain_coe_pos_ne_one hl0 hgt.ne' x).mp (memDomain_of_memNonnegDom hx)
    have hev : (fun t : ℝ ↦ powerTransform x (t : EReal)) =ᶠ[𝓝 l]
        fun t ↦ t * ((1 + (1 - t) / t * x) ^ (1 / (1 - t)) - 1) :=
      (eventually_gt_nhds hgt).mono fun _ ht ↦
        powerTransform_coe_pos_ne_one (zero_lt_one.trans ht) ht.ne' x
    rw [continuousAt_congr hev]
    have hcb : ContinuousAt (fun t : ℝ ↦ 1 + (1 - t) / t * x) l := by
      fun_prop (discharger := exact hl0.ne')
    have hce : ContinuousAt (fun t : ℝ ↦ (1 : ℝ) / (1 - t)) l := by
      fun_prop (discharger := exact sub_ne_zero.mpr hgt.ne)
    exact continuousAt_id.mul ((hcb.rpow hce (Or.inl hdom.ne')).sub continuousAt_const)

private lemma exists_unique_of_ivt {x y L : ℝ} (hx0 : 0 < x) (hy0 : Real.exp x - 1 < y)
    (hL1 : 1 < L) (hLy : y < powerTransform x (L : EReal))
    (hdom_all : ∀ t ∈ Icc (1 : ℝ) L, MemNonnegDom x (t : EReal)) :
    ∃! lam : ℝ, 1 < lam ∧ MemNonnegDom x (lam : EReal) ∧ powerTransform x (lam : EReal) = y := by
  have hcont : ContinuousOn (fun t : ℝ ↦ powerTransform x (t : EReal)) (Icc 1 L) := fun t ht ↦
    (continuousAt_powerTransform_param ht.1 (hdom_all t ht)).continuousWithinAt
  have hmem : y ∈ Icc (powerTransform x ((1 : ℝ) : EReal)) (powerTransform x (L : EReal)) := by
    rw [EReal.coe_one, powerTransform_one]; exact ⟨hy0.le, hLy.le⟩
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := (intermediate_value_Icc hL1.le hcont) hmem
  have hlam1 : 1 < lam := lt_of_le_of_ne hlam_mem.1 fun h ↦ by
    dsimp only at hlam_eq; rw [← h, EReal.coe_one, powerTransform_one] at hlam_eq; linarith
  refine ⟨lam, ⟨hlam1, hdom_all lam hlam_mem, hlam_eq⟩, fun lam' ⟨_, hdom', hlam_eq'⟩ ↦ ?_⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · exact absurd (hlam_eq'.trans hlam_eq.symm) (powerTransform_strictMono_param_of_pos hx0
      (EReal.coe_lt_coe_iff.mpr hlt) (hdom_all lam hlam_mem)).ne
  · rfl
  · exact absurd (hlam_eq.trans hlam_eq'.symm)
      (powerTransform_strictMono_param_of_pos hx0 (EReal.coe_lt_coe_iff.mpr hgt) hdom').ne

/-- Attainment on `0 < x < 1` (L347): every `(x, y)` with `exp x - 1 < y < -log (1 - x)` is
uniquely attained by `powerTransform x (λ : EReal)` for some `1 < λ`. -/
theorem yellowRegion_attained_by_powerTransform {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : Real.exp x - 1 < y) (hy1 : y < -Real.log (1 - x)) :
    ∃! lam : ℝ, 1 < lam ∧ MemNonnegDom x (lam : EReal) ∧ powerTransform x (lam : EReal) = y := by
  have hlim : Tendsto (fun t : ℝ ↦ powerTransform x (t : EReal)) atTop (𝓝 (-Real.log (1 - x))) :=
    by simpa [powerTransform_top] using tendsto_powerTransform_atTop hx1
  obtain ⟨L, hLy, hL1⟩ := ((hlim.eventually (Ioi_mem_nhds hy1)).and
    (eventually_gt_atTop (1 : ℝ))).exists
  exact exists_unique_of_ivt hx0 hy0 hL1 hLy fun t ht ↦
    memNonnegDom_of_one_le hx0.le ht.1 fun h ↦ absurd (hx1.trans h) (lt_irrefl x)

private lemma tendsto_powerTransform_one_atTop :
    Tendsto (fun l : ℝ ↦ powerTransform 1 (l : EReal)) atTop atTop := by
  have hle : ∀ᶠ l : ℝ in atTop, Real.log l ≤ powerTransform 1 (l : EReal) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with l hl1
    have hl0 : 0 < l := zero_lt_one.trans hl1
    have h1l : 0 < l - 1 := sub_pos.mpr hl1
    rw [powerTransform_coe_pos_ne_one hl0 hl1.ne',
      show 1 + (1 - l) / l * 1 = l⁻¹ by field_simp [hl0.ne']; ring,
      show (l⁻¹) ^ (1 / (1 - l)) = Real.exp (Real.log l / (l - 1)) by
        rw [Real.rpow_def_of_pos (inv_pos.mpr hl0), Real.log_inv]
        congr 1; field_simp [h1l.ne', sub_ne_zero.mpr hl1.ne]; ring]
    have hexp := Real.add_one_le_exp (Real.log l / (l - 1))
    have h2 := mul_le_mul_of_nonneg_left
      (show Real.log l / (l - 1) ≤ Real.exp (Real.log l / (l - 1)) - 1 by linarith) hl0.le
    have h3 : Real.log l ≤ l * (Real.log l / (l - 1)) := by
      rw [show l * (Real.log l / (l - 1)) = (l / (l - 1)) * Real.log l by ring]
      exact le_mul_of_one_le_left (Real.log_pos hl1).le ((one_le_div h1l).mpr (by linarith))
    exact h3.trans h2
  exact tendsto_atTop_mono' atTop hle Real.tendsto_log_atTop

private lemma tendsto_powerTransform_param_nhdsLT_of_one_lt {x : ℝ} (hx : 1 < x) :
    Tendsto (fun l : ℝ ↦ powerTransform x (l : EReal)) (𝓝[<] (x / (x - 1))) atTop := by
  set b := x / (x - 1)
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hb : 1 < b := (one_lt_div hx1).mpr (by linarith)
  have hu : Tendsto (fun l : ℝ ↦ 1 + (1 - l) / l * x) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have heq : 1 + (1 - b) / b * x = 0 := by
        dsimp [b]; field_simp [hx1.ne', (zero_lt_one.trans hx).ne']; ring
      have hc : ContinuousAt (fun l : ℝ ↦ 1 + (1 - l) / l * x) b := by
        fun_prop (discharger := exact (zero_lt_one.trans hb).ne')
      simpa [heq] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin,
        (eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds] with l hlb hl1
      have hxb : l * (x - 1) < x := (lt_div_iff₀ hx1).mp (mem_Iio.mp hlb)
      rw [show 1 + (1 - l) / l * x = (x - l * (x - 1)) / l by
        field_simp [(zero_lt_one.trans hl1).ne']; ring]
      exact div_pos (sub_pos.mpr hxb) (zero_lt_one.trans hl1)
  have hrpow := _root_.tendsto_rpow_neg_nhdsGT_zero (div_neg_of_pos_of_neg one_pos (sub_neg.mpr hb))
  have hlim : Tendsto (fun l : ℝ ↦ (1 + (1 - l) / l * x) ^ (1 / (1 - b)) - 1) (𝓝[<] b) atTop :=
    (hrpow.comp hu).atTop_add tendsto_const_nhds
  have hle : ∀ᶠ l : ℝ in 𝓝[<] b,
      (1 + (1 - l) / l * x) ^ (1 / (1 - b)) - 1 ≤ powerTransform x (l : EReal) := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds, (tendsto_nhdsWithin_iff.mp hu).2,
      (hu.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds one_pos),
      hlim.eventually_ge_atTop 0] with l hlb hl1 hupos hul1 hge0
    have hlb' : l < b := mem_Iio.mp hlb
    have hexp_le : 1 / (1 - l) ≤ 1 / (1 - b) := by
      rw [one_div, one_div]
      exact (inv_lt_inv_of_neg (sub_neg.mpr hl1) (by linarith)).mpr (by linarith) |>.le
    have hpow_le := Real.rpow_le_rpow_of_exponent_ge hupos hul1.le hexp_le
    rw [powerTransform_coe_pos_ne_one (zero_lt_one.trans hl1) hl1.ne']
    nlinarith
  exact tendsto_atTop_mono' (𝓝[<] b) hle hlim

/-- Attainment on `1 ≤ x` (L347): every `(x, y)` with `1 ≤ x` and `exp x - 1 < y` is uniquely
attained by `powerTransform x (λ : EReal)` for some `1 < λ` in `MemNonnegDom`. -/
theorem yellowRegion_attained_by_powerTransform_of_one_le {x y : ℝ} (hx1 : 1 ≤ x)
    (hy0 : Real.exp x - 1 < y) :
    ∃! lam : ℝ, 1 < lam ∧ MemNonnegDom x (lam : EReal) ∧ powerTransform x (lam : EReal) = y := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  rcases eq_or_lt_of_le hx1 with rfl | hxgt
  · obtain ⟨L, hLy, hL1⟩ := ((tendsto_powerTransform_one_atTop.eventually_gt_atTop y).and
      (eventually_gt_atTop (1 : ℝ))).exists
    exact exists_unique_of_ivt zero_lt_one hy0 hL1 hLy fun t ht ↦
      memNonnegDom_of_one_le zero_le_one ht.1 (fun h ↦ by linarith)
  · set b := x / (x - 1)
    have hb : 1 < b := (one_lt_div (sub_pos.mpr hxgt)).mpr (by linarith)
    have hEv := ((tendsto_powerTransform_param_nhdsLT_of_one_lt hxgt).eventually_gt_atTop y).and
      (eventually_mem_nhdsWithin.and ((eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds))
    obtain ⟨L, hLy, hLb, hL1⟩ := hEv.exists
    exact exists_unique_of_ivt hx0 hy0 hL1 hLy fun t ht ↦
      memNonnegDom_of_one_le hx0.le ht.1 fun _ ↦ lt_of_le_of_lt ht.2 (mem_Iio.mp hLb)

/-- Unified attainment on `MemYellowRegion` (L347). -/
theorem yellowRegion_attained_of_memYellowRegion {x y : ℝ} (h : MemYellowRegion x y) :
    ∃! lam : ℝ, 1 < lam ∧ MemNonnegDom x (lam : EReal) ∧ powerTransform x (lam : EReal) = y := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · exact yellowRegion_attained_by_powerTransform h.1 hx1 h.2.1 (h.2.2 hx1)
  · exact yellowRegion_attained_by_powerTransform_of_one_le hx1 h.2.1

/-! ### 3. Counterexamples and Sharp Repairs for Equation (31) (L350–362) -/

/-- Counterexample to Equation (31) left (`if λ > 0`, L355): at `λ = 1 > 0`, the
denominator `1 - λ` vanishes, and no real `(a, q)` makes `a * boxCoxOfPower ((1 - 1) / 1 * x) q`
agree with `powerTransform x 1 = exp x - 1` for `x > 0`. -/
theorem not_powerTransform_eq_boxCox_at_one :
    (1 - (1 : ℝ) = 0) ∧
      ∀ a q : ℝ, ∃ x : ℝ, 0 < x ∧
        powerTransform x (1 : EReal) ≠ a * boxCoxOfPower ((1 - 1) / 1 * x) q := by
  refine ⟨sub_self 1, fun a q ↦ ⟨1, one_pos, ?_⟩⟩
  simp only [sub_self, zero_div, zero_mul, boxCoxOfPower_zero_left, mul_zero, powerTransform_one]
  exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos))

/-- Sharp repair of Equation (31) left for `l < 0` (L353):
`f(x, l) = -l * h(-x / l, l + 1)` for all `x : ℝ`. -/
theorem powerTransform_coe_neg_eq_boxCox {l : ℝ} (hl : l < 0) (x : ℝ) :
    powerTransform x (l : EReal) = -l * boxCoxOfPower (-x / l) (l + 1) := by
  by_cases hln1 : l = -1
  · subst hln1
    rw [show ((-1 : ℝ) : EReal) = (-1 : EReal) by rw [EReal.coe_neg, EReal.coe_one],
      powerTransform_neg_one]
    simp
  · have hl1 : l + 1 ≠ 0 := fun h ↦ hln1 (by linarith)
    rw [powerTransform_coe_neg_ne_neg_one hl hln1, boxCoxOfPower_of_ne_zero hl1,
      Statistics.boxCox_apply, show 1 + -x / l = 1 - x / l by ring]
    field_simp [hl1]

/-- Sharp repair of Equation (31) left for `l = 0` (L354): `f(x, 0) = h(x, 1)` for all `x : ℝ`. -/
theorem powerTransform_zero_eq_boxCox (x : ℝ) :
    powerTransform x (0 : EReal) = boxCoxOfPower x 1 := by
  simp [Statistics.boxCox_apply]

/-- Sharp repair of Equation (31) left for `0 < l`, `l ≠ 1` (L355):
`f(x, l) = (l / (1 - l)) * h((1 - l) / l * x, 1 / (1 - l))` for all `x : ℝ`. -/
theorem powerTransform_coe_pos_ne_one_eq_boxCox {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1) (x : ℝ) :
    powerTransform x (l : EReal) =
      (l / (1 - l)) * boxCoxOfPower ((1 - l) / l * x) (1 / (1 - l)) := by
  have h1l : 1 - l ≠ 0 := sub_ne_zero.mpr hl1.symm
  rw [powerTransform_coe_pos_ne_one hl0 hl1, boxCoxOfPower_of_ne_zero (one_div_ne_zero h1l),
    Statistics.boxCox_apply]
  field_simp [h1l]

/-- Unified sharp repair of Equation (31) left (L352–355) separating `λ = 1`. -/
theorem powerTransform_eq_boxCoxOfPower (l x : ℝ) :
    powerTransform x (l : EReal) =
      if l < 0 then -l * boxCoxOfPower (-x / l) (l + 1)
      else if l = 0 then boxCoxOfPower x 1
      else if l = 1 then Real.exp x - 1
      else (l / (1 - l)) * boxCoxOfPower ((1 - l) / l * x) (1 / (1 - l)) := by
  split_ifs with h1 h2 h3
  · exact powerTransform_coe_neg_eq_boxCox h1 x
  · subst h2; rw [EReal.coe_zero]; exact powerTransform_zero_eq_boxCox x
  · subst h3; simp
  · exact powerTransform_coe_pos_ne_one_eq_boxCox (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)) h3 x

/-- Counterexample to Equation (31) right at `λ = 0` (L358–360): none of the stated
case guards (`λ < 0`, `λ = 1`, `λ > 0`) covers `λ = 0`, and the `λ = 1` branch fails at `x = 1`
(while the `λ > 0` branch divides by `0`). -/
theorem not_boxCoxOfPower_eq_right_at_zero :
    ¬ ((0 : ℝ) < 0 ∨ (0 : ℝ) = 1 ∨ 0 < (0 : ℝ)) ∧
      ∃ x : ℝ, 0 < 1 + x ∧ boxCoxOfPower x 0 ≠ powerTransform x (0 : EReal) := by
  refine ⟨by norm_num, ⟨1, by norm_num, ?_⟩⟩
  rw [boxCoxOfPower_zero, powerTransform_zero_param]
  have hlog : Real.log (1 + 1) < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (Real.exp_one_gt_d9.trans' (by norm_num))
  exact hlog.ne

/-- Counterexample to Equation (31) right on `0 < λ < 1` (L360): the stated `λ > 0`
branch fails inside `MemDomain` (witness `x = 1`, `λ = 1/2`). -/
theorem not_boxCoxOfPower_eq_of_Ioo :
    ∃ x lam : ℝ, 0 < lam ∧ lam < 1 ∧ 0 < 1 + x ∧
      MemDomain ((lam - 1) * x) ((1 - 1 / lam : ℝ) : EReal) ∧
      boxCoxOfPower x lam ≠
        (1 / (lam - 1)) * powerTransform ((lam - 1) * x) ((1 - 1 / lam : ℝ) : EReal) := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [show ((-1 : ℝ) : EReal) = (-1 : EReal) by rw [EReal.coe_neg, EReal.coe_one]]
  · rw [boxCoxOfPower_of_ne_zero (by norm_num), Statistics.boxCox_apply]
    norm_num [show ((-1 : ℝ) : EReal) = (-1 : EReal) by rw [EReal.coe_neg, EReal.coe_one]]
    have hlt1 : (((1 + 1 : ℝ) ^ (1 / 2 : ℝ) - 1) / (1 / 2)) < 1 := by
      rw [show (1 + 1 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 by rw [← Real.sqrt_eq_rpow]; norm_num]
      have hs2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    have hgt1 : 1 < (-2 : ℝ) * Real.log (-(1 / 2) + 1) := by
      rw [show (-2 : ℝ) * Real.log (-(1 / 2) + 1) = Real.log 4 by
        rw [show -(1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring, ← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
    linarith

/-- Sharp repair of Equation (31) right for `l < 1` (including `l = 0`, L358):
`h(x, l) = (1 / (1 - l)) * f((1 - l) * x, l - 1)` for all `x : ℝ`. -/
theorem boxCoxOfPower_of_lt_one {l : ℝ} (hl : l < 1) (x : ℝ) :
    boxCoxOfPower x l = (1 / (1 - l)) * powerTransform ((1 - l) * x) ((l - 1 : ℝ) : EReal) := by
  have h1l : 1 - l ≠ 0 := sub_ne_zero.mpr hl.ne'
  rw [← normBoxCox_of_lt_one_eq hl]
  by_cases h0 : l = 0
  · subst h0; simp
  · rw [normBoxCox_of_lt_one_ne_zero h0 hl, boxCoxOfPower_of_ne_zero h0, Statistics.boxCox_apply]
    field_simp [h0, h1l]

/-- Sharp repair of Equation (31) right at `l = 0`: `h(x, 0) = f(x, -1)` for all `x : ℝ`. -/
theorem boxCoxOfPower_zero_eq_powerTransform (x : ℝ) :
    boxCoxOfPower x 0 = powerTransform x (-1 : EReal) := by simp

/-- Sharp repair of Equation (31) right at `l = 1` (L359): `h(x, 1) = f(x, 0)` for all `x : ℝ`. -/
theorem boxCoxOfPower_one_eq_powerTransform (x : ℝ) :
    boxCoxOfPower x 1 = powerTransform x (0 : EReal) := by simp [Statistics.boxCox_apply]

/-- Sharp repair of Equation (31) right for `1 < l` (L360):
`h(x, l) = (1 / (l - 1)) * f((l - 1) * x, 1 - 1 / l)` for all `x : ℝ`. -/
theorem boxCoxOfPower_of_one_lt {l : ℝ} (hl : 1 < l) (x : ℝ) :
    boxCoxOfPower x l =
      (1 / (l - 1)) * powerTransform ((l - 1) * x) ((1 - 1 / l : ℝ) : EReal) := by
  have hl0 : l ≠ 0 := by linarith
  rw [← normBoxCox_of_one_lt_eq hl, normBoxCox_of_gt_one hl, boxCoxOfPower_of_ne_zero hl0,
    Statistics.boxCox_apply]
  field_simp [hl0, sub_ne_zero.mpr hl.ne']

/-- Dual representation for `l < 0`: `h(x, l)` also equals
`(1 / (l - 1)) * f((l - 1) * x, 1 - 1 / l)`. -/
theorem boxCoxOfPower_of_lt_zero_eq_gt_one {l : ℝ} (hl : l < 0) (x : ℝ) :
    boxCoxOfPower x l =
      (1 / (l - 1)) * powerTransform ((l - 1) * x) ((1 - 1 / l : ℝ) : EReal) := by
  have hL : 1 < 1 - 1 / l := by linarith [div_neg_of_pos_of_neg one_pos hl]
  have hL0 : 0 < 1 - 1 / l := zero_lt_one.trans hL
  have h1l : l - 1 ≠ 0 := by linarith
  have hsub : 1 - 1 / l = (l - 1) / l := by field_simp [hl.ne]
  rw [boxCoxOfPower_of_ne_zero hl.ne, Statistics.boxCox_apply,
    powerTransform_coe_pos_ne_one hL0 hL.ne',
    show 1 + (1 - (1 - 1 / l)) / (1 - 1 / l) * ((l - 1) * x) = 1 + x by
      rw [hsub]; field_simp [hl.ne, h1l]; ring,
    show 1 / (1 - (1 - 1 / l)) = l by rw [hsub]; field_simp [hl.ne, h1l]; ring]
  field_simp [hl.ne, h1l]

/-- Unified sharp repair of Equation (31) right (L357–361) using `l < 1`, `l = 1`, `1 < l`. -/
theorem boxCoxOfPower_eq_powerTransform (l x : ℝ) :
    boxCoxOfPower x l =
      if l < 1 then (1 / (1 - l)) * powerTransform ((1 - l) * x) ((l - 1 : ℝ) : EReal)
      else if l = 1 then powerTransform x (0 : EReal)
      else (1 / (l - 1)) * powerTransform ((l - 1) * x) ((1 - 1 / l : ℝ) : EReal) := by
  split_ifs with h1 h2
  · exact boxCoxOfPower_of_lt_one h1 x
  · subst h2; exact boxCoxOfPower_one_eq_powerTransform x
  · exact boxCoxOfPower_of_one_lt (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)) x

/-! ### 4. Scaled Box-Cox Reduction for `λ > 1` and Exponent Erratum (L363) -/

/-- Counterexample (L363): for `λ > 1`, the Box-Cox exponent `q = 1 / (1 - λ)` need
not lie in `[-1, 0)` (witness `λ = 3/2`, where `q = -2`). -/
theorem not_boxCox_exponent_in_Ico_neg_one_zero :
    ∃ lam : ℝ, 1 < lam ∧ (1 / (1 - lam) : ℝ) ∉ Ico (-1 : ℝ) 0 := by
  refine ⟨3 / 2, by norm_num, ?_⟩
  norm_num [mem_Ico]

/-- For all `l > 1`, the Box-Cox exponent `q = 1 / (1 - l)` is strictly negative. -/
theorem boxCox_exponent_neg {l : ℝ} (hl : 1 < l) : 1 / (1 - l) < 0 :=
  div_neg_of_pos_of_neg one_pos (sub_neg.mpr hl)

/-- Sharp repair (L363): for `l > 1`, `1 / (1 - l) ∈ [-1, 0)` if and only if `2 ≤ l`. -/
theorem boxCox_exponent_mem_Ico_iff {l : ℝ} (hl : 1 < l) :
    1 / (1 - l) ∈ Ico (-1 : ℝ) 0 ↔ 2 ≤ l := by
  have h1l : 0 < l - 1 := sub_pos.mpr hl
  rw [mem_Ico, and_iff_left (boxCox_exponent_neg hl),
    show 1 / (1 - l) = -(1 / (l - 1)) by field_simp [h1l.ne', sub_ne_zero.mpr hl.ne]; ring,
    neg_le_neg_iff, div_le_one h1l]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Sharp repair (L363): for `l > 1`, `1 / (1 - l) < -1` if and only if `l < 2`. -/
theorem boxCox_exponent_lt_neg_one_iff {l : ℝ} (hl : 1 < l) :
    1 / (1 - l) < -1 ↔ l < 2 := by
  have h := not_iff_not.mpr (boxCox_exponent_mem_Ico_iff hl)
  simp only [mem_Ico, boxCox_exponent_neg hl, and_true, not_le] at h
  exact h

/-- Scaled negative-exponent Box-Cox reduction (L363): for `1 < l`, with `a = l / (1 - l) < 0`,
`b = (1 - l) / l < 0`, and `q = 1 / (1 - l) < 0`, we have
`f(x, l) = a * ((b * x + 1) ^ q - 1) / q = a * h(b * x, q)`. -/
theorem powerTransform_gt_one_eq_scaled_boxCox {l : ℝ} (hl : 1 < l) (x : ℝ) :
    let a := l / (1 - l)
    let b := (1 - l) / l
    let q := 1 / (1 - l)
    a < 0 ∧ b < 0 ∧ q < 0 ∧
      powerTransform x (l : EReal) = a * ((b * x + 1) ^ q - 1) / q ∧
      powerTransform x (l : EReal) = a * boxCoxOfPower (b * x) q := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have h1l : 1 - l < 0 := sub_neg.mpr hl
  have hq : 1 / (1 - l) < 0 := div_neg_of_pos_of_neg one_pos h1l
  have hbox := powerTransform_coe_pos_ne_one_eq_boxCox hl0 hl.ne' x
  refine ⟨div_neg_of_pos_of_neg hl0 h1l, div_neg_of_neg_of_pos h1l hl0, hq, ?_, hbox⟩
  rw [hbox, boxCoxOfPower_of_ne_zero hq.ne, Statistics.boxCox_apply]
  ring

/-- The linear ramp `x ↦ b * x + 1` with `b = (1 - l) / l < 0` (`1 < l`) is strictly decreasing,
takes value `1` at `0`, and vanishes at `-b⁻¹ = l / (l - 1) > 1` (L363). -/
theorem strictAnti_linearRamp_gt_one {l : ℝ} (hl : 1 < l) :
    let b := (1 - l) / l
    StrictAnti (fun x : ℝ ↦ b * x + 1) ∧ b * 0 + 1 = 1 ∧
      b * (-b⁻¹) + 1 = 0 ∧ -b⁻¹ = l / (l - 1) ∧ 1 < -b⁻¹ := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hb : (1 - l) / l < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hl) hl0
  have hneg_inv : -((1 - l) / l)⁻¹ = l / (l - 1) := by
    field_simp [hl0.ne', sub_ne_zero.mpr hl.ne]; ring
  refine ⟨fun x y hxy ↦ by nlinarith, by ring, ?_, hneg_inv, ?_⟩
  · rw [mul_neg, mul_inv_cancel₀ hb.ne]; ring
  · rw [hneg_inv, one_lt_div (sub_pos.mpr hl)]; linarith

/-- For every finite `l > 1`, `x = 1` lies strictly inside `MemNonnegDom 1 l` (`1 < l / (l - 1)`),
and `powerTransform x l → +∞` as `x → (-b⁻¹)⁻ = (l / (l - 1))⁻` (L363). -/
theorem tendsto_powerTransform_nhdsLT_of_neg_inv {l : ℝ} (hl : 1 < l) :
    MemNonnegDom 1 (l : EReal) ∧
      Tendsto (fun x ↦ powerTransform x (l : EReal)) (𝓝[<] (-((1 - l) / l)⁻¹)) atTop := by
  have hneg_inv : -((1 - l) / l)⁻¹ = l / (l - 1) := by
    field_simp [(zero_lt_one.trans hl).ne', sub_ne_zero.mpr hl.ne]; ring
  refine ⟨?_, ?_⟩
  · rw [memNonnegDom_iff]
    refine ⟨zero_le_one, ?_⟩
    rw [nonnegUpperBound_of_one_lt_coe hl, EReal.coe_lt_coe_iff, one_lt_div (sub_pos.mpr hl)]
    linarith
  · rw [hneg_inv]; exact tendsto_powerTransform_nhdsLT_of_one_lt hl

/-- As `l → +∞`, the blowup endpoint `-b⁻¹ = l / (l - 1)` approaches `1` (L363). -/
theorem tendsto_neg_inv_slope_atTop :
    Tendsto (fun l : ℝ ↦ -((1 - l) / l)⁻¹) atTop (𝓝 1) := by
  have hev : (fun l : ℝ ↦ -((1 - l) / l)⁻¹) =ᶠ[atTop] fun l ↦ (1 - l⁻¹)⁻¹ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with l hl
    field_simp [(zero_lt_one.trans hl).ne', sub_ne_zero.mpr hl.ne]; ring
  refine Tendsto.congr' hev.symm ?_
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).inv₀ (by norm_num)

end Papers.arxiv_2502_10647
