module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Himmel, "Homogeneity",
   arXiv:2509.25227 (v2), https://arxiv.org/abs/2509.25227. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2509_25227.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Examples of Homogeneity Functions, the Harmonic Mean, and Internal Means

This module formalizes Sections 2, 3, and 4 of Martin Himmel, *Homogeneity* (`arXiv:2509.25227v2`).
It computes the multiplicative, additive, logarithmic, and exponential homogeneity functions of the
classical single-variable generators (linear, power, identity, exponential, logarithmic, sine, and
cosine functions, including Chebyshev polynomial representations), develops the bivariable
homogeneity theory of the harmonic mean and its interplay with the arithmetic and geometric means,
and analyzes homogeneity properties of `min`, `max`, and positive internal means.

## Main declarations

* `Papers.arxiv_2509_25227.mulHom_const_mul`, `addHom_const_mul`, `logHom_const_mul`,
  `expHom_const_mul`: homogeneity functions of linear generators `y ↦ c * y`.
* `Papers.arxiv_2509_25227.mulHom_rpow`, `addHom_rpow`, `logHom_rpow`, `expHom_rpow`,
  `expHom_rpow_scale`, `addHom_id`, `mulHom_id`, `logHom_id`, `expHom_id`: power and identity
  generators.
* `Papers.arxiv_2509_25227.mulHom_const_rpow`, `addHom_const_rpow`, `logHom_const_rpow`,
  `expHom_const_rpow`: exponential generators `y ↦ a ^ y`.
* `Papers.arxiv_2509_25227.mulHom_const_mul_log`, `addHom_const_mul_log`,
  `addHom_const_mul_log_scale`, `logHom_const_mul_log`, `expHom_const_mul_log`,
  `expHom_const_mul_log_zero_tendsto_one`: logarithmic generators `y ↦ c * log y`.
* `Papers.arxiv_2509_25227.mulHom_sin_complex`, `addHom_sin`, `logHom_sin`, `expHom_sin`,
  `mulHom_cos_complex`, `chebyshev_T_eval_eq_cos_arccos`, `cos_int_mul_eq_chebyshev_T`,
  `mulHom_cos_int_eq_chebyshev_T`, `addHom_cos`, `logHom_cos`, `expHom_cos`,
  `expHom_cos_complex`: trigonometric generators and Chebyshev polynomial formulas.
* `Papers.arxiv_2509_25227.bivarMulHom_harmonicMean`, `bivarAddHom_harmonicMean`,
  `bivarAddHom_harmonicMean_disparity`, `bivarExpHom_harmonicMean`, `bivarLogHom_harmonicMean`,
  `harmonicMean_eq_geomMean_sq_div_arithMean`, `bivarAddHom_geomMean_sq`,
  `bivarAddHom_harmonicMean_diag`, `bivarExpHom_harmonicMean_diag`,
  `bivarLogHom_harmonicMean_diag`: homogeneity of the harmonic mean.
* `Papers.arxiv_2509_25227.min_eq_half_add_sub_abs`, `max_eq_half_add_add_abs`,
  `bivarAddHom_min`, `bivarExpHom_min`, `bivarLogHom_min`, `bivarMulHom_min`,
  `bivarMulHom_min_ite`, `bivarAddHom_max`, `bivarExpHom_max`, `bivarLogHom_max`,
  `bivarMulHom_max`, `bivarMulHom_max_ite`, `IsInternalMean.bivarMulHom_mul_bounds`:
  homogeneity of `min`, `max`, and positive internal means.

## Source correspondence

* Section 2.1 (`Homogeneity.tex`, lines 777–818): linear functions.
* Section 2.2 (`Homogeneity.tex`, lines 819–874): power functions and Remark 12 (`id`).
* Section 2.3 (`Homogeneity.tex`, lines 876–916): exponential functions.
* Section 2.4 (`Homogeneity.tex`, lines 925–977): logarithmic functions and limit at `(1, 0)`.
* Section 2.5 (`Homogeneity.tex`, lines 982–1032): sine function.
* Section 2.6 (`Homogeneity.tex`, lines 1034–1100): cosine function and Chebyshev polynomials.
* Section 3 (`Homogeneity.tex`, lines 1102–1189): bivariable homogeneity of the harmonic mean.
* Section 4 (`Homogeneity.tex`, lines 1191–1256): `min`, `max`, and internality bounds for means.

## Formalization Notes

* Section 2.6 (`Homogeneity.tex`, line 1049): the displayed identity `\cos(tx) = T_t(x)` evaluates
  the Chebyshev polynomial `T_t` at `x` rather than `\cos x` (refuted at `t = 1, x = 0` in
  `cos_mul_ne_chebyshev_T_self`, where `\cos 0 = 1 \neq 0 = T_1(0)`). The repaired identity
  `\cos(nx) = T_n(\cos x)` is proved in `cos_int_mul_eq_chebyshev_T` and
  `cos_nat_mul_eq_chebyshev_T`.
* Section 3.2 and 3.4 (`Homogeneity.tex`, lines 1126 and 1176): the two displayed formulas for the
  additive homogeneity function `\textsc{a}_H(x, y, t)` of the harmonic mean omit factors of `2`
  from `A(x, y) = (x + y) / 2` (refuted at `x = y = t = 1` in
  `bivarAddHom_harmonicMean_line1126_counterexample` and
  `bivarAddHom_harmonicMean_line1176_counterexample`, where `\textsc{a}_H(1, 1, 1) = 1` while the
  displayed expressions evaluate to `1/4` and `1/2`). The exact repaired forms are proved in
  `bivarAddHom_harmonicMean`, `bivarAddHom_harmonicMean_disparity`, and
  `bivarAddHom_harmonicMean_eq_add_sq_sub`.
* Section 4 (`Homogeneity.tex`, lines 1234 and 1252–1253): in line 1234, the denominator of
  `\textsc{m}_{\max}(x, y, t)` is written `x + y - |x - y|` (`= 2 \min(x, y)`) instead of
  `x + y + |x - y|` (`= 2 \max(x, y)`); in lines 1252–1253, substituting
  `M(tx, ty) = \textsc{m}_M(x, y, t) M(x, y)` into `\min(tx, ty) \le M(tx, ty) \le \max(tx, ty)`
  divides by `\min(x, y)`, `M(x, y)`, and `\max(x, y)` instead of multiplying by them. Both are
  refuted on `(0, +\infty)` at `x = 1, y = 3, t = 1` in `bivarMulHom_max_line1234_counterexample`
  and `internalMean_div_bounds_counterexample`, and repaired in `bivarMulHom_max` and
  `IsInternalMean.bivarMulHom_mul_bounds`.
-/

public section

namespace Papers.arxiv_2509_25227

/-! ### Section 2.1: Linear (Additive) Generators -/

/-- For a nonzero slope `c` and nonzero `x`, the multiplicative homogeneity function of `y ↦ c * y`
equals `t`. -/
theorem mulHom_const_mul {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) (t : ℝ) :
    mulHom (fun y ↦ c * y) x t = t := by
  rw [mulHom_apply]
  have hcx : c * x ≠ 0 := mul_ne_zero hc hx
  calc
    c * (t * x) / (c * x) = t * (c * x) / (c * x) := by ring
    _ = t := mul_div_cancel_right₀ t hcx

/-- For `c ≠ 0` and `x ≠ 0`, the multiplicative homogeneity function of `f(y) = c * y` equals
`f(t) / f(1) = (c * t) / (c * 1)`. -/
theorem mulHom_const_mul_eq_div_one {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) (t : ℝ) :
    mulHom (fun y ↦ c * y) x t = (c * t) / (c * 1) := by
  rw [mulHom_const_mul hc hx t, mul_one, mul_div_cancel_left₀ t hc]

/-- The additive homogeneity function of `y ↦ c * y` equals `c * t`. -/
theorem addHom_const_mul (c x t : ℝ) : addHom (fun y ↦ c * y) x t = c * t := by
  rw [addHom_apply]; ring

/-- The logarithmic homogeneity function of `y ↦ c * y` equals `c * x * (t - 1)`. -/
theorem logHom_const_mul (c x t : ℝ) : logHom (fun y ↦ c * y) x t = c * x * (t - 1) := by
  rw [logHom_apply]; ring

/-- For `c ≠ 0` and `x ≠ 0`, the logarithmic homogeneity function of `f(y) = c * y` factors as
`f(x) * mulHom f x (t - 1)`. -/
theorem logHom_const_mul_eq_mul_mulHom {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) (t : ℝ) :
    logHom (fun y ↦ c * y) x t = c * x * mulHom (fun y ↦ c * y) x (t - 1) := by
  rw [logHom_const_mul, mulHom_const_mul hc hx (t - 1)]

/-- For `c ≠ 0` and `x ≠ 0`, the exponential homogeneity function of `y ↦ c * y` equals
`1 + t / x`. -/
theorem expHom_const_mul {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) (t : ℝ) :
    expHom (fun y ↦ c * y) x t = 1 + t / x := by
  rw [expHom_apply, mul_div_mul_left (x + t) x hc, add_div, div_self hx]

/-- For `c ≠ 0` and `x ≠ 0`, the exponential homogeneity function of `f(y) = c * y` equals
`1 + f(t) / f(x) = 1 + (c * t) / (c * x)`. -/
theorem expHom_const_mul_eq_one_add_div {c x : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) (t : ℝ) :
    expHom (fun y ↦ c * y) x t = 1 + (c * t) / (c * x) := by
  rw [expHom_const_mul hc hx t, mul_div_mul_left t x hc]

/-! ### Section 2.2: Power Generators and the Identity Function -/

/-- For `p : ℝ` and positive `x` and `t`, the multiplicative homogeneity function of `y ↦ y ^ p`
equals `t ^ p`. -/
theorem mulHom_rpow (p : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    mulHom (fun y ↦ y ^ p) x t = t ^ p := by
  rw [mulHom_apply, Real.mul_rpow ht.le hx.le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx p).ne']

/-- The additive homogeneity function of `y ↦ y ^ p` equals `(x + t) ^ p - x ^ p`. -/
theorem addHom_rpow (p x t : ℝ) : addHom (fun y ↦ y ^ p) x t = (x + t) ^ p - x ^ p := by
  rw [addHom_apply]

/-- For `p : ℝ` and positive `x` and `t`, the logarithmic homogeneity function of `y ↦ y ^ p`
equals `x ^ p * (t ^ p - 1)`. -/
theorem logHom_rpow (p : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    logHom (fun y ↦ y ^ p) x t = x ^ p * (t ^ p - 1) := by
  rw [logHom_apply, Real.mul_rpow ht.le hx.le]; ring

/-- For `p : ℝ`, `0 < x`, and `0 < x + t`, the exponential homogeneity function of `y ↦ y ^ p`
equals `(1 + t / x) ^ p`. -/
theorem expHom_rpow (p : ℝ) {x t : ℝ} (hx : 0 < x) (hxt : 0 < x + t) :
    expHom (fun y ↦ y ^ p) x t = (1 + t / x) ^ p := by
  rw [expHom_apply, ← Real.div_rpow hxt.le hx.le p, add_div, div_self hx.ne']

/-- For `p : ℝ` and positive `x`, `t`, and `s`, the exponential homogeneity function of `y ↦ y ^ p`
is homogeneous of degree zero under positive joint scaling `(x, t) ↦ (s * x, s * t)`. -/
theorem expHom_rpow_scale (p : ℝ) {x t s : ℝ} (hx : 0 < x) (ht : 0 < t) (hs : 0 < s) :
    expHom (fun y ↦ y ^ p) (s * x) (s * t) = expHom (fun y ↦ y ^ p) x t := by
  have hsx : 0 < s * x := mul_pos hs hx
  have hsxt : 0 < s * x + s * t := add_pos hsx (mul_pos hs ht)
  rw [expHom_rpow p hsx hsxt, expHom_rpow p hx (add_pos hx ht), mul_div_mul_left t x hs.ne']

/-- The additive homogeneity function of `id` equals `t`. -/
theorem addHom_id (x t : ℝ) : addHom id x t = t := by
  simp only [addHom_apply, id_eq, add_sub_cancel_left]

/-- For `x ≠ 0`, the multiplicative homogeneity function of `id` equals `t`. -/
theorem mulHom_id {x : ℝ} (hx : x ≠ 0) (t : ℝ) : mulHom id x t = t := by
  simp only [mulHom_apply, id_eq, mul_div_cancel_right₀ t hx]

/-- The logarithmic homogeneity function of `id` equals `x * (t - 1)`. -/
theorem logHom_id (x t : ℝ) : logHom id x t = x * (t - 1) := by
  simp only [logHom_apply, id_eq]; ring

/-- For `x ≠ 0`, the exponential homogeneity function of `id` equals `1 + t / x`. -/
theorem expHom_id {x : ℝ} (hx : x ≠ 0) (t : ℝ) : expHom id x t = 1 + t / x := by
  simp only [expHom_apply, id_eq, add_div, div_self hx]

/-! ### Section 2.3: Exponential Generators -/

/-- For `0 < a`, the multiplicative homogeneity function of `y ↦ a ^ y` equals
`a ^ (x * (t - 1))`. -/
theorem mulHom_const_rpow {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    mulHom (fun y ↦ a ^ y) x t = a ^ (x * (t - 1)) := by
  have heq : t * x - x = x * (t - 1) := by ring
  rw [mulHom_apply, ← Real.rpow_sub ha, heq]

/-- For `0 < a`, the additive homogeneity function of `y ↦ a ^ y` equals `a ^ x * (a ^ t - 1)`. -/
theorem addHom_const_rpow {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    addHom (fun y ↦ a ^ y) x t = a ^ x * (a ^ t - 1) := by
  rw [addHom_apply, Real.rpow_add ha]; ring

/-- For `0 < a`, the logarithmic homogeneity function of `y ↦ a ^ y` equals
`a ^ x * (a ^ (x * (t - 1)) - 1)`. -/
theorem logHom_const_rpow {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    logHom (fun y ↦ a ^ y) x t = a ^ x * (a ^ (x * (t - 1)) - 1) := by
  have heq : x + x * (t - 1) = t * x := by ring
  rw [logHom_apply, mul_sub, mul_one, ← Real.rpow_add ha, heq]

/-- For `0 < a`, the logarithmic homogeneity function of `f(y) = a ^ y` factors as
`a ^ x * (mulHom f x t - 1)`. -/
theorem logHom_const_rpow_eq_mul_mulHom {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    logHom (fun y ↦ a ^ y) x t = a ^ x * (mulHom (fun y ↦ a ^ y) x t - 1) := by
  rw [logHom_const_rpow ha, mulHom_const_rpow ha]

/-- For `0 < a`, the exponential homogeneity function of `y ↦ a ^ y` equals `a ^ t`. -/
theorem expHom_const_rpow {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    expHom (fun y ↦ a ^ y) x t = a ^ t := by
  rw [expHom_apply, Real.rpow_add ha, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ha x).ne']

/-! ### Section 2.4: Logarithmic Generators -/

/-- For `c ≠ 0`, `0 < x`, `x ≠ 1`, and `0 < t`, the multiplicative homogeneity function of
`y ↦ c * log y` equals `1 + log t / log x`. -/
theorem mulHom_const_mul_log {c x t : ℝ} (hc : c ≠ 0) (hx : 0 < x) (hx1 : x ≠ 1) (ht : 0 < t) :
    mulHom (fun y ↦ c * Real.log y) x t = 1 + Real.log t / Real.log x := by
  have hlogx : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  rw [mulHom_apply, mul_div_mul_left _ _ hc, Real.log_mul ht.ne' hx.ne', add_comm, add_div,
    div_self hlogx]

/-- For `c ≠ 0`, `0 < x`, `x ≠ 1`, and `0 < t`, the multiplicative homogeneity function of
`f(y) = c * log y` equals `1 + f(t) / f(x) = 1 + (c * log t) / (c * log x)`. -/
theorem mulHom_const_mul_log_eq_one_add_div {c x t : ℝ} (hc : c ≠ 0) (hx : 0 < x) (hx1 : x ≠ 1)
    (ht : 0 < t) :
    mulHom (fun y ↦ c * Real.log y) x t = 1 + (c * Real.log t) / (c * Real.log x) := by
  rw [mulHom_const_mul_log hc hx hx1 ht, mul_div_mul_left _ _ hc]

/-- For `0 < x` and `0 < x + t`, the additive homogeneity function of `y ↦ c * log y` equals
`c * log (1 + t / x)`. -/
theorem addHom_const_mul_log (c : ℝ) {x t : ℝ} (hx : 0 < x) (hxt : 0 < x + t) :
    addHom (fun y ↦ c * Real.log y) x t = c * Real.log (1 + t / x) := by
  have h1 : 1 + t / x = (x + t) / x := by rw [add_div, div_self hx.ne']
  rw [addHom_apply, h1, Real.log_div hxt.ne' hx.ne']; ring

/-- For `0 < x`, `0 < x + t`, and `0 < s`, the additive homogeneity function of `y ↦ c * log y` is
homogeneous of degree zero: `addHom f (s * x) (s * t) = addHom f x t`. -/
theorem addHom_const_mul_log_scale (c : ℝ) {x t s : ℝ} (hx : 0 < x) (hxt : 0 < x + t)
    (hs : 0 < s) :
    addHom (fun y ↦ c * Real.log y) (s * x) (s * t) = addHom (fun y ↦ c * Real.log y) x t := by
  have hsx : 0 < s * x := mul_pos hs hx
  have hsxt : 0 < s * x + s * t := by
    have heq : s * x + s * t = s * (x + t) := by ring
    rw [heq]; exact mul_pos hs hxt
  rw [addHom_const_mul_log c hsx hsxt, addHom_const_mul_log c hx hxt, mul_div_mul_left t x hs.ne']

/-- For `0 < x` and `0 < t`, the logarithmic homogeneity function of `y ↦ c * log y` equals
`c * log t`. -/
theorem logHom_const_mul_log (c : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    logHom (fun y ↦ c * Real.log y) x t = c * Real.log t := by
  rw [logHom_apply, Real.log_mul ht.ne' hx.ne']; ring

/-- For `c ≠ 0`, `0 < x`, and `x ≠ 1`, the exponential homogeneity function of `y ↦ c * log y`
equals `log (x + t) / log x`. -/
theorem expHom_const_mul_log {c x : ℝ} (hc : c ≠ 0) (hx : 0 < x) (hx1 : x ≠ 1) (t : ℝ) :
    expHom (fun y ↦ c * Real.log y) x t = Real.log (x + t) / Real.log x := by
  have hlogx : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  rw [expHom_apply, div_eq_div_iff (mul_ne_zero hc hlogx) hlogx]; ring

/-- For `c ≠ 0`, as `x → 1` with `x ≠ 1` at `t = 0`, `expHom (fun y ↦ c * log y) x 0` tends to
`1`. -/
theorem expHom_const_mul_log_zero_tendsto_one {c : ℝ} (hc : c ≠ 0) :
    Filter.Tendsto (fun x ↦ expHom (fun y ↦ c * Real.log y) x 0) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos), self_mem_nhdsWithin] with x hx
    hx1
  have hlogx : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  rw [expHom_const_mul_log hc hx hx1 0, add_zero, div_self hlogx]

/-! ### Section 2.5: Sine Generator -/

private lemma exp_I_mul_add_exp_neg_I_mul (u : ℝ) :
    Complex.exp (Complex.I * u) + Complex.exp (-Complex.I * u) = 2 * (Real.cos u : ℂ) := by
  rw [Complex.ofReal_cos, Complex.two_cos]
  congr 1 <;> congr 1 <;> ring

private lemma cos_sub_pi_div_two_eq_sin (u : ℝ) : Real.cos (u - Real.pi / 2) = Real.sin u := by
  rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Whenever `sin x ≠ 0`, the multiplicative homogeneity function of `Real.sin` admits the Euler
complex-exponential representation with phase shift `-π / 2`. -/
theorem mulHom_sin_complex {x : ℝ} (hsin : Real.sin x ≠ 0) (t : ℝ) :
    ((mulHom Real.sin x t : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (t * x - Real.pi / 2)) +
          Complex.exp (-Complex.I * (t * x - Real.pi / 2))) /
        (Complex.exp (Complex.I * (x - Real.pi / 2)) +
          Complex.exp (-Complex.I * (x - Real.pi / 2))) := by
  have h1 : Complex.exp (Complex.I * (t * x - Real.pi / 2)) +
      Complex.exp (-Complex.I * (t * x - Real.pi / 2)) = 2 * (Real.sin (t * x) : ℂ) := by
    have hcast : (t : ℂ) * x - Real.pi / 2 = ((t * x - Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, exp_I_mul_add_exp_neg_I_mul, cos_sub_pi_div_two_eq_sin]
  have h2 : Complex.exp (Complex.I * (x - Real.pi / 2)) +
      Complex.exp (-Complex.I * (x - Real.pi / 2)) = 2 * (Real.sin x : ℂ) := by
    have hcast : (x : ℂ) - Real.pi / 2 = ((x - Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, exp_I_mul_add_exp_neg_I_mul, cos_sub_pi_div_two_eq_sin]
  have hsinC : (Real.sin x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [mulHom_apply, Complex.ofReal_div, h1, h2,
    div_eq_div_iff hsinC (mul_ne_zero two_ne_zero hsinC)]
  ring

/-- Angle-addition expansion of the additive homogeneity function of `Real.sin`. -/
theorem addHom_sin_eq_add (x t : ℝ) :
    addHom Real.sin x t = Real.sin x * (Real.cos t - 1) + Real.sin t * Real.cos x := by
  rw [addHom_apply, Real.sin_add]; ring

/-- Product-to-sum form of the additive homogeneity function of `Real.sin`. -/
theorem addHom_sin (x t : ℝ) :
    addHom Real.sin x t = 2 * Real.sin (t / 2) * Real.cos (t / 2 + x) := by
  have h1 : (x + t - x) / 2 = t / 2 := by ring
  have h2 : (x + t + x) / 2 = t / 2 + x := by ring
  rw [addHom_apply, Real.sin_sub_sin, h1, h2]

/-- Product-to-sum form of the logarithmic homogeneity function of `Real.sin`. -/
theorem logHom_sin (x t : ℝ) :
    logHom Real.sin x t = -2 * Real.sin (x / 2 * (1 - t)) * Real.cos (x / 2 * (1 + t)) := by
  have h1 : (t * x - x) / 2 = -(x / 2 * (1 - t)) := by ring
  have h2 : (t * x + x) / 2 = x / 2 * (1 + t) := by ring
  rw [logHom_apply, Real.sin_sub_sin, h1, h2, Real.sin_neg]; ring

/-- Whenever `sin x ≠ 0`, the exponential homogeneity function of `Real.sin` equals
`cos t + sin t * cot x`. -/
theorem expHom_sin {x : ℝ} (hsin : Real.sin x ≠ 0) (t : ℝ) :
    expHom Real.sin x t = Real.cos t + Real.sin t * Real.cot x := by
  rw [expHom_apply, Real.sin_add, Real.cot_eq_cos_div_sin, add_div,
    mul_div_cancel_left₀ _ hsin]; ring

/-! ### Section 2.6: Cosine Generator and Chebyshev Polynomials -/

/-- Whenever `cos x ≠ 0`, the multiplicative homogeneity function of `Real.cos` admits the Euler
complex-exponential representation `(e^{itx} + e^{-itx}) / (e^{ix} + e^{-ix})`. -/
theorem mulHom_cos_complex {x : ℝ} (hcos : Real.cos x ≠ 0) (t : ℝ) :
    ((mulHom Real.cos x t : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (t * x)) + Complex.exp (-Complex.I * (t * x))) /
        (Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x)) := by
  have h1 : Complex.exp (Complex.I * (t * x)) + Complex.exp (-Complex.I * (t * x)) =
      2 * (Real.cos (t * x) : ℂ) := by
    have hcast : (t : ℂ) * x = ((t * x : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, exp_I_mul_add_exp_neg_I_mul]
  have h2 : Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x) = 2 * (Real.cos x : ℂ) :=
    exp_I_mul_add_exp_neg_I_mul x
  have hcosC : (Real.cos x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  rw [mulHom_apply, Complex.ofReal_div, h1, h2,
    div_eq_div_iff hcosC (mul_ne_zero two_ne_zero hcosC)]; ring

/-- On `[-1, 1]`, the `n`-th Chebyshev polynomial of the first kind satisfies
`T_n(x) = cos (n * arccos x)`. -/
theorem chebyshev_T_eval_eq_cos_arccos (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (Polynomial.Chebyshev.T ℝ n).eval x = Real.cos (n * Real.arccos x) := by
  conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
  simp only [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]

/-- Base cases `T_0 = 1`, `T_1 = X` and three-term recurrence
`T_{n + 2}(x) = 2 * x * T_{n + 1}(x) - T_n(x)` for Chebyshev polynomials of the first kind. -/
theorem chebyshev_T_base_and_recurrence (n : ℕ) (x : ℝ) :
    Polynomial.Chebyshev.T ℝ 0 = 1 ∧ Polynomial.Chebyshev.T ℝ 1 = Polynomial.X ∧
      (Polynomial.Chebyshev.T ℝ (n + 2)).eval x =
        2 * x * (Polynomial.Chebyshev.T ℝ (n + 1)).eval x -
          (Polynomial.Chebyshev.T ℝ n).eval x := by
  refine ⟨Polynomial.Chebyshev.T_zero ℝ, Polynomial.Chebyshev.T_one ℝ, ?_⟩
  rw [Polynomial.Chebyshev.T_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

/-- Counterexample showing that `cos (n * x)` does not equal `T_n(x)` when `T_n` is evaluated at `x`
directly rather than at `cos x` (witnessed by `n = 1` and `x = 0`). -/
theorem cos_mul_ne_chebyshev_T_self :
    ∃ (n : ℕ) (x : ℝ), Real.cos (n * x) ≠ (Polynomial.Chebyshev.T ℝ n).eval x :=
  ⟨1, 0, by simp⟩

/-- Repaired Chebyshev multiple-angle identity for integer multipliers:
`cos (n * x) = T_n(cos x)` for all `n : ℤ` and `x : ℝ`. -/
theorem cos_int_mul_eq_chebyshev_T (n : ℤ) (x : ℝ) :
    Real.cos (n * x) = (Polynomial.Chebyshev.T ℝ n).eval (Real.cos x) :=
  (Polynomial.Chebyshev.T_real_cos (θ := x) (n := n)).symm

/-- Repaired Chebyshev multiple-angle identity for natural-number multipliers:
`cos (n * x) = T_n(cos x)` for all `n : ℕ` and `x : ℝ`. -/
theorem cos_nat_mul_eq_chebyshev_T (n : ℕ) (x : ℝ) :
    Real.cos (n * x) = (Polynomial.Chebyshev.T ℝ n).eval (Real.cos x) := by
  exact_mod_cast cos_int_mul_eq_chebyshev_T (n : ℤ) x

/-- Whenever `cos x ≠ 0`, the multiplicative homogeneity function of `Real.cos` at an integer
multiplier `n : ℤ` equals `T_n(cos x) / cos x`. -/
theorem mulHom_cos_int_eq_chebyshev_T (n : ℤ) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    mulHom Real.cos x n = (Polynomial.Chebyshev.T ℝ n).eval (Real.cos x) / Real.cos x := by
  rw [mulHom_apply, div_eq_div_iff hcos hcos, cos_int_mul_eq_chebyshev_T]

/-- Whenever `cos x ≠ 0`, the multiplicative homogeneity function of `Real.cos` at a natural-number
multiplier `n : ℕ` equals `T_n(cos x) / cos x`. -/
theorem mulHom_cos_nat_eq_chebyshev_T (n : ℕ) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    mulHom Real.cos x n = (Polynomial.Chebyshev.T ℝ n).eval (Real.cos x) / Real.cos x := by
  exact_mod_cast mulHom_cos_int_eq_chebyshev_T (n : ℤ) hcos

/-- Angle-addition expansion of the additive homogeneity function of `Real.cos`. -/
theorem addHom_cos_eq_sub (x t : ℝ) :
    addHom Real.cos x t = Real.cos x * (Real.cos t - 1) - Real.sin x * Real.sin t := by
  rw [addHom_apply, Real.cos_add]; ring

/-- Product-to-sum form of the additive homogeneity function of `Real.cos`. -/
theorem addHom_cos (x t : ℝ) :
    addHom Real.cos x t = -2 * Real.sin (x + t / 2) * Real.sin (t / 2) := by
  have h1 : (x + t + x) / 2 = x + t / 2 := by ring
  have h2 : (x + t - x) / 2 = t / 2 := by ring
  rw [addHom_apply, Real.cos_sub_cos, h1, h2]

/-- Product-to-sum form of the logarithmic homogeneity function of `Real.cos`. -/
theorem logHom_cos (x t : ℝ) :
    logHom Real.cos x t = -2 * Real.sin (x * (t - 1) / 2) * Real.sin (x * (t + 1) / 2) := by
  have h1 : (t * x + x) / 2 = x * (t + 1) / 2 := by ring
  have h2 : (t * x - x) / 2 = x * (t - 1) / 2 := by ring
  rw [logHom_apply, Real.cos_sub_cos, h1, h2]; ring

/-- Whenever `cos x ≠ 0`, the exponential homogeneity function of `Real.cos` equals
`cos t - tan x * sin t`. -/
theorem expHom_cos {x : ℝ} (hcos : Real.cos x ≠ 0) (t : ℝ) :
    expHom Real.cos x t = Real.cos t - Real.tan x * Real.sin t := by
  rw [expHom_apply, Real.cos_add, Real.tan_eq_sin_div_cos, sub_div,
    mul_div_cancel_left₀ _ hcos]; ring

/-- Whenever `cos x ≠ 0`, the exponential homogeneity function of `Real.cos` admits the complex
exponential form `(e^{it} + e^{-i(2x + t)}) / (1 + e^{-2ix})`. -/
theorem expHom_cos_complex {x : ℝ} (hcos : Real.cos x ≠ 0) (t : ℝ) :
    ((expHom Real.cos x t : ℝ) : ℂ) =
      (Complex.exp (Complex.I * t) + Complex.exp (-Complex.I * (2 * x + t))) /
        (1 + Complex.exp (-2 * Complex.I * x)) := by
  have hexp_ne : Complex.exp (Complex.I * x) ≠ 0 := Complex.exp_ne_zero _
  have hcosC : (Real.cos x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hden_mul : (1 + Complex.exp (-2 * Complex.I * x)) * Complex.exp (Complex.I * x) =
      2 * (Real.cos x : ℂ) := by
    have hexp_arg : -2 * Complex.I * x + Complex.I * x = -Complex.I * x := by ring
    rw [add_mul, one_mul, ← Complex.exp_add, hexp_arg, exp_I_mul_add_exp_neg_I_mul]
  have hden_ne : 1 + Complex.exp (-2 * Complex.I * x) ≠ 0 := fun h0 ↦
    mul_ne_zero two_ne_zero hcosC (by rw [h0, zero_mul] at hden_mul; exact hden_mul.symm)
  have hnum_mul : (Complex.exp (Complex.I * t) + Complex.exp (-Complex.I * (2 * x + t))) *
      Complex.exp (Complex.I * x) = 2 * (Real.cos (x + t) : ℂ) := by
    have ha1 : Complex.I * t + Complex.I * x = Complex.I * ((x + t : ℝ) : ℂ) := by push_cast; ring
    have ha2 : -Complex.I * (2 * x + t) + Complex.I * x = -Complex.I * ((x + t : ℝ) : ℂ) := by
      push_cast; ring
    rw [add_mul, ← Complex.exp_add, ← Complex.exp_add, ha1, ha2, exp_I_mul_add_exp_neg_I_mul]
  rw [expHom_apply, Complex.ofReal_div, div_eq_div_iff hcosC hden_ne]
  apply mul_right_cancel₀ hexp_ne
  linear_combination (Real.cos (x + t) : ℂ) * hden_mul - (Real.cos x : ℂ) * hnum_mul

/-! ### Section 3: Homogeneity and the Harmonic Mean -/

/-- For positive `x`, `y`, and `t`, the harmonic mean is positively homogeneous of degree `1`, so
`bivarMulHom harmonicMean x y t = t`. -/
theorem bivarMulHom_harmonicMean {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    bivarMulHom harmonicMean x y t = t := by
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  have htxy : t * x + t * y ≠ 0 := (add_pos (mul_pos ht hx) (mul_pos ht hy)).ne'
  have hH : 2 * x * y / (x + y) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx.ne') hy.ne') hxy
  rw [bivarMulHom_apply, harmonicMean_apply, harmonicMean_apply, div_eq_iff hH, div_eq_iff htxy]
  have hnum : t * (2 * x * y / (x + y)) * (t * x + t * y) =
      t * t * (2 * x * y / (x + y) * (x + y)) := by ring
  rw [hnum, div_mul_cancel₀ _ hxy]; ring

/-- Counterexample on `(0, +∞)³` showing that `bivarAddHom harmonicMean x y t` is not equal to
`t * ((x - y) ^ 2 + t * (x + y)) / ((x + y + 2 * t) * (x + y))` (witnessed by `x = y = t = 1`). -/
theorem bivarAddHom_harmonicMean_line1126_counterexample :
    ∃ x > 0, ∃ y > 0, ∃ t > 0,
      bivarAddHom harmonicMean x y t ≠
        t * ((x - y) ^ 2 + t * (x + y)) / ((x + y + 2 * t) * (x + y)) := by
  refine ⟨1, one_pos, 1, one_pos, 1, one_pos, ?_⟩
  rw [bivarAddHom_apply, harmonicMean_apply, harmonicMean_apply]; norm_num

/-- Counterexample on `(0, +∞)³` showing that `bivarAddHom harmonicMean x y t` is not equal to
`(t * (x ^ 2 + y ^ 2) + t ^ 2 * (x + y)) / ((x + y + 2 * t) * (x + y))`
(witnessed by `x = y = t = 1`). -/
theorem bivarAddHom_harmonicMean_line1176_counterexample :
    ∃ x > 0, ∃ y > 0, ∃ t > 0,
      bivarAddHom harmonicMean x y t ≠
        (t * (x ^ 2 + y ^ 2) + t ^ 2 * (x + y)) / ((x + y + 2 * t) * (x + y)) := by
  refine ⟨1, one_pos, 1, one_pos, 1, one_pos, ?_⟩
  rw [bivarAddHom_apply, harmonicMean_apply, harmonicMean_apply]; norm_num

/-- Repaired rational expression for the additive homogeneity function of the harmonic mean in
terms of `x ^ 2 + y ^ 2` and `x + y` whenever `x + y ≠ 0` and `x + y + 2 * t ≠ 0`. -/
theorem bivarAddHom_harmonicMean {x y t : ℝ} (hxy : x + y ≠ 0) (hxyt : x + y + 2 * t ≠ 0) :
    bivarAddHom harmonicMean x y t =
      (2 * t * (x ^ 2 + y ^ 2) + 2 * t ^ 2 * (x + y)) / ((x + y + 2 * t) * (x + y)) := by
  have hxyt' : x + t + (y + t) = x + y + 2 * t := by ring
  rw [bivarAddHom_apply, harmonicMean_apply, harmonicMean_apply, hxyt', div_sub_div _ _ hxyt hxy]
  congr 1; ring

/-- Repaired disparity expression for the additive homogeneity function of the harmonic mean in
terms of `(x - y) ^ 2` and `x + y` whenever `x + y ≠ 0` and `x + y + 2 * t ≠ 0`. -/
theorem bivarAddHom_harmonicMean_disparity {x y t : ℝ} (hxy : x + y ≠ 0)
    (hxyt : x + y + 2 * t ≠ 0) :
    bivarAddHom harmonicMean x y t =
      t * ((x - y) ^ 2 + (x + y) * (x + y + 2 * t)) / ((x + y + 2 * t) * (x + y)) := by
  rw [bivarAddHom_harmonicMean hxy hxyt]; congr 1; ring

/-- Decomposed form of the additive homogeneity function of the harmonic mean separating the linear
translation term `t` from `t * (x - y) ^ 2 / ((x + y + 2 * t) * (x + y))`. -/
theorem bivarAddHom_harmonicMean_eq_add_sq_sub {x y t : ℝ} (hxy : x + y ≠ 0)
    (hxyt : x + y + 2 * t ≠ 0) :
    bivarAddHom harmonicMean x y t =
      t + t * (x - y) ^ 2 / ((x + y + 2 * t) * (x + y)) := by
  have hprod : (x + y + 2 * t) * (x + y) ≠ 0 := mul_ne_zero hxyt hxy
  have hterm : t * ((x + y) * (x + y + 2 * t)) / ((x + y + 2 * t) * (x + y)) = t := by
    have heq : t * ((x + y) * (x + y + 2 * t)) = t * ((x + y + 2 * t) * (x + y)) := by ring
    rw [heq, mul_div_cancel_right₀ t hprod]
  rw [bivarAddHom_harmonicMean_disparity hxy hxyt, mul_add, add_div, hterm, add_comm]

/-- For positive `x` and `y` with `x + y + 2 * t ≠ 0`, the exponential homogeneity function of the
harmonic mean equals `(x + t) * (y + t) * (x + y) / (x * y * (x + y + 2 * t))`. -/
theorem bivarExpHom_harmonicMean {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxyt : x + y + 2 * t ≠ 0) :
    bivarExpHom harmonicMean x y t =
      (x + t) * (y + t) * (x + y) / (x * y * (x + y + 2 * t)) := by
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  have hxyt' : x + t + (y + t) = x + y + 2 * t := by ring
  have hH : 2 * x * y / (x + y) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx.ne') hy.ne') hxy
  have hden : x * y * (x + y + 2 * t) ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hxyt
  rw [bivarExpHom_apply, harmonicMean_apply, harmonicMean_apply, hxyt', div_eq_div_iff hH hden]
  have h1 : 2 * (x + t) * (y + t) / (x + y + 2 * t) * (x + y + 2 * t) =
      2 * (x + t) * (y + t) := div_mul_cancel₀ _ hxyt
  have h2 : 2 * x * y / (x + y) * (x + y) = 2 * x * y := div_mul_cancel₀ _ hxy
  linear_combination x * y * h1 - (x + t) * (y + t) * h2

/-- For positive `x`, `y`, and `t`, the logarithmic homogeneity function of the harmonic mean
equals `(t - 1) * harmonicMean x y`. -/
theorem bivarLogHom_harmonicMean {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    bivarLogHom harmonicMean x y t = (t - 1) * harmonicMean x y := by
  have hH_pos : 0 < harmonicMean x y := by
    rw [harmonicMean_apply]; exact div_pos (mul_pos (mul_pos two_pos hx) hy) (add_pos hx hy)
  have hmul := bivarMulHom_harmonicMean hx hy ht
  rw [bivarMulHom_apply, div_eq_iff hH_pos.ne'] at hmul
  rw [bivarLogHom_apply, hmul]; ring

/-- Explicit rational form `2 * (t - 1) * x * y / (x + y)` of `bivarLogHom harmonicMean x y t` for
positive `x`, `y`, and `t`. -/
theorem bivarLogHom_harmonicMean_eq_div {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    bivarLogHom harmonicMean x y t = 2 * (t - 1) * x * y / (x + y) := by
  rw [bivarLogHom_harmonicMean hx hy ht, harmonicMean_apply]; ring

/-- For positive `x` and `y`, the harmonic, geometric, and arithmetic means satisfy
`harmonicMean x y = geomMean x y ^ 2 / arithMean x y`. -/
theorem harmonicMean_eq_geomMean_sq_div_arithMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmonicMean x y = geomMean x y ^ 2 / arithMean x y := by
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  rw [harmonicMean_apply, geomMean_apply, arithMean_apply, Real.sq_sqrt (mul_nonneg hx.le hy.le),
    div_eq_div_iff hxy (div_ne_zero hxy two_ne_zero)]; ring

/-- The arithmetic mean is translative: `arithMean (x + t) (y + t) = t + arithMean x y`. -/
theorem arithMean_shift (x y t : ℝ) : arithMean (x + t) (y + t) = t + arithMean x y := by
  rw [arithMean_apply, arithMean_apply]; ring

/-- The arithmetic mean is homogeneous of degree `1`:
`arithMean (t * x) (t * y) = t * arithMean x y`. -/
theorem arithMean_scale (x y t : ℝ) : arithMean (t * x) (t * y) = t * arithMean x y := by
  rw [arithMean_apply, arithMean_apply]; ring

/-- For nonnegative `x`, `y`, `x + t`, and `y + t`, the additive homogeneity function of the
squared geometric mean `(u, v) ↦ geomMean u v ^ 2` equals `t * (x + y) + t ^ 2`. -/
theorem bivarAddHom_geomMean_sq {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxt : 0 ≤ x + t)
    (hyt : 0 ≤ y + t) :
    bivarAddHom (fun u v ↦ geomMean u v ^ 2) x y t = t * (x + y) + t ^ 2 := by
  rw [bivarAddHom_apply, geomMean_apply, geomMean_apply, Real.sq_sqrt (mul_nonneg hxt hyt),
    Real.sq_sqrt (mul_nonneg hx hy)]; ring

/-- The harmonic mean is symmetric in its two arguments. -/
theorem harmonicMean_comm (x y : ℝ) : harmonicMean x y = harmonicMean y x := by
  rw [harmonicMean_apply, harmonicMean_apply]; ring

/-- Symmetry of all four bivariable homogeneity functions of the harmonic mean in `(x, y)`. -/
theorem bivarHom_harmonicMean_comm (x y t : ℝ) :
    bivarAddHom harmonicMean x y t = bivarAddHom harmonicMean y x t ∧
      bivarMulHom harmonicMean x y t = bivarMulHom harmonicMean y x t ∧
      bivarExpHom harmonicMean x y t = bivarExpHom harmonicMean y x t ∧
      bivarLogHom harmonicMean x y t = bivarLogHom harmonicMean y x t := by
  simp only [bivarAddHom_apply, bivarMulHom_apply, bivarExpHom_apply, bivarLogHom_apply,
    harmonicMean_comm]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- Reflexivity of the harmonic mean at nonzero `x`: `harmonicMean x x = x`. -/
theorem harmonicMean_self {x : ℝ} (hx : x ≠ 0) : harmonicMean x x = x := by
  have h2x : x + x ≠ 0 := by
    have heq : x + x = 2 * x := by ring
    rw [heq]; exact mul_ne_zero two_ne_zero hx
  rw [harmonicMean_apply]
  calc
    2 * x * x / (x + x) = x * (x + x) / (x + x) := by ring
    _ = x := mul_div_cancel_right₀ x h2x

/-- Along the diagonal `x = y` with `x ≠ 0` and `x + t ≠ 0`,
`bivarAddHom harmonicMean x x t = t`. -/
theorem bivarAddHom_harmonicMean_diag {x t : ℝ} (hx : x ≠ 0) (hxt : x + t ≠ 0) :
    bivarAddHom harmonicMean x x t = t := by
  rw [bivarAddHom_apply, harmonicMean_self hxt, harmonicMean_self hx]; ring

/-- Along the diagonal `x = y` with `x ≠ 0` and `x + t ≠ 0`,
`bivarExpHom harmonicMean x x t = 1 + t / x`. -/
theorem bivarExpHom_harmonicMean_diag {x t : ℝ} (hx : x ≠ 0) (hxt : x + t ≠ 0) :
    bivarExpHom harmonicMean x x t = 1 + t / x := by
  rw [bivarExpHom_apply, harmonicMean_self hxt, harmonicMean_self hx, add_div, div_self hx]

/-- Along the diagonal `x = y` with `x ≠ 0` and `t ≠ 0`,
`bivarLogHom harmonicMean x x t = (t - 1) * x`. -/
theorem bivarLogHom_harmonicMean_diag {x t : ℝ} (hx : x ≠ 0) (ht : t ≠ 0) :
    bivarLogHom harmonicMean x x t = (t - 1) * x := by
  rw [bivarLogHom_apply, harmonicMean_self (mul_ne_zero ht hx), harmonicMean_self hx]; ring

/-! ### Section 4: Homogeneity and Internal Means -/

/-- Expression of `min x y` in terms of `x + y` and `|x - y|`. -/
theorem min_eq_half_add_sub_abs (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Expression of `max x y` in terms of `x + y` and `|x - y|`. -/
theorem max_eq_half_add_add_abs (x y : ℝ) : max x y = (x + y + |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma abs_mul_sub_eq (x y t : ℝ) : |t * x - t * y| = |t| * |x - y| := by
  have h : t * x - t * y = t * (x - y) := by ring
  rw [h, abs_mul]

/-- The additive homogeneity function of `min` equals `t`. -/
theorem bivarAddHom_min (x y t : ℝ) : bivarAddHom min x y t = t := by
  have h : x + t - (y + t) = x - y := by ring
  rw [bivarAddHom_apply, min_eq_half_add_sub_abs, min_eq_half_add_sub_abs, h]; ring

/-- Whenever `min x y ≠ 0`, the exponential homogeneity function of `min` equals
`(x + y + 2 * t - |x - y|) / (x + y - |x - y|)`. -/
theorem bivarExpHom_min {x y : ℝ} (hmin : min x y ≠ 0) (t : ℝ) :
    bivarExpHom min x y t = (x + y + 2 * t - |x - y|) / (x + y - |x - y|) := by
  have hden : x + y - |x - y| ≠ 0 := fun h0 ↦ hmin (by rw [min_eq_half_add_sub_abs, h0, zero_div])
  have hsub : x + t - (y + t) = x - y := by ring
  rw [bivarExpHom_apply, div_eq_div_iff hmin hden, min_eq_half_add_sub_abs (x + t) (y + t),
    min_eq_half_add_sub_abs x y, hsub]; ring

/-- Explicit absolute-value formula for the logarithmic homogeneity function of `min`. -/
theorem bivarLogHom_min (x y t : ℝ) :
    bivarLogHom min x y t = 1 / 2 * (x * (t - 1) + y * (t - 1) - (|t| - 1) * |x - y|) := by
  rw [bivarLogHom_apply, min_eq_half_add_sub_abs, min_eq_half_add_sub_abs, abs_mul_sub_eq]; ring

/-- Whenever `min x y ≠ 0`, the multiplicative homogeneity function of `min` equals
`(t * (x + y) - |t| * |x - y|) / (x + y - |x - y|)`. -/
theorem bivarMulHom_min {x y : ℝ} (hmin : min x y ≠ 0) (t : ℝ) :
    bivarMulHom min x y t = (t * (x + y) - |t| * |x - y|) / (x + y - |x - y|) := by
  have hden : x + y - |x - y| ≠ 0 := fun h0 ↦ hmin (by rw [min_eq_half_add_sub_abs, h0, zero_div])
  rw [bivarMulHom_apply, div_eq_div_iff hmin hden, min_eq_half_add_sub_abs (t * x) (t * y),
    min_eq_half_add_sub_abs x y, abs_mul_sub_eq]; ring

/-- Piecewise expression for `bivarMulHom min x y t` when `min x y ≠ 0`: it equals `t` for `0 ≤ t`
and `t * (max x y / min x y)` for `t < 0`. -/
theorem bivarMulHom_min_ite {x y : ℝ} (hmin : min x y ≠ 0) (t : ℝ) :
    bivarMulHom min x y t = if 0 ≤ t then t else t * (max x y / min x y) := by
  split_ifs with ht
  · have hscale : min (t * x) (t * y) = t * min x y := by
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, min_eq_left (mul_le_mul_of_nonneg_left hxy ht)]
      · rw [min_eq_right hyx, min_eq_right (mul_le_mul_of_nonneg_left hyx ht)]
    rw [bivarMulHom_apply, hscale, mul_div_cancel_right₀ t hmin]
  · push Not at ht
    have hscale : min (t * x) (t * y) = t * max x y := by
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy, min_eq_right (mul_le_mul_of_nonpos_left hxy ht.le)]
      · rw [max_eq_left hyx, min_eq_left (mul_le_mul_of_nonpos_left hyx ht.le)]
    rw [bivarMulHom_apply, hscale, mul_div_assoc]

/-- The additive homogeneity function of `max` equals `t`. -/
theorem bivarAddHom_max (x y t : ℝ) : bivarAddHom max x y t = t := by
  have h : x + t - (y + t) = x - y := by ring
  rw [bivarAddHom_apply, max_eq_half_add_add_abs, max_eq_half_add_add_abs, h]; ring

/-- Whenever `max x y ≠ 0`, the exponential homogeneity function of `max` equals
`(x + y + 2 * t + |x - y|) / (x + y + |x - y|)`. -/
theorem bivarExpHom_max {x y : ℝ} (hmax : max x y ≠ 0) (t : ℝ) :
    bivarExpHom max x y t = (x + y + 2 * t + |x - y|) / (x + y + |x - y|) := by
  have hden : x + y + |x - y| ≠ 0 := fun h0 ↦ hmax (by rw [max_eq_half_add_add_abs, h0, zero_div])
  have hsub : x + t - (y + t) = x - y := by ring
  rw [bivarExpHom_apply, div_eq_div_iff hmax hden, max_eq_half_add_add_abs (x + t) (y + t),
    max_eq_half_add_add_abs x y, hsub]; ring

/-- Explicit absolute-value formula for the logarithmic homogeneity function of `max`. -/
theorem bivarLogHom_max (x y t : ℝ) :
    bivarLogHom max x y t = 1 / 2 * (x * (t - 1) + y * (t - 1) + (|t| - 1) * |x - y|) := by
  rw [bivarLogHom_apply, max_eq_half_add_add_abs, max_eq_half_add_add_abs, abs_mul_sub_eq]; ring

/-- Counterexample on `(0, +∞)³` showing that `bivarMulHom max x y t` does not equal
`(t * (x + y) + |t| * |x - y|) / (x + y - |x - y|)` (witnessed by `x = 1`, `y = 3`, `t = 1`). -/
theorem bivarMulHom_max_line1234_counterexample :
    ∃ x > 0, ∃ y > 0, ∃ t > 0,
      bivarMulHom max x y t ≠ (t * (x + y) + |t| * |x - y|) / (x + y - |x - y|) := by
  refine ⟨1, one_pos, 3, by norm_num, 1, one_pos, ?_⟩
  rw [bivarMulHom_apply]; norm_num

/-- Repaired absolute-value formula for `bivarMulHom max x y t` whenever `max x y ≠ 0`:
`(t * (x + y) + |t| * |x - y|) / (x + y + |x - y|)`. -/
theorem bivarMulHom_max {x y : ℝ} (hmax : max x y ≠ 0) (t : ℝ) :
    bivarMulHom max x y t = (t * (x + y) + |t| * |x - y|) / (x + y + |x - y|) := by
  have hden : x + y + |x - y| ≠ 0 := fun h0 ↦ hmax (by rw [max_eq_half_add_add_abs, h0, zero_div])
  rw [bivarMulHom_apply, div_eq_div_iff hmax hden, max_eq_half_add_add_abs (t * x) (t * y),
    max_eq_half_add_add_abs x y, abs_mul_sub_eq]; ring

/-- Piecewise expression for `bivarMulHom max x y t` when `max x y ≠ 0`: it equals `t` for `0 ≤ t`
and `t * (min x y / max x y)` for `t < 0`. -/
theorem bivarMulHom_max_ite {x y : ℝ} (hmax : max x y ≠ 0) (t : ℝ) :
    bivarMulHom max x y t = if 0 ≤ t then t else t * (min x y / max x y) := by
  split_ifs with ht
  · have hscale : max (t * x) (t * y) = t * max x y := by
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy, max_eq_right (mul_le_mul_of_nonneg_left hxy ht)]
      · rw [max_eq_left hyx, max_eq_left (mul_le_mul_of_nonneg_left hyx ht)]
    rw [bivarMulHom_apply, hscale, mul_div_cancel_right₀ t hmax]
  · push Not at ht
    have hscale : max (t * x) (t * y) = t * min x y := by
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_left (mul_le_mul_of_nonpos_left hxy ht.le)]
      · rw [min_eq_right hyx, max_eq_right (mul_le_mul_of_nonpos_left hyx ht.le)]
    rw [bivarMulHom_apply, hscale, mul_div_assoc]

/-- The arithmetic mean is an internal mean on `(0, +∞)`. -/
theorem isInternalMean_Ioi_arithMean : IsInternalMean (Set.Ioi 0) arithMean := by
  rw [isInternalMean_iff]
  refine ⟨fun x hx y hy ↦ ?_, fun x _ y _ ↦ ?_⟩
  · rw [arithMean_apply]; exact div_pos (add_pos hx hy) two_pos
  · rw [arithMean_apply]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]; constructor <;> linarith
    · rw [min_eq_right hyx, max_eq_left hyx]; constructor <;> linarith

/-- The harmonic mean is an internal mean on `(0, +∞)`. -/
theorem isInternalMean_Ioi_harmonicMean : IsInternalMean (Set.Ioi 0) harmonicMean := by
  rw [isInternalMean_iff]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [harmonicMean_apply]; exact div_pos (mul_pos (mul_pos two_pos hx) hy) (add_pos hx hy)
  · have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hxy_pos : 0 < x + y := add_pos hx0 hy0
    rw [harmonicMean_apply]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy, le_div_iff₀ hxy_pos, div_le_iff₀ hxy_pos]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_right hyx, max_eq_left hyx, le_div_iff₀ hxy_pos, div_le_iff₀ hxy_pos]
      exact ⟨by nlinarith, by nlinarith⟩

/-- Counterexample showing that for a positive internal mean `M` on `(0, +∞)` (witnessed by
`arithMean` at `x = 1`, `y = 3`, `t = 1`), dividing `bivarMulHom` by `min`, `M`, and `max` reverses
rather than preserves the internality inequalities. -/
theorem internalMean_div_bounds_counterexample :
    IsInternalMean (Set.Ioi 0) arithMean ∧
      ∃ x ∈ Set.Ioi (0 : ℝ), ∃ y ∈ Set.Ioi (0 : ℝ), ∃ t > 0,
        ¬ (bivarMulHom min x y t / min x y ≤ bivarMulHom arithMean x y t / arithMean x y ∧
            bivarMulHom arithMean x y t / arithMean x y ≤ bivarMulHom max x y t / max x y) := by
  refine ⟨isInternalMean_Ioi_arithMean, 1, one_pos, 3, by norm_num, 1, one_pos, ?_⟩
  rw [bivarMulHom_apply, bivarMulHom_apply, bivarMulHom_apply, arithMean_apply, arithMean_apply]
  norm_num

/-- Rescaled internality bounds `min (t * x) (t * y) ≤ M (t * x) (t * y) ≤ max (t * x) (t * y)`
whenever `M` is an internal mean on `I` and `t * x, t * y ∈ I`. -/
theorem IsInternalMean.scale_bounds {I : Set ℝ} {M : ℝ → ℝ → ℝ} (hM : IsInternalMean I M)
    {x y t : ℝ} (htx : t * x ∈ I) (hty : t * y ∈ I) :
    min (t * x) (t * y) ≤ M (t * x) (t * y) ∧ M (t * x) (t * y) ≤ max (t * x) (t * y) :=
  (isInternalMean_iff I M).mp hM |>.2 (t * x) htx (t * y) hty

/-- Repaired internality bounds for a positive internal mean `M` on `I ⊆ (0, +∞)` in terms of
multiplicative homogeneity functions: multiplying `bivarMulHom` by `min x y`, `M x y`, and
`max x y` preserves the two-sided internality inequalities. -/
theorem IsInternalMean.bivarMulHom_mul_bounds {I : Set ℝ} {M : ℝ → ℝ → ℝ}
    (hM : IsInternalMean I M) (hI_pos : I ⊆ Set.Ioi 0) {x y t : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (htx : t * x ∈ I) (hty : t * y ∈ I) :
    bivarMulHom min x y t * min x y ≤ bivarMulHom M x y t * M x y ∧
      bivarMulHom M x y t * M x y ≤ bivarMulHom max x y t * max x y := by
  have hx_pos : 0 < x := hI_pos hx
  have hy_pos : 0 < y := hI_pos hy
  have hM_pos : 0 < M x y := hI_pos (((isInternalMean_iff I M).mp hM).1 x hx y hy)
  have hmin_ne : min x y ≠ 0 := (lt_min hx_pos hy_pos).ne'
  have hmax_ne : max x y ≠ 0 := (lt_max_of_lt_left hx_pos).ne'
  rw [bivarMulHom_apply, bivarMulHom_apply, bivarMulHom_apply, div_mul_cancel₀ _ hmin_ne,
    div_mul_cancel₀ _ hM_pos.ne', div_mul_cancel₀ _ hmax_ne]
  exact hM.scale_bounds htx hty

end Papers.arxiv_2509_25227
