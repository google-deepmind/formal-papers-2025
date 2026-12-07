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
public import Papers.arxiv_2509_25227.Defs

/-!
# Even-Odd Decompositions, Classical Conjugates, and Mean Weight Functions

This module formalizes the unnumbered section on additive and multiplicative even-odd
decompositions together with Sections 9, 10, and 11 of Martin Himmel, *Homogeneity*
(`arXiv:2509.25227v2`).

Specifically, we establish:
1. Existence, parity, uniqueness, and arithmetic-mean representations of the additive decomposition
   `f = evenPart f + oddPart f`, together with exponential-logarithmic conjugation to `(0, +∞)`
   and the multiplicative decomposition `g = mulEvenPart g * mulOddPart g`, its parity
   characterizations, uniqueness on positive functions, and geometric-mean representations.
2. Decompositions and exponential-logarithmic conjugates of the classical sine, cosine, natural
   power `x ↦ x ^ n`, and exponential `x ↦ a ^ x` families.
3. Affine representations of bivariable functions via their weight function `meanWeight`, the
   interval characterization of `IsInternalMean` by `[0, 1]`-valued weights, the multivariate
   slice weight formulas for constant-weight affine combinations, and a concrete counterexample via
   the three-variable harmonic mean confirming the conditional-diagonality critique for general
   three-variable means.
4. Weight functions of beta-type functionals `betaType f`, the generator `u ↦ 2 * u` producing
   `harmonicMean`, and exponential generators `IsExponentialOn` together with their shifted
   relationship to `meanWeight harmonicMean`.

## Main declarations

* `Papers.arxiv_2509_25227.evenPart_add_oddPart`, `even_odd_decomp_unique`,
  `evenPart_eq_arithMean`, `oddPart_eq_arithMean`: additive even-odd decomposition and mean form.
* `Papers.arxiv_2509_25227.mulEvenPart_expLogConj`, `mulOddPart_expLogConj`,
  `mulEvenPart_mul_mulOddPart`, `mul_even_odd_decomp_unique`, `mulEvenPart_eq_geomMean`,
  `mulOddPart_eq_geomMean`: multiplicative even-odd decomposition and geometric-mean form.
* `Papers.arxiv_2509_25227.expLogConj_sin_mem_Icc`, `expLogConj_cos_mem_Icc`,
  `expLogConj_pow`, `expLogConj_const_rpow`, `mulEvenPart_expLogConj_const_rpow`,
  `mulOddPart_expLogConj_const_rpow`, `expLogConj_exp`: classical examples and conjugates.
* `Papers.arxiv_2509_25227.mean_eq_affine_meanWeight`,
  `min_le_and_le_max_iff_meanWeight_mem_Icc`, `isInternalMean_iff_diag_and_meanWeight_mem_Icc`,
  `kVarSliceWeight`, `affineComb_slice_weight_eq`, `affineComb_last_weight_eq`,
  `threeVarWeight1`, `threeVarWeight2`, `threeVarHarmonicMean`,
  `threeVarHarmonicMean_ne_slice_affine`: linear-space mean weights and slice counterexample.
* `Papers.arxiv_2509_25227.meanWeight_betaType`, `betaType_two_mul_eq_harmonicMean`,
  `isInternalMean_harmonicMean`, `meanWeight_harmonicMean`,
  `meanWeight_betaType_of_isExponentialOn`,
  `meanWeight_betaType_eq_meanWeight_harmonicMean_shifted`: beta-type and harmonic weights.

## Source correspondence

* Unnumbered section "Decomposition into even and odd part"
  (`Homogeneity.tex`, lines 2260–2354): additive and multiplicative
  even/odd decompositions and arithmetic/geometric mean representations.
* Section 9 (`Homogeneity.tex`, lines 2355–2398): sine (Section 9.1), cosine (Section 9.2),
  power functions (Section 9.3), and exponential functions (Section 9.4).
* Section 10 (`Homogeneity.tex`, lines 2400–2469): means in a linear space, two- and
  three-variable weight derivations, Remark 22, and Remark 23.
* Section 11 (`Homogeneity.tex`, lines 2471–2517): bivariable weight functions, beta-type means,
  harmonic mean weight, and exponential beta-type weights (excluding `\iffalse ... \fi` blocks).

## Formalization Notes

* In the unnumbered section (`Homogeneity.tex`, lines 2288–2300), two unnumbered transitional
  displays contain typographical operators (`\cot`, `\cdot`, `+`) between equations (2279) and
  (2306); the surrounding identities are formalized in
  `expLogConj_eq_sqrt_exp_add_mul_sqrt_exp_sub` and `expLogConj_eq_mul_even_odd`.
* In Section 9.4 (`Homogeneity.tex`, lines 2391–2397), the conjugate of `f(x) = a^x` (`a > 0`) is
  written as `g(u) = e^{a^{\log u}} = u^{\log a}` with `g_{me}(u) = \sqrt{e^{u + 1/u}}` and
  `g_{mo}(u) = \sqrt{e^{u - 1/u}}`. Since `a^{\log u} = u^{\log a}`, the outer exponential remains
  present: `g(u) = \exp(u^{\log a})`, `g_{me}(u) = \sqrt{\exp(u^{\log a} + u^{-\log a})}`, and
  `g_{mo}(u) = \sqrt{\exp(u^{\log a} - u^{-\log a})}`, which specialize to the printed square-root
  formulas when `a = e`. Counterexamples at `a = 1, u = 2` and the general and base-`e` identities
  are proved in Section 9.4 below; see `README.md#formalization-notes`.
* In Section 11 (`Homogeneity.tex`, line 2515), for an exponential generator `f`, the relation with
  the harmonic weight `\lambda_H` is printed as `\lambda_f(x, y) = \lambda_f(x + 1 - 2y, 1 - y)`.
  Both this literal equation and `\lambda_f(x, y) = \lambda_H(x + 1 - 2y, 1 - y)` fail at
  `f = \exp`, `(x, y) = (3, 0)` (`meanWeight_betaType_exp_shift_self_ne`,
  `meanWeight_betaType_exp_shift_harmonic_ne`); the valid shifted relation is
  `\lambda_f(x, y) = (1 - y) / ((x - 1) + (1 - y)) = \lambda_H(x - 1, 1 - y)` off the shifted
  diagonal `x + y ≠ 2` (`meanWeight_betaType_eq_meanWeight_harmonicMean_shifted`).
-/

public section

namespace Papers.arxiv_2509_25227

/-! ### Additive Even and Odd Decomposition -/

/-- Pointwise additive decomposition `f_e(x) + f_o(x) = f(x)` for any `f : ℝ → ℝ`. -/
theorem evenPart_add_oddPart (f : ℝ → ℝ) (x : ℝ) : evenPart f x + oddPart f x = f x := by
  rw [evenPart_apply, oddPart_apply]; ring

/-- Symmetry `f_e(-x) = f_e(x)` of the additive even part. -/
theorem evenPart_neg (f : ℝ → ℝ) (x : ℝ) : evenPart f (-x) = evenPart f x := by
  rw [evenPart_apply, evenPart_apply, neg_neg, add_comm]

/-- The additive even part `evenPart f` is an even function. -/
theorem even_evenPart (f : ℝ → ℝ) : Function.Even (evenPart f) := evenPart_neg f

/-- Antisymmetry `f_o(-x) = -f_o(x)` of the additive odd part. -/
theorem oddPart_neg (f : ℝ → ℝ) (x : ℝ) : oddPart f (-x) = -oddPart f x := by
  rw [oddPart_apply, oddPart_apply, neg_neg]; ring

/-- The additive odd part `oddPart f` is an odd function. -/
theorem odd_oddPart (f : ℝ → ℝ) : Function.Odd (oddPart f) := oddPart_neg f

/-- A function coincides with its additive even part if and only if it is even. -/
theorem evenPart_eq_self_iff_even (f : ℝ → ℝ) : evenPart f = f ↔ Function.Even f := by
  constructor
  · intro h x
    have hx := congrFun h x
    rw [evenPart_apply] at hx; linarith
  · intro hf; ext x; rw [evenPart_apply, hf x]; ring

/-- A function coincides with its additive odd part if and only if it is odd. -/
theorem oddPart_eq_self_iff_odd (f : ℝ → ℝ) : oddPart f = f ↔ Function.Odd f := by
  constructor
  · intro h x
    have hx := congrFun h x
    rw [oddPart_apply] at hx; linarith
  · intro hf; ext x; rw [oddPart_apply, hf x]; ring

/-- Uniqueness of the additive decomposition of `f : ℝ → ℝ` into an even function `e` and an odd
function `o`. -/
theorem even_odd_decomp_unique {f e o : ℝ → ℝ} (he : Function.Even e) (ho : Function.Odd o)
    (hf : ∀ x, f x = e x + o x) : e = evenPart f ∧ o = oddPart f := by
  refine ⟨?_, ?_⟩ <;> ext x <;> [rw [evenPart_apply]; rw [oddPart_apply]] <;>
    rw [hf x, hf (-x), he x, ho x] <;> ring

/-- Arithmetic-mean representation `f_e(x) = A(f(x), f(-x))` of the additive even part. -/
theorem evenPart_eq_arithMean (f : ℝ → ℝ) (x : ℝ) :
    evenPart f x = arithMean (f x) (f (-x)) := by rw [evenPart_apply, arithMean_apply]

/-- Arithmetic-mean representation `f_o(x) = A(f(x), -f(-x))` of the additive odd part. -/
theorem oddPart_eq_arithMean (f : ℝ → ℝ) (x : ℝ) :
    oddPart f x = arithMean (f x) (-f (-x)) := by
  rw [oddPart_apply, arithMean_apply, sub_eq_add_neg]

/-! ### Exponential Conjugation and Multiplicative Even-Odd Decomposition -/

/-- Factoring the exponential-logarithmic conjugate via the exponential of the additive even and
odd parts at `log u`. -/
theorem expLogConj_eq_exp_evenPart_mul_exp_oddPart (f : ℝ → ℝ) (u : ℝ) :
    expLogConj f u = Real.exp (evenPart f (Real.log u)) * Real.exp (oddPart f (Real.log u)) := by
  rw [expLogConj_apply, ← Real.exp_add, evenPart_add_oddPart]

/-- Square-root factorization of `expLogConj f u` at `u > 0` in terms of `log u` and `log (1 / u)`.
-/
theorem expLogConj_eq_sqrt_exp_add_mul_sqrt_exp_sub (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    expLogConj f u =
      Real.sqrt (Real.exp (f (Real.log u) + f (Real.log (1 / u)))) *
        Real.sqrt (Real.exp (f (Real.log u) - f (Real.log (1 / u)))) := by
  rw [Real.log_div one_ne_zero hu.ne', Real.log_one, zero_sub,
    ← Real.sqrt_mul (Real.exp_nonneg _), ← Real.exp_add]
  have hexp :
      f (Real.log u) + f (-Real.log u) + (f (Real.log u) - f (-Real.log u)) =
        2 * f (Real.log u) := by ring
  rw [hexp, two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _), expLogConj_apply]

/-- The multiplicative even part of `expLogConj f` at `u > 0` equals `exp (evenPart f (log u))`. -/
theorem mulEvenPart_expLogConj (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    mulEvenPart (expLogConj f) u = Real.exp (evenPart f (Real.log u)) := by
  rw [mulEvenPart_apply, expLogConj_apply, expLogConj_apply, Real.log_div one_ne_zero hu.ne',
    Real.log_one, zero_sub, ← Real.exp_add]
  have h2 : f (Real.log u) + f (-Real.log u) = evenPart f (Real.log u) + evenPart f (Real.log u) :=
    by rw [evenPart_apply]; ring
  rw [h2, Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]

/-- The multiplicative odd part of `expLogConj f` at `u > 0` equals `exp (oddPart f (log u))`. -/
theorem mulOddPart_expLogConj (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    mulOddPart (expLogConj f) u = Real.exp (oddPart f (Real.log u)) := by
  rw [mulOddPart_apply, expLogConj_apply, expLogConj_apply, Real.log_div one_ne_zero hu.ne',
    Real.log_one, zero_sub, ← Real.exp_sub]
  have h2 : f (Real.log u) - f (-Real.log u) = oddPart f (Real.log u) + oddPart f (Real.log u) :=
    by rw [oddPart_apply]; ring
  rw [h2, Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]

/-- Multiplicative even-odd factorization of `expLogConj f` on `(0, +∞)`. -/
theorem expLogConj_eq_mul_even_odd (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    expLogConj f u = mulEvenPart (expLogConj f) u * mulOddPart (expLogConj f) u := by
  rw [mulEvenPart_expLogConj f hu, mulOddPart_expLogConj f hu,
    ← expLogConj_eq_exp_evenPart_mul_exp_oddPart]

/-- The exponential-logarithmic conjugate of an even function is multiplicatively even on
`(0, +∞)`. -/
theorem isMulEvenOnPos_expLogConj_of_even {f : ℝ → ℝ} (hf : Function.Even f) :
    IsMulEvenOnPos (expLogConj f) := by
  rw [isMulEvenOnPos_iff]
  intro u _
  rw [expLogConj_apply, expLogConj_apply, one_div, Real.log_inv, hf (Real.log u)]

/-- The exponential-logarithmic conjugate of an odd function is multiplicatively odd on
`(0, +∞)`. -/
theorem isMulOddOnPos_expLogConj_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) :
    IsMulOddOnPos (expLogConj f) := by
  rw [isMulOddOnPos_iff]
  intro u _
  rw [expLogConj_apply, expLogConj_apply, one_div, Real.log_inv, hf (Real.log u), Real.exp_neg,
    one_div]

/-- Positivity of `mulEvenPart g u` for positive `g` on `(0, +∞)` and `u > 0`. -/
theorem mulEvenPart_pos {g : ℝ → ℝ} (hg : ∀ u > 0, 0 < g u) {u : ℝ} (hu : 0 < u) :
    0 < mulEvenPart g u := by
  rw [mulEvenPart_apply]
  exact Real.sqrt_pos.mpr (mul_pos (hg u hu) (hg (1 / u) (one_div_pos.mpr hu)))

/-- Positivity of `mulOddPart g u` for positive `g` on `(0, +∞)` and `u > 0`. -/
theorem mulOddPart_pos {g : ℝ → ℝ} (hg : ∀ u > 0, 0 < g u) {u : ℝ} (hu : 0 < u) :
    0 < mulOddPart g u := by
  rw [mulOddPart_apply]
  exact Real.sqrt_pos.mpr (div_pos (hg u hu) (hg (1 / u) (one_div_pos.mpr hu)))

/-- Multiplicative decomposition `g_{me}(u) * g_{mo}(u) = g(u)` for positive `g` on `(0, +∞)`. -/
theorem mulEvenPart_mul_mulOddPart {g : ℝ → ℝ} (hg : ∀ u > 0, 0 < g u) {u : ℝ} (hu : 0 < u) :
    mulEvenPart g u * mulOddPart g u = g u := by
  have hgu : 0 < g u := hg u hu
  have hginv : 0 < g (1 / u) := hg (1 / u) (one_div_pos.mpr hu)
  rw [mulEvenPart_apply, mulOddPart_apply, ← Real.sqrt_mul (mul_pos hgu hginv).le]
  have hprod : g u * g (1 / u) * (g u / g (1 / u)) = g u * g u := by field_simp [hginv.ne']
  rw [hprod, Real.sqrt_mul_self hgu.le]

/-- Inversion invariance `g_{me}(1 / u) = g_{me}(u)` of the multiplicative even part. -/
theorem isMulEvenOnPos_mulEvenPart (g : ℝ → ℝ) : IsMulEvenOnPos (mulEvenPart g) := by
  rw [isMulEvenOnPos_iff]
  intro u _
  rw [mulEvenPart_apply, mulEvenPart_apply, one_div_one_div, mul_comm]

/-- Inversion anti-invariance `g_{mo}(1 / u) = 1 / g_{mo}(u)` of the multiplicative odd part. -/
theorem isMulOddOnPos_mulOddPart (g : ℝ → ℝ) : IsMulOddOnPos (mulOddPart g) := by
  rw [isMulOddOnPos_iff]
  intro u _
  rw [mulOddPart_apply, mulOddPart_apply, one_div_one_div, ← inv_div, Real.sqrt_inv, ← one_div]

/-- A positive function on `(0, +∞)` coincides with its multiplicative even part if and only if it
is multiplicatively even on `(0, +∞)`. -/
theorem mulEvenPart_eq_self_iff_isMulEvenOnPos {g : ℝ → ℝ} (hg : ∀ u > 0, 0 < g u) :
    (∀ u > 0, mulEvenPart g u = g u) ↔ IsMulEvenOnPos g := by
  constructor
  · intro h
    rw [isMulEvenOnPos_iff]
    intro u hu
    rw [← h (1 / u) (one_div_pos.mpr hu), ← h u hu]
    exact (isMulEvenOnPos_iff _).mp (isMulEvenOnPos_mulEvenPart g) u hu
  · intro h u hu
    rw [mulEvenPart_apply, (isMulEvenOnPos_iff g).mp h u hu, Real.sqrt_mul_self (hg u hu).le]

/-- A positive function on `(0, +∞)` coincides with its multiplicative odd part if and only if it
is multiplicatively odd on `(0, +∞)`. -/
theorem mulOddPart_eq_self_iff_isMulOddOnPos {g : ℝ → ℝ} (hg : ∀ u > 0, 0 < g u) :
    (∀ u > 0, mulOddPart g u = g u) ↔ IsMulOddOnPos g := by
  constructor
  · intro h
    rw [isMulOddOnPos_iff]
    intro u hu
    rw [← h (1 / u) (one_div_pos.mpr hu), ← h u hu]
    exact (isMulOddOnPos_iff _).mp (isMulOddOnPos_mulOddPart g) u hu
  · intro h u hu
    rw [mulOddPart_apply, (isMulOddOnPos_iff g).mp h u hu, one_div, div_inv_eq_mul,
      Real.sqrt_mul_self (hg u hu).le]

/-- Uniqueness of the decomposition of `g` on `(0, +∞)` as a product of a positive multiplicatively
even function `e` and a positive multiplicatively odd function `o`. -/
theorem mul_even_odd_decomp_unique {g e o : ℝ → ℝ}
    (he_pos : ∀ u > 0, 0 < e u) (ho_pos : ∀ u > 0, 0 < o u)
    (he : IsMulEvenOnPos e) (ho : IsMulOddOnPos o)
    (hg : ∀ u > 0, g u = e u * o u) :
    (∀ u > 0, e u = mulEvenPart g u) ∧ (∀ u > 0, o u = mulOddPart g u) := by
  rw [isMulEvenOnPos_iff] at he; rw [isMulOddOnPos_iff] at ho
  constructor
  · intro u hu
    have hou : o u ≠ 0 := (ho_pos u hu).ne'
    rw [mulEvenPart_apply, hg u hu, hg (1 / u) (one_div_pos.mpr hu), he u hu, ho u hu]
    have hprod : e u * o u * (e u * (1 / o u)) = e u * e u := by field_simp [hou]
    rw [hprod, Real.sqrt_mul_self (he_pos u hu).le]
  · intro u hu
    have heu : e u ≠ 0 := (he_pos u hu).ne'; have hou : o u ≠ 0 := (ho_pos u hu).ne'
    rw [mulOddPart_apply, hg u hu, hg (1 / u) (one_div_pos.mpr hu), he u hu, ho u hu]
    have hquot : e u * o u / (e u * (1 / o u)) = o u * o u := by field_simp [heu, hou]
    rw [hquot, Real.sqrt_mul_self (ho_pos u hu).le]

/-- Geometric-mean representation `g_{me}(u) = G(g(u), g(1 / u))` of the multiplicative even part.
-/
theorem mulEvenPart_eq_geomMean (g : ℝ → ℝ) (u : ℝ) :
    mulEvenPart g u = geomMean (g u) (g (1 / u)) := by rw [mulEvenPart_apply, geomMean_apply]

/-- Geometric-mean representation `g_{mo}(u) = G(g(u), 1 / g(1 / u))` of the multiplicative odd
part. -/
theorem mulOddPart_eq_geomMean (g : ℝ → ℝ) (u : ℝ) :
    mulOddPart g u = geomMean (g u) (1 / g (1 / u)) := by
  rw [mulOddPart_apply, geomMean_apply, div_eq_mul_one_div]

/-! ### Classical Function Examples and Exponential Conjugates -/

private lemma odd_sin : Function.Odd Real.sin := Real.sin_neg

/-- The sine function coincides with its additive odd part. -/
theorem oddPart_sin : oddPart Real.sin = Real.sin := (oddPart_eq_self_iff_odd Real.sin).mpr odd_sin

/-- The additive even part of the sine function vanishes identically. -/
theorem evenPart_sin : evenPart Real.sin = 0 := by
  ext x; rw [evenPart_apply, Real.sin_neg, add_neg_cancel, zero_div, Pi.zero_apply]

/-- The exponential-logarithmic conjugate `u ↦ exp (sin (log u))` takes values in `[e⁻¹, e]`. -/
theorem expLogConj_sin_mem_Icc (u : ℝ) :
    expLogConj Real.sin u ∈ Set.Icc (Real.exp (-1)) (Real.exp 1) := by
  rw [expLogConj_apply]
  exact ⟨Real.exp_le_exp.mpr (Real.neg_one_le_sin _), Real.exp_le_exp.mpr (Real.sin_le_one _)⟩

/-- The exponential-logarithmic conjugate of `Real.sin` is multiplicatively odd on `(0, +∞)`. -/
theorem isMulOddOnPos_expLogConj_sin : IsMulOddOnPos (expLogConj Real.sin) :=
  isMulOddOnPos_expLogConj_of_odd odd_sin

private lemma even_cos : Function.Even Real.cos := Real.cos_neg

/-- The cosine function coincides with its additive even part. -/
theorem evenPart_cos : evenPart Real.cos = Real.cos :=
  (evenPart_eq_self_iff_even Real.cos).mpr even_cos

/-- The additive odd part of the cosine function vanishes identically. -/
theorem oddPart_cos : oddPart Real.cos = 0 := by
  ext x; rw [oddPart_apply, Real.cos_neg, sub_self, zero_div, Pi.zero_apply]

/-- The exponential-logarithmic conjugate `u ↦ exp (cos (log u))` takes values in `[e⁻¹, e]`. -/
theorem expLogConj_cos_mem_Icc (u : ℝ) :
    expLogConj Real.cos u ∈ Set.Icc (Real.exp (-1)) (Real.exp 1) := by
  rw [expLogConj_apply]
  exact ⟨Real.exp_le_exp.mpr (Real.neg_one_le_cos _), Real.exp_le_exp.mpr (Real.cos_le_one _)⟩

/-- The exponential-logarithmic conjugate of `Real.cos` is multiplicatively even on `(0, +∞)`. -/
theorem isMulEvenOnPos_expLogConj_cos : IsMulEvenOnPos (expLogConj Real.cos) :=
  isMulEvenOnPos_expLogConj_of_even even_cos

private lemma even_pow_of_even {n : ℕ} (hn : Even n) : Function.Even (fun x : ℝ ↦ x ^ n) :=
  fun x ↦ hn.neg_pow x

private lemma odd_pow_of_odd {n : ℕ} (hn : Odd n) : Function.Odd (fun x : ℝ ↦ x ^ n) :=
  fun x ↦ hn.neg_pow x

/-- For even `n : ℕ`, the power function `x ↦ x ^ n` coincides with its additive even part. -/
theorem evenPart_pow_of_even {n : ℕ} (hn : Even n) :
    evenPart (fun x : ℝ ↦ x ^ n) = fun x ↦ x ^ n :=
  (evenPart_eq_self_iff_even _).mpr (even_pow_of_even hn)

/-- For even `n : ℕ`, the additive odd part of `x ↦ x ^ n` vanishes identically. -/
theorem oddPart_pow_of_even {n : ℕ} (hn : Even n) : oddPart (fun x : ℝ ↦ x ^ n) = 0 := by
  ext x; rw [oddPart_apply, hn.neg_pow, sub_self, zero_div, Pi.zero_apply]

/-- For even `n : ℕ`, the exponential-logarithmic conjugate of `x ↦ x ^ n` is multiplicatively even
on `(0, +∞)`. -/
theorem isMulEvenOnPos_expLogConj_pow_of_even {n : ℕ} (hn : Even n) :
    IsMulEvenOnPos (expLogConj (fun x ↦ x ^ n)) :=
  isMulEvenOnPos_expLogConj_of_even (even_pow_of_even hn)

/-- For odd `n : ℕ`, the power function `x ↦ x ^ n` coincides with its additive odd part. -/
theorem oddPart_pow_of_odd {n : ℕ} (hn : Odd n) :
    oddPart (fun x : ℝ ↦ x ^ n) = fun x ↦ x ^ n :=
  (oddPart_eq_self_iff_odd _).mpr (odd_pow_of_odd hn)

/-- For odd `n : ℕ`, the additive even part of `x ↦ x ^ n` vanishes identically. -/
theorem evenPart_pow_of_odd {n : ℕ} (hn : Odd n) : evenPart (fun x : ℝ ↦ x ^ n) = 0 := by
  ext x; rw [evenPart_apply, hn.neg_pow, add_neg_cancel, zero_div, Pi.zero_apply]

/-- For odd `n : ℕ`, the exponential-logarithmic conjugate of `x ↦ x ^ n` is multiplicatively odd
on `(0, +∞)`. -/
theorem isMulOddOnPos_expLogConj_pow_of_odd {n : ℕ} (hn : Odd n) :
    IsMulOddOnPos (expLogConj (fun x ↦ x ^ n)) :=
  isMulOddOnPos_expLogConj_of_odd (odd_pow_of_odd hn)

/-- Power representation `exp ((log u) ^ n) = u ^ ((log u) ^ (n - 1))` of the conjugate of
`x ↦ x ^ n` for `1 ≤ n` and `u > 0`. -/
theorem expLogConj_pow {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    expLogConj (fun x ↦ x ^ n) u = u ^ (Real.log u ^ (n - 1)) := by
  rw [expLogConj_apply, Real.rpow_def_of_pos hu]
  congr 1
  calc
    Real.log u ^ n = Real.log u ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
    _ = Real.log u ^ (n - 1) * Real.log u := pow_succ (Real.log u) (n - 1)
    _ = Real.log u * Real.log u ^ (n - 1) := mul_comm _ _

/-- Additive even part `(a ^ x + a ^ (-x)) / 2` of the exponential function `t ↦ a ^ t`. -/
theorem evenPart_const_rpow (a x : ℝ) :
    evenPart (fun t ↦ a ^ t) x = (a ^ x + a ^ (-x)) / 2 := by
  rw [evenPart_apply]

/-- Additive odd part `(a ^ x - a ^ (-x)) / 2` of the exponential function `t ↦ a ^ t`. -/
theorem oddPart_const_rpow (a x : ℝ) :
    oddPart (fun t ↦ a ^ t) x = (a ^ x - a ^ (-x)) / 2 := by
  rw [oddPart_apply]

/-- Repaired exponential-logarithmic conjugate of `x ↦ a ^ x` (`a > 0, u > 0`):
`exp (a ^ log u) = exp (u ^ log a)`. -/
theorem expLogConj_const_rpow {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    expLogConj (fun x ↦ a ^ x) u = Real.exp (u ^ Real.log a) := by
  rw [expLogConj_apply, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hu, mul_comm]

/-- Repaired multiplicative even part of `expLogConj (fun x ↦ a ^ x)` for `a > 0` and `u > 0`. -/
theorem mulEvenPart_expLogConj_const_rpow {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    mulEvenPart (expLogConj (fun x ↦ a ^ x)) u =
      Real.sqrt (Real.exp (u ^ Real.log a + u ^ (-Real.log a))) := by
  rw [mulEvenPart_apply, expLogConj_const_rpow ha hu,
    expLogConj_const_rpow ha (one_div_pos.mpr hu), ← Real.exp_add, one_div,
    ← Real.rpow_neg_eq_inv_rpow]

/-- Repaired multiplicative odd part of `expLogConj (fun x ↦ a ^ x)` for `a > 0` and `u > 0`. -/
theorem mulOddPart_expLogConj_const_rpow {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    mulOddPart (expLogConj (fun x ↦ a ^ x)) u =
      Real.sqrt (Real.exp (u ^ Real.log a - u ^ (-Real.log a))) := by
  rw [mulOddPart_apply, expLogConj_const_rpow ha hu,
    expLogConj_const_rpow ha (one_div_pos.mpr hu), ← Real.exp_sub, one_div,
    ← Real.rpow_neg_eq_inv_rpow]

/-- At base `e`, `expLogConj Real.exp u = Real.exp u` for all `u > 0`. -/
theorem expLogConj_exp {u : ℝ} (hu : 0 < u) : expLogConj Real.exp u = Real.exp u := by
  rw [expLogConj_apply, Real.exp_log hu]

/-- At base `e`, the multiplicative even part of `expLogConj Real.exp` is
`sqrt (exp (u + 1 / u))` for `u > 0`. -/
theorem mulEvenPart_expLogConj_exp {u : ℝ} (hu : 0 < u) :
    mulEvenPart (expLogConj Real.exp) u = Real.sqrt (Real.exp (u + 1 / u)) := by
  rw [mulEvenPart_apply, expLogConj_exp hu, expLogConj_exp (one_div_pos.mpr hu), ← Real.exp_add]

/-- At base `e`, the multiplicative odd part of `expLogConj Real.exp` is
`sqrt (exp (u - 1 / u))` for `u > 0`. -/
theorem mulOddPart_expLogConj_exp {u : ℝ} (hu : 0 < u) :
    mulOddPart (expLogConj Real.exp) u = Real.sqrt (Real.exp (u - 1 / u)) := by
  rw [mulOddPart_apply, expLogConj_exp hu, expLogConj_exp (one_div_pos.mpr hu), ← Real.exp_sub]

/-- Counterexample showing that `expLogConj (fun x ↦ a ^ x) u` need not equal `u ^ log a` for
positive `a` and `u` (witnessed at `a = 1, u = 2`). -/
theorem expLogConj_const_rpow_ne_rpow_log :
    ∃ a > 0, ∃ u > 0, expLogConj (fun x ↦ a ^ x) u ≠ u ^ Real.log a := by
  refine ⟨1, one_pos, 2, two_pos, ?_⟩
  rw [expLogConj_apply, Real.one_rpow, Real.log_one, Real.rpow_zero]
  exact (Real.one_lt_exp_iff.mpr one_pos).ne'

/-- Counterexample showing that `mulEvenPart (expLogConj (fun x ↦ a ^ x)) u` need not equal
`sqrt (exp (u + 1 / u))` for positive `a` and `u` (witnessed at `a = 1, u = 2`). -/
theorem mulEvenPart_expLogConj_const_rpow_ne :
    ∃ a > 0, ∃ u > 0,
      mulEvenPart (expLogConj (fun x ↦ a ^ x)) u ≠ Real.sqrt (Real.exp (u + 1 / u)) := by
  refine ⟨1, one_pos, 2, two_pos, fun h ↦ ?_⟩
  rw [mulEvenPart_apply, expLogConj_apply, expLogConj_apply, Real.one_rpow, Real.one_rpow,
    Real.sqrt_mul_self (Real.exp_nonneg 1)] at h
  have hsq : Real.exp 1 * Real.exp 1 = Real.exp ((2 : ℝ) + 1 / 2) := by
    rw [h, Real.mul_self_sqrt (Real.exp_nonneg _)]
  rw [← Real.exp_add] at hsq
  linarith [Real.exp_injective hsq]

/-- Counterexample showing that `mulOddPart (expLogConj (fun x ↦ a ^ x)) u` need not equal
`sqrt (exp (u - 1 / u))` for positive `a` and `u` (witnessed at `a = 1, u = 2`). -/
theorem mulOddPart_expLogConj_const_rpow_ne :
    ∃ a > 0, ∃ u > 0,
      mulOddPart (expLogConj (fun x ↦ a ^ x)) u ≠ Real.sqrt (Real.exp (u - 1 / u)) := by
  refine ⟨1, one_pos, 2, two_pos, fun h ↦ ?_⟩
  rw [mulOddPart_apply, expLogConj_apply, expLogConj_apply, Real.one_rpow, Real.one_rpow,
    div_self (Real.exp_ne_zero 1), Real.sqrt_one] at h
  have hgt : 1 < Real.exp ((2 : ℝ) - 1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  nlinarith [Real.mul_self_sqrt (Real.exp_nonneg ((2 : ℝ) - 1 / 2))]

/-! ### Means in a Linear Space and Multivariate Slice Weights -/

/-- Off-diagonal affine reconstruction `M x y = λ(x, y) * x + (1 - λ(x, y)) * y` of any bivariable
function `M : ℝ → ℝ → ℝ` from its weight function `meanWeight M`. -/
theorem mean_eq_affine_meanWeight (M : ℝ → ℝ → ℝ) {x y : ℝ} (hne : x ≠ y) :
    M x y = meanWeight M x y * x + (1 - meanWeight M x y) * y := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  rw [meanWeight_apply]; field_simp [hsub]; ring

/-- Uniqueness of the affine weight `λ` satisfying `M x y = λ * x + (1 - λ) * y` when `x ≠ y`. -/
theorem eq_meanWeight_of_affine {M : ℝ → ℝ → ℝ} {x y lam : ℝ} (hne : x ≠ y)
    (hM : M x y = lam * x + (1 - lam) * y) : lam = meanWeight M x y := by
  rw [meanWeight_apply, hM, eq_div_iff (sub_ne_zero.mpr hne)]; ring

/-- For `x ≠ y`, `M x y` lies between `min x y` and `max x y` if and only if its weight
`meanWeight M x y` lies in `[0, 1]`. -/
theorem min_le_and_le_max_iff_meanWeight_mem_Icc (M : ℝ → ℝ → ℝ) {x y : ℝ} (hne : x ≠ y) :
    (min x y ≤ M x y ∧ M x y ≤ max x y) ↔ meanWeight M x y ∈ Set.Icc 0 1 := by
  rw [meanWeight_apply, Set.mem_Icc]
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hneg : x - y < 0 := sub_neg.mpr hxy
    rw [min_eq_left hxy.le, max_eq_right hxy.le, div_nonneg_iff, div_le_iff_of_neg hneg]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨Or.inr ⟨by linarith, hneg.le⟩, by linarith⟩,
      fun ⟨h0, _⟩ ↦ h0.elim (fun h0 ↦ by linarith [h0.2]) fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · have hpos : 0 < x - y := sub_pos.mpr hyx
    rw [min_eq_right hyx.le, max_eq_left hyx.le, div_nonneg_iff, div_le_iff₀ hpos]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨Or.inl ⟨by linarith, hpos.le⟩, by linarith⟩,
      fun ⟨h0, _⟩ ↦ h0.elim (fun _ ↦ ⟨by linarith, by linarith⟩) fun h0 ↦ by linarith [h0.2]⟩

/-- Every internal mean `M` on `I` has `[0, 1]`-valued weight `meanWeight M x y` at distinct
points `x, y ∈ I`. -/
theorem IsInternalMean.meanWeight_mem_Icc {I : Set ℝ} {M : ℝ → ℝ → ℝ} (hM : IsInternalMean I M)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) :
    meanWeight M x y ∈ Set.Icc 0 1 :=
  (min_le_and_le_max_iff_meanWeight_mem_Icc M hne).mp
    ((isInternalMean_iff I M).mp hM |>.2 x hx y hy)

/-- On an interval `I`, `M` is an internal mean if and only if `M` is reflexive on the diagonal of
`I` and `meanWeight M x y ∈ [0, 1]` for all distinct `x, y ∈ I`. -/
theorem isInternalMean_iff_diag_and_meanWeight_mem_Icc {I : Set ℝ} (hI : I.OrdConnected)
    (M : ℝ → ℝ → ℝ) :
    IsInternalMean I M ↔
      (∀ x ∈ I, M x x = x) ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → meanWeight M x y ∈ Set.Icc 0 1 := by
  constructor
  · intro hM
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ hM.meanWeight_mem_Icc hx hy hne⟩
    have hbounds := (isInternalMean_iff I M).mp hM |>.2 x hx x hx
    rw [min_self, max_self] at hbounds
    exact le_antisymm hbounds.2 hbounds.1
  · rintro ⟨hdiag, hw⟩
    rw [isInternalMean_iff]
    have hbounds : ∀ x ∈ I, ∀ y ∈ I, min x y ≤ M x y ∧ M x y ≤ max x y := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; rw [hdiag x hx, min_self, max_self]; exact ⟨le_rfl, le_rfl⟩
      · exact (min_le_and_le_max_iff_meanWeight_mem_Icc M hxy).mpr (hw x hx y hy hxy)
    refine ⟨fun x hx y hy ↦ ?_, hbounds⟩
    have hb := hbounds x hx y hy
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hb; exact hI.out hx hy hb
    · rw [min_eq_right hle, max_eq_left hle] at hb; exact hI.out hy hx hb

/-- Slice weight quotient `(M (update (const z) i xi) - z) / (xi - z)` of a `k`-variable operator
`M : (Fin k → ℝ) → ℝ` along coordinate `i`. -/
noncomputable def kVarSliceWeight {k : ℕ} (M : (Fin k → ℝ) → ℝ) (i : Fin k) (xi z : ℝ) : ℝ :=
  (M (Function.update (fun _ ↦ z) i xi) - z) / (xi - z)

theorem kVarSliceWeight_def {k : ℕ} (M : (Fin k → ℝ) → ℝ) (i : Fin k) :
    kVarSliceWeight M i = fun xi z ↦ (M (Function.update (fun _ ↦ z) i xi) - z) / (xi - z) := by
  rfl

@[simp]
theorem kVarSliceWeight_apply {k : ℕ} (M : (Fin k → ℝ) → ℝ) (i : Fin k) (xi z : ℝ) :
    kVarSliceWeight M i xi z = (M (Function.update (fun _ ↦ z) i xi) - z) / (xi - z) := by
  rfl

/-- For a constant-weight `k`-variable affine combination `x ↦ ∑ j, w j * x j` with `∑ j, w j = 1`,
the slice quotient along coordinate `i` at `xi ≠ z` recovers `w i`. -/
theorem affineComb_slice_weight_eq {k : ℕ} {w : Fin k → ℝ} (hw : ∑ j, w j = 1) (i : Fin k)
    {xi z : ℝ} (hne : xi ≠ z) :
    ((∑ j, w j * Function.update (fun _ ↦ z) i xi j) - z) / (xi - z) = w i := by
  classical
  have hsub : xi - z ≠ 0 := sub_ne_zero.mpr hne
  have hsum :
      ∑ j, w j * Function.update (fun _ : Fin k ↦ z) i xi j =
        w i * xi + (∑ j ∈ Finset.univ.erase i, w j) * z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have herase : ∑ j ∈ Finset.univ.erase i, w j = 1 - w i := by
    linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i), hw]
  rw [hsum, herase, div_eq_iff hsub]; ring

/-- Equivalently, `kVarSliceWeight` recovers the `i`-th weight of a normalized `k`-variable affine
combination whenever `xi ≠ z`. -/
theorem kVarSliceWeight_affineComb {k : ℕ} {w : Fin k → ℝ} (hw : ∑ j, w j = 1) (i : Fin k)
    {xi z : ℝ} (hne : xi ≠ z) :
    kVarSliceWeight (fun x ↦ ∑ j, w j * x j) i xi z = w i := by
  rw [kVarSliceWeight_apply]; exact affineComb_slice_weight_eq hw i hne

/-- In a normalized `(k + 1)`-variable weight vector `w`, the last weight equals one minus the sum
of the first `k` weights. -/
theorem affineComb_last_weight_eq {k : ℕ} {w : Fin (k + 1) → ℝ} (hw : ∑ j, w j = 1) :
    w (Fin.last k) = 1 - ∑ j : Fin k, w j.castSucc := by
  linarith [Fin.sum_univ_castSucc w, hw]

/-- Consequently, in a normalized `(k + 1)`-variable affine combination, the last weight equals one
minus the sum of the first `k` slice weights `kVarSliceWeight` whenever `xi ≠ z`. -/
theorem affineComb_last_weight_eq_sub_sum_kVarSliceWeight {k : ℕ} {w : Fin (k + 1) → ℝ}
    (hw : ∑ j, w j = 1) {xi z : ℝ} (hne : xi ≠ z) :
    w (Fin.last k) =
      1 - ∑ j : Fin k, kVarSliceWeight (fun x ↦ ∑ m, w m * x m) j.castSucc xi z := by
  rw [affineComb_last_weight_eq hw]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (kVarSliceWeight_affineComb hw j.castSucc hne).symm

/-- Candidate first weight `(M x y y - y) / (x - y)` obtained from the diagonal slice `z = y` of a
three-variable operator `M`. -/
noncomputable def threeVarWeight1 (M : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (M x y y - y) / (x - y)

theorem threeVarWeight1_def (M : ℝ → ℝ → ℝ → ℝ) :
    threeVarWeight1 M = fun x y ↦ (M x y y - y) / (x - y) := by rfl

@[simp]
theorem threeVarWeight1_apply (M : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) :
    threeVarWeight1 M x y = (M x y y - y) / (x - y) := by rfl

/-- Candidate second weight `(M x x z - z) / (x - z) - (M x y y - y) / (x - y)` obtained by
combining the diagonal slices `y = x` and `z = y` of a three-variable operator `M`. -/
noncomputable def threeVarWeight2 (M : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (M x x z - z) / (x - z) - (M x y y - y) / (x - y)

theorem threeVarWeight2_def (M : ℝ → ℝ → ℝ → ℝ) :
    threeVarWeight2 M = fun x y z ↦ (M x x z - z) / (x - z) - (M x y y - y) / (x - y) := by rfl

@[simp]
theorem threeVarWeight2_apply (M : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :
    threeVarWeight2 M x y z = (M x x z - z) / (x - z) - (M x y y - y) / (x - y) := by rfl

/-- When `M(x, y, z) = λ x + μ y + (1 - (λ + μ)) z` has constant weights `λ, μ`, the slice
quotient `threeVarWeight1 M x y` equals `λ` for `x ≠ y`. -/
theorem threeVarWeight1_of_affine {M : ℝ → ℝ → ℝ → ℝ} {lam mu x y : ℝ} (hne : x ≠ y)
    (hM : ∀ u v w, M u v w = lam * u + mu * v + (1 - (lam + mu)) * w) :
    threeVarWeight1 M x y = lam := by
  rw [threeVarWeight1_apply, hM x y y, div_eq_iff (sub_ne_zero.mpr hne)]; ring

/-- When `M(x, y, z) = λ x + μ y + (1 - (λ + μ)) z` has constant weights `λ, μ`, the difference of
slice quotients `threeVarWeight2 M x y z` equals `μ` for `x ≠ y` and `x ≠ z`. -/
theorem threeVarWeight2_of_affine {M : ℝ → ℝ → ℝ → ℝ} {lam mu x y z : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z)
    (hM : ∀ u v w, M u v w = lam * u + mu * v + (1 - (lam + mu)) * w) :
    threeVarWeight2 M x y z = mu := by
  have hsub_xy : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hsub_xz : x - z ≠ 0 := sub_ne_zero.mpr hxz
  rw [threeVarWeight2_apply, hM x x z, hM x y y]; field_simp [hsub_xy, hsub_xz]; ring

/-- Three-variable harmonic mean `H₃(x, y, z) = 3 * x * y * z / (x * y + y * z + z * x)`. -/
noncomputable def threeVarHarmonicMean (x y z : ℝ) : ℝ :=
  3 * x * y * z / (x * y + y * z + z * x)

theorem threeVarHarmonicMean_def :
    threeVarHarmonicMean = fun x y z ↦ 3 * x * y * z / (x * y + y * z + z * x) := by rfl

@[simp]
theorem threeVarHarmonicMean_apply (x y z : ℝ) :
    threeVarHarmonicMean x y z = 3 * x * y * z / (x * y + y * z + z * x) := by rfl

/-- Reflexivity `H₃(x, x, x) = x` of the three-variable harmonic mean on `(0, +∞)`. -/
theorem threeVarHarmonicMean_self {x : ℝ} (hx : 0 < x) : threeVarHarmonicMean x x x = x := by
  have hden : x * x + x * x + x * x ≠ 0 := by positivity
  rw [threeVarHarmonicMean_apply, div_eq_iff hden]; ring

/-- Internality `min x (min y z) ≤ H₃(x, y, z) ≤ max x (max y z)` of the three-variable harmonic
mean on `(0, +∞)³`. -/
theorem threeVarHarmonicMean_mem_Icc_min_max {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    threeVarHarmonicMean x y z ∈ Set.Icc (min x (min y z)) (max x (max y z)) := by
  rw [threeVarHarmonicMean_apply, Set.mem_Icc]
  have hden : 0 < x * y + y * z + z * x := by positivity
  let m := min x (min y z)
  have hmx : m ≤ x := min_le_left x (min y z)
  have hmy : m ≤ y := (min_le_right x (min y z)).trans (min_le_left y z)
  have hmz : m ≤ z := (min_le_right x (min y z)).trans (min_le_right y z)
  let M := max x (max y z)
  have hMx : x ≤ M := le_max_left x (max y z)
  have hMy : y ≤ M := (le_max_left y z).trans (le_max_right x (max y z))
  have hMz : z ≤ M := (le_max_right y z).trans (le_max_right x (max y z))
  constructor
  · rw [le_div_iff₀ hden]
    have h1 : m * (x * y) ≤ z * (x * y) := mul_le_mul_of_nonneg_right hmz (by positivity)
    have h2 : m * (y * z) ≤ x * (y * z) := mul_le_mul_of_nonneg_right hmx (by positivity)
    have h3 : m * (z * x) ≤ y * (z * x) := mul_le_mul_of_nonneg_right hmy (by positivity)
    linarith
  · rw [div_le_iff₀ hden]
    have h1 : z * (x * y) ≤ M * (x * y) := mul_le_mul_of_nonneg_right hMz (by positivity)
    have h2 : x * (y * z) ≤ M * (y * z) := mul_le_mul_of_nonneg_right hMx (by positivity)
    have h3 : y * (z * x) ≤ M * (z * x) := mul_le_mul_of_nonneg_right hMy (by positivity)
    linarith

/-- Rigorous confirmation of the conditional-diagonality failure: for the genuine three-variable
harmonic mean on `(0, +∞)³` at pairwise distinct positive arguments `(1, 2, 3)`, the slice weight
formulas `threeVarWeight1` and `threeVarWeight2` fail to reconstruct `H₃(1, 2, 3)` (`18 / 11 ≠
23 / 14`). -/
theorem threeVarHarmonicMean_ne_slice_affine :
    threeVarHarmonicMean 1 2 3 ≠
      threeVarWeight1 threeVarHarmonicMean 1 2 * 1 +
        threeVarWeight2 threeVarHarmonicMean 1 2 3 * 2 +
        (1 - (threeVarWeight1 threeVarHarmonicMean 1 2 +
          threeVarWeight2 threeVarHarmonicMean 1 2 3)) * 3 := by
  simp only [threeVarWeight1_apply, threeVarWeight2_apply, threeVarHarmonicMean_apply]
  norm_num

/-! ### Beta-Type, Harmonic, and Exponential Weight Functions -/

/-- Explicit weight function `(f x * f y - y * f (x + y)) / ((x - y) * f (x + y))` of the
beta-type operator `betaType f` at `x ≠ y` with `f (x + y) ≠ 0`. -/
theorem meanWeight_betaType (f : ℝ → ℝ) {x y : ℝ} (hne : x ≠ y) (hfxy : f (x + y) ≠ 0) :
    meanWeight (betaType f) x y =
      (f x * f y - y * f (x + y)) / ((x - y) * f (x + y)) := by
  symm; apply eq_meanWeight_of_affine hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  rw [betaType_apply]; field_simp [hsub, hfxy]; ring

/-- The linear generator `u ↦ 2 * u` turns `betaType` into the harmonic mean wherever `x + y ≠ 0`.
-/
theorem betaType_two_mul_eq_harmonicMean {x y : ℝ} (hxy : x + y ≠ 0) :
    betaType (fun u ↦ 2 * u) x y = harmonicMean x y := by
  rw [betaType_apply, harmonicMean_apply, div_eq_div_iff (mul_ne_zero two_ne_zero hxy) hxy]; ring

/-- The harmonic mean is an internal mean on `(0, +∞)`. -/
theorem isInternalMean_harmonicMean : IsInternalMean (Set.Ioi 0) harmonicMean := by
  rw [isInternalMean_iff]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [Set.mem_Ioi, harmonicMean_apply]
    have hx' : 0 < x := hx; have hy' : 0 < y := hy; positivity
  · have hx' : 0 < x := hx; have hy' : 0 < y := hy
    have hsum : 0 < x + y := add_pos hx' hy'
    rw [harmonicMean_apply]
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, le_div_iff₀ hsum, div_le_iff₀ hsum]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_right hle, max_eq_left hle, le_div_iff₀ hsum, div_le_iff₀ hsum]
      exact ⟨by nlinarith, by nlinarith⟩

/-- Consequently, `betaType (fun u ↦ 2 * u)` is an internal mean on `(0, +∞)`. -/
theorem isInternalMean_betaType_two_mul : IsInternalMean (Set.Ioi 0) (betaType (fun u ↦ 2 * u)) :=
  by
  have hH := (isInternalMean_iff (Set.Ioi 0) harmonicMean).mp isInternalMean_harmonicMean
  rw [isInternalMean_iff]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [betaType_two_mul_eq_harmonicMean (add_pos hx hy).ne']; exact hH.1 x hx y hy
  · rw [betaType_two_mul_eq_harmonicMean (add_pos hx hy).ne']; exact hH.2 x hx y hy

/-- Weight function `λ_H(x, y) = y / (x + y)` of the harmonic mean off the diagonal `x ≠ y` and
away from `x + y = 0`. -/
theorem meanWeight_harmonicMean {x y : ℝ} (hne : x ≠ y) (hxy : x + y ≠ 0) :
    meanWeight harmonicMean x y = y / (x + y) := by
  symm; apply eq_meanWeight_of_affine hne
  rw [harmonicMean_apply]; field_simp [hxy]; ring

/-- The standard exponential function `Real.exp` satisfies the exponential Cauchy equation on `ℝ`.
-/
theorem isExponentialOn_exp : IsExponentialOn Set.univ Real.exp := by
  rw [isExponentialOn_iff]; intro x _ y _; exact Real.exp_add x y

/-- If `f` satisfies the exponential Cauchy equation on `I` and `f (x + y) ≠ 0`, then
`betaType f x y = 1`. -/
theorem betaType_eq_one_of_isExponentialOn {I : Set ℝ} {f : ℝ → ℝ} (hf : IsExponentialOn I f)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hfxy : f (x + y) ≠ 0) : betaType f x y = 1 := by
  rw [betaType_apply, ← (isExponentialOn_iff I f).mp hf x hx y hy, div_self hfxy]

/-- For an exponential generator `f` on `I`, the beta-type weight function at `x ≠ y` with
`f (x + y) ≠ 0` simplifies to `(1 - y) / (x - y)`. -/
theorem meanWeight_betaType_of_isExponentialOn {I : Set ℝ} {f : ℝ → ℝ} (hf : IsExponentialOn I f)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) (hfxy : f (x + y) ≠ 0) :
    meanWeight (betaType f) x y = (1 - y) / (x - y) := by
  rw [meanWeight_betaType f hne hfxy, ← (isExponentialOn_iff I f).mp hf x hx y hy]
  have hnum : f (x + y) - y * f (x + y) = (1 - y) * f (x + y) := by ring
  rw [hnum, mul_div_mul_right (1 - y) (x - y) hfxy]

/-- Counterexample refuting the literal shift identity
`λ_f(x, y) = λ_f(x + 1 - 2 * y, 1 - y)` for the exponential generator `f = Real.exp` at
`(x, y) = (3, 0)` (`1 / 3 ≠ 0`). -/
theorem meanWeight_betaType_exp_shift_self_ne :
    meanWeight (betaType Real.exp) 3 0 ≠
      meanWeight (betaType Real.exp) (3 + 1 - 2 * 0) (1 - 0) := by
  have h1 := meanWeight_betaType_of_isExponentialOn isExponentialOn_exp (Set.mem_univ 3)
    (Set.mem_univ 0) (by norm_num) (Real.exp_ne_zero _)
  have h2 := meanWeight_betaType_of_isExponentialOn isExponentialOn_exp
    (Set.mem_univ (3 + 1 - 2 * 0)) (Set.mem_univ (1 - 0)) (by norm_num) (Real.exp_ne_zero _)
  rw [h1, h2]; norm_num

/-- Counterexample refuting the shifted harmonic-weight identity
`λ_f(x, y) = λ_H(x + 1 - 2 * y, 1 - y)` for the exponential generator `f = Real.exp` at
`(x, y) = (3, 0)` (`1 / 3 ≠ 1 / 5`). -/
theorem meanWeight_betaType_exp_shift_harmonic_ne :
    meanWeight (betaType Real.exp) 3 0 ≠
      meanWeight harmonicMean (3 + 1 - 2 * 0) (1 - 0) := by
  have h1 := meanWeight_betaType_of_isExponentialOn isExponentialOn_exp (Set.mem_univ 3)
    (Set.mem_univ 0) (by norm_num) (Real.exp_ne_zero _)
  have h2 : meanWeight harmonicMean (3 + 1 - 2 * 0) (1 - 0) =
      (1 - 0) / ((3 + 1 - 2 * 0) + (1 - 0)) := meanWeight_harmonicMean (by norm_num) (by norm_num)
  rw [h1, h2]; norm_num

/-- Repaired rational shift identity rewriting the exponential beta-type weight as the harmonic
weight formula `(1 - y) / ((x - 1) + (1 - y))` at shifted arguments `(x - 1, 1 - y)`. -/
theorem meanWeight_betaType_eq_harmonic_rational_shifted {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsExponentialOn I f) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y)
    (hfxy : f (x + y) ≠ 0) :
    meanWeight (betaType f) x y = (1 - y) / ((x - 1) + (1 - y)) := by
  rw [meanWeight_betaType_of_isExponentialOn hf hx hy hne hfxy]; ring

/-- Repaired relation `λ_f(x, y) = λ_H(x - 1, 1 - y)` between the weight function of an
exponential beta-type operator and `meanWeight harmonicMean` off the shifted diagonal
`x + y ≠ 2`. -/
theorem meanWeight_betaType_eq_meanWeight_harmonicMean_shifted {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsExponentialOn I f) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y)
    (hdiag : x + y ≠ 2) (hfxy : f (x + y) ≠ 0) :
    meanWeight (betaType f) x y = meanWeight harmonicMean (x - 1) (1 - y) := by
  have hne_shift : x - 1 ≠ 1 - y := fun heq ↦ hdiag (by linarith)
  have hsum_shift : (x - 1) + (1 - y) ≠ 0 := fun h0 ↦ hne (by linarith)
  rw [meanWeight_betaType_eq_harmonic_rational_shifted hf hx hy hne hfxy,
    meanWeight_harmonicMean hne_shift hsum_shift]

end Papers.arxiv_2509_25227
