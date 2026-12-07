module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Kroesche, Lance L. Littlejohn,
   Graeme Reinhart, "Carl Størmer and his Numbers", arXiv:2511.03030 (v3),
   https://arxiv.org/abs/2511.03030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03030.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gregory Numbers, Gaussian Primes, and Approximations of `π`

This module formalizes the material on Gregory numbers `t_x = arctan (1 / x)`, classical
approximations of `π`, Gaussian prime criteria, complex argument identities, Section 5
arctan identities (Vega, Euler, Machin, Størmer 1896, and numerical examples), and Lehmer's
arccotangent recurrence from `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex`
(`arXiv:2511.03030v3`), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_03030.archimedes_pi_bounds`,
  `Papers.arxiv_2511_03030.zu_pi_approx_rel_error`,
  `Papers.arxiv_2511_03030.zu_pi_best_rational_approx_four_digits`: Archimedes' bounds, Zu
  Chongzhi's relative error bound, and optimality among denominators `≤ 9999`.
- `Papers.arxiv_2511_03030.gregory`, `Papers.arxiv_2511_03030.hasSum_gregory`,
  `Papers.arxiv_2511_03030.tendsto_sum_gregory`: Gregory numbers `t_x = Real.arctan (1 / x)`
  and convergence of the MacLaurin–Gregory series for `|x| ≥ 1`.
- `Papers.arxiv_2511_03030.gaussianInt_prime_of_prime_norm`,
  `Papers.arxiv_2511_03030.gaussianInt_irreducible_of_prime_sq_add_sq`: Gaussian prime
  criterion and concrete examples (`1 ± i`, `3i ± 2`, `3 ± i`).
- `Papers.arxiv_2511_03030.arg_of_re_pos`,
  `Papers.arxiv_2511_03030.arg_pow_eq_mul_of_mem_Ioo`,
  `Papers.arxiv_2511_03030.coe_angle_eq_iff_exists_int_eight_mul_gregory_one`: complex
  argument formulas and `Real.Angle` lifting lemmas.
- `Papers.arxiv_2511_03030.gregory_three`,
  `Papers.arxiv_2511_03030.gregory_eighteen_div_five`,
  `Papers.arxiv_2511_03030.vega_identity`, `Papers.arxiv_2511_03030.gregory_seventy`,
  `Papers.arxiv_2511_03030.euler_identity`, `Papers.arxiv_2511_03030.machin_identity`,
  `Papers.arxiv_2511_03030.stormer_1896_identity`,
  `Papers.arxiv_2511_03030.arccot`, `Papers.arxiv_2511_03030.lehmerStep`,
  `Papers.arxiv_2511_03030.lehmerQuots`, `Papers.arxiv_2511_03030.lehmerSeq`,
  `Papers.arxiv_2511_03030.arccot_eq_alternating_sum_lehmer`, and
  `Papers.arxiv_2511_03030.gregory_eq_alternating_sum_lehmer`.

## Source correspondence

- `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex`:
  - Section 1 (L174–176) and Section 5 (L488–493): `gregory`, `hasSum_gregory`,
    `tendsto_sum_gregory`.
  - Section 5 (L477–486): `archimedes_pi_bounds`, `zu_pi_approx_rel_error`,
    `zu_pi_best_rational_approx_four_digits`.
  - Section 5 (L495–515): `euler_identity`, `machin_identity`, `machin_pi_identity`,
    `stormer_1896_identity`.
  - Section 5 (L520–537): Gaussian prime lemmas, `arg_of_re_pos`, `arg_nat_add_i`,
    `arg_pos_real_mul`, `arg_pow_eq_nsmul_angle`, `arg_pow_eq_mul_of_mem_Ioo`.
  - Section 5 (L607–640, L657–718): `example_5_1_gaussian`, `example_5_1_erratum`,
    `gregory_three`, `example_5_2_gaussian`, `gregory_eighteen_div_five`, `arccot`, `lehmerStep`,
    `lehmerQuots`, `lehmerSeq`, `arccot_lehmer_step_of_dvd`, `arccot_lehmer_step_of_not_dvd`,
    `arccot_eq_alternating_sum_lehmer`, `gregory_lehmer_step_of_dvd`, `gregory_lehmer_step`,
    `gregory_eq_alternating_sum_lehmer`, `lehmer_lt_one_erratum`, `vega_gaussian`,
    `vega_identity`, `example_5_4_gaussian`, `gregory_seventy`, `euler_gaussian`,
    `example_5_5_erratum`, `machin_gaussian`.
-/

public section

namespace Papers.arxiv_2511_03030

/-! ### Classical Approximations of `π` (Section 5, L477–486) -/

section PiApproximations

/-- Archimedes' classical bounds on `π`: `223 / 71 < π < 22 / 7`. -/
theorem archimedes_pi_bounds : (223 : ℝ) / 71 < Real.pi ∧ Real.pi < 22 / 7 := by
  constructor
  · linarith [Real.pi_gt_d4]
  · linarith [Real.pi_lt_d4]

/-- Zu Chongzhi's approximation `355 / 113` has relative error strictly less than `0.000009%`
(i.e. `0.000009 / 100`). -/
theorem zu_pi_approx_rel_error : |Real.pi - 355 / 113| / Real.pi < 0.000009 / 100 := by
  have hpi_lt : Real.pi < 355 / 113 := by linarith [Real.pi_lt_d20]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [abs_of_neg (sub_neg.mpr hpi_lt), neg_sub, div_lt_iff₀ hpi_pos]
  linarith [Real.pi_gt_d20]

/-- Zu Chongzhi's fraction `355 / 113` is strictly closer to `π` than every other rational
number `p / q` with `1 ≤ q ≤ 9999`. -/
theorem zu_pi_best_rational_approx_four_digits {p : ℤ} {q : ℕ}
    (hq1 : 1 ≤ q) (hq9999 : q ≤ 9999) (hne : (p : ℝ) / q ≠ 355 / 113) :
    |Real.pi - 355 / 113| < |Real.pi - (p : ℝ) / q| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hzu_err : |Real.pi - 355 / 113| < 3 / 10 ^ 7 := by
    rw [abs_lt]
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hnum_ne : 113 * p - 355 * (q : ℤ) ≠ 0 := by
    intro heq
    apply hne
    have hreal : (113 : ℝ) * (p : ℝ) = (355 : ℝ) * (q : ℝ) := by
      exact_mod_cast sub_eq_zero.mp heq
    field_simp [hq_pos.ne']
    linarith
  have hnum_abs : (1 : ℝ) ≤ |(113 * p - 355 * (q : ℤ) : ℤ)| := by
    exact_mod_cast Int.one_le_abs hnum_ne
  have hdiff_ge : (1 : ℝ) / (113 * 9999) ≤ |(p : ℝ) / q - 355 / 113| := by
    have heq : (p : ℝ) / q - 355 / 113 =
        ((113 * p - 355 * (q : ℤ) : ℤ) : ℝ) / (113 * (q : ℝ)) := by
      push_cast
      field_simp [hq_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos (by norm_num) hq_pos)]
    have hden_le : (113 : ℝ) * (q : ℝ) ≤ 113 * 9999 := by
      gcongr
      exact_mod_cast hq9999
    calc (1 : ℝ) / (113 * 9999)
        ≤ 1 / (113 * (q : ℝ)) := one_div_le_one_div_of_le (by positivity) hden_le
      _ ≤ |((113 * p - 355 * (q : ℤ) : ℤ) : ℝ)| / (113 * (q : ℝ)) := by
          gcongr
          simpa using hnum_abs
  have htri : |(p : ℝ) / q - 355 / 113| ≤ |Real.pi - (p : ℝ) / q| + |Real.pi - 355 / 113| := by
    have hsplit : (p : ℝ) / q - 355 / 113 = (Real.pi - 355 / 113) - (Real.pi - (p : ℝ) / q) := by
      ring
    rw [hsplit]
    simpa only [add_comm] using abs_sub (Real.pi - 355 / 113) (Real.pi - (p : ℝ) / q)
  have hgap : (6 : ℝ) / 10 ^ 7 < (1 : ℝ) / (113 * 9999) := by norm_num
  linarith

end PiApproximations

/-! ### Gregory Numbers and the MacLaurin–Gregory Series (L174–176, L488–493) -/

section GregorySeries

/-- The Gregory number `t_x := Real.arctan (1 / x)` (totalized by `Real.arctan 0 = 0` at `0`). -/
noncomputable def gregory (x : ℝ) : ℝ :=
  Real.arctan (1 / x)

/-- Definitional equality for `gregory`. -/
theorem gregory_def : gregory = fun x : ℝ ↦ Real.arctan (1 / x) := by
  rfl

/-- Unapplied-friendly equality `gregory x = Real.arctan (1 / x)`. -/
theorem gregory_eq_arctan_one_div (x : ℝ) : gregory x = Real.arctan (1 / x) := by
  rfl

/-- Simplification formula for `gregory x`. -/
@[simp, grind =]
theorem gregory_apply (x : ℝ) : gregory x = Real.arctan x⁻¹ := by
  rw [gregory_eq_arctan_one_div, one_div]

/-- At `x = 0`, the totalized Gregory function evaluates to `0`. -/
theorem gregory_zero : gregory 0 = 0 := by
  simp

/-- `gregory` is an odd function on `ℝ`. -/
theorem gregory_neg (x : ℝ) : gregory (-x) = -gregory x := by
  simp [inv_neg]

/-- `t_1 = π / 4`. -/
theorem gregory_one : gregory 1 = Real.pi / 4 := by
  simp

/-- Formula for `gregory (a / b)` as `Real.arctan (b / a)`. -/
theorem gregory_div (a b : ℝ) : gregory (a / b) = Real.arctan (b / a) := by
  rw [gregory_apply, inv_div]

/-- `gregory x` is strictly positive when `0 < x`. -/
theorem gregory_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < gregory x := by
  rw [gregory_apply, Real.arctan_pos, inv_pos]
  exact hx

/-- `gregory x` is nonnegative when `0 ≤ x`. -/
theorem gregory_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gregory x := by
  rw [gregory_apply, Real.arctan_nonneg, inv_nonneg]
  exact hx

/-- Every Gregory value satisfies `gregory x < π / 2`. -/
theorem gregory_lt_pi_div_two (x : ℝ) : gregory x < Real.pi / 2 := by
  rw [gregory_apply]
  exact Real.arctan_lt_pi_div_two x⁻¹

/-- Every Gregory value satisfies `-(π / 2) < gregory x`. -/
theorem neg_pi_div_two_lt_gregory (x : ℝ) : -(Real.pi / 2) < gregory x := by
  rw [gregory_apply]
  exact Real.neg_pi_div_two_lt_arctan x⁻¹

/-- Every Gregory value lies in `(-π / 2, π / 2)`. -/
theorem gregory_mem_Ioo (x : ℝ) : gregory x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨neg_pi_div_two_lt_gregory x, gregory_lt_pi_div_two x⟩

/-- For `1 ≤ x`, `gregory x ≤ π / 4`. -/
theorem gregory_le_pi_div_four {x : ℝ} (hx : 1 ≤ x) : gregory x ≤ Real.pi / 4 := by
  rw [gregory_apply, ← Real.arctan_one, Real.arctan_le_arctan_iff]
  exact inv_le_one_of_one_le₀ hx

/-- For `0 < x`, `gregory x < 1 / x`. -/
theorem gregory_lt_inv_of_pos {x : ℝ} (hx : 0 < x) : gregory x < 1 / x := by
  rw [gregory_eq_arctan_one_div]
  exact Real.arctan_lt_self (one_div_pos.mpr hx)

/-- `gregory` is strictly decreasing on `(0, ∞)`. -/
theorem gregory_strictAntiOn_Ioi : StrictAntiOn gregory (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [gregory_apply, gregory_apply, Real.arctan_lt_arctan_iff]
  exact inv_strictAnti₀ hx hxy

/-- The MacLaurin–Gregory series for `t_x` converges unconditionally when `1 < |x|`. -/
theorem hasSum_gregory {x : ℝ} (hx : 1 < |x|) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) * x ^ (2 * k + 1))) (gregory x) := by
  have hnorm : ‖x⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_inv]
    exact inv_lt_one_of_one_lt₀ hx
  have hs := Real.hasSum_arctan hnorm
  rw [← gregory_apply] at hs
  refine hs.congr_fun fun k ↦ ?_
  push_cast
  rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- The MacLaurin–Gregory series partial sums converge to `t_x` for all `|x| ≥ 1`. -/
theorem tendsto_sum_gregory {x : ℝ} (hx : 1 ≤ |x|) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) * x ^ (2 * k + 1)))
      Filter.atTop (nhds (gregory x)) := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact (hasSum_gregory hlt).tendsto_sum_nat
  · have hcases : x = 1 ∨ x = -1 := abs_eq zero_le_one |>.mp heq.symm
    rcases hcases with rfl | rfl
    · simpa [gregory_one] using Real.tendsto_sum_pi_div_four
    · have hodd : ∀ k : ℕ, ((-1 : ℝ)) ^ (2 * k + 1) = -1 := fun k ↦ by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have hsum :
          (fun N : ℕ ↦
            ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) * (-1 : ℝ) ^ (2 * k + 1))) =
          (fun N : ℕ ↦ -(∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (2 * k + 1 : ℝ))) := by
        ext N
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hodd k, mul_neg_one, div_neg]
      rw [hsum, gregory_neg, gregory_one]
      exact Real.tendsto_sum_pi_div_four.neg

end GregorySeries

/-! ### Gaussian Primes and Complex Argument Lemmas (Section 5, L520–537) -/

section GaussianAndArg

/-- If `z : GaussianInt` has prime norm `z.norm.natAbs`, then `z` is prime in `GaussianInt`. -/
theorem gaussianInt_prime_of_prime_norm {z : GaussianInt} (hp : z.norm.natAbs.Prime) :
    Prime z := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    exact hp.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu)
  · intro a b hab
    have hnorm : z.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
      rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
    have hdvd : a.norm.natAbs ∣ z.norm.natAbs := ⟨b.norm.natAbs, hnorm⟩
    rcases (Nat.dvd_prime hp).mp hdvd with ha1 | haz
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
    · rw [haz] at hnorm
      have hb1 : b.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left hp.pos (by linarith [mul_one z.norm.natAbs])
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb1)

/-- If `(a ^ 2 + b ^ 2).natAbs` is prime, then `⟨a, b⟩ : GaussianInt` is irreducible. -/
theorem gaussianInt_irreducible_of_prime_sq_add_sq {a b : ℤ}
    (hp : (a ^ 2 + b ^ 2).natAbs.Prime) : Irreducible (⟨a, b⟩ : GaussianInt) := by
  have hnorm : (⟨a, b⟩ : GaussianInt).norm.natAbs = (a ^ 2 + b ^ 2).natAbs := by
    congr 1
    rw [Zsqrtd.norm_def]
    ring
  exact (gaussianInt_prime_of_prime_norm (hnorm ▸ hp)).irreducible

/-- `1 + i` is irreducible in `GaussianInt`. -/
theorem irreducible_one_add_i : Irreducible (⟨1, 1⟩ : GaussianInt) :=
  gaussianInt_irreducible_of_prime_sq_add_sq (by decide)

/-- `1 - i` is irreducible in `GaussianInt`. -/
theorem irreducible_one_sub_i : Irreducible (⟨1, -1⟩ : GaussianInt) :=
  gaussianInt_irreducible_of_prime_sq_add_sq (by decide)

/-- `2 + 3i` is irreducible in `GaussianInt`. -/
theorem irreducible_two_add_three_i : Irreducible (⟨2, 3⟩ : GaussianInt) :=
  gaussianInt_irreducible_of_prime_sq_add_sq (by decide)

/-- `-2 + 3i` (`3i - 2`) is irreducible in `GaussianInt`. -/
theorem irreducible_neg_two_add_three_i : Irreducible (⟨-2, 3⟩ : GaussianInt) :=
  gaussianInt_irreducible_of_prime_sq_add_sq (by decide)

/-- `3 + i` is not irreducible in `GaussianInt`, since `3 + i = (2 - i)(1 + i)`. -/
theorem not_irreducible_three_add_i : ¬ Irreducible (⟨3, 1⟩ : GaussianInt) := by
  intro hirr
  have hprod : (⟨3, 1⟩ : GaussianInt) = ⟨2, -1⟩ * ⟨1, 1⟩ := by decide
  rcases hirr.isUnit_or_isUnit hprod with hu | hu
  · have hnorm : (⟨2, -1⟩ : GaussianInt).norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
    norm_num [Zsqrtd.norm_def] at hnorm
  · have hnorm : (⟨1, 1⟩ : GaussianInt).norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
    norm_num [Zsqrtd.norm_def] at hnorm

/-- `3 - i` is not irreducible in `GaussianInt`, since `3 - i = (2 + i)(1 - i)`. -/
theorem not_irreducible_three_sub_i : ¬ Irreducible (⟨3, -1⟩ : GaussianInt) := by
  intro hirr
  have hprod : (⟨3, -1⟩ : GaussianInt) = ⟨2, 1⟩ * ⟨1, -1⟩ := by decide
  rcases hirr.isUnit_or_isUnit hprod with hu | hu
  · have hnorm : (⟨2, 1⟩ : GaussianInt).norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
    norm_num [Zsqrtd.norm_def] at hnorm
  · have hnorm : (⟨1, -1⟩ : GaussianInt).norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
    norm_num [Zsqrtd.norm_def] at hnorm

/-- For any complex number with positive real part, `arg z = Real.arctan (z.im / z.re)`. -/
theorem arg_eq_arctan_div_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  have hmem : Complex.arg z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have htan : Real.tan (Complex.arg z) = z.im / z.re := Complex.tan_arg z
  exact (Real.arctan_eq_of_tan_eq htan hmem).symm

/-- For `a > 0` and `b : ℝ`, `Complex.arg ⟨a, b⟩ = Real.arctan (b / a)`. -/
theorem arg_of_re_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Complex.arg (⟨a, b⟩ : ℂ) = Real.arctan (b / a) :=
  arg_eq_arctan_div_of_re_pos ha

/-- For a Gaussian integer `⟨a, b⟩` with `a > 0`, `arg ⟨a, b⟩ = Real.arctan (b / a)`. -/
theorem arg_gaussianInt_of_re_pos {a b : ℤ} (ha : 0 < a) :
    Complex.arg ((⟨a, b⟩ : GaussianInt) : ℂ) = Real.arctan ((b : ℝ) / a) := by
  have hre : 0 < ((⟨a, b⟩ : GaussianInt) : ℂ).re := by
    simp only [GaussianInt.re_toComplex, Int.cast_pos]
    exact ha
  simpa [GaussianInt.re_toComplex, GaussianInt.im_toComplex] using
    arg_eq_arctan_div_of_re_pos hre

/-- For `n > 0`, `Complex.arg (n + i) = gregory n`. -/
theorem arg_nat_add_i {n : ℕ} (hn : 0 < n) :
    Complex.arg ((n : ℂ) + Complex.I) = gregory n := by
  have hre : 0 < ((n : ℂ) + Complex.I).re := by
    simpa only [Complex.add_re, Complex.natCast_re, Complex.I_re, add_zero] using
      Nat.cast_pos.mpr hn
  have harg := arg_eq_arctan_div_of_re_pos hre
  simpa using harg

/-- For `n > 0`, `Complex.arg (n - i) = -gregory n`. -/
theorem arg_nat_sub_i {n : ℕ} (hn : 0 < n) :
    Complex.arg ((n : ℂ) - Complex.I) = -gregory n := by
  have hre : 0 < ((n : ℂ) - Complex.I).re := by
    simpa only [Complex.sub_re, Complex.natCast_re, Complex.I_re, sub_zero] using
      Nat.cast_pos.mpr hn
  have harg := arg_eq_arctan_div_of_re_pos hre
  simpa [neg_div] using harg

/-- For `a : ℤ` with `0 < a`, `Complex.arg ((⟨a, 1⟩ : GaussianInt) : ℂ) = gregory a`. -/
theorem arg_gaussianInt_int_add_one {a : ℤ} (ha : 0 < a) :
    Complex.arg ((⟨a, 1⟩ : GaussianInt) : ℂ) = gregory a := by
  rw [arg_gaussianInt_of_re_pos ha]
  simp

/-- For `a : ℤ` with `0 < a`, `Complex.arg ((⟨a, -1⟩ : GaussianInt) : ℂ) = -gregory a`. -/
theorem arg_gaussianInt_int_sub_one {a : ℤ} (ha : 0 < a) :
    Complex.arg ((⟨a, -1⟩ : GaussianInt) : ℂ) = -gregory a := by
  rw [arg_gaussianInt_of_re_pos ha]
  simp [neg_div]

/-- For `n > 0`, `Complex.arg ((⟨n, 1⟩ : GaussianInt) : ℂ) = gregory n`. -/
theorem arg_gaussianInt_nat_add_one {n : ℕ} (hn : 0 < n) :
    Complex.arg ((⟨n, 1⟩ : GaussianInt) : ℂ) = gregory n := by
  simpa using arg_gaussianInt_int_add_one (Int.natCast_pos.mpr hn)

/-- For `n > 0`, `Complex.arg ((⟨n, -1⟩ : GaussianInt) : ℂ) = -gregory n`. -/
theorem arg_gaussianInt_nat_sub_one {n : ℕ} (hn : 0 < n) :
    Complex.arg ((⟨n, -1⟩ : GaussianInt) : ℂ) = -gregory n := by
  simpa using arg_gaussianInt_int_sub_one (Int.natCast_pos.mpr hn)

/-- Positive real scalars do not change `Complex.arg`. -/
theorem arg_pos_real_mul {c : ℝ} (hc : 0 < c) (z : ℂ) :
    Complex.arg (c * z) = Complex.arg z :=
  Complex.arg_real_mul z hc

/-- Complex powers satisfy `(arg (z ^ k) : Real.Angle) = k • (arg z : Real.Angle)`. -/
theorem arg_pow_eq_nsmul_angle (z : ℂ) (k : ℕ) :
    (Complex.arg (z ^ k) : Real.Angle) = k • (Complex.arg z : Real.Angle) :=
  Complex.arg_pow_coe_angle z k

/-- When `k * Complex.arg z ∈ (-π, π]`, `Complex.arg (z ^ k) = k * Complex.arg z`. -/
theorem arg_pow_eq_mul_of_mem_Ioc {z : ℂ} {k : ℕ}
    (hk : (k : ℝ) * Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (z ^ k) = k * Complex.arg z := by
  rw [← Complex.arg_coe_angle_toReal_eq_arg, Complex.arg_pow_coe_angle,
    ← Real.Angle.natCast_mul_eq_nsmul]
  exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hk

/-- When `k * Complex.arg z ∈ (-π, π)`, `Complex.arg (z ^ k) = k * Complex.arg z`. -/
theorem arg_pow_eq_mul_of_mem_Ioo {z : ℂ} {k : ℕ}
    (hk : (k : ℝ) * Complex.arg z ∈ Set.Ioo (-Real.pi) Real.pi) :
    Complex.arg (z ^ k) = k * Complex.arg z :=
  arg_pow_eq_mul_of_mem_Ioc (Set.Ioo_subset_Ioc_self hk)

/-- Two real numbers represent the same `Real.Angle` iff they differ by an integer multiple
of `8 * gregory 1` (`= 2 * π`). -/
theorem coe_angle_eq_iff_exists_int_eight_mul_gregory_one {α β : ℝ} :
    (α : Real.Angle) = (β : Real.Angle) ↔ ∃ k : ℤ, α - β = (8 * k : ℤ) * gregory 1 := by
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine exists_congr fun k ↦ ?_
  have h : (2 : ℝ) * Real.pi * (k : ℝ) = ((8 * k : ℤ) : ℝ) * gregory 1 := by
    push_cast
    rw [gregory_one]
    ring
  rw [h]

/-- If `(α : Real.Angle) = (β : Real.Angle)` and `|α - β| < 2 * π`, then `α = β` in `ℝ`. -/
theorem eq_of_coe_angle_eq_of_abs_sub_lt {α β : ℝ}
    (hangle : (α : Real.Angle) = (β : Real.Angle)) (habs : |α - β| < 2 * Real.pi) :
    α = β := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hangle
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at habs
  have hk_abs : |(k : ℝ)| < 1 := by
    nlinarith [Real.two_pi_pos]
  have hk_int : |k| < 1 := by exact_mod_cast hk_abs
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp hk_int
  rw [hk0, Int.cast_zero, mul_zero] at hk
  exact sub_eq_zero.mp hk

/-- Multiplicative `Real.Angle` rule for nonzero Gaussian integers. -/
theorem arg_gaussianInt_mul_coe_angle {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0) :
    (Complex.arg ((z * w : GaussianInt) : ℂ) : Real.Angle) =
      Complex.arg (z : ℂ) + Complex.arg (w : ℂ) := by
  rw [GaussianInt.toComplex_mul]
  exact Complex.arg_mul_coe_angle
    (GaussianInt.toComplex_eq_zero.not.mpr hz)
    (GaussianInt.toComplex_eq_zero.not.mpr hw)

/-- Power `Real.Angle` rule for Gaussian integers. -/
theorem arg_gaussianInt_pow_coe_angle (z : GaussianInt) (k : ℕ) :
    (Complex.arg ((z ^ k : GaussianInt) : ℂ) : Real.Angle) =
      k • (Complex.arg (z : ℂ) : Real.Angle) := by
  rw [GaussianInt.toComplex.map_pow]
  exact Complex.arg_pow_coe_angle (z : ℂ) k

/-- `8 • (gregory 1 : Real.Angle) = 0`. -/
theorem eight_nsmul_coe_gregory_one : (8 : ℕ) • (gregory 1 : Real.Angle) = 0 := by
  rw [← Real.Angle.natCast_mul_eq_nsmul, Nat.cast_ofNat, gregory_one]
  have h : (8 : ℝ) * (Real.pi / 4) = 2 * Real.pi := by ring
  rw [h, Real.Angle.coe_two_pi]

end GaussianAndArg

/-! ### Section 5 Identities and Lehmer's Recurrence (L495–515, L607–640, L657–718) -/

section IdentitiesAndLehmer

private lemma arg_gaussianInt_pos_nat_mul {c : ℕ} (hc : 0 < c) (z : GaussianInt) :
    Complex.arg (((c : GaussianInt) * z : GaussianInt) : ℂ) = Complex.arg (z : ℂ) := by
  rw [GaussianInt.toComplex_mul]
  simpa [GaussianInt.toComplex_def] using arg_pos_real_mul (Nat.cast_pos.mpr hc) (z : ℂ)

private lemma arg_gaussianInt_natCast (c : ℕ) :
    Complex.arg ((c : GaussianInt) : ℂ) = 0 := by
  have hcast : ((c : GaussianInt) : ℂ) = (c : ℂ) := by
    apply Complex.ext <;> simp
  rw [hcast, Complex.natCast_arg]

private lemma arg_gaussianInt_neg_int (c : ℤ) (hc : c < 0) :
    Complex.arg ((c : GaussianInt) : ℂ) = Real.pi := by
  have hcast : ((c : GaussianInt) : ℂ) = ((c : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hcast]
  exact Complex.arg_ofReal_of_neg (Int.cast_lt_zero.mpr hc)

/-- Example 5.1 Gaussian identity: `(3 + i)(2 + i) = 5(1 + i)`. -/
theorem example_5_1_gaussian :
    (⟨3, 1⟩ : GaussianInt) * ⟨2, 1⟩ = 5 * ⟨1, 1⟩ := by
  decide

/-- Erratum witness for Example 5.1 (L610): `(3 + i)(2 + i) = 5(1 + i) ≠ 1 + i`. -/
theorem example_5_1_erratum :
    (⟨3, 1⟩ : GaussianInt) * ⟨2, 1⟩ ≠ ⟨1, 1⟩ ∧
      (⟨3, 1⟩ : GaussianInt) * ⟨2, 1⟩ = 5 * ⟨1, 1⟩ := by
  exact ⟨by decide, example_5_1_gaussian⟩

/-- Example 5.1: `t_3 = t_1 - t_2`. -/
theorem gregory_three : gregory 3 = gregory 1 - gregory 2 := by
  have hmul := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle))
    example_5_1_gaussian
  have hL : (Complex.arg (((⟨3, 1⟩ : GaussianInt) * ⟨2, 1⟩ : GaussianInt) : ℂ) : Real.Angle) =
      (gregory 3 : Real.Angle) + gregory 2 := by
    rw [arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_int_add_one (by decide), arg_gaussianInt_int_add_one (by decide)]
    push_cast
    rfl
  have hR : (Complex.arg ((5 * ⟨1, 1⟩ : GaussianInt) : ℂ) : Real.Angle) = gregory 1 := by
    rw [show (5 : GaussianInt) = ((5 : ℕ) : GaussianInt) by rfl,
      arg_gaussianInt_pos_nat_mul (by decide), arg_gaussianInt_int_add_one (by decide)]
    push_cast
    rfl
  rw [hL, hR, ← Real.Angle.coe_add] at hmul
  have h1 := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 1)
  have h2 := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 2)
  have h3 := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 3)
  have hp1 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 1)
  have hp2 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 2)
  have hp3 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 3)
  have heq := eq_of_coe_angle_eq_of_abs_sub_lt hmul (by
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos])
  linarith

/-- Example 5.2 Gaussian identities:
`(18 + 5i)(136 + i) = 349(7 + 2i)` and `(18 + 5i)(136 + i)(23 + i) = 349 * 53 * (3 + i)`. -/
theorem example_5_2_gaussian :
    (⟨18, 5⟩ : GaussianInt) * ⟨136, 1⟩ = 349 * ⟨7, 2⟩ ∧
      (⟨18, 5⟩ : GaussianInt) * ⟨136, 1⟩ * ⟨23, 1⟩ = (349 * 53 : GaussianInt) * ⟨3, 1⟩ := by
  exact ⟨by decide, by decide⟩

/-- Example 5.2: `t_{18/5} = t_1 - t_2 - t_{136} - t_{23}`. -/
theorem gregory_eighteen_div_five :
    gregory (18 / 5) = gregory 1 - gregory 2 - gregory 136 - gregory 23 := by
  have hmul := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle))
    example_5_2_gaussian.2
  have h18 : Complex.arg ((⟨18, 5⟩ : GaussianInt) : ℂ) = gregory (18 / 5) := by
    rw [arg_gaussianInt_of_re_pos (by decide), gregory_div]
    norm_num
  have hL :
      (Complex.arg (((⟨18, 5⟩ : GaussianInt) * ⟨136, 1⟩ * ⟨23, 1⟩ : GaussianInt) : ℂ) :
          Real.Angle) =
        (gregory (18 / 5) : Real.Angle) + gregory 136 + gregory 23 := by
    rw [arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      h18, arg_gaussianInt_int_add_one (by decide), arg_gaussianInt_int_add_one (by decide)]
    push_cast
    rfl
  have hR :
      (Complex.arg (((349 * 53 : GaussianInt) * ⟨3, 1⟩ : GaussianInt) : ℂ) : Real.Angle) =
        gregory 3 := by
    rw [show (349 * 53 : GaussianInt) = ((18497 : ℕ) : GaussianInt) by decide,
      arg_gaussianInt_pos_nat_mul (by decide), arg_gaussianInt_int_add_one (by decide)]
    push_cast
    rfl
  rw [hL, hR, ← Real.Angle.coe_add, ← Real.Angle.coe_add] at hmul
  have h18_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 18 / 5)
  have h136_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 136)
  have h23_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 23)
  have h3_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 3)
  have hp18 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 18 / 5)
  have hp136 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 136)
  have hp23 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 23)
  have hp3 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 3)
  have heq := eq_of_coe_angle_eq_of_abs_sub_lt hmul (by
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos])
  linarith [gregory_three]

/-- Vega's Gaussian identity (Example 5.3): `(7 + i)(2 - i) = 5(3 - i)`. -/
theorem vega_gaussian : (⟨7, 1⟩ : GaussianInt) * ⟨2, -1⟩ = 5 * ⟨3, -1⟩ := by
  decide

/-- Vega's identity (Example 5.3): `t_1 = 2 t_3 + t_7`. -/
theorem vega_identity : gregory 1 = 2 * gregory 3 + gregory 7 := by
  have hmul := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) vega_gaussian
  have hL :
      (Complex.arg (((⟨7, 1⟩ : GaussianInt) * ⟨2, -1⟩ : GaussianInt) : ℂ) : Real.Angle) =
        (gregory 7 : Real.Angle) + (-gregory 2 : ℝ) := by
    rw [arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_int_add_one (by decide), arg_gaussianInt_int_sub_one (by decide)]
    push_cast
    rfl
  have hR : (Complex.arg ((5 * ⟨3, -1⟩ : GaussianInt) : ℂ) : Real.Angle) = (-gregory 3 : ℝ) := by
    rw [show (5 : GaussianInt) = ((5 : ℕ) : GaussianInt) by rfl,
      arg_gaussianInt_pos_nat_mul (by decide), arg_gaussianInt_int_sub_one (by decide)]
    push_cast
    rfl
  rw [hL, hR, ← Real.Angle.coe_add] at hmul
  have h7_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 7)
  have h2_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 2)
  have h3_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 3)
  have hp7 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 7)
  have hp2 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 2)
  have hp3 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 3)
  have heq := eq_of_coe_angle_eq_of_abs_sub_lt hmul (by
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos])
  linarith [gregory_three]

/-- Example 5.4 Gaussian identity: `(70 + i)(5 - i)^2 (12 - i) = 9802(2 - i)`. -/
theorem example_5_4_gaussian :
    (⟨70, 1⟩ : GaussianInt) * ⟨5, -1⟩ ^ 2 * ⟨12, -1⟩ = 9802 * ⟨2, -1⟩ := by
  decide

/-- Example 5.4: `t_{70} = -t_2 + 2 t_5 + t_{12}`. -/
theorem gregory_seventy : gregory 70 = -gregory 2 + 2 * gregory 5 + gregory 12 := by
  have hmul := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle))
    example_5_4_gaussian
  have hL :
      (Complex.arg (((⟨70, 1⟩ : GaussianInt) * ⟨5, -1⟩ ^ 2 * ⟨12, -1⟩ : GaussianInt) : ℂ) :
          Real.Angle) =
        (gregory 70 : Real.Angle) + 2 • ((-gregory 5 : ℝ) : Real.Angle) + (-gregory 12 : ℝ) := by
    rw [arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_int_add_one (by decide), arg_gaussianInt_pow_coe_angle,
      arg_gaussianInt_int_sub_one (by decide), arg_gaussianInt_int_sub_one (by decide)]
    push_cast
    rfl
  have hR :
      (Complex.arg ((9802 * ⟨2, -1⟩ : GaussianInt) : ℂ) : Real.Angle) = (-gregory 2 : ℝ) := by
    rw [show (9802 : GaussianInt) = ((9802 : ℕ) : GaussianInt) by rfl,
      arg_gaussianInt_pos_nat_mul (by decide), arg_gaussianInt_int_sub_one (by decide)]
    push_cast
    rfl
  rw [hL, hR, ← Real.Angle.natCast_mul_eq_nsmul,
    ← Real.Angle.coe_add, ← Real.Angle.coe_add] at hmul
  have h70_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 70)
  have h5_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 5)
  have h12_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 12)
  have h2_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 2)
  have hp70 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 70)
  have hp5 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 5)
  have hp12 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 12)
  have hp2 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 2)
  have heq := eq_of_coe_angle_eq_of_abs_sub_lt hmul (by
    push_cast
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos])
  push_cast at heq
  linarith

/-- Euler's Gaussian identity (Example 5.5): `(79 + 3i)(1 + i)(2 + i)^5 = -6250`. -/
theorem euler_gaussian :
    (⟨79, 3⟩ : GaussianInt) * ⟨1, 1⟩ * ⟨2, 1⟩ ^ 5 = -6250 := by
  decide

/-- Euler's identity: `t_1 = 5 t_7 + 2 t_{79/3}`. -/
theorem euler_identity : gregory 1 = 5 * gregory 7 + 2 * gregory (79 / 3) := by
  have hmul := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) euler_gaussian
  have h79 : Complex.arg ((⟨79, 3⟩ : GaussianInt) : ℂ) = gregory (79 / 3) := by
    rw [arg_gaussianInt_of_re_pos (by decide), gregory_div]
    norm_num
  have hL :
      (Complex.arg (((⟨79, 3⟩ : GaussianInt) * ⟨1, 1⟩ * ⟨2, 1⟩ ^ 5 : GaussianInt) : ℂ) :
          Real.Angle) =
        (gregory (79 / 3) : Real.Angle) + gregory 1 + 5 • (gregory 2 : Real.Angle) := by
    rw [arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      h79, arg_gaussianInt_int_add_one (by decide), arg_gaussianInt_pow_coe_angle,
      arg_gaussianInt_int_add_one (by decide)]
    push_cast
    rfl
  have hR : (Complex.arg ((-6250 : GaussianInt) : ℂ) : Real.Angle) = Real.pi := by
    rw [show (-6250 : GaussianInt) = ((-6250 : ℤ) : GaussianInt) by rfl,
      arg_gaussianInt_neg_int (-6250) (by decide)]
  rw [hL, hR, ← Real.Angle.natCast_mul_eq_nsmul,
    ← Real.Angle.coe_add, ← Real.Angle.coe_add] at hmul
  have h79_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 79 / 3)
  have h1_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 1)
  have h2_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 2)
  have hp79 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 79 / 3)
  have hp1 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 1)
  have hp2 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 2)
  have heq := eq_of_coe_angle_eq_of_abs_sub_lt hmul (by
    push_cast
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos])
  push_cast at heq
  linarith [gregory_one, gregory_three, vega_identity]

/-- Erratum witness for Example 5.5 (L704): the middle step `t₁ - 5(t₁ - 2 t₂)` equals
`-4 t₁ + 10 t₂ ≠ 6 t₁ - 10 t₂`, whereas replacing `-` by `+` gives
`6 t₁ - 10 t₂ = t₁ + 5(t₁ - 2 t₂) = t₁ - 5 t₇`. -/
theorem example_5_5_erratum :
    6 * gregory 1 - 10 * gregory 2 ≠ gregory 1 - 5 * (gregory 1 - 2 * gregory 2) ∧
      6 * gregory 1 - 10 * gregory 2 = gregory 1 + 5 * (gregory 1 - 2 * gregory 2) ∧
      gregory 1 + 5 * (gregory 1 - 2 * gregory 2) = gregory 1 - 5 * gregory 7 := by
  have h7pos : 0 < gregory 7 := gregory_pos_of_pos (by norm_num)
  refine ⟨?_, by ring, ?_⟩
  · intro heq
    linarith [gregory_three, vega_identity]
  · linarith [gregory_three, vega_identity]

/-- Machin's Gaussian identity (Example 5.6): `(239 + i)(5 - i)^4 = 114244(1 - i)`. -/
theorem machin_gaussian :
    (⟨239, 1⟩ : GaussianInt) * ⟨5, -1⟩ ^ 4 = 114244 * ⟨1, -1⟩ := by
  decide

/-- Machin's identity: `t_1 = 4 t_5 - t_{239}`. -/
theorem machin_identity : gregory 1 = 4 * gregory 5 - gregory 239 := by
  have hmul := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) machin_gaussian
  have hL :
      (Complex.arg (((⟨239, 1⟩ : GaussianInt) * ⟨5, -1⟩ ^ 4 : GaussianInt) : ℂ) : Real.Angle) =
        (gregory 239 : Real.Angle) + 4 • ((-gregory 5 : ℝ) : Real.Angle) := by
    rw [arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_int_add_one (by decide), arg_gaussianInt_pow_coe_angle,
      arg_gaussianInt_int_sub_one (by decide)]
    push_cast
    rfl
  have hR :
      (Complex.arg ((114244 * ⟨1, -1⟩ : GaussianInt) : ℂ) : Real.Angle) = (-gregory 1 : ℝ) := by
    rw [show (114244 : GaussianInt) = ((114244 : ℕ) : GaussianInt) by rfl,
      arg_gaussianInt_pos_nat_mul (by decide), arg_gaussianInt_int_sub_one (by decide)]
    push_cast
    rfl
  rw [hL, hR, ← Real.Angle.natCast_mul_eq_nsmul, ← Real.Angle.coe_add] at hmul
  have h239_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 239)
  have h5_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 5)
  have h1_le := gregory_le_pi_div_four (by norm_num : (1 : ℝ) ≤ 1)
  have hp239 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 239)
  have hp5 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 5)
  have hp1 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 1)
  have heq := eq_of_coe_angle_eq_of_abs_sub_lt hmul (by
    push_cast
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos])
  push_cast at heq
  linarith

/-- Machin's formula for `π`: `π = 16 arctan (1 / 5) - 4 arctan (1 / 239)`. -/
theorem machin_pi_identity :
    Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have hm := machin_identity
  rw [gregory_one, gregory_eq_arctan_one_div, gregory_eq_arctan_one_div] at hm
  linarith

/-- Størmer's 1896 identity:
`t_1 = 44 t_{57} + 7 t_{239} - 12 t_{682} + 24 t_{12943}`. -/
theorem stormer_1896_identity :
    gregory 1 = 44 * gregory 57 + 7 * gregory 239 - 12 * gregory 682 + 24 * gregory 12943 := by
  have hf57 : (⟨57, 1⟩ : GaussianInt) = ⟨1, -1⟩ * ⟨2, 1⟩ ^ 3 * ⟨3, -2⟩ := by decide
  have hf239 : (⟨239, 1⟩ : GaussianInt) = (-1 : GaussianInt) * ⟨1, -1⟩ * ⟨3, -2⟩ ^ 4 := by
    decide
  have hf682 : (⟨682, -1⟩ : GaussianInt) = ⟨2, -1⟩ ^ 3 * ⟨6, 5⟩ ^ 2 := by decide
  have hf12943 :
      (⟨12943, 1⟩ : GaussianInt) = ⟨1, 1⟩ * ⟨2, -1⟩ ^ 4 * ⟨3, 2⟩ ^ 3 * ⟨6, -5⟩ := by
    decide
  have hc32 : (⟨3, -2⟩ : GaussianInt) * ⟨3, 2⟩ = ((13 : ℕ) : GaussianInt) := by decide
  have hc65 : (⟨6, 5⟩ : GaussianInt) * ⟨6, -5⟩ = ((61 : ℕ) : GaussianInt) := by decide
  let α : Real.Angle := Complex.arg ((⟨3, -2⟩ : GaussianInt) : ℂ)
  let β : Real.Angle := Complex.arg ((⟨6, 5⟩ : GaussianInt) : ℂ)
  have h32_opp : (Complex.arg ((⟨3, 2⟩ : GaussianInt) : ℂ) : Real.Angle) = -α := by
    have hc := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) hc32
    rw [arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_natCast 13, Real.Angle.coe_zero] at hc
    exact eq_neg_of_add_eq_zero_right hc
  have h65_opp : (Complex.arg ((⟨6, -5⟩ : GaussianInt) : ℂ) : Real.Angle) = -β := by
    have hc := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) hc65
    rw [arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_natCast 61, Real.Angle.coe_zero] at hc
    exact eq_neg_of_add_eq_zero_right hc
  have h57 : (gregory 57 : Real.Angle) =
      -(gregory 1 : Real.Angle) + 3 • (gregory 2 : Real.Angle) + α := by
    have h := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) hf57
    rw [arg_gaussianInt_int_add_one (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_pow_coe_angle,
      arg_gaussianInt_int_sub_one (by decide), arg_gaussianInt_int_add_one (by decide),
      Real.Angle.coe_neg] at h
    push_cast at h
    exact h
  have h239 : (gregory 239 : Real.Angle) =
      (Real.pi : Real.Angle) + -(gregory 1 : Real.Angle) + 4 • α := by
    have h := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) hf239
    rw [arg_gaussianInt_int_add_one (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      show (-1 : GaussianInt) = ((-1 : ℤ) : GaussianInt) by rfl,
      arg_gaussianInt_neg_int (-1) (by decide),
      arg_gaussianInt_int_sub_one (by decide), arg_gaussianInt_pow_coe_angle,
      Real.Angle.coe_neg] at h
    push_cast at h
    exact h
  have h682 : (-gregory 682 : Real.Angle) =
      3 • -(gregory 2 : Real.Angle) + 2 • β := by
    have h := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) hf682
    rw [arg_gaussianInt_int_sub_one (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_pow_coe_angle, arg_gaussianInt_pow_coe_angle,
      arg_gaussianInt_int_sub_one (by decide), Real.Angle.coe_neg] at h
    push_cast at h
    exact h
  have h12943 : (gregory 12943 : Real.Angle) =
      (gregory 1 : Real.Angle) + 4 • -(gregory 2 : Real.Angle) + 3 • (-α) + (-β) := by
    have h := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) hf12943
    rw [arg_gaussianInt_int_add_one (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_mul_coe_angle (by decide) (by decide),
      arg_gaussianInt_pow_coe_angle, arg_gaussianInt_pow_coe_angle,
      arg_gaussianInt_int_add_one (by decide), arg_gaussianInt_int_sub_one (by decide),
      Real.Angle.coe_neg, h32_opp, h65_opp] at h
    push_cast at h
    exact h
  have hpi_ang : (Real.pi : Real.Angle) = 4 • (gregory 1 : Real.Angle) := by
    rw [← Real.Angle.natCast_mul_eq_nsmul, Nat.cast_ofNat, gregory_one]
    congr 1
    ring
  have hsum_ang :
      ((44 * gregory 57 + 7 * gregory 239 - 12 * gregory 682 + 24 * gregory 12943 : ℝ) :
          Real.Angle) =
        (gregory 1 : Real.Angle) := by
    have hcoe :
        ((44 * gregory 57 + 7 * gregory 239 - 12 * gregory 682 + 24 * gregory 12943 : ℝ) :
            Real.Angle) =
          44 • (gregory 57 : Real.Angle) + 7 • (gregory 239 : Real.Angle) +
            12 • (-gregory 682 : Real.Angle) + 24 • (gregory 12943 : Real.Angle) := by
      rw [sub_eq_add_neg, show -(12 * gregory 682) = 12 * (-gregory 682) by ring]
      simp only [Real.Angle.coe_add, ← Real.Angle.natCast_mul_eq_nsmul, ← Real.Angle.coe_neg]
      norm_num
    rw [hcoe, h57, h239, h682, h12943, hpi_ang]
    simp only [← natCast_zsmul]
    abel
  have h57_lt := gregory_lt_inv_of_pos (by norm_num : (0 : ℝ) < 57)
  have h239_lt := gregory_lt_inv_of_pos (by norm_num : (0 : ℝ) < 239)
  have h682_lt := gregory_lt_inv_of_pos (by norm_num : (0 : ℝ) < 682)
  have h12943_lt := gregory_lt_inv_of_pos (by norm_num : (0 : ℝ) < 12943)
  have hp57 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 57)
  have hp239 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 239)
  have hp682 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 682)
  have hp12943 := gregory_pos_of_pos (by norm_num : (0 : ℝ) < 12943)
  have h1_eq := gregory_one
  have heq := eq_of_coe_angle_eq_of_abs_sub_lt hsum_ang (by
    rw [abs_lt]
    constructor <;> linarith [Real.pi_gt_three])
  exact heq.symm

/-- The arccotangent function `arccot x := π / 2 - Real.arctan x`, agreeing with `gregory x`
for `0 < x` and equal to `π / 2` at `x = 0`. -/
noncomputable def arccot (x : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan x

/-- Definitional equality for `arccot`. -/
theorem arccot_def : arccot = fun x : ℝ ↦ Real.pi / 2 - Real.arctan x := by
  rfl

/-- Simplification formula for `arccot x`. -/
@[simp, grind =]
theorem arccot_apply (x : ℝ) : arccot x = Real.pi / 2 - Real.arctan x := by
  rfl

/-- `arccot 0 = π / 2`. -/
theorem arccot_zero : arccot 0 = Real.pi / 2 := by
  simp

/-- For `0 < x`, `arccot x` coincides with `gregory x = Real.arctan (1 / x)`. -/
theorem arccot_eq_gregory_of_pos {x : ℝ} (hx : 0 < x) : arccot x = gregory x := by
  rw [arccot_apply, gregory_apply, Real.arctan_inv_of_pos hx]

/-- One step of Lehmer's arccotangent recurrence (L636–640): given `(a, b)`, let `n = a / b`,
returning `(a * n + b, a % b)`. -/
def lehmerStep (ab : ℕ × ℕ) : ℕ × ℕ :=
  (ab.1 * (ab.1 / ab.2) + ab.2, ab.1 % ab.2)

/-- Definitional equality for `lehmerStep`. -/
theorem lehmerStep_def :
    lehmerStep = fun ab : ℕ × ℕ ↦ (ab.1 * (ab.1 / ab.2) + ab.2, ab.1 % ab.2) := by
  rfl

/-- Simplification formula for `lehmerStep (a, b)`. -/
@[simp, grind =]
theorem lehmerStep_apply (a b : ℕ) :
    lehmerStep (a, b) = (a * (a / b) + b, a % b) := by
  rfl

/-- Each Lehmer step strictly decreases the second coordinate whenever `0 < b`. -/
theorem lehmerStep_snd_lt {a b : ℕ} (hb : 0 < b) : (lehmerStep (a, b)).2 < b := by
  rw [lehmerStep_apply]
  exact Nat.mod_lt a hb

/-- When `0 < b ≤ a`, the next Lehmer pair `(a', b')` satisfies `b' < a'`. -/
theorem lehmerStep_lt_fst {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (lehmerStep (a, b)).2 < (lehmerStep (a, b)).1 := by
  rw [lehmerStep_apply]
  have hmod : a % b < b := Nat.mod_lt a hb
  have hq : 1 ≤ a / b := Nat.div_pos hba hb
  have ha : a ≤ a * (a / b) := Nat.le_mul_of_pos_right a hq
  omega

/-- Gaussian integer identity underlying Lehmer's recurrence:
`(a + bi)(n - i) = a' - b'i` where `n = a / b` and `(a', b') = lehmerStep (a, b)`. -/
theorem lehmer_step_gaussian (a b : ℕ) :
    (⟨a, b⟩ : GaussianInt) * ⟨((a / b : ℕ) : ℤ), -1⟩ =
      ⟨(lehmerStep (a, b)).1, -(lehmerStep (a, b)).2⟩ := by
  rw [lehmerStep_apply]
  ext
  · simp only [Zsqrtd.re_mul, Nat.cast_add, Nat.cast_mul]
    ring
  · simp only [Zsqrtd.im_mul]
    have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hdiv_z : (b : ℤ) * ((a / b : ℕ) : ℤ) + ((a % b : ℕ) : ℤ) = (a : ℤ) := by
      rw [← Int.natCast_mul, ← Int.natCast_add, hdiv]
    linarith

/-- Single-step identity for Lehmer's recurrence when `b ∣ a` (`0 < b`):
`arccot (a / b) = arccot (a / b (nat div))` (exact termination, with no `/ 0`). -/
theorem arccot_lehmer_step_of_dvd {a b : ℕ} (hb : 0 < b) (hdvd : b ∣ a) :
    arccot ((a : ℝ) / b) = arccot ((a / b : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [mul_comm b k, Nat.mul_div_cancel _ hb]
  push_cast
  rw [mul_div_cancel_right₀ _ hb0]

private theorem gregory_lehmer_step_of_le_aux {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    gregory ((a : ℝ) / b) =
      gregory ((a / b : ℕ) : ℝ) -
        gregory (((lehmerStep (a, b)).1 : ℝ) / (lehmerStep (a, b)).2) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hb hba
  have hq_pos : 0 < a / b := Nat.div_pos hba hb
  have ha'_pos : 0 < (lehmerStep (a, b)).1 := by
    rw [lehmerStep_apply]
    exact lt_of_lt_of_le hb (Nat.le_add_left _ _)
  have hmul := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle))
    (lehmer_step_gaussian a b)
  have hz1 : (⟨a, b⟩ : GaussianInt) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.re h
    simp only [Zsqrtd.re_zero] at this
    omega
  have hz2 : (⟨((a / b : ℕ) : ℤ), -1⟩ : GaussianInt) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.im h
    simp only [Zsqrtd.im_zero] at this
    omega
  have hL1 : Complex.arg ((⟨a, b⟩ : GaussianInt) : ℂ) = gregory ((a : ℝ) / b) := by
    rw [arg_gaussianInt_of_re_pos (by exact_mod_cast ha_pos), gregory_div]
    simp
  have hL2 :
      Complex.arg ((⟨((a / b : ℕ) : ℤ), -1⟩ : GaussianInt) : ℂ) = -gregory ((a / b : ℕ) : ℝ) :=
    arg_gaussianInt_nat_sub_one hq_pos
  have hR :
      Complex.arg ((⟨(lehmerStep (a, b)).1, -(lehmerStep (a, b)).2⟩ : GaussianInt) : ℂ) =
        -gregory (((lehmerStep (a, b)).1 : ℝ) / (lehmerStep (a, b)).2) := by
    rw [arg_gaussianInt_of_re_pos (by exact_mod_cast ha'_pos), gregory_div, Int.cast_neg,
      Int.cast_natCast, Int.cast_natCast, neg_div, Real.arctan_neg]
  rw [arg_gaussianInt_mul_coe_angle hz1 hz2, hL1, hL2, hR, ← Real.Angle.coe_add] at hmul
  have hab_ge : (1 : ℝ) ≤ (a : ℝ) / b := by
    rw [one_le_div (Nat.cast_pos.mpr hb)]
    exact_mod_cast hba
  have hq_ge : (1 : ℝ) ≤ ((a / b : ℕ) : ℝ) := by
    exact_mod_cast hq_pos
  have h_ab_le := gregory_le_pi_div_four hab_ge
  have h_q_le := gregory_le_pi_div_four hq_ge
  have h_ab_pos := gregory_pos_of_pos (div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hb))
  have h_q_pos := gregory_pos_of_pos (Nat.cast_pos.mpr hq_pos)
  have h_next_nonneg :
      0 ≤ gregory (((lehmerStep (a, b)).1 : ℝ) / (lehmerStep (a, b)).2) :=
    gregory_nonneg_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have h_next_lt := gregory_lt_pi_div_two (((lehmerStep (a, b)).1 : ℝ) / (lehmerStep (a, b)).2)
  have heq := eq_of_coe_angle_eq_of_abs_sub_lt hmul (by
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos])
  linarith

/-- Single-step identity for Lehmer's recurrence when `¬ b ∣ a` (`0 < b`): for all `a : ℕ`
(including `0 < a < b` where `a / b = 0`),
`arccot (a / b) = arccot (a / b (nat)) - arccot (a' / b')`
with `(a', b') = lehmerStep (a, b)` and `0 < b'`. -/
theorem arccot_lehmer_step_of_not_dvd {a b : ℕ} (hb : 0 < b) (hndvd : ¬ b ∣ a) :
    arccot ((a : ℝ) / b) =
      arccot ((a / b : ℕ) : ℝ) -
        arccot (((lehmerStep (a, b)).1 : ℝ) / (lehmerStep (a, b)).2) := by
  have hmod_ne : a % b ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hmod_pos : 0 < a % b := Nat.pos_of_ne_zero hmod_ne
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    exact hndvd (dvd_zero b)
  rcases lt_or_ge a b with hab | hba
  · have hq0 : a / b = 0 := Nat.div_eq_of_lt hab
    have hmod_eq : a % b = a := Nat.mod_eq_of_lt hab
    have hstep1 : (lehmerStep (a, b)).1 = b := by
      rw [lehmerStep_apply, hq0, mul_zero, zero_add]
    have hstep2 : (lehmerStep (a, b)).2 = a := by
      rw [lehmerStep_apply, hmod_eq]
    have hab_pos : (0 : ℝ) < (a : ℝ) / b :=
      div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hb)
    rw [hq0, Nat.cast_zero, arccot_zero, hstep1, hstep2]
    simp only [arccot_apply, sub_sub_cancel]
    rw [← inv_div (a : ℝ) (b : ℝ), Real.arctan_inv_of_pos hab_pos]
  · have ha'_pos : 0 < (lehmerStep (a, b)).1 := by
      rw [lehmerStep_apply]
      exact lt_of_lt_of_le hb (Nat.le_add_left _ _)
    have hb'_pos : 0 < (lehmerStep (a, b)).2 := by
      rw [lehmerStep_apply]
      exact hmod_pos
    have hq_pos : 0 < a / b := Nat.div_pos hba hb
    rw [arccot_eq_gregory_of_pos (div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hb)),
      arccot_eq_gregory_of_pos (Nat.cast_pos.mpr hq_pos),
      arccot_eq_gregory_of_pos
        (div_pos (Nat.cast_pos.mpr ha'_pos) (Nat.cast_pos.mpr hb'_pos))]
    exact gregory_lehmer_step_of_le_aux hb hba

/-- Single-step identity for Lehmer's recurrence in terms of `gregory` when `b ∣ a` and
`0 < b ≤ a` (exact termination, with no `/ 0`). -/
theorem gregory_lehmer_step_of_dvd {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (hdvd : b ∣ a) :
    gregory ((a : ℝ) / b) = gregory ((a / b : ℕ) : ℝ) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hb hba
  have hq_pos : 0 < a / b := Nat.div_pos hba hb
  rw [← arccot_eq_gregory_of_pos (div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hb)),
    ← arccot_eq_gregory_of_pos (Nat.cast_pos.mpr hq_pos)]
  exact arccot_lehmer_step_of_dvd hb hdvd

/-- Guarded single-step identity for Lehmer's recurrence in terms of `gregory`: when `0 < b ≤ a`
and `¬ b ∣ a`, `0 < (lehmerStep (a, b)).2` and
`t_{a / b} = t_{a / b (nat div)} - t_{a' / b'}` where `(a', b') = lehmerStep (a, b)`. -/
theorem gregory_lehmer_step {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (hndvd : ¬ b ∣ a) :
    gregory ((a : ℝ) / b) =
      gregory ((a / b : ℕ) : ℝ) -
        gregory (((lehmerStep (a, b)).1 : ℝ) / (lehmerStep (a, b)).2) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hb hba
  have hq_pos : 0 < a / b := Nat.div_pos hba hb
  have ha'_pos : 0 < (lehmerStep (a, b)).1 := by
    rw [lehmerStep_apply]
    exact lt_of_lt_of_le hb (Nat.le_add_left _ _)
  have hb'_pos : 0 < (lehmerStep (a, b)).2 := by
    rw [lehmerStep_apply]
    exact Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  rw [← arccot_eq_gregory_of_pos (div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hb)),
    ← arccot_eq_gregory_of_pos (Nat.cast_pos.mpr hq_pos),
    ← arccot_eq_gregory_of_pos (div_pos (Nat.cast_pos.mpr ha'_pos) (Nat.cast_pos.mpr hb'_pos))]
  exact arccot_lehmer_step_of_not_dvd hb hndvd

/-- Sequence of pairs `(a_j, b_j)` generated by Lehmer's arccotangent recurrence starting from
`(a, b)`: `(a_0, b_0) = (a, b)` and `(a_{j+1}, b_{j+1}) = lehmerStep (a_j, b_j)`. -/
def lehmerSeq (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, b)
  | j + 1 => lehmerStep (lehmerSeq a b j)

/-- Base case of `lehmerSeq`. -/
@[simp, grind =]
theorem lehmerSeq_zero (a b : ℕ) : lehmerSeq a b 0 = (a, b) := by
  rfl

/-- Successor step of `lehmerSeq`. -/
@[simp, grind =]
theorem lehmerSeq_succ (a b j : ℕ) :
    lehmerSeq a b (j + 1) = lehmerStep (lehmerSeq a b j) := by
  rfl

private lemma lehmerSeq_step_shift (a b k : ℕ) :
    lehmerSeq (lehmerStep (a, b)).1 (lehmerStep (a, b)).2 k = lehmerSeq a b (k + 1) := by
  induction k with
  | zero => rfl
  | succ m ih => rw [lehmerSeq_succ, lehmerSeq_succ, ih]

/-- At every index `j`, `lehmerSeq a b` satisfies Lehmer's recurrence relations
`a_j = n_j * b_j + b_{j+1}` and `a_{j+1} = a_j * n_j + b_j` where `n_j = a_j / b_j`. -/
theorem lehmerSeq_recurrence (a b j : ℕ) :
    (lehmerSeq a b j).1 =
        ((lehmerSeq a b j).1 / (lehmerSeq a b j).2) * (lehmerSeq a b j).2 +
          (lehmerSeq a b (j + 1)).2 ∧
      (lehmerSeq a b (j + 1)).1 =
        (lehmerSeq a b j).1 * ((lehmerSeq a b j).1 / (lehmerSeq a b j).2) +
          (lehmerSeq a b j).2 := by
  rw [lehmerSeq_succ, lehmerStep_apply]
  have hdiv := Nat.div_add_mod (lehmerSeq a b j).1 (lehmerSeq a b j).2
  rw [mul_comm] at hdiv
  exact ⟨hdiv.symm, rfl⟩

/-- Terminating list of Lehmer integer quotients `[n_0, n_1, ..., n_{m-1}]` generated from
`(a, b)`, halting when the remainder reaches `0`. -/
def lehmerQuots (a b : ℕ) : List ℕ :=
  if b = 0 then []
  else (a / b) :: lehmerQuots (lehmerStep (a, b)).1 (lehmerStep (a, b)).2
termination_by b
decreasing_by
  exact lehmerStep_snd_lt (Nat.pos_of_ne_zero (by assumption))

/-- Base case of `lehmerQuots` at `b = 0`. -/
@[simp, grind =]
theorem lehmerQuots_zero (a : ℕ) : lehmerQuots a 0 = [] := by
  rw [lehmerQuots]
  simp

/-- Recursive expansion of `lehmerQuots` when `0 < b`. -/
theorem lehmerQuots_of_pos {a b : ℕ} (hb : 0 < b) :
    lehmerQuots a b =
      (a / b) :: lehmerQuots (lehmerStep (a, b)).1 (lehmerStep (a, b)).2 := by
  rw [lehmerQuots]
  simp [hb.ne']

/-- Every entry `(lehmerQuots a b)[j]` has positive denominator `(lehmerSeq a b j).2` and equals
the Euclidean quotient `(lehmerSeq a b j).1 / (lehmerSeq a b j).2`. -/
theorem lehmerQuots_getElem (a b : ℕ) {j : ℕ} (hj : j < (lehmerQuots a b).length) :
    0 < (lehmerSeq a b j).2 ∧
      (lehmerQuots a b)[j] = (lehmerSeq a b j).1 / (lehmerSeq a b j).2 := by
  induction b using Nat.strong_induction_on generalizing a j with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp at hj
    · have hqs := lehmerQuots_of_pos hb (a := a)
      simp_rw [hqs] at hj ⊢
      cases j with
      | zero =>
        simpa using hb
      | succ k =>
        have hk : k < (lehmerQuots (lehmerStep (a, b)).1 (lehmerStep (a, b)).2).length := by
          simpa using hj
        rw [List.getElem_cons_succ, ← lehmerSeq_step_shift a b k]
        exact ih _ (lehmerStep_snd_lt hb) (lehmerStep (a, b)).1 hk

/-- When `0 < b ≤ a`, every Lehmer quotient in `lehmerQuots a b` is positive. -/
theorem lehmerQuots_pos_of_le {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) {j : ℕ}
    (hj : j < (lehmerQuots a b).length) : 0 < (lehmerQuots a b)[j] := by
  induction b using Nat.strong_induction_on generalizing a j with
  | ind b ih =>
    have hqs := lehmerQuots_of_pos hb (a := a)
    simp_rw [hqs] at hj ⊢
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact Nat.div_pos hba hb
    | succ k =>
      have hk : k < (lehmerQuots (lehmerStep (a, b)).1 (lehmerStep (a, b)).2).length := by
        simpa using hj
      have hb'0 : (lehmerStep (a, b)).2 ≠ 0 := by
        intro hz
        have hnil : lehmerQuots (lehmerStep (a, b)).1 (lehmerStep (a, b)).2 = [] := by
          rw [hz, lehmerQuots_zero]
        rw [hnil, List.length_nil] at hk
        omega
      have hb'_pos : 0 < (lehmerStep (a, b)).2 := Nat.pos_of_ne_zero hb'0
      have hba' : (lehmerStep (a, b)).2 ≤ (lehmerStep (a, b)).1 :=
        (lehmerStep_lt_fst hb hba).le
      rw [List.getElem_cons_succ]
      exact ih _ (lehmerStep_snd_lt hb) hb'_pos hba' hk

private lemma alternating_fun_sum_cons (f : ℝ → ℝ) (l : List ℕ) (x : ℕ) (xs : List ℕ)
    (hl : l = x :: xs) :
    (∑ j : Fin l.length, (-1 : ℝ) ^ (j : ℕ) * f ((l[j] : ℕ) : ℝ)) =
      f (x : ℝ) -
        ∑ j : Fin xs.length, (-1 : ℝ) ^ (j : ℕ) * f ((xs[j] : ℕ) : ℝ) := by
  subst hl
  change (∑ j : Fin (xs.length + 1),
      (-1 : ℝ) ^ (j : ℕ) * f (((x :: xs)[(j : ℕ)] : ℕ) : ℝ)) =
    f (x : ℝ) -
      ∑ j : Fin xs.length, (-1 : ℝ) ^ (j : ℕ) * f ((xs[(j : ℕ)] : ℕ) : ℝ)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, Fin.val_succ, pow_succ,
    mul_neg_one, neg_mul, List.getElem_cons_succ, Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg]

/-- **Unconditional Lehmer alternating arccotangent expansion** (L632–640): for every `a : ℕ`
and `0 < b` (including `0 ≤ a < b`),
`arccot (a / b) = ∑ j : Fin m, (-1) ^ j * arccot (n_j)`. -/
theorem arccot_eq_alternating_sum_lehmer (a : ℕ) {b : ℕ} (hb : 0 < b) :
    arccot ((a : ℝ) / b) =
      ∑ j : Fin (lehmerQuots a b).length,
        (-1 : ℝ) ^ (j : ℕ) * arccot (((lehmerQuots a b)[j] : ℕ) : ℝ) := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    let a' := (lehmerStep (a, b)).1
    let b' := (lehmerStep (a, b)).2
    have hqs : lehmerQuots a b = (a / b) :: lehmerQuots a' b' := lehmerQuots_of_pos hb
    have hsplit := alternating_fun_sum_cons arccot (lehmerQuots a b) (a / b) (lehmerQuots a' b') hqs
    rw [hsplit]
    by_cases hdvd : b ∣ a
    · have hb'0 : b' = 0 := by
        dsimp only [b', lehmerStep_apply]
        exact Nat.mod_eq_zero_of_dvd hdvd
      have hsum0 :
          (∑ j : Fin (lehmerQuots a' b').length,
              (-1 : ℝ) ^ (j : ℕ) * arccot (((lehmerQuots a' b')[j] : ℕ) : ℝ)) = 0 := by
        simp [hb'0]
      rw [hsum0, sub_zero]
      exact arccot_lehmer_step_of_dvd hb hdvd
    · have hb'pos : 0 < b' := by
        dsimp only [b', lehmerStep_apply]
        exact Nat.pos_of_ne_zero fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
      have hih := ih b' (lehmerStep_snd_lt hb) a' hb'pos
      rw [← hih]
      exact arccot_lehmer_step_of_not_dvd hb hdvd

/-- **Lehmer's alternating arccotangent expansion for `gregory`** (L632–640): for `0 < b ≤ a`,
`t_{a / b} = ∑ j : Fin m, (-1) ^ j * t_{n_j}` where `[n_0, ..., n_{m-1}] = lehmerQuots a b`. -/
theorem gregory_eq_alternating_sum_lehmer {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    gregory ((a : ℝ) / b) =
      ∑ j : Fin (lehmerQuots a b).length,
        (-1 : ℝ) ^ (j : ℕ) * gregory (((lehmerQuots a b)[j] : ℕ) : ℝ) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hb hba
  rw [← arccot_eq_gregory_of_pos (div_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hb)),
    arccot_eq_alternating_sum_lehmer a hb]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_pos : 0 < ((lehmerQuots a b)[j] : ℝ) :=
    Nat.cast_pos.mpr (lehmerQuots_pos_of_le hb hba j.isLt)
  rw [arccot_eq_gregory_of_pos hj_pos]

/-- Witness explaining the `b ≤ a` guard for `gregory`: for `0 < a < b`, `arccot (a / b)` satisfies
`arccot 0 - arccot (b / a) = π / 2 - gregory (b / a)`, whereas totalized `gregory 0 = 0 ≠ π / 2`;
for instance at `a = 2, b = 3`, `lehmerQuots 2 3 = [0, 1, 5]` matches `arccot` but not `gregory`. -/
theorem lehmer_lt_one_erratum :
    arccot 0 = Real.pi / 2 ∧ gregory 0 = 0 ∧ arccot 0 ≠ gregory 0 ∧
      lehmerQuots 2 3 = [0, 1, 5] ∧
      arccot ((2 : ℝ) / 3) = arccot 0 - arccot 1 + arccot 5 ∧
      gregory ((2 : ℝ) / 3) ≠ gregory 0 - gregory 1 + gregory 5 := by
  have hpi : Real.pi / 2 ≠ 0 := by positivity [Real.pi_pos]
  have hq : lehmerQuots 2 3 = [0, 1, 5] := by
    rw [lehmerQuots_of_pos (by decide), lehmerStep_apply]
    norm_num
    rw [lehmerQuots_of_pos (by decide), lehmerStep_apply]
    norm_num
    rw [lehmerQuots_of_pos (by decide), lehmerStep_apply]
    norm_num
  have harc := arccot_eq_alternating_sum_lehmer 2 (by decide : 0 < 3)
  rw [alternating_fun_sum_cons arccot (lehmerQuots 2 3) 0 [1, 5] hq,
    alternating_fun_sum_cons arccot [1, 5] 1 [5] rfl,
    alternating_fun_sum_cons arccot [5] 5 [] rfl] at harc
  have harc_eq : arccot ((2 : ℝ) / 3) = arccot 0 - arccot 1 + arccot 5 := by
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, List.length_nil,
      Fin.sum_univ_zero, sub_zero] at harc
    linarith
  have hne : gregory ((2 : ℝ) / 3) ≠ gregory 0 - gregory 1 + gregory 5 := by
    rw [← arccot_eq_gregory_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
      ← arccot_eq_gregory_of_pos (by norm_num : (0 : ℝ) < 1),
      ← arccot_eq_gregory_of_pos (by norm_num : (0 : ℝ) < 5),
      gregory_zero, harc_eq, arccot_zero]
    intro h
    linarith [Real.pi_pos]
  exact ⟨arccot_zero, gregory_zero, by simp [hpi], hq, harc_eq, hne⟩

end IdentitiesAndLehmer

end Papers.arxiv_2511_03030
