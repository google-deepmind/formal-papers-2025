module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ziwei, Zheng Zhiyong, "The second
   moment of Ramanujan sums", arXiv:2506.18395v3, https://arxiv.org/abs/2506.18395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.BellSeriesIdentities
public import PaperLib.NumberTheory.LSeries.Ramanujan

import PaperLib.NumberTheory.LSeries.AnalyticIdentities
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Ramanujan Sums, Second Moments, and the Complex-Exponent Four-Zeta Identity

This module formalizes the foundational arithmetic definitions and Dirichlet-series identities used
in Hong and Zheng's paper *The second moment of Ramanujan sums* (`arXiv:2506.18395v3`):

1. **Ramanujan sums and second moments**: defines the zero-extended Ramanujan sum
   `ramanujanSum q n`, the unsmoothed second moment `unsmoothedSecondMoment x y`, and the smoothed
   second moment `smoothedSecondMoment W x y`, proves their characterizations via coprime residues,
   integer divisor sums, finite cutoff truncation, and the divisor-sum bound
   `‖ramanujanSum q n‖ ≤ σ₁(n)`.
2. **Modulus-variable Ramanujan Dirichlet series**: proves `HasSum` and `tsum` forms of
   Ramanujan's identity $\sum_{q=1}^\infty c_q(n) q^{-s} = \sigma_{1 - s}(n) / \zeta(s)$ for
   $\mathrm{Re}(s) > 1$ and $n \ge 1$, together with the divisor-count bound
   `‖complexSigma a n‖ ≤ d(n)` for $\mathrm{Re}(a) \le 0$.
3. **Complex-exponent Ramanujan four-zeta identity**: defines the complex-exponent power arithmetic
   function `powC w`, establishes its Bell series and global Dirichlet convolution factorization for
   $\sigma_a \cdot \sigma_b$, deduces the four-zeta identity
   $L(\sigma_a \cdot \sigma_b, s) =
     \zeta(s)\zeta(s - a)\zeta(s - b)\zeta(s - a - b) / \zeta(2s - a - b)$,
   and specializes to $a = 1 - s_1$, $b = 1 - s_2$, $s = s_3$.

## Main declarations

- `Papers.arxiv_2506_18395.ramanujanSum`,
  `Papers.arxiv_2506_18395.ramanujanSum_eq_sum_coprime`,
  `Papers.arxiv_2506_18395.ramanujanSum_eq_intRamanujanSum`,
  `Papers.arxiv_2506_18395.norm_ramanujanSum_le_sigma_one`: Ramanujan sums and divisor bound.
- `Papers.arxiv_2506_18395.unsmoothedSecondMoment`,
  `Papers.arxiv_2506_18395.unsmoothedSecondMoment_cast_eq`,
  `Papers.arxiv_2506_18395.smoothedSecondMoment`,
  `Papers.arxiv_2506_18395.smoothedSecondMoment_eq_finset_sum`: second moments and truncation.
- `Papers.arxiv_2506_18395.norm_complexSigma_le_divisor_count`,
  `Papers.arxiv_2506_18395.hasSum_ramanujanSum_div_cpow`,
  `Papers.arxiv_2506_18395.tsum_ramanujanSum_div_cpow`: modulus-variable Ramanujan series.
- `Papers.arxiv_2506_18395.powC`, `Papers.arxiv_2506_18395.isMultiplicative_powC`,
  `Papers.arxiv_2506_18395.LSeriesSummable_powC_iff`, `Papers.arxiv_2506_18395.LSeries_powC`,
  `Papers.arxiv_2506_18395.pmul_complexSigma_mul_sqStretch_powC`,
  `Papers.arxiv_2506_18395.pmul_complexSigma_eq`,
  `Papers.arxiv_2506_18395.LSeriesSummable_pmul_complexSigma`,
  `Papers.arxiv_2506_18395.LSeries_pmul_complexSigma`,
  `Papers.arxiv_2506_18395.tsum_complexSigma_mul_div_cpow`: complex-exponent four-zeta
  identity.

## Source correspondence

- `main.tex` (`arXiv:2506.18395v3`):
  - Section 1, eq. (1.1): `ramanujanSum`, `ramanujanSum_eq_sum_coprime`,
    `ramanujanSum_eq_intRamanujanSum`, `norm_ramanujanSum_le_sigma_one`.
  - Section 1, eq. (1.2): `unsmoothedSecondMoment`, `unsmoothedSecondMoment_cast_eq`.
  - Section 1, eq. (1.4): `smoothedSecondMoment`, `smoothedSecondMoment_eq_finset_sum`.
  - Section 2.2 (`Ramanujan's identity`), citing `[TH]` eq. (3.1):
    `hasSum_ramanujanSum_div_cpow`, `tsum_ramanujanSum_div_cpow`,
    `norm_complexSigma_le_divisor_count`.
  - Section 2.2 (`Ramanujan's identity`), citing `[TH]` eq. (3.6):
    `powC`, `pmul_complexSigma_mul_sqStretch_powC`, `pmul_complexSigma_eq`,
    `LSeriesSummable_pmul_complexSigma`, `LSeries_pmul_complexSigma`,
    `summable_complexSigma_mul_div_cpow`, `hasSum_complexSigma_mul_div_cpow`,
    `tsum_complexSigma_mul_div_cpow`.
-/

public section

namespace Papers.arxiv_2506_18395

open Filter Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma
open scoped LSeries.notation

/-! ### Ramanujan sums and second moments -/

section RamanujanAndMoments

/-- Ramanujan's trigonometric sum $c_q(n)$ for natural numbers $q, n \in \mathbb{N}$, extended by
$0$ at modulus $q = 0$. -/
@[expose] noncomputable def ramanujanSum (q n : ℕ) : ℂ :=
  if h : q = 0 then 0 else @ZMod.ramanujanSum q ⟨h⟩ (n : ZMod q)

/-- Definitional unfolding of `ramanujanSum`. -/
theorem ramanujanSum_def (q n : ℕ) :
    ramanujanSum q n = if h : q = 0 then 0 else @ZMod.ramanujanSum q ⟨h⟩ (n : ZMod q) :=
  rfl

/-- At modulus `0`, `ramanujanSum 0 n` vanishes for every `n : ℕ`. -/
@[simp, grind =]
theorem ramanujanSum_zero_left (n : ℕ) : ramanujanSum 0 n = 0 := by
  simp [ramanujanSum_def]

/-- For a nonzero modulus `q`, `ramanujanSum q n` coincides with `ZMod.ramanujanSum q (n : ZMod q)`.
-/
theorem ramanujanSum_of_ne_zero {q : ℕ} [NeZero q] (n : ℕ) :
    ramanujanSum q n = ZMod.ramanujanSum q (n : ZMod q) := by
  rw [ramanujanSum_def, dite_eq_right (NeZero.ne q)]

/-- Expansion of `ramanujanSum q n` (`q ≠ 0`) as a sum of `ZMod.stdAddChar` over residues coprime
to `q`. -/
theorem ramanujanSum_eq_sum_coprime_stdAddChar {q : ℕ} [NeZero q] (n : ℕ) :
    ramanujanSum q n =
      ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) := by
  rw [ramanujanSum_of_ne_zero, ZMod.ramanujanSum_eq_sum_coprime]

/-- Trigonometric expansion of `ramanujanSum q n` over coprime residues modulo `q`:
$c_q(n) = \sum_{\substack{0 \le a < q \\ \gcd(a, q) = 1}} \exp(2 \pi i n a / q)$. -/
theorem ramanujanSum_eq_sum_coprime (q n : ℕ) :
    ramanujanSum q n =
      ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (a : ℂ)) / (q : ℂ)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have : NeZero q := ⟨hq⟩
    rw [ramanujanSum_eq_sum_coprime_stdAddChar]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcast : (n : ZMod q) * (a : ZMod q) = (((n * a : ℕ) : ℤ) : ZMod q) := by
      push_cast; rfl
    rw [hcast, ZMod.stdAddChar_coe]
    push_cast
    ring_nf

/-- Kluyver–Ramanujan integer identification: `ramanujanSum q n` equals the cast of
`ZMod.intRamanujanSum q n` to `ℂ` for all `q, n : ℕ`. -/
theorem ramanujanSum_eq_intRamanujanSum (q n : ℕ) :
    ramanujanSum q n = (ZMod.intRamanujanSum q n : ℂ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have : NeZero q := ⟨hq⟩
    rw [ramanujanSum_of_ne_zero, ZMod.ramanujanSum_natCast_eq_intRamanujanSum]

/-- `ramanujanSum q n` is real-valued for all `q, n : ℕ`. -/
@[simp]
theorem ramanujanSum_im_eq_zero (q n : ℕ) : (ramanujanSum q n).im = 0 := by
  rw [ramanujanSum_eq_intRamanujanSum, Complex.intCast_im]

/-- `ramanujanSum q n` equals the cast of its real part to `ℂ`. -/
theorem ofReal_ramanujanSum_re (q n : ℕ) :
    ((ramanujanSum q n).re : ℂ) = ramanujanSum q n :=
  Complex.ext rfl (by simp)

/-- Divisor-sum upper bound on Ramanujan sums: for `1 ≤ n` and any `q : ℕ`,
$\lVert c_q(n) \rVert \le \sum_{d \mid n} d$. -/
theorem norm_ramanujanSum_le_sigma_one (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖ramanujanSum q n‖ ≤ ∑ d ∈ n.divisors, (d : ℝ) := by
  rw [ramanujanSum_eq_intRamanujanSum, ZMod.intRamanujanSum_def, Complex.norm_intCast,
    Int.cast_sum]
  push_cast
  calc
    |∑ d ∈ (Int.gcd (n : ℤ) q).divisors, (d : ℝ) * (μ (q / d) : ℝ)|
      ≤ ∑ d ∈ (Int.gcd (n : ℤ) q).divisors, |(d : ℝ) * (μ (q / d) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Int.gcd (n : ℤ) q).divisors, (d : ℝ) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
        have hmu : |(μ (q / d) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        exact mul_le_of_le_one_right (Nat.cast_nonneg d) hmu
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
        rw [Int.gcd_natCast_natCast]
        exact Nat.divisors_subset_of_dvd (by omega) (Nat.gcd_dvd_left n q)

/-- The unsmoothed second moment of averages of Ramanujan sums:
$C_2(x, y) = \sum_{1 \le n \le y} \left(\sum_{1 \le q \le x} c_q(n)\right)^2$. -/
@[expose] noncomputable def unsmoothedSecondMoment (x y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (∑ q ∈ Finset.Icc 1 ⌊x⌋₊, (ZMod.intRamanujanSum q n : ℝ)) ^ 2

/-- Definitional unfolding of `unsmoothedSecondMoment`. -/
theorem unsmoothedSecondMoment_def (x y : ℝ) :
    unsmoothedSecondMoment x y =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (∑ q ∈ Finset.Icc 1 ⌊x⌋₊, (ZMod.intRamanujanSum q n : ℝ)) ^ 2 :=
  rfl

/-- `unsmoothedSecondMoment x y` is always nonnegative. -/
theorem unsmoothedSecondMoment_nonneg (x y : ℝ) : 0 ≤ unsmoothedSecondMoment x y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Complex-cast expression for `unsmoothedSecondMoment x y` in terms of `ramanujanSum`. -/
theorem unsmoothedSecondMoment_cast_eq (x y : ℝ) :
    (unsmoothedSecondMoment x y : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (∑ q ∈ Finset.Icc 1 ⌊x⌋₊, ramanujanSum q n) ^ 2 := by
  rw [unsmoothedSecondMoment_def]
  push_cast
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (ramanujanSum_eq_intRamanujanSum q n).symm

/-- The smoothed second moment of averages of Ramanujan sums with weight $W$:
$C(x, y; W) = \sum_{n \ge 1} \left(\sum_{q \ge 1} c_q(n)\,W(q/x)\right)^2 W(n/y)$. -/
@[expose] noncomputable def smoothedSecondMoment (W : ℝ → ℝ) (x y : ℝ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else
    (∑' q : ℕ, ramanujanSum q n * (W (q / x) : ℂ)) ^ 2 * (W (n / y) : ℂ)

/-- Definitional unfolding of `smoothedSecondMoment`. -/
theorem smoothedSecondMoment_def (W : ℝ → ℝ) (x y : ℝ) :
    smoothedSecondMoment W x y =
      ∑' n : ℕ, if n = 0 then 0 else
        (∑' q : ℕ, ramanujanSum q n * (W (q / x) : ℂ)) ^ 2 * (W (n / y) : ℂ) :=
  rfl

/-- When $W(t) = 0$ for $t > B$ and $x, y > 0$, both infinite sums in
`smoothedSecondMoment W x y` collapse to finite sums over $1 \le q \le B x$ and $1 \le n \le B y$.
-/
theorem smoothedSecondMoment_eq_finset_sum_of_vanish {W : ℝ → ℝ} {B x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hWB : ∀ t, B < t → W t = 0) :
    smoothedSecondMoment W x y =
      ∑ n ∈ Finset.Icc 1 ⌊B * y⌋₊,
        (∑ q ∈ Finset.Icc 1 ⌊B * x⌋₊, ramanujanSum q n * (W (q / x) : ℂ)) ^ 2 *
          (W (n / y) : ℂ) := by
  have hvanish :
      ∀ {z : ℝ} {k : ℕ}, 0 < z → k ≠ 0 → k ∉ Finset.Icc 1 ⌊B * z⌋₊ → W (k / z) = 0 := by
    intro z k hz hk0 hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hklt | hkB
    · omega
    · exact hWB _ ((lt_div_iff₀ hz).mpr (Nat.lt_of_floor_lt hkB))
  have hinner (n : ℕ) :
      (∑' q : ℕ, ramanujanSum q n * (W (q / x) : ℂ)) =
        ∑ q ∈ Finset.Icc 1 ⌊B * x⌋₊, ramanujanSum q n * (W (q / x) : ℂ) :=
    tsum_eq_sum fun q hq ↦ by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      · simp [hvanish hx hq0 hq]
  rw [smoothedSecondMoment_def]
  simp_rw [hinner]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊B * y⌋₊)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [hn0]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [hn0, hvanish hy hn0 hn]

/-- When $W$ is supported in $(0, B]$ and $x, y > 0$, both infinite sums in
`smoothedSecondMoment W x y` collapse to finite sums over $1 \le q \le B x$ and $1 \le n \le B y$.
-/
theorem smoothedSecondMoment_eq_finset_sum {W : ℝ → ℝ} {B x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hW : Function.support W ⊆ Set.Ioc 0 B) :
    smoothedSecondMoment W x y =
      ∑ n ∈ Finset.Icc 1 ⌊B * y⌋₊,
        (∑ q ∈ Finset.Icc 1 ⌊B * x⌋₊, ramanujanSum q n * (W (q / x) : ℂ)) ^ 2 *
          (W (n / y) : ℂ) :=
  smoothedSecondMoment_eq_finset_sum_of_vanish hx hy
    fun _ ht ↦ Function.notMem_support.mp fun h ↦ not_le_of_gt ht (hW h).2

/-- Sanity check: choosing the sharp cutoff weight `Set.indicator (Set.Ioc 0 1) 1` reduces
`smoothedSecondMoment` to `(unsmoothedSecondMoment x y : ℂ)` for `0 < x, 0 < y`. -/
theorem smoothedSecondMoment_indicator_Ioc_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    smoothedSecondMoment (Set.indicator (Set.Ioc 0 1) fun _ ↦ 1) x y =
      (unsmoothedSecondMoment x y : ℂ) := by
  have hsupp : Function.support (Set.indicator (Set.Ioc 0 (1 : ℝ)) fun _ ↦ (1 : ℝ)) ⊆
      Set.Ioc 0 1 := fun t ht ↦ by
    by_contra hnot
    exact ht (Set.indicator_of_notMem hnot _)
  rw [smoothedSecondMoment_eq_finset_sum hx hy hsupp, unsmoothedSecondMoment_cast_eq,
    one_mul, one_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
  have hn_le : (n : ℝ) ≤ y := ((Finset.mem_Icc.mp hn).2 |> fun h ↦
    (Nat.cast_le (α := ℝ)).mpr h |>.trans (Nat.floor_le hy.le))
  have hn_mem : (n : ℝ) / y ∈ Set.Ioc 0 1 :=
    ⟨div_pos (Nat.cast_pos.mpr hn_pos) hy, (div_le_one hy).mpr hn_le⟩
  rw [Set.indicator_of_mem hn_mem, Complex.ofReal_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq_pos : 0 < q := (Finset.mem_Icc.mp hq).1
  have hq_le : (q : ℝ) ≤ x := ((Finset.mem_Icc.mp hq).2 |> fun h ↦
    (Nat.cast_le (α := ℝ)).mpr h |>.trans (Nat.floor_le hx.le))
  have hq_mem : (q : ℝ) / x ∈ Set.Ioc 0 1 :=
    ⟨div_pos (Nat.cast_pos.mpr hq_pos) hx, (div_le_one hx).mpr hq_le⟩
  rw [Set.indicator_of_mem hq_mem, Complex.ofReal_one, mul_one]

/-- Concrete evaluation witness: `unsmoothedSecondMoment 2 2 = 4`. -/
theorem unsmoothedSecondMoment_two_two : unsmoothedSecondMoment 2 2 = 4 := by
  have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [unsmoothedSecondMoment_def, hfloor, hIcc]
  have hc21 : ZMod.intRamanujanSum 2 1 = -1 := by
    rw [ZMod.intRamanujanSum_one_right, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  have hc22 : ZMod.intRamanujanSum 2 2 = 1 := by
    rw [← ZMod.intRamanujanSum_emod 2 2]
    norm_num [ZMod.intRamanujanSum_zero_right]
  simp [hc21, hc22]
  norm_num

end RamanujanAndMoments

/-! ### Ramanujan's modulus-variable Dirichlet series and divisor-count bound -/

section ModulusVariableSeries

/-- Divisor-count upper bound on `ArithmeticFunction.complexSigma`: when `a.re ≤ 0`,
$\lVert \sigma_a(n) \rVert \le d(n)$ for all $n \in \mathbb{N}$. -/
theorem norm_complexSigma_le_divisor_count {a : ℂ} (ha : a.re ≤ 0) (n : ℕ) :
    ‖ArithmeticFunction.complexSigma a n‖ ≤ (n.divisors.card : ℝ) := by
  rw [ArithmeticFunction.complexSigma_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ d ∈ n.divisors, ‖(d : ℂ) ^ a‖
      ≤ ∑ _ ∈ n.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [Complex.norm_natCast_cpow_of_pos hd_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd_pos) ha
    _ = (n.divisors.card : ℝ) := by simp

/-- For fixed `n ≥ 1` and `1 < s.re`, the modulus-variable sequence `q ↦ ramanujanSum q n` has
absolutely summable `LSeries` at `s`. -/
theorem LSeriesSummable_ramanujanSum_left {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun q : ℕ ↦ ramanujanSum q n) s := by
  have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  refine (LSeriesSummable_congr s fun {q} _ ↦ ?_).mpr
    (ZMod.LSeriesSummable_intRamanujanSum_left hn0 hs)
  exact ramanujanSum_eq_intRamanujanSum q n

/-- Ramanujan's modulus-variable identity in `LSeries` form: for `1 ≤ n` and `1 < s.re`,
$L(c_{\bullet}(n), s) = \sigma_{1 - s}(n) / \zeta(s)$. -/
theorem LSeries_ramanujanSum_left {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun q : ℕ ↦ ramanujanSum q n) s =
      ArithmeticFunction.complexSigma (1 - s) n / riemannZeta s := by
  rw [LSeries_congr (fun {q} _ ↦ ramanujanSum_eq_intRamanujanSum q n) s]
  exact ZMod.LSeries_intRamanujanSum_natCast_left hn hs

/-- Absolute summability of `q ↦ ramanujanSum q n / q ^ s` for `1 ≤ n` and `1 < s.re`. -/
theorem summable_ramanujanSum_div_cpow {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q : ℕ ↦ ramanujanSum q n / (q : ℂ) ^ s) := by
  have h := LSeriesSummable_ramanujanSum_left hn hs
  rw [LSeriesSummable] at h
  refine h.congr fun q ↦ ?_
  rw [LSeries.term_def₀ (ramanujanSum_zero_left n), Complex.cpow_neg, div_eq_mul_inv]

/-- Ramanujan's modulus-variable identity (`HasSum` form): for `1 ≤ n` and `1 < s.re`,
$\sum_{q=0}^\infty c_q(n) / q^s = \sigma_{1 - s}(n) / \zeta(s)$. -/
theorem hasSum_ramanujanSum_div_cpow {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun q : ℕ ↦ ramanujanSum q n / (q : ℂ) ^ s)
      (ArithmeticFunction.complexSigma (1 - s) n / riemannZeta s) := by
  have h := (LSeriesSummable_ramanujanSum_left hn hs).LSeriesHasSum
  rw [LSeries_ramanujanSum_left hn hs, LSeriesHasSum] at h
  refine h.congr_fun fun q ↦ ?_
  rw [LSeries.term_def₀ (ramanujanSum_zero_left n), Complex.cpow_neg, div_eq_mul_inv]

/-- Ramanujan's modulus-variable identity (`∑'` form): for `1 ≤ n` and `1 < s.re`,
$\sum_{q=0}^\infty c_q(n) / q^s = \sigma_{1 - s}(n) / \zeta(s)$. -/
theorem tsum_ramanujanSum_div_cpow {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    (∑' q : ℕ, ramanujanSum q n / (q : ℂ) ^ s) =
      ArithmeticFunction.complexSigma (1 - s) n / riemannZeta s := by
  rw [← LSeries_def₀ (f := fun q : ℕ ↦ ramanujanSum q n) (ramanujanSum_zero_left n) s,
    LSeries_ramanujanSum_left hn hs]

end ModulusVariableSeries

/-! ### Complex-exponent power function and Ramanujan's four-zeta identity -/

section ComplexFourZeta

/-- Complex-exponent power arithmetic function sending $n \ge 1$ to $n^w$ and $0$ to $0$. -/
@[expose] noncomputable def powC (w : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else (n : ℂ) ^ w, by simp⟩

/-- Definitional unfolding of `powC`. -/
theorem powC_def (w : ℂ) :
    powC w = ⟨fun n ↦ if n = 0 then 0 else (n : ℂ) ^ w, by simp⟩ :=
  rfl

/-- Pointwise evaluation of `powC w`. -/
@[grind =]
theorem powC_apply (w : ℂ) (n : ℕ) :
    powC w n = if n = 0 then 0 else (n : ℂ) ^ w :=
  rfl

/-- Pointwise evaluation of `powC w` at a nonzero index `n`. -/
@[simp, grind =]
theorem powC_apply_ne (w : ℂ) {n : ℕ} (hn : n ≠ 0) : powC w n = (n : ℂ) ^ w :=
  ite_eq_right hn

/-- `powC w` evaluates to `1` at `1`. -/
theorem powC_one_right (w : ℂ) : powC w 1 = 1 := by
  simp

/-- At exponent `0`, `powC 0` coincides with `(ζ : ArithmeticFunction ℂ)`. -/
theorem powC_zero_eq_zeta : powC 0 = (ζ : ArithmeticFunction ℂ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- At a natural-number exponent `k`, `powC (k : ℂ)` coincides with `(ArithmeticFunction.pow k)`.
-/
theorem powC_natCast (k : ℕ) :
    powC (k : ℂ) = (ArithmeticFunction.pow k : ArithmeticFunction ℂ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, Complex.cpow_natCast]

/-- Pointwise multiplication of `powC a` and `powC b` adds exponents. -/
theorem powC_add (a b : ℂ) : powC (a + b) = (powC a).pmul (powC b) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]

/-- `powC w` is completely multiplicative for every `w : ℂ`. -/
theorem isCompletelyMultiplicative_powC (w : ℂ) :
    ArithmeticFunction.IsCompletelyMultiplicative (powC w) := by
  rw [ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero]
  refine ⟨powC_one_right w, fun {m n} hm hn ↦ ?_⟩
  rw [powC_apply_ne w (mul_ne_zero hm hn), powC_apply_ne w hm, powC_apply_ne w hn, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]

/-- `powC w` is multiplicative for every `w : ℂ`. -/
@[arith_mult]
theorem isMultiplicative_powC (w : ℂ) : (powC w).IsMultiplicative :=
  (isCompletelyMultiplicative_powC w).isMultiplicative

/-- Convolution factorization $\zeta * \mathrm{powC}_w = \sigma_w$ in `ArithmeticFunction ℂ`. -/
theorem zeta_mul_powC_eq_complexSigma (w : ℂ) :
    (ζ : ArithmeticFunction ℂ) * powC w = ArithmeticFunction.complexSigma w := by
  ext n
  rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.complexSigma_apply]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  exact powC_apply_ne w (Nat.pos_of_mem_divisors hd).ne'

/-- Pointwise twisting by `powC w` translates each Dirichlet term from `s` to `s - w`. -/
theorem term_pmul_powC (f : ArithmeticFunction ℂ) (w s : ℂ) (n : ℕ) :
    LSeries.term ↗(f.pmul (powC w)) s n = LSeries.term ↗f (s - w) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, ArithmeticFunction.pmul_apply,
      powC_apply_ne w hn, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← Complex.cpow_neg,
      ← Complex.cpow_neg, ← Complex.cpow_add _ _ hn0, neg_sub, sub_eq_add_neg, add_comm w (-s)]

/-- `L(f.pmul (powC w), s)` converges absolutely if and only if `L(f, s - w)` converges
absolutely. -/
theorem LSeriesSummable_pmul_powC_iff (f : ArithmeticFunction ℂ) (w s : ℂ) :
    LSeriesSummable ↗(f.pmul (powC w)) s ↔ LSeriesSummable ↗f (s - w) := by
  rw [LSeriesSummable, funext (term_pmul_powC f w s), ← LSeriesSummable]

/-- Complex index-power shift identity: $L(f \cdot \mathrm{powC}_w, s) = L(f, s - w)$ for all
$s, w \in \mathbb{C}$. -/
theorem LSeries_pmul_powC (f : ArithmeticFunction ℂ) (w s : ℂ) :
    LSeries ↗(f.pmul (powC w)) s = LSeries ↗f (s - w) :=
  tsum_congr (term_pmul_powC f w s)

private lemma coe_zeta_pmul_powC (w : ℂ) :
    (ζ : ArithmeticFunction ℂ).pmul (powC w) = powC w := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- `L(powC w, s)` converges absolutely if and only if $1 + \mathrm{Re}(w) < \mathrm{Re}(s)$. -/
theorem LSeriesSummable_powC_iff (w s : ℂ) :
    LSeriesSummable ↗(powC w) s ↔ 1 + w.re < s.re := by
  rw [← coe_zeta_pmul_powC w, LSeriesSummable_pmul_powC_iff,
    show (↗(ζ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗ζ by ext n; simp,
    ArithmeticFunction.LSeriesSummable_zeta_iff, Complex.sub_re]
  constructor <;> intro h <;> linarith

/-- For $1 + \mathrm{Re}(w) < \mathrm{Re}(s)$, $L(\mathrm{powC}_w, s) = \zeta(s - w)$. -/
theorem LSeries_powC {w s : ℂ} (hs : 1 + w.re < s.re) :
    LSeries ↗(powC w) s = riemannZeta (s - w) := by
  have hs' : 1 < (s - w).re := by rw [Complex.sub_re]; linarith
  rw [← coe_zeta_pmul_powC w, LSeries_pmul_powC,
    show (↗(ζ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗ζ by ext n; simp,
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs']

private lemma eq_of_mul_eq_of_constantCoeff_eq_one {u a b : PowerSeries ℂ}
    (hu : u.constantCoeff = 1) (h : u * a = u * b) : a = b :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (hu ▸ isUnit_one)).mul_left_cancel h

private lemma coeff_zero_one_sub_C_mul_X_mul (r : ℂ) (F : PowerSeries ℂ) :
    ((1 - PowerSeries.C r * PowerSeries.X) * F).coeff 0 = F.coeff 0 := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]

private lemma coeff_succ_one_sub_C_mul_X_mul (r : ℂ) (F : PowerSeries ℂ) (n : ℕ) :
    ((1 - PowerSeries.C r * PowerSeries.X) * F).coeff (n + 1) =
      F.coeff (n + 1) - r * F.coeff n := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private lemma complexSigma_apply_prime_pow_succ (w : ℂ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ArithmeticFunction.complexSigma w (p ^ (n + 1)) =
      1 + (p : ℂ) ^ w * ArithmeticFunction.complexSigma w (p ^ n) := by
  rw [ArithmeticFunction.complexSigma_apply, Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Nat.cast_one, Complex.one_cpow, add_comm]
  congr 1
  rw [ArithmeticFunction.complexSigma_apply, Nat.sum_divisors_prime_pow hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

private lemma mul_bellSeries_complexSigma (w : ℂ) {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.X) * (1 - PowerSeries.C ((p : ℂ) ^ w) * PowerSeries.X) *
      ArithmeticFunction.bellSeries p (ArithmeticFunction.complexSigma w) = 1 := by
  have hpow : (1 - PowerSeries.C ((p : ℂ) ^ w) * PowerSeries.X) *
      ArithmeticFunction.bellSeries p (powC w) = 1 := by
    simpa [hp.ne_zero] using
      (isCompletelyMultiplicative_powC w).one_sub_C_mul_X_mul_bellSeries p
  calc
    (1 - PowerSeries.X) * (1 - PowerSeries.C ((p : ℂ) ^ w) * PowerSeries.X) *
        ArithmeticFunction.bellSeries p (ArithmeticFunction.complexSigma w)
      = ((1 - PowerSeries.X) * ArithmeticFunction.bellSeries p (ζ : ArithmeticFunction ℂ)) *
          ((1 - PowerSeries.C ((p : ℂ) ^ w) * PowerSeries.X) *
            ArithmeticFunction.bellSeries p (powC w)) := by
        rw [← zeta_mul_powC_eq_complexSigma, ArithmeticFunction.bellSeries_mul hp]; ring
    _ = 1 := by rw [ArithmeticFunction.one_sub_X_mul_bellSeries_zeta hp, hpow, mul_one]

/-- **Complex-Exponent Ramanujan Divisor-Product Convolution Identity**: for all $a, b \in
\mathbb{C}$,
$(\sigma_a \cdot \sigma_b) * \mathrm{sqStretch}(\mathrm{powC}_{a + b})
  = \zeta * \mathrm{powC}_a * \mathrm{powC}_b * \mathrm{powC}_{a + b}$
in `ArithmeticFunction ℂ`. -/
theorem pmul_complexSigma_mul_sqStretch_powC (a b : ℂ) :
    (ArithmeticFunction.complexSigma a).pmul (ArithmeticFunction.complexSigma b) *
        PaperLib.ArithmeticFunction.sqStretch (powC (a + b)) =
      (ζ : ArithmeticFunction ℂ) * powC a * powC b * powC (a + b) := by
  have hmult_lhs : (((ArithmeticFunction.complexSigma a).pmul
      (ArithmeticFunction.complexSigma b)) *
      PaperLib.ArithmeticFunction.sqStretch (powC (a + b))).IsMultiplicative :=
    ((ArithmeticFunction.isMultiplicative_complexSigma a).pmul
      (ArithmeticFunction.isMultiplicative_complexSigma b)).mul
      (PaperLib.ArithmeticFunction.IsMultiplicative.sqStretch (isMultiplicative_powC (a + b)))
  have hmult_rhs :
      ((ζ : ArithmeticFunction ℂ) * powC a * powC b * powC (a + b)).IsMultiplicative :=
    ((ArithmeticFunction.isMultiplicative_zeta.natCast.mul (isMultiplicative_powC a)).mul
      (isMultiplicative_powC b)).mul (isMultiplicative_powC (a + b))
  rw [hmult_lhs.eq_iff_bellSeries_eq hmult_rhs]
  intro p hp
  let lin (r : ℂ) : PowerSeries ℂ := 1 - PowerSeries.C r * PowerSeries.X
  set pa : ℂ := (p : ℂ) ^ a
  set pb : ℂ := (p : ℂ) ^ b
  set pab : ℂ := (p : ℂ) ^ (a + b)
  set F := ArithmeticFunction.bellSeries p
    ((ArithmeticFunction.complexSigma a).pmul (ArithmeticFunction.complexSigma b))
  have hpab : pab = pa * pb := Complex.cpow_add a b (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hlin : lin pab * F =
      ArithmeticFunction.bellSeries p (ζ : ArithmeticFunction ℂ) +
        PowerSeries.C pa * PowerSeries.X *
          ArithmeticFunction.bellSeries p (ArithmeticFunction.complexSigma a) +
        PowerSeries.C pb * PowerSeries.X *
          ArithmeticFunction.bellSeries p (ArithmeticFunction.complexSigma b) := by
    ext m
    cases m with
    | zero =>
      rw [coeff_zero_one_sub_C_mul_X_mul]
      simp [F]
    | succ n =>
      rw [coeff_succ_one_sub_C_mul_X_mul, map_add, map_add,
        mul_assoc (PowerSeries.C pa), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        mul_assoc (PowerSeries.C pb), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [F, ArithmeticFunction.coeff_bellSeries, ArithmeticFunction.pmul_apply,
        ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne (pow_ne_zero (n + 1) hp.ne_zero),
        complexSigma_apply_prime_pow_succ a hp n, complexSigma_apply_prime_pow_succ b hp n,
        Nat.cast_one]
      rw [hpab]
      dsimp only [pa, pb]
      ring
  have hram : (1 - PowerSeries.X) * lin pa * lin pb * lin pab * F =
      1 - PowerSeries.C pab * PowerSeries.X ^ 2 := by
    calc
      (1 - PowerSeries.X) * lin pa * lin pb * lin pab * F
        = lin pa * lin pb *
            ((1 - PowerSeries.X) * ArithmeticFunction.bellSeries p (ζ : ArithmeticFunction ℂ)) +
          PowerSeries.C pa * PowerSeries.X * lin pb *
            ((1 - PowerSeries.X) * lin pa *
              ArithmeticFunction.bellSeries p (ArithmeticFunction.complexSigma a)) +
          PowerSeries.C pb * PowerSeries.X * lin pa *
            ((1 - PowerSeries.X) * lin pb *
              ArithmeticFunction.bellSeries p (ArithmeticFunction.complexSigma b)) := by
          rw [mul_assoc _ (lin pab) F, hlin]; dsimp only [lin]; ring
      _ = 1 - PowerSeries.C pab * PowerSeries.X ^ 2 := by
          rw [ArithmeticFunction.one_sub_X_mul_bellSeries_zeta hp,
            mul_bellSeries_complexSigma a hp, mul_bellSeries_complexSigma b hp, hpab,
            map_mul PowerSeries.C pa pb]
          dsimp only [lin]
          ring
  set u : PowerSeries ℂ :=
    (1 - PowerSeries.X) * lin pa * lin pb * lin pab * (1 - PowerSeries.C pab * PowerSeries.X ^ 2)
  refine eq_of_mul_eq_of_constantCoeff_eq_one (u := u) (by simp [u, lin]) ?_
  have hZ := ArithmeticFunction.one_sub_X_mul_bellSeries_zeta (R := ℂ) hp
  have hpow_local : ∀ c : ℂ, lin ((p : ℂ) ^ c) * ArithmeticFunction.bellSeries p (powC c) = 1 :=
    fun c ↦ by
      simpa [lin, hp.ne_zero] using
        (isCompletelyMultiplicative_powC c).one_sub_C_mul_X_mul_bellSeries p
  have hsq := PaperLib.ArithmeticFunction.one_sub_C_mul_X_sq_mul_bellSeries_sqStretch
    (powC (a + b)) pab hp (hpow_local (a + b))
  calc
    u * ArithmeticFunction.bellSeries p
        ((ArithmeticFunction.complexSigma a).pmul (ArithmeticFunction.complexSigma b) *
          PaperLib.ArithmeticFunction.sqStretch (powC (a + b)))
      = ((1 - PowerSeries.X) * lin pa * lin pb * lin pab * F) *
          ((1 - PowerSeries.C pab * PowerSeries.X ^ 2) *
            ArithmeticFunction.bellSeries p
              (PaperLib.ArithmeticFunction.sqStretch (powC (a + b)))) := by
          rw [ArithmeticFunction.bellSeries_mul hp]
          dsimp only [u, F]
          ring
    _ = ((1 - PowerSeries.X) * ArithmeticFunction.bellSeries p (ζ : ArithmeticFunction ℂ)) *
          (lin pa * ArithmeticFunction.bellSeries p (powC a)) *
          (lin pb * ArithmeticFunction.bellSeries p (powC b)) *
          (lin pab * ArithmeticFunction.bellSeries p (powC (a + b))) *
          (1 - PowerSeries.C pab * PowerSeries.X ^ 2) := by
          rw [hram, hsq, hZ, hpow_local a, hpow_local b, hpow_local (a + b)]
          ring
    _ = u * ArithmeticFunction.bellSeries p
          ((ζ : ArithmeticFunction ℂ) * powC a * powC b * powC (a + b)) := by
          rw [ArithmeticFunction.bellSeries_mul hp, ArithmeticFunction.bellSeries_mul hp,
            ArithmeticFunction.bellSeries_mul hp]
          dsimp only [u]
          ring

/-- Möbius-inverted form of Ramanujan's complex-exponent divisor-product identity in
`ArithmeticFunction ℂ`:
$\sigma_a \cdot \sigma_b
  = \zeta * \mathrm{powC}_a * \mathrm{powC}_b * \mathrm{powC}_{a + b}
    * \mathrm{sqStretch}(\mu \cdot \mathrm{powC}_{a + b})$. -/
theorem pmul_complexSigma_eq (a b : ℂ) :
    (ArithmeticFunction.complexSigma a).pmul (ArithmeticFunction.complexSigma b) =
      (ζ : ArithmeticFunction ℂ) * powC a * powC b * powC (a + b) *
        PaperLib.ArithmeticFunction.sqStretch
          ((μ : ArithmeticFunction ℂ).pmul (powC (a + b))) := by
  have hinv : PaperLib.ArithmeticFunction.sqStretch (powC (a + b)) *
      PaperLib.ArithmeticFunction.sqStretch
        ((μ : ArithmeticFunction ℂ).pmul (powC (a + b))) = 1 := by
    have hm : powC (a + b) * ((μ : ArithmeticFunction ℂ).pmul (powC (a + b))) = 1 := by
      simpa [ArithmeticFunction.zeta_pmul] using
        PaperLib.ArithmeticFunction.zeta_pmul_mul_moebius_pmul
          (isCompletelyMultiplicative_powC (a + b))
    rw [← PaperLib.ArithmeticFunction.sqStretch_mul, hm, PaperLib.ArithmeticFunction.sqStretch_one]
  rw [← mul_one ((ArithmeticFunction.complexSigma a).pmul (ArithmeticFunction.complexSigma b)),
    ← hinv, ← mul_assoc, pmul_complexSigma_mul_sqStretch_powC]

private lemma LSeriesSummable_sqStretch_moebius_pmul_powC (w : ℂ) {s : ℂ}
    (hs : 1 + w.re < 2 * s.re) :
    LSeriesSummable
      ↗(PaperLib.ArithmeticFunction.sqStretch ((μ : ArithmeticFunction ℂ).pmul (powC w))) s := by
  have hs' : 1 < (2 * s - w).re := by simp; linarith
  rw [PaperLib.ArithmeticFunction.LSeriesSummable_sqStretch_iff, LSeriesSummable_pmul_powC_iff,
    show (↗(μ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗μ by ext n; simp,
    ArithmeticFunction.LSeriesSummable_moebius_iff]
  exact hs'

private lemma LSeries_sqStretch_moebius_pmul_powC (w : ℂ) {s : ℂ}
    (hs : 1 + w.re < 2 * s.re) :
    LSeries
      ↗(PaperLib.ArithmeticFunction.sqStretch ((μ : ArithmeticFunction ℂ).pmul (powC w))) s =
      (riemannZeta (2 * s - w))⁻¹ := by
  have hs' : 1 < (2 * s - w).re := by simp; linarith
  rw [PaperLib.ArithmeticFunction.LSeries_sqStretch, LSeries_pmul_powC,
    show (↗(μ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗μ by ext n; simp,
    PaperLib.ArithmeticFunction.LSeries_moebius hs']

/-- Absolute convergence of `L((complexSigma a).pmul (complexSigma b), s)` whenever
$\mathrm{Re}(s) > \max\{1, 1 + \mathrm{Re}(a), 1 + \mathrm{Re}(b), 1 + \mathrm{Re}(a) +
\mathrm{Re}(b)\}$. -/
theorem LSeriesSummable_pmul_complexSigma {a b s : ℂ}
    (hs : max 1 (max (1 + a.re) (max (1 + b.re) (1 + a.re + b.re))) < s.re) :
    LSeriesSummable ↗((ArithmeticFunction.complexSigma a).pmul
      (ArithmeticFunction.complexSigma b)) s := by
  have h1 : 1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have ha : 1 + a.re < s.re :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
  have hb : 1 + b.re < s.re :=
    lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hs
  have hab : 1 + (a + b).re < s.re := by
    rw [Complex.add_re, ← add_assoc]
    exact lt_of_le_of_lt
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hs
  have h2 : 1 + (a + b).re < 2 * s.re := by linarith
  have s1 : LSeriesSummable ↗(ζ : ArithmeticFunction ℂ) s := by
    rw [show (↗(ζ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗ζ by ext n; simp]
    exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr h1
  have s2 : LSeriesSummable ↗(powC a) s := (LSeriesSummable_powC_iff a s).mpr ha
  have s3 : LSeriesSummable ↗(powC b) s := (LSeriesSummable_powC_iff b s).mpr hb
  have s4 : LSeriesSummable ↗(powC (a + b)) s := (LSeriesSummable_powC_iff (a + b) s).mpr hab
  have s5 := LSeriesSummable_sqStretch_moebius_pmul_powC (a + b) h2
  rw [pmul_complexSigma_eq a b]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul s1 s2) s3) s4) s5

/-- **Complex-Exponent Ramanujan Four-Zeta Identity**: whenever
$\mathrm{Re}(s) > \max\{1, 1 + \mathrm{Re}(a), 1 + \mathrm{Re}(b), 1 + \mathrm{Re}(a) +
\mathrm{Re}(b)\}$,
$L(\sigma_a \cdot \sigma_b, s)
  = \frac{\zeta(s)\,\zeta(s - a)\,\zeta(s - b)\,\zeta(s - a - b)}{\zeta(2s - a - b)}$. -/
theorem LSeries_pmul_complexSigma {a b s : ℂ}
    (hs : max 1 (max (1 + a.re) (max (1 + b.re) (1 + a.re + b.re))) < s.re) :
    LSeries ↗((ArithmeticFunction.complexSigma a).pmul (ArithmeticFunction.complexSigma b)) s =
      riemannZeta s * riemannZeta (s - a) * riemannZeta (s - b) *
        riemannZeta (s - a - b) / riemannZeta (2 * s - a - b) := by
  have h1 : 1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have ha : 1 + a.re < s.re :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
  have hb : 1 + b.re < s.re :=
    lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hs
  have hab : 1 + (a + b).re < s.re := by
    rw [Complex.add_re, ← add_assoc]
    exact lt_of_le_of_lt
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hs
  have h2 : 1 + (a + b).re < 2 * s.re := by linarith
  have hζ_coe : (↗(ζ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗ζ := by ext n; simp
  have s1 : LSeriesSummable ↗(ζ : ArithmeticFunction ℂ) s := by
    rw [hζ_coe]; exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr h1
  have s2 : LSeriesSummable ↗(powC a) s := (LSeriesSummable_powC_iff a s).mpr ha
  have s3 : LSeriesSummable ↗(powC b) s := (LSeriesSummable_powC_iff b s).mpr hb
  have s4 : LSeriesSummable ↗(powC (a + b)) s := (LSeriesSummable_powC_iff (a + b) s).mpr hab
  have s5 := LSeriesSummable_sqStretch_moebius_pmul_powC (a + b) h2
  have s12 := ArithmeticFunction.LSeriesSummable_mul s1 s2
  have s123 := ArithmeticFunction.LSeriesSummable_mul s12 s3
  have s1234 := ArithmeticFunction.LSeriesSummable_mul s123 s4
  rw [pmul_complexSigma_eq a b, ArithmeticFunction.LSeries_mul' s1234 s5,
    ArithmeticFunction.LSeries_mul' s123 s4, ArithmeticFunction.LSeries_mul' s12 s3,
    ArithmeticFunction.LSeries_mul' s1 s2, hζ_coe,
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta h1, LSeries_powC ha, LSeries_powC hb,
    LSeries_powC hab, LSeries_sqStretch_moebius_pmul_powC (a + b) h2, sub_sub, sub_sub,
    div_eq_mul_inv]

/-- Absolute summability of the shifted product series
$\sum_n \sigma_{1 - s_1}(n)\,\sigma_{1 - s_2}(n)\,n^{-s_3}$ in the region
$\mathrm{Re}(s_3) > \max\{1, 2 - \mathrm{Re}(s_1), 2 - \mathrm{Re}(s_2),
3 - (\mathrm{Re}(s_1) + \mathrm{Re}(s_2))\}$. -/
theorem summable_complexSigma_mul_div_cpow {s₁ s₂ s₃ : ℂ}
    (hs : max 1 (max (2 - s₁.re) (max (2 - s₂.re) (3 - (s₁.re + s₂.re)))) < s₃.re) :
    Summable (fun n : ℕ ↦
      ArithmeticFunction.complexSigma (1 - s₁) n *
        ArithmeticFunction.complexSigma (1 - s₂) n / (n : ℂ) ^ s₃) := by
  have hs' : max 1 (max (1 + (1 - s₁).re)
      (max (1 + (1 - s₂).re) (1 + (1 - s₁).re + (1 - s₂).re))) < s₃.re := by
    rw [show 1 + (1 - s₁).re = 2 - s₁.re by simp; ring,
      show 1 + (1 - s₂).re = 2 - s₂.re by simp; ring,
      show 2 - s₁.re + (1 - s₂).re = 3 - (s₁.re + s₂.re) by simp; ring]
    exact hs
  have hL := LSeriesSummable_pmul_complexSigma hs'
  rw [LSeriesSummable] at hL
  refine hL.congr fun n ↦ ?_
  rw [LSeries.term_def₀ (by simp), ArithmeticFunction.pmul_apply, Complex.cpow_neg,
    div_eq_mul_inv]

/-- `HasSum` form of the shifted Ramanujan four-zeta identity for $\sigma_{1 - s_1}(n)\,
\sigma_{1 - s_2}(n)\,n^{-s_3}$. -/
theorem hasSum_complexSigma_mul_div_cpow {s₁ s₂ s₃ : ℂ}
    (hs : max 1 (max (2 - s₁.re) (max (2 - s₂.re) (3 - (s₁.re + s₂.re)))) < s₃.re) :
    HasSum (fun n : ℕ ↦
      ArithmeticFunction.complexSigma (1 - s₁) n *
        ArithmeticFunction.complexSigma (1 - s₂) n / (n : ℂ) ^ s₃)
      (riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (s₃ + s₂ - 1) *
        riemannZeta (s₃ + s₁ + s₂ - 2) / riemannZeta (2 * s₃ + s₁ + s₂ - 2)) := by
  have hs' : max 1 (max (1 + (1 - s₁).re)
      (max (1 + (1 - s₂).re) (1 + (1 - s₁).re + (1 - s₂).re))) < s₃.re := by
    rw [show 1 + (1 - s₁).re = 2 - s₁.re by simp; ring,
      show 1 + (1 - s₂).re = 2 - s₂.re by simp; ring,
      show 2 - s₁.re + (1 - s₂).re = 3 - (s₁.re + s₂.re) by simp; ring]
    exact hs
  have hL := (LSeriesSummable_pmul_complexSigma hs').LSeriesHasSum
  rw [LSeries_pmul_complexSigma hs', LSeriesHasSum] at hL
  have hval : riemannZeta s₃ * riemannZeta (s₃ - (1 - s₁)) * riemannZeta (s₃ - (1 - s₂)) *
      riemannZeta (s₃ - (1 - s₁) - (1 - s₂)) / riemannZeta (2 * s₃ - (1 - s₁) - (1 - s₂)) =
      riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (s₃ + s₂ - 1) *
        riemannZeta (s₃ + s₁ + s₂ - 2) / riemannZeta (2 * s₃ + s₁ + s₂ - 2) := by
    ring_nf
  rw [hval] at hL
  refine hL.congr_fun fun n ↦ ?_
  rw [LSeries.term_def₀ (by simp), ArithmeticFunction.pmul_apply, Complex.cpow_neg,
    div_eq_mul_inv]

/-- **Shifted Complex Ramanujan Four-Zeta Identity**: whenever
$\mathrm{Re}(s_3) > \max\{1, 2 - \mathrm{Re}(s_1), 2 - \mathrm{Re}(s_2),
3 - (\mathrm{Re}(s_1) + \mathrm{Re}(s_2))\}$,
$\sum_{n=0}^\infty \frac{\sigma_{1 - s_1}(n)\,\sigma_{1 - s_2}(n)}{n^{s_3}}
  = \frac{\zeta(s_3)\,\zeta(s_3 + s_1 - 1)\,\zeta(s_3 + s_2 - 1)\,\zeta(s_3 + s_1 + s_2 - 2)}
    {\zeta(2 s_3 + s_1 + s_2 - 2)}$. -/
theorem tsum_complexSigma_mul_div_cpow {s₁ s₂ s₃ : ℂ}
    (hs : max 1 (max (2 - s₁.re) (max (2 - s₂.re) (3 - (s₁.re + s₂.re)))) < s₃.re) :
    (∑' n : ℕ, ArithmeticFunction.complexSigma (1 - s₁) n *
        ArithmeticFunction.complexSigma (1 - s₂) n / (n : ℂ) ^ s₃) =
      riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (s₃ + s₂ - 1) *
        riemannZeta (s₃ + s₁ + s₂ - 2) / riemannZeta (2 * s₃ + s₁ + s₂ - 2) :=
  (hasSum_complexSigma_mul_div_cpow hs).tsum_eq

/-- Concrete evaluation check at $s_1 = s_2 = 1$, $s_3 = 2$:
$\sum_{n=0}^\infty d(n)^2 / n^2 = \zeta(2)^4 / \zeta(4) = 5\pi^4 / 72$. -/
theorem tsum_complexSigma_zero_mul_div_cpow_two :
    (∑' n : ℕ, ArithmeticFunction.complexSigma 0 n * ArithmeticFunction.complexSigma 0 n /
      (n : ℂ) ^ (2 : ℂ)) = 5 * (Real.pi : ℂ) ^ 4 / 72 := by
  have h := tsum_complexSigma_mul_div_cpow (s₁ := 1) (s₂ := 1) (s₃ := 2) (by norm_num)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [sub_self] at h
  rw [h, show (2 : ℂ) + 1 - 1 = 2 by norm_num, show (2 : ℂ) + 1 + 1 - 2 = 2 by norm_num,
    show 2 * (2 : ℂ) + 1 + 1 - 2 = 4 by norm_num, riemannZeta_two, riemannZeta_four]
  field_simp
  ring

end ComplexFourZeta

end Papers.arxiv_2506_18395
