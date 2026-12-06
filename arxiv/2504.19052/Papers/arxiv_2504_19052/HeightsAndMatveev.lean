module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the k-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import PaperLib.NumberTheory.Height.PolyEval
public import Mathlib.Data.Nat.Prime.Nth
public import TauCeti.NumberTheory.Height.MahlerMeasure

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobinBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeldBounds
import PaperLib.NumberTheory.Transcendental.ElementaryValues
import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Logarithmic Heights, the Quadratic Field $\mathbb{Q}(\varphi)$, Prime Bounds, and Matveev Helpers

This module formalizes the logarithmic Weil height identities and estimates, the quadratic number
field $\mathbb{Q}(\varphi)$, the Rosser–Schoenfeld prime bounds, and the Matveev linear-forms-in-
logarithms specializations used in *On the Largest Prime factor of the $k$-generalized Pell
numbers* (`arXiv:2504.19052v1`).

## Main declarations

- **Logarithmic Weil height formulas and arithmetic**:
  - `absLogHeight₁_eq_primitiveMinpoly_sum`: formula expressing
    `NumberField.absLogHeight₁ γ` for algebraic `γ` in terms of the leading coefficient of
    `TauCeti.primitiveMinpoly γ` and the complex conjugates `(minpoly ℚ γ).aroots ℂ`.
  - `absLogHeight₁_div_int_of_coprime`, `absLogHeight₁_natCast_of_pos`:
    exact logarithmic height formulas for coprime rational quotients `p / q` (`1 ≤ q`) and positive
    natural numbers.
  - `absLogHeight₁_div_le`, `absLogHeight₁_zpow` (complementing
    `NumberField.absLogHeight₁_add_le`, `NumberField.absLogHeight₁_sub_le`, and
    `NumberField.absLogHeight₁_mul_le` from `PaperLib.NumberTheory.Height.PolyEval`):
    quotient subadditivity and integer-power scaling for `NumberField.absLogHeight₁`.
- **Concrete quadratic field $\mathbb{Q}(\varphi)$ and Binet-coefficient height bounds**:
  - `goldenField`, `goldenField_def`, `instFiniteDimensionalGoldenField`,
    `finrank_goldenField`, `goldenRatio_mem_goldenField`: the quadratic intermediate
    field $\mathbb{Q}(\varphi) \subseteq \mathbb{R}$ of degree $2$ over $\mathbb{Q}$.
  - `ten_div_five_sub_sqrt_five_eq`, `ten_div_five_sub_sqrt_five_mem_goldenField`,
    `irrational_five_sub_sqrt_five_div_ten_mul_goldenRatio_pow`: algebraic identity
    $10 / (5 - \sqrt{5}) = \varphi + 2 \in \mathbb{Q}(\varphi)$ and irrationality of
    $((5 - \sqrt{5}) / 10)\varphi^{2n}$ for all $n \in \mathbb{N}$.
  - `absLogHeight₁_goldenRatio`, `absLogHeight₁_ten_div_five_sub_sqrt_five_lt`,
    `four_mul_log_goldenRatio_add_lt_mul_log`, `absLogHeight₁_ratFunc_kPell_lt`,
    `absLogHeight₁_ratFunc_kPell_lt_mul_log`: explicit logarithmic height evaluations and
    upper bounds for $\varphi$, $10 / (5 - \sqrt{5})$, and
    $f_k(\alpha) = (\alpha - 1) / ((k + 1)\alpha^2 - 3k\alpha + k - 1)$.
- **Rosser–Schoenfeld $n$-th prime upper and lower bounds**:
  - `nth_prime_sub_one_lt_sq`, `cast_nth_prime_sub_one_lt_sq`: strict upper bound
    $p_{m - 1} < m^2$ for all $m \ge 2$ (proved in Lean under standard Lean axioms).
  - `mul_log_lt_nth_prime_sub_one`: strict lower bound $s \log s < p_{s - 1}$ for all
    $s \ge 2$ (proved in Lean under standard Lean axioms).
- **Matveev lower-bound specializations**:
  - `log_abs_prod_zpow_sub_one_gt_of_mem`,
    `log_abs_prod_pow_mul_zpow_mul_zpow_sub_one_gt`,
    `log_abs_kPell_matveev_gt`, `log_abs_goldenField_matveev_gt`: intermediate-field
    membership and $(s + 2)$-factor Matveev lower bounds (via
    `PaperLib.Real.satisfiesMatveevBound_of_ne_zero`, backed by the `PaperLib` megatheorem
    `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`).

## Source correspondence

- `main.tex`, Section 2.2 (`\label{def2.1}` and lines 176–191):
  `absLogHeight₁_eq_primitiveMinpoly_sum`,
  `absLogHeight₁_div_int_of_coprime`, `absLogHeight₁_natCast_of_pos`,
  `NumberField.absLogHeight₁_add_le`, `NumberField.absLogHeight₁_sub_le`,
  `NumberField.absLogHeight₁_mul_le`, `absLogHeight₁_div_le`,
  `absLogHeight₁_zpow`, `absLogHeight₁_ratFunc_kPell_lt`,
  `four_mul_log_goldenRatio_add_lt_mul_log`, `absLogHeight₁_ratFunc_kPell_lt_mul_log`.
- `main.tex`, Section 2.2 (`\label{thm:Matp}`) and Sections 3.1,
  3.3 (`\label{eq3.4p}`, `\label{eq3.15p}`, lines 318–337 and 479–501):
  `goldenField`, `finrank_goldenField`, `goldenRatio_mem_goldenField`,
  `ten_div_five_sub_sqrt_five_eq`, `ten_div_five_sub_sqrt_five_mem_goldenField`,
  `irrational_five_sub_sqrt_five_div_ten_mul_goldenRatio_pow`,
  `absLogHeight₁_goldenRatio`, `absLogHeight₁_ten_div_five_sub_sqrt_five_lt`,
  `log_abs_prod_zpow_sub_one_gt_of_mem`,
  `log_abs_prod_pow_mul_zpow_mul_zpow_sub_one_gt`,
  `log_abs_kPell_matveev_gt`, `log_abs_goldenField_matveev_gt`.
- `main.tex`, Section 3.1 (lines 346, 378):
  `nth_prime_sub_one_lt_sq`, `cast_nth_prime_sub_one_lt_sq`,
  `mul_log_lt_nth_prime_sub_one`.

## Formalization notes

None.
-/

@[expose] public section

/-! ### 1. Logarithmic Weil Height Formula and Arithmetic Properties -/

namespace Papers.arxiv_2504_19052

open NumberField Real

section LogarithmicHeightAPI

variable {F : Type*} [Field F] [CharZero F]

/-- Logarithmic Weil height of an algebraic element $\gamma$ expressed via the positive leading
coefficient of its primitive minimal polynomial over $\mathbb{Z}$ and the complex roots of its
minimal polynomial over $\mathbb{Q}$:
$h(\gamma) = \frac{1}{d}\bigl(\log a_0 +
\sum_{i=1}^d \log \max\{1, \lVert \gamma^{(i)} \rVert\}\bigr)$. -/
theorem absLogHeight₁_eq_primitiveMinpoly_sum {γ : F} (hγ : IsAlgebraic ℚ γ) :
    absLogHeight₁ γ =
      (1 / ((minpoly ℚ γ).natDegree : ℝ)) *
        (Real.log (TauCeti.primitiveMinpoly γ).leadingCoeff +
          (((minpoly ℚ γ).aroots ℂ).map fun z ↦ Real.log (max 1 ‖z‖)).sum) := by
  have hd_pos : 0 < (minpoly ℚ γ).natDegree := minpoly.natDegree_pos hγ.isIntegral
  have hd_ne : ((minpoly ℚ γ).natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have ha_pos : (0 : ℝ) < (TauCeti.primitiveMinpoly γ).leadingCoeff := by
    exact_mod_cast TauCeti.leadingCoeff_primitiveMinpoly_pos γ
  set s : Multiset ℝ := ((minpoly ℚ γ).aroots ℂ).map fun z ↦ max 1 ‖z‖
  have hs_ne : ∀ x ∈ s, x ≠ 0 := by
    intro x hx
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
    positivity
  have hprod_ne : s.prod ≠ 0 :=
    Multiset.prod_eq_zero_iff.not.mpr fun h0 ↦ hs_ne 0 h0 rfl
  have hlog :
      Real.log (TauCeti.mahlerMeasure γ) =
        Real.log (TauCeti.primitiveMinpoly γ).leadingCoeff +
          (((minpoly ℚ γ).aroots ℂ).map fun z ↦ Real.log (max 1 ‖z‖)).sum := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod γ, Real.log_mul ha_pos.ne' hprod_ne,
      Real.log_multiset_prod hs_ne, Multiset.map_map]
    rfl
  rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ γ] at hlog
  field_simp [hd_ne]
  linarith

/-- For coprime `p : ℤ` and `q : ℕ` with `1 ≤ q` in a characteristic-zero field `F`, the absolute
logarithmic Weil height of `(p : F) / (q : F)` equals `Real.log (max (|p| : ℝ) (q : ℝ))`. -/
theorem absLogHeight₁_div_int_of_coprime {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) :
    absLogHeight₁ ((p : F) / (q : F)) = Real.log (max (|p| : ℝ) (q : ℝ)) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
  have hcast : ((p : F) / (q : F)) = (((p : ℚ) / (q : ℚ) : ℚ) : F) := by push_cast; rfl
  have hcop_int : p.natAbs.Coprime (q : ℤ).natAbs := by simpa using hcop
  have hnum : ((p : ℚ) / ((q : ℤ) : ℚ)).num = p :=
    Rat.num_div_eq_of_coprime hq_pos hcop_int
  have hden : ((p : ℚ) / ((q : ℤ) : ℚ)).den = q := by
    exact_mod_cast Rat.den_div_eq_of_coprime hq_pos hcop_int
  rw [hcast, absLogHeight₁_ratCast, ← Int.cast_natCast q, Rat.logHeight₁_eq_log_max, hnum, hden]
  congr 1
  rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]

/-- For every positive natural number `1 ≤ n` in a characteristic-zero field `F`, the absolute
logarithmic Weil height of `(n : F)` equals `Real.log n`. -/
theorem absLogHeight₁_natCast_of_pos {n : ℕ} (hn : 1 ≤ n) :
    absLogHeight₁ (n : F) = Real.log n := by
  have : NeZero n := ⟨by omega⟩
  rw [absLogHeight₁, absMulHeight₁_natCast]

/-- Subadditivity of `NumberField.absLogHeight₁` on quotients of algebraic elements over `ℚ`:
$h(\gamma_1 / \gamma_2) \le h(\gamma_1) + h(\gamma_2)$. -/
theorem absLogHeight₁_div_le {γ₁ γ₂ : F} (hγ₁ : IsAlgebraic ℚ γ₁) (hγ₂ : IsAlgebraic ℚ γ₂) :
    absLogHeight₁ (γ₁ / γ₂) ≤ absLogHeight₁ γ₁ + absLogHeight₁ γ₂ := by
  rw [div_eq_mul_inv, ← absLogHeight₁_inv γ₂]
  exact absLogHeight₁_mul_le hγ₁ hγ₂.inv

/-- Integer-power scaling of `NumberField.absLogHeight₁` in any characteristic-zero field `F`:
$h(\gamma^s) = |s| h(\gamma)$ for all $s \in \mathbb{Z}$. -/
theorem absLogHeight₁_zpow (γ : F) (s : ℤ) :
    absLogHeight₁ (γ ^ s) = |(s : ℝ)| * absLogHeight₁ γ := by
  rcases Int.eq_nat_or_neg s with ⟨n, rfl | rfl⟩ <;> simp [absLogHeight₁_pow]

end LogarithmicHeightAPI


/-! ### 2. The Quadratic Field $\mathbb{Q}(\varphi)$ and Height Bounds -/


/-- The real quadratic intermediate field $\mathbb{Q}(\varphi) \subseteq \mathbb{R}$ generated over
$\mathbb{Q}$ by `Real.goldenRatio`. -/
noncomputable def goldenField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.goldenRatio}

/-- Defining equation for `goldenField`. -/
theorem goldenField_def :
    goldenField = IntermediateField.adjoin ℚ {Real.goldenRatio} :=
  (rfl)

private lemma isIntegral_rat_goldenRatio : IsIntegral ℚ Real.goldenRatio :=
  Pell.isIntegral_int_goldenRatio.tower_top

/-- Finite-dimensionality of `goldenField` over `ℚ`. -/
scoped instance instFiniteDimensionalGoldenField : FiniteDimensional ℚ goldenField :=
  IntermediateField.adjoin.finiteDimensional isIntegral_rat_goldenRatio

/-- The quadratic field $\mathbb{Q}(\varphi)$ has degree $2$ over $\mathbb{Q}$. -/
@[simp]
theorem finrank_goldenField : Module.finrank ℚ goldenField = 2 :=
  Pell.finrank_adjoin_goldenRatio

/-- The golden ratio $\varphi$ belongs to `goldenField`. -/
theorem goldenRatio_mem_goldenField : Real.goldenRatio ∈ goldenField :=
  IntermediateField.mem_adjoin_simple_self ℚ Real.goldenRatio

/-- Algebraic identity $\frac{10}{5 - \sqrt{5}} = \varphi + 2$. -/
theorem ten_div_five_sub_sqrt_five_eq :
    (10 : ℝ) / (5 - Real.sqrt 5) = Real.goldenRatio + 2 := by
  have hsqrt_lt : Real.sqrt 5 < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden_ne : (5 : ℝ) - Real.sqrt 5 ≠ 0 := sub_ne_zero.mpr hsqrt_lt.ne'
  rw [div_eq_iff hden_ne, Real.goldenRatio]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Membership of $\frac{10}{5 - \sqrt{5}}$ in `goldenField`. -/
theorem ten_div_five_sub_sqrt_five_mem_goldenField :
    (10 : ℝ) / (5 - Real.sqrt 5) ∈ goldenField := by
  rw [ten_div_five_sub_sqrt_five_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
  exact goldenField.add_mem goldenRatio_mem_goldenField (goldenField.natCast_mem 2)

/-- For every natural number $n \in \mathbb{N}$, the real number
$\frac{5 - \sqrt{5}}{10} \varphi^{2n}$ is irrational. -/
theorem irrational_five_sub_sqrt_five_div_ten_mul_goldenRatio_pow (n : ℕ) :
    Irrational (((5 - Real.sqrt 5) / 10) * Real.goldenRatio ^ (2 * n)) := by
  have hcoeff : (5 - Real.sqrt 5) / 10 = (3 - Real.goldenRatio) / 5 := by
    rw [Real.goldenRatio]
    ring
  rw [hcoeff]
  rcases n with _ | m
  · simp only [mul_zero, pow_zero, mul_one]
    have heq : (3 - Real.goldenRatio) / 5 =
        ((-1 / 5 : ℚ) : ℝ) * Real.goldenRatio + ((3 / 5 : ℚ) : ℝ) := by
      push_cast; ring
    rw [heq]
    exact (Real.goldenRatio_irrational.ratCast_mul (by norm_num)).add_ratCast (3 / 5 : ℚ)
  · have hpow : Real.goldenRatio ^ (2 * (m + 1)) =
        Real.goldenRatio * (Nat.fib (2 * m + 2) : ℝ) + (Nat.fib (2 * m + 1) : ℝ) := by
      have h := Real.goldenRatio_mul_fib_succ_add_fib (2 * m + 1)
      simpa [show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using h.symm
    let a : ℚ := (2 * (Nat.fib (2 * m + 2) : ℚ) - (Nat.fib (2 * m + 1) : ℚ)) / 5
    let b : ℚ := (3 * (Nat.fib (2 * m + 1) : ℚ) - (Nat.fib (2 * m + 2) : ℚ)) / 5
    have hfib_le : Nat.fib (2 * m + 1) ≤ Nat.fib (2 * m + 2) := Nat.fib_mono (by omega)
    have hfib_pos : 0 < Nat.fib (2 * m + 2) := Nat.fib_pos.mpr (by omega)
    have ha_ne : a ≠ 0 := by
      have hle_q : (Nat.fib (2 * m + 1) : ℚ) ≤ (Nat.fib (2 * m + 2) : ℚ) := by
        exact_mod_cast hfib_le
      have hpos_q : (0 : ℚ) < (Nat.fib (2 * m + 2) : ℚ) := by exact_mod_cast hfib_pos
      have ha_pos : (0 : ℚ) < a := by dsimp [a]; linarith
      exact ha_pos.ne'
    have hexpand : ((3 - Real.goldenRatio) / 5) * Real.goldenRatio ^ (2 * (m + 1)) =
        (a : ℝ) * Real.goldenRatio + (b : ℝ) := by
      rw [hpow]
      dsimp [a, b]
      push_cast
      linear_combination -(Nat.fib (2 * m + 2) : ℝ) / 5 * Real.goldenRatio_sq
    rw [hexpand]
    exact (Real.goldenRatio_irrational.ratCast_mul ha_ne).add_ratCast b

/-- Absolute logarithmic Weil height $h(\varphi) = \frac{\log \varphi}{2}$ of `Real.goldenRatio`. -/
theorem absLogHeight₁_goldenRatio :
    NumberField.absLogHeight₁ Real.goldenRatio = Real.log Real.goldenRatio / 2 :=
  Pell.absLogHeight₁_goldenRatio

/-- Explicit upper bound $h\bigl(10 / (5 - \sqrt{5})\bigr) < 4 \log 10$ on the absolute logarithmic
Weil height of $\frac{10}{5 - \sqrt{5}}$. -/
theorem absLogHeight₁_ten_div_five_sub_sqrt_five_lt :
    NumberField.absLogHeight₁ ((10 : ℝ) / (5 - Real.sqrt 5)) < 4 * Real.log 10 := by
  rw [ten_div_five_sub_sqrt_five_eq]
  have hφ_alg : IsAlgebraic ℚ Real.goldenRatio := isIntegral_rat_goldenRatio.isAlgebraic
  have h2_alg : IsAlgebraic ℚ (2 : ℝ) := isAlgebraic_natCast 2
  have hadd := NumberField.absLogHeight₁_add_le hφ_alg h2_alg
  have h2_ht : NumberField.absLogHeight₁ (2 : ℝ) = Real.log 2 := by
    simpa using NumberField.absLogHeight₁_natCast (F := ℝ) 2
  rw [absLogHeight₁_goldenRatio, h2_ht] at hadd
  have hlog2 : Real.log 2 < Real.log 10 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlogφ : Real.log Real.goldenRatio < Real.log 10 :=
    Real.log_lt_log Real.goldenRatio_pos (Real.goldenRatio_lt_two.trans (by norm_num))
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  linarith

private lemma two_mul_log_two_lt_three_mul_log_goldenRatio :
    2 * Real.log 2 < 3 * Real.log Real.goldenRatio := by
  have h4_lt : (2 : ℝ) ^ 2 < Real.goldenRatio ^ 3 := by
    have hcube : Real.goldenRatio ^ 3 = 2 + Real.sqrt 5 := by
      calc Real.goldenRatio ^ 3
          = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
        _ = 2 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]; ring
        _ = 2 + Real.sqrt 5 := by rw [Real.goldenRatio]; ring
    have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hlog := Real.log_lt_log (by positivity) h4_lt
  simpa [Real.log_pow] using hlog

/-- For every integer $k \ge 2$, one has
$4 k \log \varphi + k \log (k + 1) < 4.5 k \log k$. -/
theorem four_mul_log_goldenRatio_add_lt_mul_log {k : ℕ} (hk : 2 ≤ k) :
    4 * (k : ℝ) * Real.log Real.goldenRatio + (k : ℝ) * Real.log ((k : ℝ) + 1) <
      4.5 * (k : ℝ) * Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hφ_lt : Real.goldenRatio < 13 / 8 := by
    rw [Real.goldenRatio]
    have hsqrt : Real.sqrt 5 < 9 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hpow_lt : Real.goldenRatio ^ 8 * ((k : ℝ) + 1) ^ 2 < (k : ℝ) ^ 9 := by
    have hφ8 : Real.goldenRatio ^ 8 < (13 / 8 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hφ_lt Real.goldenRatio_pos.le (by decide)
    rcases eq_or_lt_of_le hk with rfl | hk3
    · norm_num at hφ8 ⊢
      linarith
    · have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hφ8_k4 : Real.goldenRatio ^ 8 < (k : ℝ) ^ 4 := by
        have h81 : ((13 / 8 : ℝ) ^ 8) < (3 : ℝ) ^ 4 := by norm_num
        exact (hφ8.trans h81).trans_le (pow_le_pow_left₀ (by positivity) hk3_real 4)
      have hk1_sq : ((k : ℝ) + 1) ^ 2 < (k : ℝ) ^ 5 := by
        have hle : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hlt : 4 * (k : ℝ) ^ 2 < (k : ℝ) ^ 3 * (k : ℝ) ^ 2 := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          have h27 : (4 : ℝ) < (3 : ℝ) ^ 3 := by norm_num
          exact h27.trans_le (pow_le_pow_left₀ (by positivity) hk3_real 3)
        calc ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by linarith
          _ < (k : ℝ) ^ 3 * (k : ℝ) ^ 2 := hlt
          _ = (k : ℝ) ^ 5 := by ring
      calc Real.goldenRatio ^ 8 * ((k : ℝ) + 1) ^ 2
          < (k : ℝ) ^ 4 * (k : ℝ) ^ 5 :=
            _root_.mul_lt_mul'' hφ8_k4 hk1_sq (by positivity) (by positivity)
        _ = (k : ℝ) ^ 9 := by ring
  have hlog := Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    at hlog
  push_cast at hlog
  nlinarith

/-- Parametric logarithmic height bound for the $k$-generalized Pell Binet rational function
$f_k(\alpha) = \frac{\alpha - 1}{(k + 1)\alpha^2 - 3k\alpha + (k - 1)}$: for $k \ge 2$ and any
algebraic $\alpha \in (1, \varphi^2)$ with $h(\alpha) \le \frac{\log \alpha}{k}$,
$h(f_k(\alpha)) < 4 k \log \varphi + k \log (k + 1)$. -/
theorem absLogHeight₁_ratFunc_kPell_lt {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα_alg : IsAlgebraic ℚ α) (hα_gt : 1 < α) (hα_lt : α < Real.goldenRatio ^ 2)
    (hα_ht : NumberField.absLogHeight₁ α ≤ Real.log α / (k : ℝ)) :
    NumberField.absLogHeight₁
        ((α - 1) / (((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1))) <
      4 * (k : ℝ) * Real.log Real.goldenRatio + (k : ℝ) * Real.log ((k : ℝ) + 1) := by
  have hα_sub_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα_gt.ne'
  set D : ℝ := ((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1)
  have hquot : D / (α - 1) =
      (((k + 1 : ℕ) : ℝ) * α - ((2 * k - 1 : ℕ) : ℝ)) - (k : ℝ) / (α - 1) := by
    have h2k : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hα_sub_ne, Nat.cast_add, Nat.cast_one, h2k]
    dsimp [D]
    ring
  have hinv_ht : NumberField.absLogHeight₁ ((α - 1) / D) =
      NumberField.absLogHeight₁ (D / (α - 1)) := by
    rw [← NumberField.absLogHeight₁_inv (D / (α - 1)), inv_div]
  rw [hinv_ht, hquot]
  have hk1_alg : IsAlgebraic ℚ ((k + 1 : ℕ) : ℝ) := isAlgebraic_natCast (k + 1)
  have h2k1_alg : IsAlgebraic ℚ ((2 * k - 1 : ℕ) : ℝ) := isAlgebraic_natCast (2 * k - 1)
  have hk_alg : IsAlgebraic ℚ (k : ℝ) := isAlgebraic_natCast k
  have hα1_alg : IsAlgebraic ℚ (α - 1) := hα_alg.sub isAlgebraic_one
  have hterm1 : NumberField.absLogHeight₁ (((k + 1 : ℕ) : ℝ) * α - ((2 * k - 1 : ℕ) : ℝ)) ≤
      Real.log 2 + Real.log ((k : ℝ) + 1) + NumberField.absLogHeight₁ α +
        Real.log ((2 * k - 1 : ℕ) : ℝ) := by
    have hsub := NumberField.absLogHeight₁_sub_le (hk1_alg.mul hα_alg) h2k1_alg
    have hmul := NumberField.absLogHeight₁_mul_le hk1_alg hα_alg
    rw [NumberField.absLogHeight₁_natCast] at hsub
    rw [NumberField.absLogHeight₁_natCast, Nat.cast_add, Nat.cast_one] at hmul
    rw [Nat.cast_add, Nat.cast_one] at hsub ⊢
    linarith
  have hterm2 : NumberField.absLogHeight₁ ((k : ℝ) / (α - 1)) ≤
      Real.log (k : ℝ) + Real.log 2 + NumberField.absLogHeight₁ α := by
    have hdiv := absLogHeight₁_div_le hk_alg hα1_alg
    have hsub := NumberField.absLogHeight₁_sub_le hα_alg isAlgebraic_one
    rw [NumberField.absLogHeight₁_natCast] at hdiv
    rw [NumberField.absLogHeight₁_one, add_zero] at hsub
    linarith
  have htotal : NumberField.absLogHeight₁
        ((((k + 1 : ℕ) : ℝ) * α - ((2 * k - 1 : ℕ) : ℝ)) - (k : ℝ) / (α - 1)) ≤
      3 * Real.log 2 + Real.log ((k : ℝ) + 1) + Real.log ((2 * k - 1 : ℕ) : ℝ) +
        Real.log (k : ℝ) + 2 * NumberField.absLogHeight₁ α := by
    have hk_div_alg : IsAlgebraic ℚ ((k : ℝ) / (α - 1)) := by
      rw [div_eq_mul_inv]
      exact hk_alg.mul hα1_alg.inv
    have htop := NumberField.absLogHeight₁_sub_le
      ((hk1_alg.mul hα_alg).sub h2k1_alg) hk_div_alg
    linarith
  have hlogα_lt : Real.log α < 2 * Real.log Real.goldenRatio := by
    have h := Real.log_lt_log (by linarith) hα_lt
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have h2ht_lt : 2 * NumberField.absLogHeight₁ α < 2 * Real.log Real.goldenRatio := by
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlogα_pos : 0 < Real.log α := Real.log_pos hα_gt
    have hdiv_le : Real.log α / (k : ℝ) ≤ Real.log α / 2 :=
      div_le_div_of_nonneg_left hlogα_pos.le (by norm_num) hk_ge2
    linarith
  have h2log2 := two_mul_log_two_lt_three_mul_log_goldenRatio
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num at htotal ⊢
    linarith
  · have hk3_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hlog_k_lt : Real.log (k : ℝ) < Real.log ((k : ℝ) + 1) :=
      Real.log_lt_log (by positivity) (by linarith)
    have hlog_2k1_lt : Real.log ((2 * k - 1 : ℕ) : ℝ) < Real.log 2 + Real.log ((k : ℝ) + 1) := by
      have hcast_lt : ((2 * k - 1 : ℕ) : ℝ) < 2 * ((k : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linarith
      have hpos_2k1 : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * k - 1)
      simpa [Real.log_mul two_ne_zero (by positivity : (k : ℝ) + 1 ≠ 0)] using
        Real.log_lt_log hpos_2k1 hcast_lt
    have hlogk1_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
    have h3logk1 : 3 * Real.log ((k : ℝ) + 1) ≤ (k : ℝ) * Real.log ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hk3_real hlogk1_pos.le
    have h12logφ : 12 * Real.log Real.goldenRatio ≤ 4 * (k : ℝ) * Real.log Real.goldenRatio := by
      nlinarith
    linarith

/-- Combined logarithmic height bound $h(f_k(\alpha)) < 4.5 k \log k$ for $k \ge 2$ and algebraic
$\alpha \in (1, \varphi^2)$ with $h(\alpha) \le \frac{\log \alpha}{k}$. -/
theorem absLogHeight₁_ratFunc_kPell_lt_mul_log {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα_alg : IsAlgebraic ℚ α) (hα_gt : 1 < α) (hα_lt : α < Real.goldenRatio ^ 2)
    (hα_ht : NumberField.absLogHeight₁ α ≤ Real.log α / (k : ℝ)) :
    NumberField.absLogHeight₁
        ((α - 1) / (((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1))) <
      4.5 * (k : ℝ) * Real.log (k : ℝ) :=
  (absLogHeight₁_ratFunc_kPell_lt hk hα_alg hα_gt hα_lt hα_ht).trans
    (four_mul_log_goldenRatio_add_lt_mul_log hk)


/-! ### 3. Rosser–Schoenfeld Prime Bounds -/


/-- For every natural number $m \ge 2$, the one-indexed $m$-th prime satisfies $p_{m - 1} < m^2$. -/
theorem nth_prime_sub_one_lt_sq {m : ℕ} (hm : 2 ≤ m) :
    Nat.nth Nat.Prime (m - 1) < m ^ 2 := by
  by_cases hm6 : 6 ≤ m
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
    have hll_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hlog_pos
    have hlog_sqrt : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos)
    rw [Real.log_sqrt hm_pos.le] at hlog_sqrt
    have hsq_sqrt : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have hsum_lt : Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) < (m : ℝ) := by
      nlinarith [sq_nonneg (Real.sqrt (m : ℝ) - 2)]
    have hmul_lt : (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) < (m : ℝ) ^ 2 := by
      nlinarith
    have hrs := (Nat.nth_prime_sub_one_le_mul_log_add_log_log hm6).trans_lt hmul_lt
    exact_mod_cast hrs
  · interval_cases m
    · rw [show (2 : ℕ) - 1 = 1 from rfl, Nat.nth_prime_one_eq_three]; decide
    · rw [show (3 : ℕ) - 1 = 2 from rfl, Nat.nth_prime_two_eq_five]; decide
    · rw [show (4 : ℕ) - 1 = 3 from rfl, Nat.nth_prime_three_eq_seven]; decide
    · have hp4 : Nat.nth Nat.Prime 4 = 11 := by
        have hp11 : Nat.Prime 11 := by decide
        have hc11 : Nat.count Nat.Prime 11 = 4 := by decide
        exact hc11 ▸ Nat.nth_count hp11
      rw [show (5 : ℕ) - 1 = 4 from rfl, hp4]; decide

/-- Real-cast form of `nth_prime_sub_one_lt_sq`: for every $m \ge 2$,
$(p_{m - 1} : \mathbb{R}) < (m : \mathbb{R})^2$. -/
theorem cast_nth_prime_sub_one_lt_sq {m : ℕ} (hm : 2 ≤ m) :
    (Nat.nth Nat.Prime (m - 1) : ℝ) < (m : ℝ) ^ 2 := by
  exact_mod_cast nth_prime_sub_one_lt_sq hm

/-- Strict Rosser–Schoenfeld lower bound on the one-indexed $s$-th prime: for every $s \ge 2$,
$s \log s < p_{s - 1}$. -/
theorem mul_log_lt_nth_prime_sub_one {s : ℕ} (hs : 2 ≤ s) :
    (s : ℝ) * Real.log (s : ℝ) < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  refine lt_of_le_of_ne (Nat.mul_log_le_nth_prime_sub_one (by omega)) fun heq ↦ ?_
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hs_ne1 : (s : ℝ) ≠ 1 := by exact_mod_cast (by omega : s ≠ 1)
  have hirr : Irrational (Real.log (s : ℝ)) :=
    Real.irrational_log_of_isAlgebraic hs_pos hs_ne1 (isAlgebraic_natCast s)
  let q : ℚ := (Nat.nth Nat.Prime (s - 1) : ℚ) / (s : ℚ)
  have hlog_eq : Real.log (s : ℝ) = (q : ℝ) := by
    dsimp [q]
    push_cast
    rw [eq_div_iff hs_pos.ne', mul_comm]
    exact heq
  exact hirr.ne_rat q hlog_eq


/-! ### 4. Matveev Linear-Forms-in-Logarithms Specializations -/


/-- Matveev's lower bound for a nonzero multiplicative linear form
$\Gamma = \prod_{i=1}^t \gamma_i^{b_i} - 1 \ne 0$ of positive elements $\gamma_i \in E$ in a
finite-dimensional intermediate field $E \subseteq \mathbb{R}$ over $\mathbb{Q}$ of degree
$D = [E : \mathbb{Q}]$, with integer exponents $|b_i| \le B$ and height parameters
$\max\{D h(\gamma_i), |\log \gamma_i|, 0.16\} \le A_i$. -/
theorem log_abs_prod_zpow_sub_one_gt_of_mem
    {t : ℕ} (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ : Fin t → ℝ} {b : Fin t → ℤ} {B : ℝ} {A : Fin t → ℝ}
    (hγ_mem : ∀ i : Fin t, γ i ∈ E)
    (hγ_pos : ∀ i : Fin t, 0 < γ i)
    (hΓ : (∏ i : Fin t, γ i ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i))
        (max |Real.log (γ i)| 0.16) ≤ A i) :
    -1.4 * 30 ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
        (1 + Real.log (Module.finrank ℚ E)) * (1 + Real.log B) * (∏ i : Fin t, A i) <
      Real.log |(∏ i : Fin t, γ i ^ b i) - 1| := by
  let γE : Fin t → E := fun i ↦ ⟨γ i, hγ_mem i⟩
  have hmb := PaperLib.Real.satisfiesMatveevBound_of_ne_zero E (γ := γE) (b := b) (B := B) (A := A)
    hγ_pos (by rwa [PaperLib.Real.mulLinearFormSubOne_def]) hB hA
  rw [PaperLib.Real.satisfiesMatveevBound_iff, PaperLib.Real.matveevLowerBoundRHS_def,
    PaperLib.Real.mulLinearFormSubOne_def] at hmb
  linarith

/-- $(s + 2)$-factor Matveev lower bound for a nonzero form
$\Gamma = \bigl(\prod_{i=1}^s p_i^{\beta_i}\bigr) \gamma_1^{b_1} \gamma_2^{b_2} - 1 \ne 0$
combining $s$ positive natural numbers $p_i \ge 1$ with two positive elements $\gamma_1, \gamma_2$
of a finite-dimensional intermediate field $E \subseteq \mathbb{R}$ over $\mathbb{Q}$. -/
theorem log_abs_prod_pow_mul_zpow_mul_zpow_sub_one_gt
    {s : ℕ} (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {p β : Fin s → ℕ} {γ₁ γ₂ : ℝ} {b₁ b₂ : ℤ} {B A₀ A₁ A₂ : ℝ}
    (hp_pos : ∀ i : Fin s, 1 ≤ p i)
    (hγ₁_mem : γ₁ ∈ E) (hγ₂_mem : γ₂ ∈ E)
    (hγ₁_pos : 0 < γ₁) (hγ₂_pos : 0 < γ₂)
    (hΓ : (∏ i : Fin s, (p i : ℝ) ^ β i) * γ₁ ^ b₁ * γ₂ ^ b₂ - 1 ≠ 0)
    (hβ : ∀ i : Fin s, (β i : ℝ) ≤ B)
    (hb₁ : |(b₁ : ℝ)| ≤ B) (hb₂ : |(b₂ : ℝ)| ≤ B)
    (hA₀ : ∀ i : Fin s, max ((Module.finrank ℚ E : ℝ) * Real.log (p i)) 0.16 ≤ A₀)
    (hA₁ : max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ γ₁)
      (max |Real.log γ₁| 0.16) ≤ A₁)
    (hA₂ : max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ γ₂)
      (max |Real.log γ₂| 0.16) ≤ A₂) :
    -1.4 * 30 ^ (s + 5) * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
        (1 + Real.log (Module.finrank ℚ E)) * (1 + Real.log B) * (A₀ ^ s * A₁ * A₂) <
      Real.log |(∏ i : Fin s, (p i : ℝ) ^ β i) * γ₁ ^ b₁ * γ₂ ^ b₂ - 1| := by
  let γ : Fin (s + 2) → ℝ := Fin.addCases (fun i : Fin s ↦ (p i : ℝ)) ![γ₁, γ₂]
  let b : Fin (s + 2) → ℤ := Fin.addCases (fun i : Fin s ↦ (β i : ℤ)) ![b₁, b₂]
  let A : Fin (s + 2) → ℝ := Fin.addCases (fun _ : Fin s ↦ A₀) ![A₁, A₂]
  have hprod_γ : (∏ j : Fin (s + 2), γ j ^ b j) =
      (∏ i : Fin s, (p i : ℝ) ^ β i) * γ₁ ^ b₁ * γ₂ ^ b₂ := by
    rw [Fin.prod_univ_add, Fin.prod_univ_two]
    simp only [γ, b, Fin.addCases_left, Fin.addCases_right, zpow_natCast,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc]
  have hprod_A : (∏ j : Fin (s + 2), A j) = A₀ ^ s * A₁ * A₂ := by
    rw [Fin.prod_univ_add, Fin.prod_univ_two]
    simp [A, mul_assoc]
  have hmem : ∀ j : Fin (s + 2), γ j ∈ E := by
    refine Fin.addCases (fun i ↦ ?_) fun k ↦ ?_
    · simp only [γ, Fin.addCases_left]
      exact E.natCast_mem (p i)
    · simp only [γ, Fin.addCases_right]
      fin_cases k <;> assumption
  have hpos : ∀ j : Fin (s + 2), 0 < γ j := by
    refine Fin.addCases (fun i ↦ ?_) fun k ↦ ?_
    · simp only [γ, Fin.addCases_left]
      exact Nat.cast_pos.mpr (hp_pos i)
    · simp only [γ, Fin.addCases_right]
      fin_cases k <;> assumption
  have hB_all : ∀ j : Fin (s + 2), |(b j : ℝ)| ≤ B := by
    refine Fin.addCases (fun i ↦ ?_) fun k ↦ ?_
    · simp only [b, Fin.addCases_left, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (β i))]
      exact hβ i
    · simp only [b, Fin.addCases_right]
      fin_cases k
      · exact hb₁
      · exact hb₂
  have hD1 : (1 : ℝ) ≤ (Module.finrank ℚ E : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := E))
  have hA_all : ∀ j : Fin (s + 2),
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j))
        (max |Real.log (γ j)| 0.16) ≤ A j := by
    refine Fin.addCases (fun i ↦ ?_) fun k ↦ ?_
    · simp only [γ, A, Fin.addCases_left, NumberField.absLogHeight₁_natCast]
      have hlog_nn : 0 ≤ Real.log (p i : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (hp_pos i))
      rw [abs_of_nonneg hlog_nn]
      have hle_D : Real.log (p i : ℝ) ≤ (Module.finrank ℚ E : ℝ) * Real.log (p i : ℝ) :=
        le_mul_of_one_le_left hlog_nn hD1
      refine max_le ((le_max_left _ _).trans (hA₀ i)) (max_le ?_ ((le_max_right _ _).trans (hA₀ i)))
      exact hle_D.trans ((le_max_left _ _).trans (hA₀ i))
    · simp only [γ, A, Fin.addCases_right]
      fin_cases k
      · exact hA₁
      · exact hA₂
  have hbound := log_abs_prod_zpow_sub_one_gt_of_mem E hmem hpos (hprod_γ ▸ hΓ) hB_all hA_all
  rw [hprod_γ, hprod_A, show s + 2 + 3 = s + 5 by omega, Nat.cast_add, Nat.cast_ofNat] at hbound
  exact hbound

private lemma add_two_rpow_four_point_five_le {s : ℕ} (hs : 2 ≤ s) :
    ((s : ℝ) + 2) ^ (4.5 : ℝ) ≤ (2264 / 100 : ℝ) * (s : ℝ) ^ (4.5 : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hdiv_le : ((s : ℝ) + 2) / (s : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hs_pos]
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hrpow_eq : ((s : ℝ) + 2) ^ (4.5 : ℝ) =
      (((s : ℝ) + 2) / (s : ℝ)) ^ (4.5 : ℝ) * (s : ℝ) ^ (4.5 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hs_pos.le, div_mul_cancel₀ _ hs_pos.ne']
  have h2_rpow : (2 : ℝ) ^ (4.5 : ℝ) ≤ 2264 / 100 := by
    have hsplit : (2 : ℝ) ^ (4.5 : ℝ) = 16 * Real.sqrt 2 := by
      rw [show (4.5 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      norm_num
    have hsqrt2 : Real.sqrt 2 < 1415 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  rw [hrpow_eq]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)).trans h2_rpow) (by positivity)

/-- Explicit Matveev lower bound for the $k$-generalized Pell Binet linear form
$\Gamma_1 = \bigl(\prod_{i=1}^s p_i^{\beta_i}\bigr) \alpha^{-n} \gamma^{-1} - 1 \ne 0$ over any
finite-dimensional field $E \subseteq \mathbb{R}$ of degree $[E : \mathbb{Q}] \le k$ containing
$\alpha \in (1, \varphi^2)$ (with $h(\alpha) \le \frac{\log \alpha}{k}$) and $\gamma > 0$ (with
$|\log \gamma| \le 4.5 k^2 \log k$ and $h(\gamma) \le 4.5 k \log k$): for $n \ge 4$, $k \ge 2$,
$s \ge 2$, $1 \le p_i \le P$ ($P \ge 2$), and $\beta_i \le 1.4 n$,
$\log |\Gamma_1| > -1.7 \cdot 10^{10} \cdot 30^s s^{4.5} k^{4 + s} (\log k)^2 (\log P)^s \log n$. -/
theorem log_abs_kPell_matveev_gt
    {s k n P : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k) (hn : 4 ≤ n) (hP : 2 ≤ P)
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (hdeg : Module.finrank ℚ E ≤ k)
    {p β : Fin s → ℕ} {α γ : ℝ}
    (hp_pos : ∀ i : Fin s, 1 ≤ p i) (hp_le : ∀ i : Fin s, p i ≤ P)
    (hβ : ∀ i : Fin s, (β i : ℝ) ≤ 1.4 * (n : ℝ))
    (hα_mem : α ∈ E) (hγ_mem : γ ∈ E)
    (hα_gt : 1 < α) (hα_lt : α < Real.goldenRatio ^ 2)
    (hα_ht : NumberField.absLogHeight₁ α ≤ Real.log α / (k : ℝ))
    (hγ_pos : 0 < γ)
    (hγ_log : |Real.log γ| ≤ 4.5 * (k : ℝ) ^ 2 * Real.log (k : ℝ))
    (hγ_ht : NumberField.absLogHeight₁ γ ≤ 4.5 * (k : ℝ) * Real.log (k : ℝ))
    (hΓ₁ : (∏ i : Fin s, (p i : ℝ) ^ β i) * α ^ (-(n : ℤ)) * γ ^ (-1 : ℤ) - 1 ≠ 0) :
    -1.7 * 10 ^ 10 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
        (Real.log (k : ℝ)) ^ 2 * (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ) <
      Real.log |(∏ i : Fin s, (p i : ℝ) ^ β i) * α ^ (-(n : ℤ)) * γ ^ (-1 : ℤ) - 1| := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hP_real : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hD_le : (Module.finrank ℚ E : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdeg
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlogP_ge : Real.log 2 ≤ Real.log (P : ℝ) := Real.log_le_log (by norm_num) hP_real
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    exact h4 ▸ Real.log_le_log (by norm_num) hn_real
  have hA₀ : ∀ i : Fin s,
      max ((Module.finrank ℚ E : ℝ) * Real.log (p i : ℝ)) 0.16 ≤ (k : ℝ) * Real.log (P : ℝ) := by
    intro i
    have hpi_le : Real.log (p i : ℝ) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp_pos i) (by exact_mod_cast hp_le i)
    refine max_le ?_ (by nlinarith)
    exact mul_le_mul hD_le hpi_le (Real.log_nonneg (Nat.one_le_cast.mpr (hp_pos i))) (by positivity)
  have hlogα_lt1 : Real.log α < 1 := by
    have hφ2_lt_e : Real.goldenRatio ^ 2 < Real.exp 1 := by
      rw [Real.goldenRatio_sq, Real.goldenRatio]
      have hsqrt5 : Real.sqrt 5 < 224 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith [Real.exp_one_gt_d9]
    exact (Real.log_lt_iff_lt_exp (by linarith)).mpr (hα_lt.trans hφ2_lt_e)
  have hA₁ : max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ α)
      (max |Real.log α| 0.16) ≤ 1 := by
    have hlogα_pos : 0 < Real.log α := Real.log_pos hα_gt
    have hD_ht : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ α ≤ 1 := by
      calc (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ α
          ≤ (k : ℝ) * (Real.log α / (k : ℝ)) :=
            mul_le_mul hD_le hα_ht (NumberField.zero_le_absLogHeight₁ α) (by positivity)
        _ = Real.log α := mul_div_cancel₀ _ (by positivity)
        _ ≤ 1 := hlogα_lt1.le
    rw [abs_of_pos hlogα_pos]
    exact max_le hD_ht (max_le hlogα_lt1.le (by norm_num))
  have hA₂ : max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ γ)
      (max |Real.log γ| 0.16) ≤ 4.5 * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
    have hD_ht : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ γ ≤
        4.5 * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
      calc (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ γ
          ≤ (k : ℝ) * (4.5 * (k : ℝ) * Real.log (k : ℝ)) :=
            mul_le_mul hD_le hγ_ht (NumberField.zero_le_absLogHeight₁ γ) (by positivity)
        _ = 4.5 * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by ring
    exact max_le hD_ht (max_le hγ_log (by nlinarith))
  have hbn : |((-(n : ℤ) : ℤ) : ℝ)| ≤ 1.4 * (n : ℝ) := by
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    linarith
  have hmat := log_abs_prod_pow_mul_zpow_mul_zpow_sub_one_gt E hp_pos hα_mem hγ_mem
    (by linarith) hγ_pos hΓ₁ hβ hbn (by norm_num; linarith) hA₀ hA₁ hA₂
  have h1_add_logD :
      1 + Real.log (Module.finrank ℚ E : ℝ) ≤ (245 / 100 : ℝ) * Real.log (k : ℝ) := by
    have hlogD_le : Real.log (Module.finrank ℚ E : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := E))) hD_le
    nlinarith
  have h1_add_logB : 1 + Real.log (1.4 * (n : ℝ)) ≤ (198 / 100 : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hlog14 : Real.log (1.4 : ℝ) < 35 / 100 := by
      have hsq : (1.4 : ℝ) ^ (2 : ℕ) < 2 := by norm_num
      have h := Real.log_lt_log (by norm_num) hsq
      rw [Real.log_pow] at h
      linarith
    nlinarith
  have hs_rpow := add_two_rpow_four_point_five_le hs
  have hD_sq : (Module.finrank ℚ E : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 2
  have h1_logD_nn : 0 ≤ 1 + Real.log (Module.finrank ℚ E : ℝ) := by
    have : (1 : ℝ) ≤ (Module.finrank ℚ E : ℝ) :=
      Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := E))
    linarith [Real.log_nonneg this]
  have h1_logB_nn : 0 ≤ 1 + Real.log (1.4 * (n : ℝ)) :=
    by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1.4 * (n : ℝ))]
  have hprod_bound :
      1.4 * 30 ^ (s + 5) * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
          (1 + Real.log (Module.finrank ℚ E)) * (1 + Real.log (1.4 * (n : ℝ))) *
          (((k : ℝ) * Real.log (P : ℝ)) ^ s * 1 * (4.5 * (k : ℝ) ^ 2 * Real.log (k : ℝ))) <
        1.7 * 10 ^ 10 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
          (Real.log (k : ℝ)) ^ 2 * (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ) := by
    have hpow_k : ((k : ℝ) * Real.log (P : ℝ)) ^ s = (k : ℝ) ^ s * (Real.log (P : ℝ)) ^ s :=
      mul_pow _ _ _
    have h30 : (30 : ℝ) ^ (s + 5) = 30 ^ 5 * 30 ^ s := by rw [pow_add, mul_comm]
    have hk4s : (k : ℝ) ^ (4 + s) = (k : ℝ) ^ 2 * (k : ℝ) ^ s * (k : ℝ) ^ 2 := by
      rw [show 4 + s = 2 + s + 2 by omega, pow_add, pow_add]
    have hcore :
        ((s : ℝ) + 2) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
            (1 + Real.log (Module.finrank ℚ E)) * (1 + Real.log (1.4 * (n : ℝ))) ≤
          ((2264 / 100 : ℝ) * (s : ℝ) ^ (4.5 : ℝ)) * (k : ℝ) ^ 2 *
            ((245 / 100 : ℝ) * Real.log (k : ℝ)) * ((198 / 100 : ℝ) * Real.log (n : ℝ)) := by
      gcongr
    have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
    have hlogP_pos : 0 < Real.log (P : ℝ) := by linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hpos_tail : 0 < (30 : ℝ) ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
        (Real.log (k : ℝ)) ^ 2 * (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ) := by positivity
    rw [hpow_k, h30, mul_one]
    have hstep1 :
        1.4 * (30 ^ 5 * (30 : ℝ) ^ s) * ((s : ℝ) + 2) ^ (4.5 : ℝ) *
            (Module.finrank ℚ E : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ E)) *
            (1 + Real.log (1.4 * (n : ℝ))) *
            ((k : ℝ) ^ s * (Real.log (P : ℝ)) ^ s * (4.5 * (k : ℝ) ^ 2 * Real.log (k : ℝ))) ≤
          (1.4 * 30 ^ 5 * (2264 / 100) * (245 / 100) * (198 / 100) * 4.5) *
            ((30 : ℝ) ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
              (Real.log (k : ℝ)) ^ 2 * (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ)) := by
      rw [hk4s]
      have hpos_rest : 0 ≤ (1.4 * 30 ^ 5 * (30 : ℝ) ^ s) *
          ((k : ℝ) ^ s * (Real.log (P : ℝ)) ^ s * (4.5 * (k : ℝ) ^ 2 * Real.log (k : ℝ))) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right hcore hpos_rest
      linarith
    have hcoeff : (1.4 * 30 ^ 5 * (2264 / 100) * (245 / 100) * (198 / 100) * 4.5 : ℝ) <
        1.7 * 10 ^ 10 := by norm_num
    have hstep2 := mul_lt_mul_of_pos_right hcoeff hpos_tail
    linarith
  linarith

private lemma goldenField_matveev_form_ne_zero {s n : ℕ} (p β : Fin s → ℕ) :
    (∏ i : Fin s, (p i : ℝ) ^ β i) * Real.goldenRatio ^ (-(2 * (n : ℤ))) *
      ((10 : ℝ) / (5 - Real.sqrt 5)) ^ (1 : ℤ) - 1 ≠ 0 := by
  intro hzero
  have heq1 : (∏ i : Fin s, (p i : ℝ) ^ β i) * Real.goldenRatio ^ (-(2 * (n : ℤ))) *
      ((10 : ℝ) / (5 - Real.sqrt 5)) = 1 := by
    simpa using sub_eq_zero.mp hzero
  have hsqrt_lt : Real.sqrt 5 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5_ne : (5 : ℝ) - Real.sqrt 5 ≠ 0 := sub_ne_zero.mpr hsqrt_lt.ne'
  have hφ_pow_ne : Real.goldenRatio ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hzpow : Real.goldenRatio ^ (-(2 * (n : ℤ))) * Real.goldenRatio ^ (2 * n) = 1 := by
    rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      inv_mul_cancel₀ hφ_pow_ne]
  have hrat_eq : ((5 - Real.sqrt 5) / 10) * Real.goldenRatio ^ (2 * n) =
      (((∏ i : Fin s, p i ^ β i : ℕ) : ℚ) : ℝ) := by
    push_cast
    calc ((5 - Real.sqrt 5) / 10) * Real.goldenRatio ^ (2 * n)
        = 1 * (((5 - Real.sqrt 5) / 10) * Real.goldenRatio ^ (2 * n)) := (one_mul _).symm
      _ = ((∏ i : Fin s, (p i : ℝ) ^ β i) * Real.goldenRatio ^ (-(2 * (n : ℤ))) *
            ((10 : ℝ) / (5 - Real.sqrt 5))) *
            (((5 - Real.sqrt 5) / 10) * Real.goldenRatio ^ (2 * n)) := by rw [heq1]
      _ = (∏ i : Fin s, (p i : ℝ) ^ β i) *
            (Real.goldenRatio ^ (-(2 * (n : ℤ))) * Real.goldenRatio ^ (2 * n)) *
            (((10 : ℝ) / (5 - Real.sqrt 5)) * ((5 - Real.sqrt 5) / 10)) := by ring
      _ = ∏ i : Fin s, (p i : ℝ) ^ β i := by
            rw [hzpow, div_mul_div_cancel₀ h5_ne, div_self (by norm_num), mul_one, mul_one]
  exact (irrational_five_sub_sqrt_five_div_ten_mul_goldenRatio_pow n).ne_rat
    (∏ i : Fin s, p i ^ β i : ℕ) hrat_eq

private lemma log_goldenRatio_bounds :
    (16 / 100 : ℝ) ≤ Real.log Real.goldenRatio ∧ Real.log Real.goldenRatio < 502 / 1000 := by
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (16 / 100 : ℝ) < Real.goldenRatio := by
      have hle := Real.exp_bound (x := (16 / 100 : ℝ)) (by norm_num) (n := 3) (by decide)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hle
      norm_num [Nat.factorial] at hle
      have hlt : Real.exp (16 / 100 : ℝ) < 12 / 10 := by linarith [abs_le.mp hle]
      have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      exact hlt.trans (by rw [Real.goldenRatio]; linarith)
    exact (Real.lt_log_iff_exp_lt Real.goldenRatio_pos).mpr hexp |>.le
  · have h2log :
        2 * Real.log Real.goldenRatio = Real.log 2 + Real.log (Real.goldenRatio ^ 2 / 2) := by
      rw [← Real.log_mul two_ne_zero (by positivity), mul_div_cancel₀ _ two_ne_zero, Real.log_pow]
      norm_num
    have hrem : Real.log (Real.goldenRatio ^ 2 / 2) ≤ Real.goldenRatio ^ 2 / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hφ2_lt : Real.goldenRatio ^ 2 < 262 / 100 := by
      rw [Real.goldenRatio_sq, Real.goldenRatio]
      have hsqrt5 : Real.sqrt 5 < 224 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    linarith [Real.log_two_lt_d9]

/-- Explicit Matveev lower bound over `goldenField` ($\mathbb{Q}(\varphi)$, degree $2$) for
$\Gamma_2 = \bigl(\prod_{i=1}^s p_i^{\beta_i}\bigr) \frac{10}{5 - \sqrt{5}} \varphi^{-2n} - 1$:
for $s \ge 2$, $n \ge 4$, $1 \le p_i \le P$ ($P \ge 2$), and $\beta_i \le 2n$, one automatically
has $\Gamma_2 \ne 0$ and
$\log |\Gamma_2| > -1.1 \cdot 10^{11} \cdot 60^s s^{4.5} (\log P)^s \log n$. -/
theorem log_abs_goldenField_matveev_gt
    {s n P : ℕ} (hs : 2 ≤ s) (hn : 4 ≤ n) (hP : 2 ≤ P)
    {p β : Fin s → ℕ}
    (hp_pos : ∀ i : Fin s, 1 ≤ p i) (hp_le : ∀ i : Fin s, p i ≤ P)
    (hβ : ∀ i : Fin s, (β i : ℝ) ≤ 2 * (n : ℝ)) :
    -1.1 * 10 ^ 11 * 60 ^ s * (s : ℝ) ^ (4.5 : ℝ) *
        (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ) <
      Real.log |(∏ i : Fin s, (p i : ℝ) ^ β i) * Real.goldenRatio ^ (-(2 * (n : ℤ))) *
        ((10 : ℝ) / (5 - Real.sqrt 5)) - 1| := by
  have hΓ₂_ne := goldenField_matveev_form_ne_zero (n := n) p β
  obtain ⟨hlogφ_ge, hlogφ_lt⟩ := log_goldenRatio_bounds
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hP_real : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogP_ge : Real.log 2 ≤ Real.log (P : ℝ) := Real.log_le_log (by norm_num) hP_real
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    exact h4 ▸ Real.log_le_log (by norm_num) hn_real
  have hA₀ : ∀ i : Fin s,
      max ((Module.finrank ℚ goldenField : ℝ) * Real.log (p i : ℝ)) 0.16 ≤
        2 * Real.log (P : ℝ) := by
    intro i
    rw [finrank_goldenField, Nat.cast_ofNat]
    have hpi_le : Real.log (p i : ℝ) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp_pos i) (by exact_mod_cast hp_le i)
    exact max_le (by linarith) (by linarith)
  have hA₁ : max ((Module.finrank ℚ goldenField : ℝ) * NumberField.absLogHeight₁ Real.goldenRatio)
      (max |Real.log Real.goldenRatio| 0.16) ≤ Real.log Real.goldenRatio := by
    rw [finrank_goldenField, Nat.cast_ofNat, absLogHeight₁_goldenRatio,
      abs_of_pos (Real.log_pos Real.one_lt_goldenRatio)]
    exact max_le (by linarith) (max_le le_rfl (by linarith))
  have hγ2_pos : 0 < (10 : ℝ) / (5 - Real.sqrt 5) := by
    rw [ten_div_five_sub_sqrt_five_eq]; linarith [Real.goldenRatio_pos]
  have hA₂ : max ((Module.finrank ℚ goldenField : ℝ) *
        NumberField.absLogHeight₁ ((10 : ℝ) / (5 - Real.sqrt 5)))
      (max |Real.log ((10 : ℝ) / (5 - Real.sqrt 5))| 0.16) ≤ 8 * Real.log 10 := by
    rw [finrank_goldenField, Nat.cast_ofNat]
    have hht := absLogHeight₁_ten_div_five_sub_sqrt_five_lt
    have hgt1 : 1 < (10 : ℝ) / (5 - Real.sqrt 5) := by
      rw [ten_div_five_sub_sqrt_five_eq]; linarith [Real.goldenRatio_pos]
    have hlt10 : (10 : ℝ) / (5 - Real.sqrt 5) < 10 := by
      rw [ten_div_five_sub_sqrt_five_eq]; linarith [Real.goldenRatio_lt_two]
    have hlog_lt : Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) < Real.log 10 :=
      Real.log_lt_log hγ2_pos hlt10
    have hlog10_gt1 : 1 < Real.log 10 := by
      have : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr this
    rw [abs_of_pos (Real.log_pos hgt1)]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hbn : |((-(2 * (n : ℤ)) : ℤ) : ℝ)| ≤ 2 * (n : ℝ) := by
    rw [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, abs_neg,
      abs_of_nonneg (by positivity)]
  have hmat := log_abs_prod_pow_mul_zpow_mul_zpow_sub_one_gt goldenField hp_pos
    goldenRatio_mem_goldenField ten_div_five_sub_sqrt_five_mem_goldenField
    Real.goldenRatio_pos hγ2_pos hΓ₂_ne hβ hbn (by norm_num; linarith) hA₀ hA₁ hA₂
  rw [zpow_one, finrank_goldenField, Nat.cast_ofNat] at hmat
  have hlog10_lt : Real.log 10 < 233 / 100 := by
    have hsplit : Real.log (10 : ℝ) = 3 * Real.log 2 + Real.log (10 / 8) := by
      rw [show (10 : ℝ) = 2 ^ (3 : ℕ) * (10 / 8) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have hrem : Real.log (10 / 8 : ℝ) ≤ 10 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have h1_log2n : 1 + Real.log (2 * (n : ℝ)) ≤ (223 / 100 : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    nlinarith
  have hs_rpow := add_two_rpow_four_point_five_le hs
  have h1_log2 : 1 + Real.log (2 : ℝ) ≤ 170 / 100 := by linarith
  have hprod_log : Real.log Real.goldenRatio * (8 * Real.log 10) ≤
      (502 / 1000 : ℝ) * (8 * (233 / 100)) := by
    have hlog10_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    nlinarith [Real.log_pos Real.one_lt_goldenRatio]
  have hcore :
      ((s : ℝ) + 2) ^ (4.5 : ℝ) * (1 + Real.log (2 : ℝ)) * (1 + Real.log (2 * (n : ℝ))) *
          (Real.log Real.goldenRatio * (8 * Real.log 10)) ≤
        ((2264 / 100 : ℝ) * (s : ℝ) ^ (4.5 : ℝ)) * (170 / 100) *
          ((223 / 100 : ℝ) * Real.log (n : ℝ)) * ((502 / 1000 : ℝ) * (8 * (233 / 100))) := by
    have h1_nn : 0 ≤ 1 + Real.log (2 : ℝ) := by positivity
    have h2_nn : 0 ≤ 1 + Real.log (2 * (n : ℝ)) :=
      by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ))]
    have h3_nn : 0 ≤ Real.log Real.goldenRatio * (8 * Real.log 10) := by
      exact mul_nonneg (Real.log_nonneg Real.one_lt_goldenRatio.le) (by positivity)
    gcongr
  have h60 : (30 : ℝ) ^ (s + 5) * (2 * Real.log (P : ℝ)) ^ s =
      30 ^ 5 * (60 : ℝ) ^ s * (Real.log (P : ℝ)) ^ s := by
    rw [pow_add, mul_pow]
    have h30_2 : (30 : ℝ) ^ s * (2 : ℝ) ^ s = (60 : ℝ) ^ s := by
      rw [← mul_pow]; norm_num
    linear_combination 30 ^ 5 * (Real.log (P : ℝ)) ^ s * h30_2
  have hlogP_pos : 0 < Real.log (P : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hpos_tail : 0 < (60 : ℝ) ^ s * (s : ℝ) ^ (4.5 : ℝ) *
      (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ) := by positivity
  have hstep1 :
      1.4 * 30 ^ (s + 5) * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
          (1 + Real.log (2 : ℝ)) * (1 + Real.log (2 * (n : ℝ))) *
          ((2 * Real.log (P : ℝ)) ^ s * Real.log Real.goldenRatio * (8 * Real.log 10)) ≤
        (1.4 * 30 ^ 5 * 4 * (2264 / 100) * (170 / 100) * (223 / 100) *
          ((502 / 1000) * (8 * (233 / 100)))) *
          ((60 : ℝ) ^ s * (s : ℝ) ^ (4.5 : ℝ) * (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ)) := by
    have hpos_60 : 0 ≤ 1.4 * 30 ^ 5 * 4 * (60 : ℝ) ^ s * (Real.log (P : ℝ)) ^ s := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcore hpos_60
    have hlhs :
        1.4 * 30 ^ (s + 5) * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (2 : ℝ) ^ 2 *
            (1 + Real.log (2 : ℝ)) * (1 + Real.log (2 * (n : ℝ))) *
            ((2 * Real.log (P : ℝ)) ^ s * Real.log Real.goldenRatio * (8 * Real.log 10)) =
          1.4 * 30 ^ 5 * 4 * (60 : ℝ) ^ s * (Real.log (P : ℝ)) ^ s *
            (((s : ℝ) + 2) ^ (4.5 : ℝ) * (1 + Real.log (2 : ℝ)) * (1 + Real.log (2 * (n : ℝ))) *
              (Real.log Real.goldenRatio * (8 * Real.log 10))) := by
      linear_combination
        1.4 * 4 * ((s : ℝ) + 2) ^ (4.5 : ℝ) * (1 + Real.log (2 : ℝ)) *
          (1 + Real.log (2 * (n : ℝ))) * (Real.log Real.goldenRatio * (8 * Real.log 10)) * h60
    rw [hlhs]
    linarith
  have hcoeff :
      (1.4 * 30 ^ 5 * 4 * (2264 / 100) * (170 / 100) * (223 / 100) *
        ((502 / 1000) * (8 * (233 / 100))) : ℝ) < 1.1 * 10 ^ 11 := by norm_num
  have hstep2 := mul_lt_mul_of_pos_right hcoeff hpos_tail
  linarith

end Papers.arxiv_2504_19052
