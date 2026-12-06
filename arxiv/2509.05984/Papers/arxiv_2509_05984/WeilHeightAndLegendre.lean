module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, "Tribonacci-Lucas numbers
   that are palindromic concatenations of two distinct repdigits", arXiv:2509.05984,
   https://arxiv.org/abs/2509.05984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.NumberTheory.Height.NumberField

import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.AdjoinPair

/-!
# Weil Height Bounds and Legendre's Continued-Fraction Criterion

Logarithmic Weil height identities and inequalities together with continued-fraction partial
quotients and Legendre's approximation criterion from Sections 2.2 and 2.3 of Mahadi Ddamulira,
*"Tribonacci-Lucas numbers that are palindromic concatenations of two distinct repdigits"*
(`arXiv:2509.05984v1`), formalized under standard Lean axioms.

## Main declarations

* **Weil height**: `Papers.arxiv_2509_05984.absLogHeight₁_rat_reduced`,
  `Papers.arxiv_2509_05984.absLogHeight₁_div_int_le`,
  `Papers.arxiv_2509_05984.absLogHeight₁_neg`,
  `Papers.arxiv_2509_05984.absLogHeight₁_zpow_elem`,
  `Papers.arxiv_2509_05984.absLogHeight₁_add_le_of_isAlgebraic`,
  `Papers.arxiv_2509_05984.absLogHeight₁_sub_le_of_isAlgebraic`,
  `Papers.arxiv_2509_05984.absLogHeight₁_mul_le_of_isAlgebraic`,
  `Papers.arxiv_2509_05984.absLogHeight₁_div_le_of_isAlgebraic`,
  `Papers.arxiv_2509_05984.absLogHeight₁_add_le`,
  `Papers.arxiv_2509_05984.absLogHeight₁_sub_le`,
  `Papers.arxiv_2509_05984.absLogHeight₁_mul_le`,
  `Papers.arxiv_2509_05984.absLogHeight₁_div_le`.
* **Legendre**: `Papers.arxiv_2509_05984.cfPartialQuotient`,
  `Papers.arxiv_2509_05984.cfMaxPartialQuotient`,
  `Papers.arxiv_2509_05984.legendre_convergent_of_lt`,
  `Papers.arxiv_2509_05984.legendre_lower_bound_of_lt_den`.

## Source correspondence

* Section 2.2, `\label{heights}` (`lines 124–132`): `absLogHeight₁_rat_reduced`,
  `absLogHeight₁_div_int_le`, `absLogHeight₁_add_le`, `absLogHeight₁_sub_le`,
  `absLogHeight₁_mul_le`, `absLogHeight₁_div_le`, `absLogHeight₁_zpow_elem`.
* Section 2.3, `\label{lg}` (`lines 172–183`): `cfPartialQuotient`, `cfMaxPartialQuotient`,
  `legendre_convergent_of_lt`, `legendre_lower_bound_of_lt_den`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05984

/-! ### 1. Logarithmic Weil height properties -/

section WeilHeight

/-- For a reduced rational `p / q` (`0 < q`, `gcd(|p|, q) = 1`),
`h(p / q) = log (max |p| q)`. -/
theorem absLogHeight₁_rat_reduced {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    NumberField.absLogHeight₁ ((p : ℝ) / (q : ℝ)) = Real.log (max (|p| : ℝ) (q : ℝ)) := by
  have hcast : ((p : ℝ) / (q : ℝ)) = (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) := by push_cast; rfl
  have hcopZ : IsCoprime p (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hq_abs : |(q : ℝ)| = (q : ℝ) := abs_of_pos (Nat.cast_pos.mpr hq)
  rw [hcast, NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁]
  have hm := Rat.mulHeight₁_intCast_div_of_isCoprime hcopZ
  push_cast at hm ⊢; rw [hm, hq_abs]

/-- For any integer `p` and `0 < q`, `h(p / q) ≤ log (max |p| q)`. -/
theorem absLogHeight₁_div_int_le (p : ℤ) {q : ℕ} (hq : 0 < q) :
    NumberField.absLogHeight₁ ((p : ℝ) / (q : ℝ)) ≤ Real.log (max (|p| : ℝ) (q : ℝ)) := by
  have hcast : ((p : ℝ) / (q : ℝ)) = (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) := by push_cast; rfl
  have hq_abs : |(q : ℝ)| = (q : ℝ) := abs_of_pos (Nat.cast_pos.mpr hq)
  rw [hcast, NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁]
  have hm := Rat.mulHeight₁_intCast_div_le p (Nat.cast_ne_zero.mpr hq.ne')
  push_cast at hm ⊢; rw [hq_abs] at hm
  exact Real.log_le_log (Height.mulHeight₁_pos _) hm

section CharZeroField

variable {F : Type*} [Field F] [CharZero F]

/-- Negation preserves the absolute logarithmic Weil height in any field of characteristic
zero. -/
@[scoped simp] theorem absLogHeight₁_neg (η : F) :
    NumberField.absLogHeight₁ (-η) = NumberField.absLogHeight₁ η := by
  by_cases hη : IsAlgebraic ℚ η
  · obtain ⟨K, _, a, -, rfl, -⟩ := TauCeti.exists_numberField_mem hη hη
    change NumberField.absLogHeight₁ ((algebraMap K F) (-a)) =
      NumberField.absLogHeight₁ ((algebraMap K F) a)
    rw [NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_map,
      NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div, Height.logHeight₁_neg]
  · have hint : ¬IsIntegral ℚ η := fun h ↦ hη h.isAlgebraic
    have hneg : ¬IsIntegral ℚ (-η) := fun h ↦ hint (by simpa using h.neg)
    simp [NumberField.absLogHeight₁, NumberField.absMulHeight₁, hint, hneg]

/-- Raising an element to an integer power `s` scales its absolute logarithmic height by
`|s|`. -/
@[scoped simp] theorem absLogHeight₁_zpow_elem (η : F) (s : ℤ) :
    NumberField.absLogHeight₁ (η ^ s) = |(s : ℝ)| * NumberField.absLogHeight₁ η := by
  cases s with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, NumberField.absLogHeight₁_pow, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  | negSucc n =>
    rw [zpow_negSucc, NumberField.absLogHeight₁_inv, NumberField.absLogHeight₁_pow]
    have hneg : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hneg, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]

/-- For algebraic elements `η₁, η₂`, `h(η₁ + η₂) ≤ h(η₁) + h(η₂) + log 2`. -/
theorem absLogHeight₁_add_le_of_isAlgebraic {η₁ η₂ : F}
    (h₁ : IsAlgebraic ℚ η₁) (h₂ : IsAlgebraic ℚ η₂) :
    NumberField.absLogHeight₁ (η₁ + η₂) ≤
      NumberField.absLogHeight₁ η₁ + NumberField.absLogHeight₁ η₂ + Real.log 2 := by
  obtain ⟨K, _, a, b, rfl, rfl⟩ := TauCeti.exists_numberField_mem h₁ h₂
  change NumberField.absLogHeight₁ ((algebraMap K F) (a + b)) ≤
    NumberField.absLogHeight₁ ((algebraMap K F) a) +
      NumberField.absLogHeight₁ ((algebraMap K F) b) + Real.log 2
  rw [NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_map,
    NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div]
  have hd : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_add_le a b
  rw [NumberField.totalWeight_eq_finrank] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hd.le
  have hsplit : ((Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight₁ a +
      Height.logHeight₁ b) / Module.finrank ℚ K =
      Height.logHeight₁ a / Module.finrank ℚ K +
        Height.logHeight₁ b / Module.finrank ℚ K + Real.log 2 := by field_simp [hd.ne']; ring
  linarith

/-- For algebraic elements `η₁, η₂`, `h(η₁ - η₂) ≤ h(η₁) + h(η₂) + log 2`. -/
theorem absLogHeight₁_sub_le_of_isAlgebraic {η₁ η₂ : F}
    (h₁ : IsAlgebraic ℚ η₁) (h₂ : IsAlgebraic ℚ η₂) :
    NumberField.absLogHeight₁ (η₁ - η₂) ≤
      NumberField.absLogHeight₁ η₁ + NumberField.absLogHeight₁ η₂ + Real.log 2 := by
  rw [sub_eq_add_neg, ← absLogHeight₁_neg η₂]
  exact absLogHeight₁_add_le_of_isAlgebraic h₁ h₂.neg

/-- For algebraic elements `η₁, η₂`, `h(η₁ * η₂) ≤ h(η₁) + h(η₂)`. -/
theorem absLogHeight₁_mul_le_of_isAlgebraic {η₁ η₂ : F}
    (h₁ : IsAlgebraic ℚ η₁) (h₂ : IsAlgebraic ℚ η₂) :
    NumberField.absLogHeight₁ (η₁ * η₂) ≤
      NumberField.absLogHeight₁ η₁ + NumberField.absLogHeight₁ η₂ := by
  obtain ⟨K, _, a, b, rfl, rfl⟩ := TauCeti.exists_numberField_mem h₁ h₂
  change NumberField.absLogHeight₁ ((algebraMap K F) (a * b)) ≤
    NumberField.absLogHeight₁ ((algebraMap K F) a) +
      NumberField.absLogHeight₁ ((algebraMap K F) b)
  rw [NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_map,
    NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)

/-- For algebraic elements `η₁, η₂`, `h(η₁ / η₂) ≤ h(η₁) + h(η₂)`. -/
theorem absLogHeight₁_div_le_of_isAlgebraic {η₁ η₂ : F}
    (h₁ : IsAlgebraic ℚ η₁) (h₂ : IsAlgebraic ℚ η₂) :
    NumberField.absLogHeight₁ (η₁ / η₂) ≤
      NumberField.absLogHeight₁ η₁ + NumberField.absLogHeight₁ η₂ := by
  rw [div_eq_mul_inv, ← NumberField.absLogHeight₁_inv η₂]
  exact absLogHeight₁_mul_le_of_isAlgebraic h₁ h₂.isIntegral.inv.isAlgebraic

end CharZeroField

section FiniteExtension

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- In any finite extension of `ℚ`, `h(η₁ + η₂) ≤ h(η₁) + h(η₂) + log 2`. -/
theorem absLogHeight₁_add_le (η₁ η₂ : K) :
    NumberField.absLogHeight₁ (η₁ + η₂) ≤
      NumberField.absLogHeight₁ η₁ + NumberField.absLogHeight₁ η₂ + Real.log 2 :=
  absLogHeight₁_add_le_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic η₁)
    (Algebra.IsAlgebraic.isAlgebraic η₂)

/-- In any finite extension of `ℚ`, `h(η₁ - η₂) ≤ h(η₁) + h(η₂) + log 2`. -/
theorem absLogHeight₁_sub_le (η₁ η₂ : K) :
    NumberField.absLogHeight₁ (η₁ - η₂) ≤
      NumberField.absLogHeight₁ η₁ + NumberField.absLogHeight₁ η₂ + Real.log 2 :=
  absLogHeight₁_sub_le_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic η₁)
    (Algebra.IsAlgebraic.isAlgebraic η₂)

/-- In any finite extension of `ℚ`, `h(η₁ * η₂) ≤ h(η₁) + h(η₂)`. -/
theorem absLogHeight₁_mul_le (η₁ η₂ : K) :
    NumberField.absLogHeight₁ (η₁ * η₂) ≤
      NumberField.absLogHeight₁ η₁ + NumberField.absLogHeight₁ η₂ :=
  absLogHeight₁_mul_le_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic η₁)
    (Algebra.IsAlgebraic.isAlgebraic η₂)

/-- In any finite extension of `ℚ`, `h(η₁ / η₂) ≤ h(η₁) + h(η₂)`. -/
theorem absLogHeight₁_div_le (η₁ η₂ : K) :
    NumberField.absLogHeight₁ (η₁ / η₂) ≤
      NumberField.absLogHeight₁ η₁ + NumberField.absLogHeight₁ η₂ :=
  absLogHeight₁_div_le_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic η₁)
    (Algebra.IsAlgebraic.isAlgebraic η₂)

end FiniteExtension

end WeilHeight

/-! ### 2. Continued-fraction partial quotients and Legendre's criterion -/

section Legendre

/-- The `i`-th partial quotient `aᵢ` of the regular continued fraction expansion of `κ`,
defaulting to `0` past termination when `κ` is rational. -/
noncomputable def cfPartialQuotient (κ : ℝ) (i : ℕ) : ℤ :=
  ((GenContFract.IntFractPair.stream κ i).map GenContFract.IntFractPair.b).getD 0

theorem cfPartialQuotient_def (κ : ℝ) (i : ℕ) :
    cfPartialQuotient κ i =
      ((GenContFract.IntFractPair.stream κ i).map GenContFract.IntFractPair.b).getD 0 := by rfl

@[simp] theorem cfPartialQuotient_zero (κ : ℝ) : cfPartialQuotient κ 0 = ⌊κ⌋ := by
  simp [cfPartialQuotient_def, GenContFract.IntFractPair.stream_zero, GenContFract.IntFractPair.of]

/-- For non-integral `κ`, shifting the partial-quotient index by `1` passes to `(Int.fract κ)⁻¹`.
-/
theorem cfPartialQuotient_succ_of_fract_ne_zero {κ : ℝ} (h : Int.fract κ ≠ 0) (i : ℕ) :
    cfPartialQuotient κ (i + 1) = cfPartialQuotient (Int.fract κ)⁻¹ i := by
  rw [cfPartialQuotient_def, cfPartialQuotient_def, GenContFract.IntFractPair.stream_succ h]

/-- If `κ` has zero fractional part, all positive-index partial quotients vanish. -/
theorem cfPartialQuotient_succ_of_fract_eq_zero {κ : ℝ} (h : Int.fract κ = 0) (i : ℕ) :
    cfPartialQuotient κ (i + 1) = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, κ = a := ⟨⌊κ⌋, eq_of_sub_eq_zero h⟩
  simp [cfPartialQuotient_def, GenContFract.IntFractPair.stream_succ_of_int]

/-- When `GenContFract.of κ` has not terminated at `k`, its `k`-th partial denominator is
`cfPartialQuotient κ (k + 1)`. -/
theorem partDens_get?_eq_some_cfPartialQuotient_succ {κ : ℝ} {k : ℕ}
    (hk : ¬ (GenContFract.of κ).TerminatedAt k) :
    (GenContFract.of κ).partDens.get? k = some (cfPartialQuotient κ (k + 1) : ℝ) := by
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp hk
  obtain ⟨ifp, hstream, hb⟩ :=
    GenContFract.IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  have hpd : (GenContFract.of κ).partDens.get? k = some gp.b := by
    simp [GenContFract.partDens, hs]
  rw [hpd, ← hb, cfPartialQuotient_def, hstream]; rfl

/-- Every partial denominator entry at index `k` of `GenContFract.of κ` equals
`cfPartialQuotient κ (k + 1)`. -/
theorem eq_cfPartialQuotient_succ_of_partDens_get? {κ b : ℝ} {k : ℕ}
    (hb : (GenContFract.of κ).partDens.get? k = some b) :
    b = (cfPartialQuotient κ (k + 1) : ℝ) := by
  have hk : ¬ (GenContFract.of κ).TerminatedAt k := fun ht ↦
    Option.some_ne_none b (hb.symm.trans (by
      simp [GenContFract.partDens, GenContFract.terminatedAt_iff_s_none.mp ht]))
  exact Option.some.inj (hb.symm.trans (partDens_get?_eq_some_cfPartialQuotient_succ hk))

/-- Maximum `max {a₀, a₁, …, aₙ}` of the partial quotients of `κ` up to index `N`. -/
noncomputable def cfMaxPartialQuotient (κ : ℝ) (N : ℕ) : ℤ :=
  ((Finset.range (N + 1)).image (cfPartialQuotient κ)).max' (by simp)

theorem cfMaxPartialQuotient_def (κ : ℝ) (N : ℕ) :
    cfMaxPartialQuotient κ N =
      ((Finset.range (N + 1)).image (cfPartialQuotient κ)).max' (by simp) := by rfl

/-- Every partial quotient `aᵢ` with `i ≤ N` is bounded above by `cfMaxPartialQuotient κ N`. -/
theorem cfPartialQuotient_le_cfMaxPartialQuotient {κ : ℝ} {i N : ℕ} (hi : i ≤ N) :
    cfPartialQuotient κ i ≤ cfMaxPartialQuotient κ N := by
  rw [cfMaxPartialQuotient_def]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)

@[simp] theorem cfMaxPartialQuotient_le_iff {κ : ℝ} {N : ℕ} {B : ℤ} :
    cfMaxPartialQuotient κ N ≤ B ↔ ∀ i ≤ N, cfPartialQuotient κ i ≤ B := by
  rw [cfMaxPartialQuotient_def, Finset.max'_le_iff]
  refine ⟨fun h i hi ↦ h _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩),
    fun h b hb ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
  exact h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

@[simp] theorem cfMaxPartialQuotient_zero (κ : ℝ) : cfMaxPartialQuotient κ 0 = ⌊κ⌋ := by
  simp [cfMaxPartialQuotient_def]

/-- Recurrence for `cfMaxPartialQuotient` when incrementing `N`. -/
theorem cfMaxPartialQuotient_succ (κ : ℝ) (N : ℕ) :
    cfMaxPartialQuotient κ (N + 1) =
      max (cfMaxPartialQuotient κ N) (cfPartialQuotient κ (N + 1)) :=
  le_antisymm
    (cfMaxPartialQuotient_le_iff.mpr fun i hi ↦ by
      rcases eq_or_lt_of_le hi with h_eq | hlt
      · rw [h_eq]; exact le_max_right _ _
      · exact (cfPartialQuotient_le_cfMaxPartialQuotient (by omega)).trans (le_max_left _ _))
    (max_le (cfMaxPartialQuotient_le_iff.mpr fun _ hi ↦
      cfPartialQuotient_le_cfMaxPartialQuotient (by omega))
      (cfPartialQuotient_le_cfMaxPartialQuotient le_rfl))

/-- **Legendre's theorem (convergent identification)**: if `κ` is a real number and `x, y ∈ ℤ`
satisfy `|κ - x / y| < 1 / (2 y²)`, then `x / y` equals a continued-fraction convergent
`κ.convergent k`. -/
theorem legendre_convergent_of_lt {κ : ℝ} {x y : ℤ}
    (h : |κ - (x : ℝ) / (y : ℝ)| < 1 / (2 * (y : ℝ) ^ 2)) :
    ∃ k : ℕ, (x : ℚ) / (y : ℚ) = κ.convergent k := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [Int.cast_zero, sq, mul_zero, mul_zero, div_zero, div_zero] at h
    exact absurd h (not_lt_of_ge (abs_nonneg _))
  set r : ℚ := (x : ℚ) / (y : ℚ)
  have hdvd : (r.den : ℤ) ∣ y := by
    rw [show r = Rat.divInt x y from Rat.intCast_div_eq_divInt x y]; exact Rat.den_dvd x y
  have hden_le : (r.den : ℝ) ≤ |(y : ℝ)| := by
    have hleZ : (r.den : ℤ) ≤ |y| :=
      Int.le_of_dvd (abs_pos.mpr hy) ((dvd_abs (r.den : ℤ) y).mpr hdvd)
    exact_mod_cast hleZ
  have hsq : (r.den : ℝ) ^ 2 ≤ (y : ℝ) ^ 2 := by
    rw [← sq_abs (y : ℝ)]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hden_le 2
  have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hr_cast : (r : ℝ) = (x : ℝ) / (y : ℝ) := by simp [r]
  have hr : |κ - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [hr_cast]; exact h.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))
  exact Real.exists_rat_eq_convergent hr

/-- **Legendre's theorem (partial-quotient lower bound)**: if `(κ.convergent N).den > M`, then
every integer `x` and positive natural number `y < M` satisfy
`1 / ((cfMaxPartialQuotient κ N + 2) y²) ≤ |κ - x / y|`. Generalizes the source statement from
positive integers `x > 0` to arbitrary `x : ℤ`. -/
theorem legendre_lower_bound_of_lt_den {κ : ℝ} {M N : ℕ} {x : ℤ} {y : ℕ}
    (hqN : M < (κ.convergent N).den) (hy : 0 < y) (hyM : y < M) :
    1 / (((cfMaxPartialQuotient κ N : ℝ) + 2) * (y : ℝ) ^ 2) ≤ |κ - (x : ℝ) / (y : ℝ)| := by
  have hdenN_gt2 : 2 < (κ.convergent N).den := by omega
  have hN_pos : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [Real.convergent_zero] at hdenN_gt2
    · exact hN
  have hnot_term0 : ¬ (GenContFract.of κ).TerminatedAt 0 := fun ht ↦ by
    have hst := GenContFract.dens_stable_of_terminated (Nat.zero_le N) ht
    rw [GenContFract.zeroth_den_eq_one, ← Real.den_convergent] at hst
    have h1 : (κ.convergent N).den = 1 := by exact_mod_cast hst
    omega
  have ha1_ge_one : 1 ≤ cfPartialQuotient κ 1 := by
    have h1 : (1 : ℝ) ≤ (cfPartialQuotient κ 1 : ℝ) := GenContFract.of_one_le_get?_partDen
      (partDens_get?_eq_some_cfPartialQuotient_succ hnot_term0)
    exact_mod_cast h1
  have hmax_ge_one : (1 : ℝ) ≤ (cfMaxPartialQuotient κ N : ℝ) := by
    exact_mod_cast ha1_ge_one.trans (cfPartialQuotient_le_cfMaxPartialQuotient hN_pos)
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
  by_contra! hlt
  have hleg : |κ - (x : ℝ) / ((y : ℤ) : ℝ)| < 1 / (2 * ((y : ℤ) : ℝ) ^ 2) := by
    push_cast
    exact hlt.trans_le
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (y : ℝ)]))
  obtain ⟨k, hk⟩ := legendre_convergent_of_lt hleg
  set r : ℚ := (x : ℚ) / (y : ℚ)
  have hr_eq : r = κ.convergent k := by simpa [r] using hk
  have hdvd : (r.den : ℤ) ∣ (y : ℤ) := by
    rw [show r = Rat.divInt x (y : ℤ) from Rat.intCast_div_eq_divInt _ _]; exact Rat.den_dvd _ _
  have hqk_le_y : (κ.convergent k).den ≤ y := by
    rw [← hr_eq]; exact Int.ofNat_le.mp (Int.le_of_dvd (Nat.cast_pos.mpr hy) hdvd)
  have hqk_lt_qN : (κ.convergent k).den < (κ.convergent N).den := by omega
  have hk_lt_N : k < N := by
    by_contra! hNk; exact hqk_lt_qN.not_ge (Real.monotone_den_convergent κ hNk)
  have hnot_term_k : ¬ (GenContFract.of κ).TerminatedAt k := fun ht ↦ by
    have hst := GenContFract.dens_stable_of_terminated hk_lt_N.le ht
    rw [← Real.den_convergent, ← Real.den_convergent] at hst
    have heq : (κ.convergent N).den = (κ.convergent k).den := by exact_mod_cast hst
    omega
  have herr := GenContFract.one_div_lt_abs_sub_convs hnot_term_k
  rw [Real.convs_eq_convergent, ← hr_eq, show (r : ℝ) = (x : ℝ) / (y : ℝ) by simp [r],
    ← Real.den_convergent, ← Real.den_convergent] at herr
  have hden_succ := GenContFract.of_den_le_partDen_add_one_mul_den
    (partDens_get?_eq_some_cfPartialQuotient_succ hnot_term_k)
  rw [← Real.den_convergent, ← Real.den_convergent] at hden_succ
  have hak_le : (cfPartialQuotient κ (k + 1) : ℝ) ≤ (cfMaxPartialQuotient κ N : ℝ) := by
    exact_mod_cast cfPartialQuotient_le_cfMaxPartialQuotient (Nat.succ_le_of_lt hk_lt_N)
  set qk : ℝ := ((κ.convergent k).den : ℝ)
  have hqk_pos : 0 < qk := Nat.cast_pos.mpr (κ.convergent k).pos
  have hqk_le_yR : qk ≤ (y : ℝ) := Nat.cast_le.mpr hqk_le_y
  have hdenom_le : qk * (qk + ((κ.convergent (k + 1)).den : ℝ)) ≤
      ((cfMaxPartialQuotient κ N : ℝ) + 2) * (y : ℝ) ^ 2 := by
    calc qk * (qk + ((κ.convergent (k + 1)).den : ℝ))
        ≤ qk * (qk + ((cfPartialQuotient κ (k + 1) : ℝ) + 1) * qk) := by gcongr
      _ = ((cfPartialQuotient κ (k + 1) : ℝ) + 2) * qk ^ 2 := by ring
      _ ≤ ((cfMaxPartialQuotient κ N : ℝ) + 2) * (y : ℝ) ^ 2 := by gcongr
  exact hlt.not_ge ((one_div_le_one_div_of_le (by positivity) hdenom_le).trans_lt herr).le

end Legendre

end Papers.arxiv_2509_05984
