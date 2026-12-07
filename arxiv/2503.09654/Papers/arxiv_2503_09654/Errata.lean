module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Mackey, "Revisiting products and
   powers of $(m,p)$ and $(m,\infty)$-isometries", arXiv:2503.09654,
   https://arxiv.org/abs/2503.09654v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import PaperLib.Combinatorics.Words.DeBruijn
public import Papers.arxiv_2503_09654.MPProducts
public import Papers.arxiv_2503_09654.BinaryWords

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import PaperLib.Algebra.Order.FloorDiv

/-!
# Genuine-Carrier Witness Constructions and Sharpness Results

Concrete counterexample witnesses and sharpness theorems on canonical carriers (`ℕ → ℝ`,
`EuclideanSpace ℝ (Fin 2)`, `DeBruijnVertex (Fin 2) 4`, `List.Vector (Fin 2) n`, and
`lp (fun _ : ℕ ↦ ℝ) ⊤`) for the five statement discrepancies in Michael Mackey's
*Revisiting products and powers of $(m,p)$ and $(m,\infty)$-isometries* (`arXiv:2503.09654v2`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2503_09654.unshiftedAltSumZero`, `Papers.arxiv_2503_09654.spikeSeq`,
  `Papers.arxiv_2503_09654.unshiftedAltSumZero_spikeSeq`,
  `Papers.arxiv_2503_09654.not_exists_polynomial_eval_eq_spikeSeq`,
  `Papers.arxiv_2503_09654.not_isMPSequence_spikeSeq`:
  vanishing of the unshifted binomial sum at `n = 0` does not imply `IsMPSequence m`.
* `Papers.arxiv_2503_09654.jordanIdentityOrbitMatrix`,
  `Papers.arxiv_2503_09654.isNatPolynomialMatrix_jordanIdentityOrbitMatrix`,
  `Papers.arxiv_2503_09654.not_isNatPolynomialMatrix_swapped_jordanIdentityOrbitMatrix`,
  `Papers.arxiv_2503_09654.exists_commute_isMPIsometry_not_swapped_polynomialMatrix`:
  joint orbit matrices `a_{i,j} = ‖S^i T^j x‖^p` have polynomial-matrix bidegree
  `(m - 1, n - 1)` rather than `(n - 1, m - 1)`.
* `Papers.arxiv_2503_09654.vP2`, `Papers.arxiv_2503_09654.vP3`,
  `Papers.arxiv_2503_09654.vP5`, `Papers.arxiv_2503_09654.vP7`,
  `Papers.arxiv_2503_09654.deBruijnAdj_threeCycle_vP2_vP7_vP5`,
  `Papers.arxiv_2503_09654.periodThreeBinarySeq_windows`,
  `Papers.arxiv_2503_09654.isMInftySeq_periodThreeBinarySeq`,
  `Papers.arxiv_2503_09654.not_deBruijnAdj_vP2_vP3`,
  `Papers.arxiv_2503_09654.not_isDeBruijnWalk_writtenWalk1234567981`,
  `Papers.arxiv_2503_09654.cyclicWindowsTwelveBit_repeats`:
  directed `3`-cycle and `12`-bit walk checks on `DeBruijnVertex (Fin 2) 4`.
* `Papers.arxiv_2503_09654.fib_add_two_lt_tribonacciG`,
  `Papers.arxiv_2503_09654.card_finiteThreeInfty_even_ne_tribonacciG_sq`,
  `Papers.arxiv_2503_09654.card_all_finiteThreeInfty_even`,
  `Papers.arxiv_2503_09654.card_all_finiteThreeInfty_even_ne_tribonacciG_sq`:
  separation between `(3, ∞)` Fibonacci counts and `(5, ∞)` Tribonacci counts `G_n^2`.
* `Papers.arxiv_2503_09654.ellInftyNat`, `Papers.arxiv_2503_09654.stabilizingShiftCLM`,
  `Papers.arxiv_2503_09654.stabilizingShiftCLM_norm_stabilizes`,
  `Papers.arxiv_2503_09654.not_isMInftyIsometry_stabilizingShiftCLM_pow_le`,
  `Papers.arxiv_2503_09654.not_isMInftyIsometry_ceil_of_not_dvd`:
  weighted unilateral shift on `ℓ^∞(ℕ)` proving universal sharpness of `(m - 2) / k + 2`.

## Source correspondence

* `main.tex`:
  - Section 2, Remark 6 (`\label{rem:5}`, lines 383–386): `unshiftedAltSumZero`, `spikeSeq`,
    `unshiftedAltSumZero_spikeSeq`, `not_exists_polynomial_eval_eq_spikeSeq`,
    `not_isMPSequence_spikeSeq`.
  - Section 4, Proof of Theorem 11 (`\label{thm:prod}`, lines 510–514):
    `jordanIdentityOrbitMatrix`, `isNatPolynomialMatrix_jordanIdentityOrbitMatrix`,
    `not_isNatPolynomialMatrix_swapped_jordanIdentityOrbitMatrix`,
    `exists_commute_isMPIsometry_not_swapped_polynomialMatrix`.
  - Section 5.1, Figure 1 prose (`\label{fig:d1}`, lines 688–690 and 729–730, patterns `P1..P9`
    and `$P_{(1234567981)}$`): `vP2`, `vP3`, `vP5`, `vP7`, `deBruijnAdj_threeCycle_vP2_vP7_vP5`,
    `periodThreeBinarySeq`, `periodThreeBinarySeq_windows`, `isMInftySeq_periodThreeBinarySeq`,
    `not_deBruijnAdj_vP2_vP3`, `writtenWalk1234567981`,
    `not_isDeBruijnWalk_writtenWalk1234567981`, `cyclicWindowsTwelveBit`,
    `cyclicWindowsTwelveBit_repeats`.
  - Section 5.2, Tribonacci word count (line 851): `fib_add_two_lt_tribonacciG`,
    `card_finiteThreeInfty_even_ne_tribonacciG_sq`, `card_all_finiteThreeInfty_even`,
    `card_all_finiteThreeInfty_even_ne_tribonacciG_sq`.
  - Section 5.2, strengthened power-order remark after Proposition 19 (lines 868–869):
    `stabilizingShiftCLM`, `stabilizingShiftCLM_norm_stabilizes`,
    `not_isMInftyIsometry_stabilizingShiftCLM_pow_le`, `not_isMInftyIsometry_ceil_of_not_dvd`,
    `not_isMInftyIsometry_stabilizingShiftCLM_three_pow_three`,
    `not_isMInftyIsometry_stabilizingShiftCLM_four_pow_two`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical statements and repairs of the five
compiled-source discrepancies witnessed in this module.
-/

public section

namespace Papers.arxiv_2503_09654

open scoped Polynomial ENNReal

/-! ### Unshifted alternating binomial sum versus polynomial interpolation -/

section UnshiftedSequenceSum

/-- Vanishing of the unshifted `m`-th alternating binomial sum of `a : ℕ → ℝ` at `n = 0`. -/
def unshiftedAltSumZero (m : ℕ) (a : ℕ → ℝ) : Prop :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * a k = 0

/-- Definitional unfolding equation for `unshiftedAltSumZero`. -/
theorem unshiftedAltSumZero_def : unshiftedAltSumZero = fun m a ↦
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * a k = 0 := by rfl

/-- Characterization of `unshiftedAltSumZero` in `simp`-normal form. -/
@[simp, grind =] theorem unshiftedAltSumZero_iff {m : ℕ} {a : ℕ → ℝ} : unshiftedAltSumZero m a ↔
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * a k = 0 := by rfl

/-- Real sequence equal to `1` at `n = m + 1` and `0` everywhere else. -/
def spikeSeq (m : ℕ) : ℕ → ℝ := fun n ↦ if n = m + 1 then 1 else 0

/-- Definitional unfolding equation for `spikeSeq`. -/
theorem spikeSeq_def : spikeSeq = fun (m n : ℕ) ↦ if n = m + 1 then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `spikeSeq`. -/
@[simp, grind =]
theorem spikeSeq_apply (m n : ℕ) : spikeSeq m n = if n = m + 1 then 1 else 0 := by rfl

/-- For every `m : ℕ`, `spikeSeq m` satisfies `unshiftedAltSumZero m (spikeSeq m)`. -/
theorem unshiftedAltSumZero_spikeSeq (m : ℕ) : unshiftedAltSumZero m (spikeSeq m) := by
  rw [unshiftedAltSumZero_iff]
  exact Finset.sum_eq_zero fun k hk ↦ by simp [Nat.ne_of_lt (Finset.mem_range.mp hk)]

/-- For every `m ≥ 1`, `spikeSeq m` cannot be interpolated on `ℕ` by any real polynomial of degree
at most `m - 1`, witnessing the statement discrepancy between a single unshifted binomial sum and
polynomial interpolation across all `n : ℕ`. -/
theorem not_exists_polynomial_eval_eq_spikeSeq {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ q : ℝ[X], q.natDegree ≤ m - 1 ∧ ∀ n : ℕ, q.eval (n : ℝ) = spikeSeq m n := by
  rintro ⟨q, hdeg, hq⟩
  let S : Finset ℝ := (Finset.range m).image Nat.cast
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hzero : q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q S
    (fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      simpa [show k ≠ m + 1 by have := Finset.mem_range.mp hk; omega] using hq k)
    (hcard ▸ Nat.lt_of_le_sub_one hm hdeg)
  have hm1 : q.eval ((m + 1 : ℕ) : ℝ) = 1 := by simpa using hq (m + 1)
  rw [hzero, Polynomial.eval_zero] at hm1
  exact zero_ne_one hm1

/-- For every `m : ℕ`, `spikeSeq m` is not an `$m$-sequence`. -/
theorem not_isMPSequence_spikeSeq (m : ℕ) : ¬ IsMPSequence m (spikeSeq m) := fun h ↦
  not_exists_polynomial_eval_eq_spikeSeq (isMPSequence_iff.mp h).1
    ((isMPSequence_iff_exists_polynomial (isMPSequence_iff.mp h).1).mp h)

end UnshiftedSequenceSum

/-! ### Polynomial-matrix row and column degree order for commuting products -/

section ProductPolynomialMatrixOrder

/-- Joint orbit norm-square matrix `a_{i,j} = ‖(I^i * T₀^j) e₁‖^2` on `EuclideanSpace ℝ (Fin 2)`
for the `(3, 2)`-isometry `T₀ = jordanShearT₀` and the `(1, 2)`-isometry `S = 1`. -/
noncomputable def jordanIdentityOrbitMatrix : ℕ → ℕ → ℝ := fun i j ↦
  ‖(((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ^ i) *
    (jordanShearT₀ ^ j)) (EuclideanSpace.single 1 (1 : ℝ))‖ ^ (2 : ℝ)

/-- Definitional unfolding equation for `jordanIdentityOrbitMatrix`. -/
theorem jordanIdentityOrbitMatrix_def : jordanIdentityOrbitMatrix = fun i j ↦
    ‖(((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ^ i) *
      (jordanShearT₀ ^ j)) (EuclideanSpace.single 1 (1 : ℝ))‖ ^ (2 : ℝ) := by rfl

/-- Explicit closed form `jordanIdentityOrbitMatrix i j = j^2 + 1`. -/
@[simp, grind =]
theorem jordanIdentityOrbitMatrix_apply (i j : ℕ) :
    jordanIdentityOrbitMatrix i j = (j : ℝ) ^ 2 + 1 := by
  dsimp only [jordanIdentityOrbitMatrix]; rw [one_pow, one_mul]
  have hnorm : ‖(jordanShearT₀ ^ j) (EuclideanSpace.single 1 (1 : ℝ))‖ ^ (2 : ℝ) =
      ‖(jordanShearT₀ ^ j) (EuclideanSpace.single 1 (1 : ℝ))‖ ^ (2 : ℕ) := by
    exact_mod_cast Real.rpow_two _
  rw [hnorm, jordanShearT₀_def, jordanShearCLM_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, jordanShearCLM_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero, mul_one,
    mul_zero, zero_add, add_zero]
  ring

/-- With `m = 3` and `n = 1`, `jordanIdentityOrbitMatrix` is an `(m - 1, n - 1) = (2, 0)`
polynomial matrix on `ℕ`. -/
theorem isNatPolynomialMatrix_jordanIdentityOrbitMatrix :
    IsNatPolynomialMatrix (3 - 1) (1 - 1) jordanIdentityOrbitMatrix := by
  rw [isNatPolynomialMatrix_iff]
  refine ⟨fun _ ↦ ⟨Polynomial.X ^ 2 + 1, ?_, fun _ ↦ by simp⟩,
    fun j ↦ ⟨Polynomial.C ((j : ℝ) ^ 2 + 1), by simp, fun _ ↦ by simp⟩⟩
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_X_pow]
  · rw [Polynomial.natDegree_one]; omega

/-- With `m = 3` and `n = 1`, `jordanIdentityOrbitMatrix` is not an `(n - 1, m - 1) = (0, 2)`
polynomial matrix on `ℕ`, because row `0` is `j ↦ j^2 + 1` and is nonconstant. -/
theorem not_isNatPolynomialMatrix_swapped_jordanIdentityOrbitMatrix :
    ¬ IsNatPolynomialMatrix (1 - 1) (3 - 1) jordanIdentityOrbitMatrix := by
  intro h
  obtain ⟨p, hpdeg, hp⟩ := (isNatPolynomialMatrix_iff.mp h).1 0
  have hpC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hpdeg)
  have h0 := hp 0; have h1 := hp 1
  rw [hpC, Polynomial.eval_C, jordanIdentityOrbitMatrix_apply] at h0 h1
  norm_num at h0 h1; linarith

/-- Combined witness on `EuclideanSpace ℝ (Fin 2)` satisfying `Commute T S`, `IsMPIsometry 3 2 T`,
and `IsMPIsometry 1 2 S` whose orbit matrix has polynomial-matrix bidegree `(3 - 1, 1 - 1)` rather
than the transposed bidegree `(1 - 1, 3 - 1)`. -/
theorem exists_commute_isMPIsometry_not_swapped_polynomialMatrix :
    ∃ (T S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      Commute T S ∧ IsMPIsometry 3 2 T ∧ IsMPIsometry 1 2 S ∧
      IsNatPolynomialMatrix (3 - 1) (1 - 1) (fun i j ↦ ‖(S ^ i * T ^ j) x‖ ^ (2 : ℝ)) ∧
      ¬ IsNatPolynomialMatrix (1 - 1) (3 - 1) (fun i j ↦ ‖(S ^ i * T ^ j) x‖ ^ (2 : ℝ)) :=
  ⟨jordanShearT₀, 1, EuclideanSpace.single 1 (1 : ℝ), Commute.one_right _,
    jordanShearT₀_isMPIsometry, isMPIsometry_one 2,
    isNatPolynomialMatrix_jordanIdentityOrbitMatrix,
    not_isNatPolynomialMatrix_swapped_jordanIdentityOrbitMatrix⟩

end ProductPolynomialMatrixOrder

/-! ### Directed `3`-cycle and `12`-bit walk analysis on `4`-bit `(3, ∞)` de Bruijn vertices -/

section DeBruijnThreeInftyCycles

/-- The `4`-bit `(3, ∞)` de Bruijn vertex `[0, 1, 1, 0]`. -/
def vP2 : DeBruijnVertex (Fin 2) 4 := ⟨[0, 1, 1, 0], rfl⟩

/-- The `4`-bit `(3, ∞)` de Bruijn vertex `[0, 1, 1, 1]`. -/
def vP3 : DeBruijnVertex (Fin 2) 4 := ⟨[0, 1, 1, 1], rfl⟩

/-- The `4`-bit `(3, ∞)` de Bruijn vertex `[1, 0, 1, 1]`. -/
def vP5 : DeBruijnVertex (Fin 2) 4 := ⟨[1, 0, 1, 1], rfl⟩

/-- The `4`-bit `(3, ∞)` de Bruijn vertex `[1, 1, 0, 1]`. -/
def vP7 : DeBruijnVertex (Fin 2) 4 := ⟨[1, 1, 0, 1], rfl⟩

/-- Underlying word of `vP2`. -/
@[simp, grind =] theorem vP2_val : vP2.val = [0, 1, 1, 0] := by rfl

/-- Underlying word of `vP3`. -/
@[simp, grind =] theorem vP3_val : vP3.val = [0, 1, 1, 1] := by rfl

/-- Underlying word of `vP5`. -/
@[simp, grind =] theorem vP5_val : vP5.val = [1, 0, 1, 1] := by rfl

/-- Underlying word of `vP7`. -/
@[simp, grind =] theorem vP7_val : vP7.val = [1, 1, 0, 1] := by rfl

/-- The three vertices `vP2`, `vP7`, `vP5` are pairwise distinct `4`-bit `(3, ∞)`-words each
containing `1`. -/
theorem isFiniteThreeInfty_vP2_vP7_vP5 :
    [vP2, vP7, vP5].Nodup ∧
      ∀ u ∈ ([vP2, vP7, vP5] : List (DeBruijnVertex (Fin 2) 4)),
        IsFiniteMInftyWord 3 u.val ∧ (1 : Fin 2) ∈ u.val := by decide

/-- The three nonconstant `(3, ∞)` vertices `vP2`, `vP7`, `vP5` form a directed `3`-cycle in
`deBruijnDigraph (Fin 2) 4`, strictly shorter than a directed `4`-cycle. -/
theorem deBruijnAdj_threeCycle_vP2_vP7_vP5 :
    DeBruijnAdj vP2 vP7 ∧ DeBruijnAdj vP7 vP5 ∧ DeBruijnAdj vP5 vP2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [deBruijnAdj_iff_drop_eq_take (by decide)]; decide)

/-- Nonconstant period-`3` binary sequence `(0, 1, 1, 0, 1, 1, ...)` generated by
`vP2 → vP7 → vP5 → vP2`. -/
def periodThreeBinarySeq (n : ℕ) : Fin 2 := if n % 3 = 0 then 0 else 1

/-- Definitional unfolding equation for `periodThreeBinarySeq`. -/
theorem periodThreeBinarySeq_def :
    periodThreeBinarySeq = fun n : ℕ ↦ if n % 3 = 0 then (0 : Fin 2) else 1 := by rfl

/-- Pointwise evaluation of `periodThreeBinarySeq`. -/
@[simp, grind =] theorem periodThreeBinarySeq_apply (n : ℕ) :
    periodThreeBinarySeq n = if n % 3 = 0 then 0 else 1 := by rfl

/-- `periodThreeBinarySeq` is nonconstant and periodic of period `3`. -/
theorem periodThreeBinarySeq_periodic :
    Function.Periodic periodThreeBinarySeq 3 ∧ periodThreeBinarySeq 0 ≠ periodThreeBinarySeq 1 :=
  ⟨fun n ↦ by simp [Nat.add_mod_right], by decide⟩

/-- The `4`-bit sliding windows of `periodThreeBinarySeq` cycle through `vP2`, `vP7`, `vP5`. -/
theorem periodThreeBinarySeq_windows (q : ℕ) :
    List.ofFn (fun i : Fin 4 ↦ periodThreeBinarySeq (3 * q + i.1)) = vP2.val ∧
      List.ofFn (fun i : Fin 4 ↦ periodThreeBinarySeq (3 * q + 1 + i.1)) = vP7.val ∧
      List.ofFn (fun i : Fin 4 ↦ periodThreeBinarySeq (3 * q + 2 + i.1)) = vP5.val := by
  have hmod : ∀ n : ℕ, periodThreeBinarySeq (3 * q + n) = periodThreeBinarySeq n :=
    fun _ ↦ by simp
  simp only [Nat.add_assoc, hmod]
  decide

/-- `periodThreeBinarySeq` defines a genuine `(3, ∞)`-sequence of period `3`. -/
theorem isMInftySeq_periodThreeBinarySeq :
    IsMInftySeq 3 (fun n ↦ ((periodThreeBinarySeq n : ℕ) : ℝ)) := by
  rw [isMInftySeq_three_binary_iff ⟨1, by decide⟩]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · by_cases h : (2 * n) % 3 = 0
    · exact Or.inr (by simp [show (2 * (n + 1)) % 3 ≠ 0 by omega])
    · exact Or.inl (by simp [h])
  · by_cases h : (2 * n + 1) % 3 = 0
    · exact Or.inr (by simp [show (2 * (n + 1) + 1) % 3 ≠ 0 by omega])
    · exact Or.inl (by simp [h])

/-- There is no directed de Bruijn arc from `vP2 = [0, 1, 1, 0]` to `vP3 = [0, 1, 1, 1]`. -/
theorem not_deBruijnAdj_vP2_vP3 : ¬ DeBruijnAdj vP2 vP3 := by
  rw [deBruijnAdj_iff_drop_eq_take (by decide)]; decide

/-- The `10`-vertex sequence `[0011, 0110, 0111, 1001, 1011, 1100, 1101, 1111, 1110, 0011]` in
`DeBruijnVertex (Fin 2) 4`. -/
def writtenWalk1234567981 : List (DeBruijnVertex (Fin 2) 4) :=
  [DeBruijnVertex.mk [0, 0, 1, 1] rfl, vP2, vP3, DeBruijnVertex.mk [1, 0, 0, 1] rfl, vP5,
    DeBruijnVertex.mk [1, 1, 0, 0] rfl, vP7, DeBruijnVertex.mk [1, 1, 1, 1] rfl,
    DeBruijnVertex.mk [1, 1, 1, 0] rfl, DeBruijnVertex.mk [0, 0, 1, 1] rfl]

/-- Definitional unfolding equation for `writtenWalk1234567981`. -/
theorem writtenWalk1234567981_def : writtenWalk1234567981 =
    [DeBruijnVertex.mk [0, 0, 1, 1] rfl, vP2, vP3, DeBruijnVertex.mk [1, 0, 0, 1] rfl, vP5,
      DeBruijnVertex.mk [1, 1, 0, 0] rfl, vP7, DeBruijnVertex.mk [1, 1, 1, 1] rfl,
      DeBruijnVertex.mk [1, 1, 1, 0] rfl, DeBruijnVertex.mk [0, 0, 1, 1] rfl] := by rfl

/-- `writtenWalk1234567981` is not a directed de Bruijn walk of `9` edges because `vP2 → vP3`
fails `DeBruijnAdj`. -/
theorem not_isDeBruijnWalk_writtenWalk1234567981 : ¬ IsDeBruijnWalk 9 writtenWalk1234567981 := by
  rintro ⟨_, hchain⟩
  rw [writtenWalk1234567981_def, List.isChain_cons_cons, List.isChain_cons_cons] at hchain
  exact not_deBruijnAdj_vP2_vP3 hchain.2.1

/-- The `12`-bit binary word `[1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0]`. -/
def printedTwelveBitWord : List (Fin 2) := [1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0]

/-- Definitional unfolding equation for `printedTwelveBitWord`. -/
theorem printedTwelveBitWord_def :
    printedTwelveBitWord = ([1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0] : List (Fin 2)) := by rfl

/-- Cyclic `4`-bit sliding windows of the periodic extension of `printedTwelveBitWord`. -/
def cyclicWindowsTwelveBit : List (DeBruijnVertex (Fin 2) 4) :=
  (List.range 12).map fun k ↦
    DeBruijnVertex.mk
      (List.ofFn fun i : Fin 4 ↦
        printedTwelveBitWord[(k + i.1) % 12]'(by
          rw [printedTwelveBitWord_def]; exact Nat.mod_lt _ (by decide)))
      List.length_ofFn

/-- Definitional unfolding equation for `cyclicWindowsTwelveBit`. -/
theorem cyclicWindowsTwelveBit_def : cyclicWindowsTwelveBit =
    (List.range 12).map fun k ↦
      DeBruijnVertex.mk
        (List.ofFn fun i : Fin 4 ↦
          printedTwelveBitWord[(k + i.1) % 12]'(by
            rw [printedTwelveBitWord_def]; exact Nat.mod_lt _ (by decide)))
        List.length_ofFn := by rfl

/-- The periodic `12`-bit sequence `[1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0]` has `12` cyclic `4`-bit
sliding windows and visits each of `vP2`, `vP7`, and `vP5` twice rather than forming a simple
`9`-cycle. -/
theorem cyclicWindowsTwelveBit_repeats :
    cyclicWindowsTwelveBit.length = 12 ∧ cyclicWindowsTwelveBit.count vP2 = 2 ∧
      cyclicWindowsTwelveBit.count vP7 = 2 ∧ cyclicWindowsTwelveBit.count vP5 = 2 ∧
      ¬ cyclicWindowsTwelveBit.Nodup := by decide

end DeBruijnThreeInftyCycles

/-! ### Separation between `(3, ∞)` Fibonacci counts and `(5, ∞)` Tribonacci counts -/

section TribonacciVsFibonacciCounts

/-- For every `n ≥ 2`, `Nat.fib (n + 2) < tribonacciG n`. -/
theorem fib_add_two_lt_tribonacciG {n : ℕ} (hn : 2 ≤ n) :
    Nat.fib (n + 2) < tribonacciG n := by
  have hpair : ∀ k : ℕ,
      Nat.fib (k + 4) < tribonacciG (k + 2) ∧ Nat.fib (k + 5) < tribonacciG (k + 3) := fun k ↦ by
    induction k with
    | zero =>
      have hg3 : tribonacciG 3 = 7 := by
        rw [tribonacciG_add_three 0, tribonacciG_two, tribonacciG_one, tribonacciG_zero]
      norm_num [Nat.fib_add_two, hg3]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 5 = (k + 4) + 2 from rfl, show k + 1 + 3 = (k + 1) + 3 from rfl,
        Nat.fib_add_two, tribonacciG_add_three (k + 1),
        show (k + 4) + 1 = k + 5 from rfl, show (k + 1) + 2 = k + 3 from rfl,
        show (k + 1) + 1 = k + 2 from rfl]
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using (hpair k).1

/-- For every `n ≥ 2`, `(Nat.fib (n + 2)) ^ 2 < (tribonacciG n) ^ 2`. -/
theorem fib_add_two_sq_lt_tribonacciG_sq {n : ℕ} (hn : 2 ≤ n) :
    (Nat.fib (n + 2)) ^ 2 < (tribonacciG n) ^ 2 :=
  Nat.pow_lt_pow_left (fib_add_two_lt_tribonacciG hn) (by decide)

/-- For every `n ≥ 2`, the number of `2 * n`-bit finite `(3, ∞)`-words containing `1` does not
equal `(tribonacciG n) ^ 2` (which counts `2 * n`-bit `(5, ∞)`-words with `1` for `n ≥ 3`). -/
theorem card_finiteThreeInfty_even_ne_tribonacciG_sq {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card { w : List.Vector (Fin 2) (2 * n) //
        IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } ≠ (tribonacciG n) ^ 2 := by
  rw [card_finiteThreeInfty_even hn]
  exact Nat.ne_of_lt (fib_add_two_sq_lt_tribonacciG_sq hn)

private lemma eq_replicate_zero_of_not_mem_one {w : List (Fin 2)} (h : (1 : Fin 2) ∉ w) :
    w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    have hb1 : b ≠ 1 := fun hb ↦ h (hb ▸ List.mem_cons_self)
    have hb0 : b = 0 := by fin_cases b <;> simp_all
    rw [List.length_cons, List.replicate_succ, hb0,
      ← ih fun hm ↦ h (List.mem_cons_of_mem b hm)]

private lemma isFiniteMInftyWord_replicate_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    IsFiniteMInftyWord m (List.replicate k 0) := by
  rw [isFiniteMInftyWord_iff]
  refine ⟨hm, fun _ _ ↦ ⟨fun _ _ _ _ _ hval ↦ ?_, fun _ _ _ _ _ hval ↦ ?_⟩⟩ <;>
    (rw [List.getElem_replicate] at hval; exact False.elim (zero_ne_one hval))

/-- Including the all-zero word `0...0`, the total number of `2 * n`-bit finite `(3, ∞)`-words for
`n ≥ 2` is `(Nat.fib (n + 2)) ^ 2 + 1`. -/
theorem card_all_finiteThreeInfty_even {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card { w : List.Vector (Fin 2) (2 * n) // IsFiniteMInftyWord 3 w.1 } =
      (Nat.fib (n + 2)) ^ 2 + 1 := by
  let z : { w : List.Vector (Fin 2) (2 * n) // IsFiniteMInftyWord 3 w.1 } :=
    ⟨⟨List.replicate (2 * n) 0, List.length_replicate⟩,
      isFiniteMInftyWord_replicate_zero (by decide) (2 * n)⟩
  let e : { w : List.Vector (Fin 2) (2 * n) // IsFiniteMInftyWord 3 w.1 } ≃
      Option { w : List.Vector (Fin 2) (2 * n) //
        IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } :=
    { toFun := fun w ↦ if h : (1 : Fin 2) ∈ w.1.1 then some ⟨w.1, ⟨w.2, h⟩⟩ else none
      invFun := fun o ↦ match o with | some u => ⟨u.1, u.2.1⟩ | none => z
      left_inv := fun w ↦ by
        dsimp only; split_ifs with h
        · rfl
        · ext1; apply Subtype.ext
          have hrep := eq_replicate_zero_of_not_mem_one h
          rw [w.1.2] at hrep; exact hrep.symm
      right_inv := fun o ↦ by
        rcases o with _ | u
        · simp [show (1 : Fin 2) ∉ z.1.1 by simp [z]]
        · simp [u.2.2] }
  rw [Fintype.card_congr e, Fintype.card_option, card_finiteThreeInfty_even hn]

/-- Even when the all-zero word `0...0` is included, the number of `2 * n`-bit finite
`(3, ∞)`-words for `n ≥ 2` never equals `(tribonacciG n) ^ 2`. -/
theorem card_all_finiteThreeInfty_even_ne_tribonacciG_sq {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card { w : List.Vector (Fin 2) (2 * n) // IsFiniteMInftyWord 3 w.1 } ≠
      (tribonacciG n) ^ 2 := by
  rw [card_all_finiteThreeInfty_even hn]
  have hlt : Nat.fib (n + 2) + 1 ≤ tribonacciG n := fib_add_two_lt_tribonacciG hn
  have hpos : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
  have h1 : (Nat.fib (n + 2)) ^ 2 + 1 < (Nat.fib (n + 2) + 1) ^ 2 := by nlinarith
  exact Nat.ne_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_left hlt 2))

end TribonacciVsFibonacciCounts

/-! ### Sharpness of `(m - 2) / k + 2` versus `⌈m / k⌉₊` on `ℓ^∞(ℕ)` -/

section StabilizingShiftSharpness

/-- The real Banach space `ℓ^∞(ℕ) = lp (fun _ : ℕ ↦ ℝ) ⊤` of bounded real sequences. -/
abbrev ellInftyNat : Type := lp (fun _ : ℕ ↦ ℝ) ⊤

private def stabilizingShiftFun (m : ℕ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (if j < m - 1 then (2 : ℝ) else 1) * x j

private lemma norm_stabilizingShiftFun_le (m : ℕ) (x : ellInftyNat) (n : ℕ) :
    ‖stabilizingShiftFun m x n‖ ≤ 2 * ‖x‖ := by
  rcases n with _ | j
  · simp [stabilizingShiftFun]
  · dsimp only [stabilizingShiftFun]; rw [norm_mul]
    have hxj : ‖x j‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x j
    have hxn : 0 ≤ ‖x j‖ := norm_nonneg _
    split_ifs
    · rw [Real.norm_ofNat]; linarith
    · rw [norm_one]; linarith

private lemma memℓp_stabilizingShiftFun (m : ℕ) (x : ellInftyNat) :
    Memℓp (stabilizingShiftFun m x) ⊤ :=
  memℓp_infty ⟨2 * ‖x‖, by rintro _ ⟨n, rfl⟩; exact norm_stabilizingShiftFun_le m x n⟩

private noncomputable def stabilizingShiftLinearMap (m : ℕ) : ellInftyNat →ₗ[ℝ] ellInftyNat where
  toFun x := ⟨stabilizingShiftFun m x, memℓp_stabilizingShiftFun m x⟩
  map_add' x y := by
    ext n; change stabilizingShiftFun m (x + y) n = stabilizingShiftFun m x n +
      stabilizingShiftFun m y n
    rcases n with _ | j <;> simp [stabilizingShiftFun, mul_add]
  map_smul' c x := by
    ext n; change stabilizingShiftFun m (c • x) n = c * stabilizingShiftFun m x n
    rcases n with _ | j <;> simp [stabilizingShiftFun, mul_left_comm]

/-- Bounded linear weighted unilateral right shift `T_m` on `ℓ^∞(ℕ)` multiplying coordinate `j`
by `2` for `j < m - 1` and by `1` for `j ≥ m - 1` before shifting to index `j + 1`. -/
noncomputable def stabilizingShiftCLM (m : ℕ) : ellInftyNat →L[ℝ] ellInftyNat :=
  (stabilizingShiftLinearMap m).mkContinuous 2 fun x ↦
    lp.norm_le_of_forall_le (by have := lp.norm_nonneg' x; positivity)
      (norm_stabilizingShiftFun_le m x)

/-- Coordinate `0` of `stabilizingShiftCLM m x` vanishes. -/
@[simp, grind =] theorem stabilizingShiftCLM_apply_zero (m : ℕ) (x : ellInftyNat) :
    stabilizingShiftCLM m x 0 = 0 := by rfl

/-- Coordinate `j + 1` of `stabilizingShiftCLM m x` is `(if j < m - 1 then 2 else 1) * x j`. -/
@[simp, grind =] theorem stabilizingShiftCLM_apply_succ (m : ℕ) (x : ellInftyNat) (j : ℕ) :
    stabilizingShiftCLM m x (j + 1) = (if j < m - 1 then (2 : ℝ) else 1) * x j := by rfl

/-- Under `n` applications of `stabilizingShiftCLM m`, the first `n` coordinates vanish. -/
theorem stabilizingShiftCLM_pow_apply_lt (m : ℕ) (x : ellInftyNat) {n t : ℕ} (ht : t < n) :
    ((stabilizingShiftCLM m ^ n) x) t = 0 := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    rcases t with _ | s
    · simp
    · rw [stabilizingShiftCLM_apply_succ, ih (by omega), mul_zero]

/-- Explicit `n`-th power action of `stabilizingShiftCLM m` at shifted coordinate `j + n`:
`((T_m ^ n) x) (j + n) = 2 ^ min n ((m - 1) - j) * x j`. -/
theorem stabilizingShiftCLM_pow_apply_add (m n j : ℕ) (x : ellInftyNat) :
    ((stabilizingShiftCLM m ^ n) x) (j + n) = (2 : ℝ) ^ min n ((m - 1) - j) * x j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.add_succ, stabilizingShiftCLM_apply_succ, ih]
    by_cases h : j + n < m - 1
    · rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h),
        Nat.min_eq_left (by omega : n + 1 ≤ (m - 1) - j),
        Nat.min_eq_left (by omega : n ≤ (m - 1) - j), pow_succ']
      ring
    · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'),
        Nat.min_eq_right (by omega : (m - 1) - j ≤ n + 1),
        Nat.min_eq_right (by omega : (m - 1) - j ≤ n), one_mul]

/-- Norm stabilization of `stabilizingShiftCLM m` from power `m - 1` onward: for every `n ≥ m - 1`
and `x : ellInftyNat`, `‖(T_m ^ n) x‖ = ‖(T_m ^ (m - 1)) x‖`. -/
theorem norm_stabilizingShiftCLM_pow_of_le (m : ℕ) {n : ℕ} (hn : m - 1 ≤ n) (x : ellInftyNat) :
    ‖(stabilizingShiftCLM m ^ n) x‖ = ‖(stabilizingShiftCLM m ^ (m - 1)) x‖ := by
  apply le_antisymm
  · refine lp.norm_le_of_forall_le (lp.norm_nonneg' _) fun t ↦ ?_
    by_cases ht : t < n
    · rw [stabilizingShiftCLM_pow_apply_lt m x ht, norm_zero]; exact lp.norm_nonneg' _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
      have heq : ((stabilizingShiftCLM m ^ n) x) (n + j) =
          ((stabilizingShiftCLM m ^ (m - 1)) x) (j + (m - 1)) := by
        rw [Nat.add_comm n j, stabilizingShiftCLM_pow_apply_add,
          stabilizingShiftCLM_pow_apply_add, Nat.min_eq_right (by omega : (m - 1) - j ≤ n),
          Nat.min_eq_right (by omega : (m - 1) - j ≤ m - 1)]
      rw [heq]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ (j + (m - 1))
  · refine lp.norm_le_of_forall_le (lp.norm_nonneg' _) fun t ↦ ?_
    by_cases ht : t < m - 1
    · rw [stabilizingShiftCLM_pow_apply_lt m x ht, norm_zero]; exact lp.norm_nonneg' _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
      have heq : ((stabilizingShiftCLM m ^ (m - 1)) x) ((m - 1) + j) =
          ((stabilizingShiftCLM m ^ n) x) (j + n) := by
        rw [Nat.add_comm (m - 1) j, stabilizingShiftCLM_pow_apply_add,
          stabilizingShiftCLM_pow_apply_add, Nat.min_eq_right (by omega : (m - 1) - j ≤ m - 1),
          Nat.min_eq_right (by omega : (m - 1) - j ≤ n)]
      rw [heq]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ (j + n)

/-- Every power `stabilizingShiftCLM m ^ ℓ` has orbit norm bounded above by
`‖(stabilizingShiftCLM m ^ m) x‖`. -/
theorem norm_stabilizingShiftCLM_pow_le (m ℓ : ℕ) (x : ellInftyNat) :
    ‖(stabilizingShiftCLM m ^ ℓ) x‖ ≤ ‖(stabilizingShiftCLM m ^ m) x‖ := by
  refine lp.norm_le_of_forall_le (lp.norm_nonneg' _) fun t ↦ ?_
  by_cases ht : t < ℓ
  · rw [stabilizingShiftCLM_pow_apply_lt m x ht, norm_zero]; exact lp.norm_nonneg' _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
    rw [Nat.add_comm ℓ j, stabilizingShiftCLM_pow_apply_add, norm_mul]
    have hpow : ‖(2 : ℝ) ^ min ℓ ((m - 1) - j)‖ ≤ ‖(2 : ℝ) ^ ((m - 1) - j)‖ := by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (Nat.min_le_right _ _)
    have hmul : ‖(2 : ℝ) ^ min ℓ ((m - 1) - j)‖ * ‖x j‖ ≤
        ‖((stabilizingShiftCLM m ^ m) x) (j + m)‖ := by
      rw [stabilizingShiftCLM_pow_apply_add,
        Nat.min_eq_right (by omega : (m - 1) - j ≤ m), norm_mul]
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    exact hmul.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero _ (j + m))

/-- `stabilizingShiftCLM m` satisfies both norm-stabilization hypotheses:
`‖(T_m ^ m) x‖ = ‖(T_m ^ (m - 1)) x‖` and `‖(T_m ^ ℓ) x‖ ≤ ‖(T_m ^ m) x‖` for all `ℓ < m - 1`
and `x : ellInftyNat`. -/
theorem stabilizingShiftCLM_norm_stabilizes (m : ℕ) (x : ellInftyNat) :
    ‖(stabilizingShiftCLM m ^ m) x‖ = ‖(stabilizingShiftCLM m ^ (m - 1)) x‖ ∧
      ∀ ℓ : ℕ, ℓ < m - 1 →
        ‖(stabilizingShiftCLM m ^ ℓ) x‖ ≤ ‖(stabilizingShiftCLM m ^ m) x‖ :=
  ⟨norm_stabilizingShiftCLM_pow_of_le m (Nat.sub_le m 1) x,
    fun ℓ _ ↦ norm_stabilizingShiftCLM_pow_le m ℓ x⟩

/-- The unit basis vector `e₀ = lp.single ⊤ 0 1` in `ℓ^∞(ℕ)`. -/
noncomputable def ellInftyBasisZero : ellInftyNat := lp.single ⊤ 0 (1 : ℝ)

/-- Definitional unfolding equation for `ellInftyBasisZero`. -/
theorem ellInftyBasisZero_def : ellInftyBasisZero = lp.single ⊤ 0 (1 : ℝ) := by rfl

private lemma ellInftyBasisZero_zero : ellInftyBasisZero 0 = 1 :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ 0 1

private lemma ellInftyBasisZero_ne {j : ℕ} (hj : j ≠ 0) : ellInftyBasisZero j = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ⊤ 0 1 hj

/-- Exact orbit norm of `ellInftyBasisZero` under `stabilizingShiftCLM m`:
`‖(T_m ^ n) e₀‖ = 2 ^ min n (m - 1)` for all `m, n : ℕ`. -/
theorem norm_stabilizingShiftCLM_pow_basisZero (m n : ℕ) :
    ‖(stabilizingShiftCLM m ^ n) ellInftyBasisZero‖ = (2 : ℝ) ^ min n (m - 1) := by
  have hn_val : ((stabilizingShiftCLM m ^ n) ellInftyBasisZero) n = (2 : ℝ) ^ min n (m - 1) := by
    have h0 := stabilizingShiftCLM_pow_apply_add m n 0 ellInftyBasisZero
    rwa [zero_add, Nat.sub_zero, ellInftyBasisZero_zero, mul_one] at h0
  apply le_antisymm
  · refine lp.norm_le_of_forall_le (by positivity) fun t ↦ ?_
    rcases lt_trichotomy t n with hlt | rfl | hgt
    · rw [stabilizingShiftCLM_pow_apply_lt m ellInftyBasisZero hlt, norm_zero]; positivity
    · rw [hn_val, Real.norm_of_nonneg (by positivity)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
      rw [Nat.add_comm n j, stabilizingShiftCLM_pow_apply_add,
        ellInftyBasisZero_ne (by omega), mul_zero, norm_zero]
      positivity
  · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero
      ((stabilizingShiftCLM m ^ n) ellInftyBasisZero) n
    rwa [hn_val, Real.norm_of_nonneg (by positivity)] at hle

/-- **Universal sharpness of `(m - 2) / k + 2`**: for every `m ≥ 2`, `k ≥ 1`, and
`μ ≤ (m - 2) / k + 1`, `stabilizingShiftCLM m ^ k` is not a `(μ, ∞)`-isometry on `ℓ^∞(ℕ)`. -/
theorem not_isMInftyIsometry_stabilizingShiftCLM_pow_le {m k μ : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hμ : μ ≤ (m - 2) / k + 1) :
    ¬ IsMInftyIsometry μ (stabilizingShiftCLM m ^ k) := by
  intro hiso; set L : ℕ := (m - 2) / k + 1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hμ
  have hL : IsMInftyIsometry L (stabilizingShiftCLM m ^ k) := by
    rw [show L = μ + d from hd]; clear hd hμ
    induction d with | zero => simpa using hiso | succ d ih => exact ih.succ
  have hkL : m - 1 ≤ k * L := by
    have hdiv := Nat.div_add_mod (m - 2) k
    have hmod := Nat.mod_lt (m - 2) (by omega : 0 < k)
    have hmul : k * L = k * ((m - 2) / k) + k := by dsimp [L]; ring
    omega
  have hnormL :
      ‖((stabilizingShiftCLM m ^ k) ^ L) ellInftyBasisZero‖ = (2 : ℝ) ^ (m - 1) := by
    rw [← pow_mul, norm_stabilizingShiftCLM_pow_basisZero, Nat.min_eq_right hkL]
  have hnorm_lt : ∀ j < L,
      ‖((stabilizingShiftCLM m ^ k) ^ j) ellInftyBasisZero‖ < (2 : ℝ) ^ (m - 1) := fun j hj ↦ by
    have hj_le : j ≤ (m - 2) / k := by dsimp [L] at hj; omega
    have hkj : k * j ≤ m - 2 := (Nat.mul_le_mul_left k hj_le).trans (Nat.mul_div_le (m - 2) k)
    rw [← pow_mul, norm_stabilizingShiftCLM_pow_basisZero,
      Nat.min_eq_left (by omega : k * j ≤ m - 1)]
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hwin := (isMInftyIsometry_iff.mp hL).2 ellInftyBasisZero
  have hL_mem : L ∈ Finset.Icc 0 L := Finset.mem_Icc.mpr ⟨Nat.zero_le L, le_rfl⟩
  rcases Nat.even_or_odd L with hLe | hLo
  · obtain ⟨j, hj_mem, hjo, hle⟩ := hwin.1 L hL_mem hLe
    have hj_ne : j ≠ L := fun h ↦ Nat.not_odd_iff_even.mpr hLe (h ▸ hjo)
    linarith [hnorm_lt j (lt_of_le_of_ne (Finset.mem_Icc.mp hj_mem).2 hj_ne)]
  · obtain ⟨j, hj_mem, hje, hle⟩ := hwin.2 L hL_mem hLo
    have hj_ne : j ≠ L := fun h ↦ Nat.not_even_iff_odd.mpr hLo (h ▸ hje)
    linarith [hnorm_lt j (lt_of_le_of_ne (Finset.mem_Icc.mp hj_mem).2 hj_ne)]

/-- Whenever `2 ≤ m`, `1 ≤ k`, and `¬ (k ∣ m - 1)`, `⌈(m : ℝ) / k⌉₊ = (m - 2) / k + 1`. -/
theorem ceil_div_eq_stabilizedPowOrder_pred_of_not_dvd {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hndvd : ¬ k ∣ m - 1) : Nat.ceil ((m : ℝ) / k) = (m - 2) / k + 1 := by
  rw [Nat.ceil_div_eq_add_sub_one_div (K := ℝ) m k,
    show m + k - 1 = (m - 1) + k by omega, Nat.add_div_right (m - 1) (by omega),
    Nat.dvd_iff_mod_eq_zero] at *
  set q := (m - 1) / k; set r := (m - 1) % k
  have hdiv : k * q + r = m - 1 := Nat.div_add_mod (m - 1) k
  have hlt : r < k := Nat.mod_lt (m - 1) (by omega)
  have hq : (m - 2) / k = q := by
    rw [show m - 2 = k * q + (r - 1) by omega, Nat.mul_add_div (by omega : 0 < k),
      Nat.div_eq_of_lt (by omega : r - 1 < k), add_zero]
  rw [hq]

/-- Whenever `2 ≤ m`, `1 ≤ k`, and `¬ (k ∣ m - 1)`, `stabilizingShiftCLM m ^ k` is not a
`(⌈(m : ℝ) / k⌉₊, ∞)`-isometry on `ℓ^∞(ℕ)`, despite `stabilizingShiftCLM m` satisfying all
norm-stabilization hypotheses at order `m`. -/
theorem not_isMInftyIsometry_ceil_of_not_dvd {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hndvd : ¬ k ∣ m - 1) :
    ¬ IsMInftyIsometry (Nat.ceil ((m : ℝ) / k)) (stabilizingShiftCLM m ^ k) :=
  not_isMInftyIsometry_stabilizingShiftCLM_pow_le hm hk
    (ceil_div_eq_stabilizedPowOrder_pred_of_not_dvd hm hk hndvd).le

/-- Concrete `(m, k) = (3, 3)` witness on `ℓ^∞(ℕ)`: `⌈3 / 3⌉₊ = 1`, `stabilizingShiftCLM 3 ^ 3`
is not a `(1, ∞)`-isometry, and `stabilizingShiftCLM 3 ^ 3` is a `(2, ∞)`-isometry. -/
theorem not_isMInftyIsometry_stabilizingShiftCLM_three_pow_three :
    Nat.ceil ((3 : ℝ) / 3) = 1 ∧ ¬ IsMInftyIsometry 1 (stabilizingShiftCLM 3 ^ 3) ∧
      IsMInftyIsometry 2 (stabilizingShiftCLM 3 ^ 3) :=
  ⟨by norm_num,
    not_isMInftyIsometry_stabilizingShiftCLM_pow_le (by decide) (by decide) (by decide),
    IsMInftyIsometry.pow_of_norm_stabilizes_order (m := 3) (k := 3) (by decide) (by decide)
      (stabilizingShiftCLM_norm_stabilizes 3)⟩

/-- Concrete `(m, k) = (4, 2)` witness on `ℓ^∞(ℕ)`: `⌈4 / 2⌉₊ = 2`, `stabilizingShiftCLM 4 ^ 2`
is not a `(2, ∞)`-isometry, and `stabilizingShiftCLM 4 ^ 2` is a `(3, ∞)`-isometry. -/
theorem not_isMInftyIsometry_stabilizingShiftCLM_four_pow_two :
    Nat.ceil ((4 : ℝ) / 2) = 2 ∧ ¬ IsMInftyIsometry 2 (stabilizingShiftCLM 4 ^ 2) ∧
      IsMInftyIsometry 3 (stabilizingShiftCLM 4 ^ 2) :=
  ⟨by norm_num,
    not_isMInftyIsometry_stabilizingShiftCLM_pow_le (by decide) (by decide) (by decide),
    IsMInftyIsometry.pow_of_norm_stabilizes_order (m := 4) (k := 2) (by decide) (by decide)
      (stabilizingShiftCLM_norm_stabilizes 4)⟩

end StabilizingShiftSharpness

end Papers.arxiv_2503_09654
