module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Ekaterina A. Vassilieva, "A
   permutation based approach to the $q$-deformation of the Dynkin Operator", arXiv:2504.09709
   (v2), https://arxiv.org/abs/2504.09709v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09709.DynkinAction
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Papers.arxiv_2504_09709.QIntegers
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Idempotence of the Dynkin Operator, Zero Coefficients, and Spectrum

This module formalizes Section 3.1 and Section 3.2 of Grinberg and Vassilieva
(`arXiv:2504.09709v2`), establishing under standard Lean axioms:

- **Idempotence (`L550–584`, Eqs. `(equation.vnbi)`, `(equation.vndi)`, `(equation.vn2vn)`)**:
  `dynkinOp_mul_basisB`, `dynkinOp_mul_basisB_of_nonempty`, `dynkinOp_mul_basisD`,
  `dynkinOp_sq`, `dynkinOp_pow_two`, `dynkinOp_idempotent`, and `dynkinOp_idempotent_field`.
- **Zero-coefficient criteria (`corollary.zerocoeffs`, `L591–609`)**: repaired characterizations
  under `0 < n` (`coeffB_dynkinQ_mul_basisB_eq_zero_iff_of_isPrimitiveRoot`,
  `coeffB_dynkinQ_mul_basisB_eq_zero_iff_one`, `coeffB_dynkinQ_mul_basisB_eq_zero_iff_zero`,
  `coeffB_dynkinQ_mul_basisB_eq_zero_iff_not_rootOfUnity`, `corollary_zerocoeffs`), together
  with explicit `n = 0` counterexamples over `ℚ` falsifying all four literal clauses when
  `0 < n` is omitted, and a non-vacuity witness at `n = 1`.
- **Eigenvalues and characteristic polynomial (`corollary.eigen`, `L611–623`)**:
  `dynkinLeftMul`, `dynkinEigenval`, `one_sub_mul_dynkinEigenval`,
  `coeffB_dynkinQ_mul_basisB_self`, `charpoly_dynkinLeftMul`, `hasEigenvalue_dynkinLeftMul_iff`,
  `hasEigenvalue_dynkinLeftMul_iff_of_ne_one`, `dynkinEigenval_eq_zero_iff_of_isPrimitiveRoot`,
  `dynkinEigenval_eq_zero_of_dvd_of_pow_eq_one`, and `corollary_eigen_nonvacuous`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709v2`):
- Section 3.1 (lines 546–584): `dynkinOp_mul_basisB`, `dynkinOp_mul_basisD`, `dynkinOp_sq`,
  `dynkinOp_pow_two`, `dynkinOp_idempotent`, `dynkinOp_idempotent_field`.
- Section 3.2 (`corollary.zerocoeffs`, lines 587–609): repaired `0 < n` iff clauses,
  `corollary_zerocoeffs`, `n = 0` refutations over `ℚ`, `corollary_zerocoeffs_nonvacuous`.
- Section 3.2 (`corollary.eigen`, lines 611–623): `dynkinLeftMul`, `dynkinEigenval`,
  `charpoly_dynkinLeftMul`, `hasEigenvalue_dynkinLeftMul_iff`,
  `hasEigenvalue_dynkinLeftMul_iff_of_ne_one`, `dynkinEigenval_eq_zero_iff_of_isPrimitiveRoot`,
  `dynkinEigenval_eq_zero_of_dvd_of_pow_eq_one`, and `corollary_eigen_nonvacuous`.

## Formalization notes

1. `corollary.zerocoeffs` (line 594) quantifies over `n ∈ ℕ` without `0 < n`; for `n = 0`,
   `dynkinQ ℚ 0 q = 0` forces `coeffB ℚ 0 ∅ (dynkinQ ℚ 0 q * basisB ℚ 0 ∅) = 0`, refuting all
   four literal `iff` statements at `I = K = ∅`. The repaired theorem adds `0 < n`.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset
open QAnalogue

/-! ### 1. Idempotence of the Classical Dynkin Operator -/

section Idempotence

/-- Left multiplication of `\mathbf{V}_n` on `\mathbf{B}_I`: `\mathbf{V}_n \mathbf{B}_I` equals
`\mathbf{V}_n` when `I = ∅` and `0` otherwise, for every `n : ℕ` and commutative ring `k`. -/
theorem dynkinOp_mul_basisB (k : Type*) [CommRing k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    dynkinOp k n * basisB k n I = if I = ∅ then dynkinOp k n else 0 := by
  by_cases hI : I = ∅
  · subst hI
    rw [ite_eq_left rfl, basisB_empty, mul_one]
  · rw [ite_eq_right hI]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (Finset.eq_empty_of_isEmpty (α := Fin 0) I) hI
    · have hmemL : dynkinOp k n * basisB k n I ∈ descentSubmodule k n := by
        rw [← mem_descentSubalgebra_iff, dynkinOp_def]
        exact (descentSubalgebra k n).mul_mem (dynkinQ_mem_descentSubalgebra k n 1)
          (basisB_mem_descentSubalgebra k n I)
      refine ext_descentSubmodule_coeffB k n hmemL (descentSubmodule k n).zero_mem fun K ↦ ?_
      rw [map_zero, dynkinOp_def, coeffB_dynkinQ_mul_basisB k hn isUnit_one I K]
      split_ifs with hIK
      · have hcard : I.card ≠ 0 :=
          Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
        rw [Ring.inverse_one, sub_self, zero_pow hcard, mul_zero, zero_mul]
      · rfl

/-- When `I` is nonempty, `\mathbf{V}_n \mathbf{B}_I = 0`. -/
theorem dynkinOp_mul_basisB_of_nonempty (k : Type*) [CommRing k] {n : ℕ}
    {I : Finset (Fin (n - 1))} (hI : I.Nonempty) :
    dynkinOp k n * basisB k n I = 0 := by
  rw [dynkinOp_mul_basisB, ite_eq_right hI.ne_empty]

/-- Left multiplication of `\mathbf{V}_n` on `\mathbf{D}_I`:
`\mathbf{V}_n \mathbf{D}_I = (-1)^{|I|} \mathbf{V}_n` for all `n : ℕ` and `I`. -/
theorem dynkinOp_mul_basisD (k : Type*) [CommRing k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    dynkinOp k n * basisD k n I = (-1 : k) ^ I.card • dynkinOp k n := by
  rw [basisD_eq_sum_basisB, mul_sum]
  refine (Finset.sum_eq_single ∅ (fun J _ hJ ↦ ?_) (fun h ↦ ?_)).trans ?_
  · rw [Algebra.mul_smul_comm, dynkinOp_mul_basisB, ite_eq_right hJ, smul_zero]
  · exact absurd (Finset.empty_mem_powerset I) h
  · rw [Algebra.mul_smul_comm, dynkinOp_mul_basisB, ite_eq_left rfl, Finset.card_empty,
      Nat.sub_zero]

/-- Multiplicative square of the Dynkin operator: `\mathbf{V}_n \mathbf{V}_n = n \mathbf{V}_n`.
-/
theorem dynkinOp_sq (k : Type*) [CommRing k] (n : ℕ) :
    dynkinOp k n * dynkinOp k n = (n : k) • dynkinOp k n := by
  conv_lhs => rhs; rw [dynkinOp_def, dynkinQ_eq_sum_basisD]
  rw [mul_sum]
  have hterm : ∀ m : Fin n,
      dynkinOp k n * ((-1 : k) ^ m.1 • basisD k n (prefixSet n m.1)) = dynkinOp k n := by
    intro m
    have hle : m.1 ≤ n - 1 := Nat.le_pred_of_lt m.isLt
    rw [Algebra.mul_smul_comm, dynkinOp_mul_basisD, card_prefixSet, min_eq_left hle, smul_smul,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k n]

/-- Power-two identity `\mathbf{V}_n^2 = n \mathbf{V}_n`. -/
theorem dynkinOp_pow_two (k : Type*) [CommRing k] (n : ℕ) :
    dynkinOp k n ^ 2 = (n : k) • dynkinOp k n := by
  rw [sq, dynkinOp_sq]

/-- Whenever `(n : k)` is a unit in `k`, `Ring.inverse (n : k) • \mathbf{V}_n` is idempotent. -/
theorem dynkinOp_idempotent (k : Type*) [CommRing k] {n : ℕ} (hn : IsUnit (n : k)) :
    ((Ring.inverse (n : k)) • dynkinOp k n) ^ 2 = (Ring.inverse (n : k)) • dynkinOp k n := by
  rw [sq, smul_mul_smul_comm, dynkinOp_sq, smul_smul, mul_assoc, Ring.inverse_mul_cancel _ hn,
    mul_one]

/-- Over a field `k` with `(n : k) ≠ 0`, `(n : k)⁻¹ • \mathbf{V}_n` is idempotent. -/
theorem dynkinOp_idempotent_field (k : Type*) [Field k] {n : ℕ} (hn : (n : k) ≠ 0) :
    ((n : k)⁻¹ • dynkinOp k n) ^ 2 = (n : k)⁻¹ • dynkinOp k n := by
  have h := dynkinOp_idempotent k hn.isUnit
  rwa [Ring.inverse_eq_inv'] at h

end Idempotence

/-! ### 2. Zero Coefficients of `V_n^{(q)} B_I` and `n = 0` Counterexamples -/

section ZeroCoefficients

/-- Over a field `k` with `0 < n`, if `q` is a primitive `p`-th root of unity (`1 < p`), then
`[\mathbf{B}_K] \mathbf{V}_n^{(q)} \mathbf{B}_I = 0` iff `I ⊈ K` or `\overline{K | I}`
contains a multiple of `p`. -/
theorem coeffB_dynkinQ_mul_basisB_eq_zero_iff_of_isPrimitiveRoot (k : Type*) [Field k]
    {n p : ℕ} (hn : 0 < n) (hp : 1 < p) {q : k} (hq : IsPrimitiveRoot q p)
    (I K : Finset (Fin (n - 1))) :
    coeffB k n K (dynkinQ k n q * basisB k n I) = 0 ↔
      ¬ I ⊆ K ∨ ∃ v ∈ subsetSplitRight n K I, p ∣ (v : ℕ) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hq1 : q ≠ 1 := hq.ne_one hp
  have hqinv1 : q⁻¹ ≠ 1 := inv_ne_one.mpr hq1
  rw [coeffB_dynkinQ_mul_basisB_field k hn hq0 I K]
  by_cases hIK : I ⊆ K
  · rw [ite_eq_left hIK, or_iff_right (not_not.mpr hIK)]
    have hpre : (-1 : k) ^ K.card * q ^ (n - 1) * (1 - q⁻¹) ^ I.card ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hq0)) ?_
      · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      · exact pow_ne_zero _ (sub_ne_zero.mpr hqinv1.symm)
    rw [mul_eq_zero, or_iff_right hpre, List.prod_eq_zero_iff]
    simp only [List.mem_map]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [qInt_eq_zero_iff_of_ne_one hqinv1 (v : ℕ), inv_pow, inv_eq_one, hq.pow_eq_one_iff_dvd]
  · rw [ite_eq_right hIK]
    exact iff_of_true rfl (Or.inl hIK)

/-- Over a characteristic-zero field `k` with `0 < n`,
`[\mathbf{B}_K] \mathbf{V}_n^{(1)} \mathbf{B}_I = 0` iff `I ≠ ∅`. -/
theorem coeffB_dynkinQ_mul_basisB_eq_zero_iff_one (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (hn : 0 < n) (I K : Finset (Fin (n - 1))) :
    coeffB k n K (dynkinQ k n 1 * basisB k n I) = 0 ↔ I ≠ ∅ := by
  by_cases hI : I = ∅
  · subst hI
    rw [ne_eq, iff_false_intro (not_not.mpr rfl), iff_false]
    rw [coeffB_dynkinQ_mul_basisB_field k hn one_ne_zero ∅ K, ite_eq_left (Finset.empty_subset K),
      subsetSplitRight_empty_right hn K, Finset.card_empty, pow_zero, mul_one,
      List.map_singleton, List.prod_singleton, inv_one, qInt_one_left]
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ one_ne_zero)) ?_
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · exact Nat.cast_ne_zero.mpr
        ((DualEquivalence.descentSetToComp n K).getLast
          (descentSetToComp_ne_nil_of_pos hn K)).pos.ne'
  · rw [← dynkinOp_def, dynkinOp_mul_basisB, ite_eq_right hI, map_zero]
    exact iff_of_true rfl hI

/-- Over a field `k` with `0 < n`,
`[\mathbf{B}_K] \mathbf{V}_n^{(0)} \mathbf{B}_I = 0` iff `I ≠ K`. -/
theorem coeffB_dynkinQ_mul_basisB_eq_zero_iff_zero (k : Type*) [Field k]
    {n : ℕ} (hn : 0 < n) (I K : Finset (Fin (n - 1))) :
    coeffB k n K (dynkinQ k n 0 * basisB k n I) = 0 ↔ I ≠ K := by
  rw [dynkinQ_zero_param hn, one_mul, coeffB_basisB]
  split_ifs with hIK
  · exact iff_of_false one_ne_zero (not_not.mpr hIK)
  · exact iff_of_true rfl hIK

/-- Over a field `k` with `0 < n`, if `q ≠ 0` is not a root of unity, then
`[\mathbf{B}_K] \mathbf{V}_n^{(q)} \mathbf{B}_I = 0` iff `I ⊈ K`. -/
theorem coeffB_dynkinQ_mul_basisB_eq_zero_iff_not_rootOfUnity (k : Type*) [Field k]
    {n : ℕ} (hn : 0 < n) {q : k} (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (I K : Finset (Fin (n - 1))) :
    coeffB k n K (dynkinQ k n q * basisB k n I) = 0 ↔ ¬ I ⊆ K := by
  have hq1 : q ≠ 1 := by simpa using hq 1 Nat.one_pos
  have hqinv1 : q⁻¹ ≠ 1 := inv_ne_one.mpr hq1
  rw [coeffB_dynkinQ_mul_basisB_field k hn hq0 I K]
  by_cases hIK : I ⊆ K
  · rw [ite_eq_left hIK]
    refine iff_of_false ?_ (not_not.mpr hIK)
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hq0)) ?_) ?_
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · exact pow_ne_zero _ (sub_ne_zero.mpr hqinv1.symm)
    · refine List.prod_ne_zero ?_
      intro hmem
      rcases List.mem_map.mp hmem with ⟨v, _, hv0⟩
      rw [qInt_eq_zero_iff_of_ne_one hqinv1 (v : ℕ), inv_pow, inv_eq_one] at hv0
      exact hq (v : ℕ) v.pos hv0
  · rw [ite_eq_right hIK]
    exact iff_of_true rfl hIK

/-- Repaired four-clause characterization of zero `\mathbf{B}`-coefficients for
`\mathbf{V}_n^{(q)} \mathbf{B}_I` over a characteristic-zero field with `0 < n`. -/
theorem corollary_zerocoeffs (k : Type*) [Field k] [CharZero k] {n : ℕ} (hn : 0 < n)
    (q : k) (I K : Finset (Fin (n - 1))) :
    (∀ p : ℕ, 1 < p → IsPrimitiveRoot q p →
      (coeffB k n K (dynkinQ k n q * basisB k n I) = 0 ↔
        ¬ I ⊆ K ∨ ∃ v ∈ subsetSplitRight n K I, p ∣ (v : ℕ))) ∧
    (q = 1 → (coeffB k n K (dynkinQ k n q * basisB k n I) = 0 ↔ I ≠ ∅)) ∧
    (q = 0 → (coeffB k n K (dynkinQ k n q * basisB k n I) = 0 ↔ I ≠ K)) ∧
    (q ≠ 0 → (∀ m : ℕ, 0 < m → q ^ m ≠ 1) →
      (coeffB k n K (dynkinQ k n q * basisB k n I) = 0 ↔ ¬ I ⊆ K)) :=
  ⟨fun _ hp hq ↦ coeffB_dynkinQ_mul_basisB_eq_zero_iff_of_isPrimitiveRoot k hn hp hq I K,
    by rintro rfl; exact coeffB_dynkinQ_mul_basisB_eq_zero_iff_one k hn I K,
    by rintro rfl; exact coeffB_dynkinQ_mul_basisB_eq_zero_iff_zero k hn I K,
    fun hq0 hq ↦ coeffB_dynkinQ_mul_basisB_eq_zero_iff_not_rootOfUnity k hn hq0 hq I K⟩

/-- For `n = 0`, every `\mathbf{B}`-coefficient of `\mathbf{V}_0^{(q)} \mathbf{B}_I` vanishes.
-/
theorem coeffB_dynkinQ_mul_basisB_zero_n (k : Type*) [CommRing k] (q : k)
    (I K : Finset (Fin (0 - 1))) :
    coeffB k 0 K (dynkinQ k 0 q * basisB k 0 I) = 0 := by
  rw [dynkinQ_zero_n, zero_mul, map_zero]

private theorem subsetSplitRight_zero_n (I K : Finset (Fin (0 - 1))) :
    subsetSplitRight 0 K I = [] := by
  have hIK : I = K := by
    rw [Finset.eq_empty_of_isEmpty (α := Fin 0) I, Finset.eq_empty_of_isEmpty (α := Fin 0) K]
  subst hIK
  rw [subsetSplitRight_self, DualEquivalence.descentSetToComp_zero]

private theorem isPrimitiveRoot_neg_one_rat : IsPrimitiveRoot (-1 : ℚ) 2 :=
  IsPrimitiveRoot.neg_one 0 (by decide)

/-- Counterexample over `ℚ` at `n = 0, I = K = ∅, q = -1, p = 2` refuting the primitive-root
clause without `0 < n`. -/
theorem corollary_zerocoeffs_counterexample_primitiveRoot :
    IsPrimitiveRoot (-1 : ℚ) 2 ∧ 1 < 2 ∧
      ¬ (coeffB ℚ 0 (∅ : Finset (Fin (0 - 1)))
          (dynkinQ ℚ 0 (-1) * basisB ℚ 0 (∅ : Finset (Fin (0 - 1)))) = 0 ↔
        ¬ (∅ : Finset (Fin (0 - 1))) ⊆ ∅ ∨
          ∃ v ∈ subsetSplitRight 0 (∅ : Finset (Fin (0 - 1))) ∅, 2 ∣ (v : ℕ)) := by
  refine ⟨isPrimitiveRoot_neg_one_rat, by decide, fun hiff ↦ ?_⟩
  have h0 : coeffB ℚ 0 (∅ : Finset (Fin (0 - 1)))
      (dynkinQ ℚ 0 (-1) * basisB ℚ 0 (∅ : Finset (Fin (0 - 1)))) = 0 :=
    coeffB_dynkinQ_mul_basisB_zero_n ℚ (-1) ∅ ∅
  rcases hiff.mp h0 with hsub | ⟨v, hv, _⟩
  · exact hsub Subset.rfl
  · rw [subsetSplitRight_zero_n] at hv
    simp at hv

/-- Counterexample over `ℚ` at `n = 0, I = K = ∅, q = 1` refuting the `q = 1` clause without
`0 < n`. -/
theorem corollary_zerocoeffs_counterexample_one :
    ¬ (coeffB ℚ 0 (∅ : Finset (Fin (0 - 1)))
        (dynkinQ ℚ 0 1 * basisB ℚ 0 (∅ : Finset (Fin (0 - 1)))) = 0 ↔
      (∅ : Finset (Fin (0 - 1))) ≠ ∅) := by
  intro hiff
  exact (hiff.mp (coeffB_dynkinQ_mul_basisB_zero_n ℚ 1 ∅ ∅)) rfl

/-- Counterexample over `ℚ` at `n = 0, I = K = ∅, q = 0` refuting the `q = 0` clause without
`0 < n`. -/
theorem corollary_zerocoeffs_counterexample_zero :
    ¬ (coeffB ℚ 0 (∅ : Finset (Fin (0 - 1)))
        (dynkinQ ℚ 0 0 * basisB ℚ 0 (∅ : Finset (Fin (0 - 1)))) = 0 ↔
      (∅ : Finset (Fin (0 - 1))) ≠ ∅) := by
  intro hiff
  exact (hiff.mp (coeffB_dynkinQ_mul_basisB_zero_n ℚ 0 ∅ ∅)) rfl

/-- Counterexample over `ℚ` at `n = 0, I = K = ∅, q = 2` refuting the non-root-of-unity clause
without `0 < n`. -/
theorem corollary_zerocoeffs_counterexample_not_rootOfUnity :
    (2 : ℚ) ≠ 0 ∧ (∀ m : ℕ, 0 < m → (2 : ℚ) ^ m ≠ 1) ∧
      ¬ (coeffB ℚ 0 (∅ : Finset (Fin (0 - 1)))
          (dynkinQ ℚ 0 2 * basisB ℚ 0 (∅ : Finset (Fin (0 - 1)))) = 0 ↔
        ¬ (∅ : Finset (Fin (0 - 1))) ⊆ ∅) := by
  refine ⟨by norm_num, fun m hm hpow ↦ ?_, fun hiff ↦ ?_⟩
  · exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hm.ne').ne' hpow
  · exact (hiff.mp (coeffB_dynkinQ_mul_basisB_zero_n ℚ 2 ∅ ∅)) Subset.rfl

/-- Combined four-part refutation over `ℚ` at `n = 0, I = K = ∅` showing that dropping `0 < n`
falsifies every literal `iff` clause of the zero-coefficient characterization. -/
theorem corollary_zerocoeffs_literal_false_at_zero :
    (IsPrimitiveRoot (-1 : ℚ) 2 ∧ 1 < 2 ∧
      ¬ (coeffB ℚ 0 (∅ : Finset (Fin (0 - 1)))
          (dynkinQ ℚ 0 (-1) * basisB ℚ 0 (∅ : Finset (Fin (0 - 1)))) = 0 ↔
        ¬ (∅ : Finset (Fin (0 - 1))) ⊆ ∅ ∨
          ∃ v ∈ subsetSplitRight 0 (∅ : Finset (Fin (0 - 1))) ∅, 2 ∣ (v : ℕ))) ∧
    ¬ (coeffB ℚ 0 (∅ : Finset (Fin (0 - 1)))
        (dynkinQ ℚ 0 1 * basisB ℚ 0 (∅ : Finset (Fin (0 - 1)))) = 0 ↔
      (∅ : Finset (Fin (0 - 1))) ≠ ∅) ∧
    ¬ (coeffB ℚ 0 (∅ : Finset (Fin (0 - 1)))
        (dynkinQ ℚ 0 0 * basisB ℚ 0 (∅ : Finset (Fin (0 - 1)))) = 0 ↔
      (∅ : Finset (Fin (0 - 1))) ≠ ∅) ∧
    ((2 : ℚ) ≠ 0 ∧ (∀ m : ℕ, 0 < m → (2 : ℚ) ^ m ≠ 1) ∧
      ¬ (coeffB ℚ 0 (∅ : Finset (Fin (0 - 1)))
          (dynkinQ ℚ 0 2 * basisB ℚ 0 (∅ : Finset (Fin (0 - 1)))) = 0 ↔
        ¬ (∅ : Finset (Fin (0 - 1))) ⊆ ∅)) :=
  ⟨corollary_zerocoeffs_counterexample_primitiveRoot,
    corollary_zerocoeffs_counterexample_one,
    corollary_zerocoeffs_counterexample_zero,
    corollary_zerocoeffs_counterexample_not_rootOfUnity⟩

/-- Non-vacuity witness for the repaired zero-coefficient characterization: `k = ℚ` and `n = 1`
satisfy all standing hypotheses of `corollary_zerocoeffs`, with
`coeffB ℚ 1 ∅ (V_1^{(1)} B_∅) = 1`. -/
theorem corollary_zerocoeffs_nonvacuous :
    ∃ (n : ℕ) (_ : 0 < n) (q : ℚ) (I K : Finset (Fin (n - 1))),
      coeffB ℚ n K (dynkinQ ℚ n q * basisB ℚ n I) = 1 ∧
      ((∀ p : ℕ, 1 < p → IsPrimitiveRoot q p →
        (coeffB ℚ n K (dynkinQ ℚ n q * basisB ℚ n I) = 0 ↔
          ¬ I ⊆ K ∨ ∃ v ∈ subsetSplitRight n K I, p ∣ (v : ℕ))) ∧
      (q = 1 → (coeffB ℚ n K (dynkinQ ℚ n q * basisB ℚ n I) = 0 ↔ I ≠ ∅)) ∧
      (q = 0 → (coeffB ℚ n K (dynkinQ ℚ n q * basisB ℚ n I) = 0 ↔ I ≠ K)) ∧
      (q ≠ 0 → (∀ m : ℕ, 0 < m → q ^ m ≠ 1) →
        (coeffB ℚ n K (dynkinQ ℚ n q * basisB ℚ n I) = 0 ↔ ¬ I ⊆ K))) := by
  refine ⟨1, Nat.one_pos, 1, ∅, ∅, ?_, corollary_zerocoeffs ℚ Nat.one_pos 1 ∅ ∅⟩
  rw [dynkinQ_one, basisB_empty, mul_one, coeffB_one, ite_eq_left rfl]

end ZeroCoefficients

/-! ### 3. Eigenvalues and Characteristic Polynomial -/

section Eigenvalues

/-- Left multiplication by `\mathbf{V}_n^{(q)}` as a `k`-linear endomorphism of Solomon's
descent algebra `descentSubalgebra k n`. -/
@[nolint defsWithUnderscore]
noncomputable def dynkinLeftMul (k : Type*) [CommRing k] (n : ℕ) (q : k) :
    Module.End k (descentSubalgebra k n) where
  toFun f := ⟨dynkinQ k n q * f.1, (descentSubalgebra k n).mul_mem
    (dynkinQ_mem_descentSubalgebra k n q) f.2⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c _ := Subtype.ext (Algebra.mul_smul_comm c _ _)

/-- Evaluation of `dynkinLeftMul` coerced back into `k S_n`. -/
@[simp]
theorem dynkinLeftMul_apply (k : Type*) [CommRing k] (n : ℕ) (q : k)
    (f : descentSubalgebra k n) :
    (dynkinLeftMul k n q f : MonoidAlgebra k (Equiv.Perm (Fin n))) =
      dynkinQ k n q * (f : MonoidAlgebra k (Equiv.Perm (Fin n))) := by
  rw [dynkinLeftMul]; rfl

/-- The diagonal eigenvalue candidate `e_I = (1 - q)^{|I|} \prod_{v \in \comp(I)} [v]_q`. -/
@[nolint defsWithUnderscore]
def dynkinEigenval (k : Type*) [CommRing k] (n : ℕ) (q : k) (I : Finset (Fin (n - 1))) : k :=
  (1 - q) ^ I.card *
    ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ qInt q (v : ℕ)).prod

/-- Definitional expansion of `dynkinEigenval`. -/
theorem dynkinEigenval_def (k : Type*) [CommRing k] (n : ℕ) (q : k)
    (I : Finset (Fin (n - 1))) :
    dynkinEigenval k n q I =
      (1 - q) ^ I.card *
        ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ qInt q (v : ℕ)).prod := by
  rw [dynkinEigenval]

private theorem prod_map_one_sub_mul_qInt {k : Type*} [CommRing k] (q : k) :
    ∀ S : List ℕ+,
      (1 - q) ^ S.length * (S.map fun v : ℕ+ ↦ qInt q (v : ℕ)).prod =
        (S.map fun v : ℕ+ ↦ 1 - q ^ (v : ℕ)).prod
  | [] => by simp
  | v :: S => by
      simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
      calc (1 - q) ^ S.length * (1 - q) *
            (qInt q (v : ℕ) * (S.map fun u : ℕ+ ↦ qInt q (u : ℕ)).prod)
          = ((1 - q) * qInt q (v : ℕ)) *
              ((1 - q) ^ S.length * (S.map fun u : ℕ+ ↦ qInt q (u : ℕ)).prod) := by ring
        _ = (1 - q ^ (v : ℕ)) * (S.map fun u : ℕ+ ↦ 1 - q ^ (u : ℕ)).prod := by
            rw [one_sub_mul_qInt, prod_map_one_sub_mul_qInt q S]

/-- For `0 < n` and any `q : k`, `(1 - q) * e_I = \prod_{v \in \comp(I)} (1 - q^v)`. -/
theorem one_sub_mul_dynkinEigenval (k : Type*) [CommRing k] {n : ℕ} (hn : 0 < n) (q : k)
    (I : Finset (Fin (n - 1))) :
    (1 - q) * dynkinEigenval k n q I =
      ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ 1 - q ^ (v : ℕ)).prod := by
  rw [dynkinEigenval_def, ← mul_assoc, mul_comm (1 - q), ← pow_succ,
    ← length_descentSetToComp hn I]
  exact prod_map_one_sub_mul_qInt q (DualEquivalence.descentSetToComp n I)

private theorem length_le_compWeight : ∀ α : List ℕ+, α.length ≤ NSym.compWeight α
  | [] => by simp
  | a :: t => by
      simp only [List.length_cons, NSym.compWeight_cons]
      have ha : 1 ≤ (a : ℕ) := a.pos
      have ht := length_le_compWeight t
      omega

private theorem pow_compWeight_sub_length_mul_prod_qInt_inv {k : Type*} [Field k] {q : k}
    (hq : q ≠ 0) :
    ∀ α : List ℕ+,
      q ^ (NSym.compWeight α - α.length) * (α.map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod =
        (α.map fun v : ℕ+ ↦ qInt q (v : ℕ)).prod
  | [] => by simp
  | v :: t => by
      have hv : 1 ≤ (v : ℕ) := v.pos
      have ht : t.length ≤ NSym.compWeight t := length_le_compWeight t
      have hexp : NSym.compWeight (v :: t) - (v :: t).length =
          ((v : ℕ) - 1) + (NSym.compWeight t - t.length) := by
        simp only [NSym.compWeight_cons, List.length_cons]
        omega
      simp only [hexp, pow_add, List.map_cons, List.prod_cons]
      calc (q ^ ((v : ℕ) - 1) * q ^ (NSym.compWeight t - t.length)) *
            (qInt q⁻¹ (v : ℕ) * (t.map fun u : ℕ+ ↦ qInt q⁻¹ (u : ℕ)).prod)
          = (qInt q⁻¹ (v : ℕ) * q ^ ((v : ℕ) - 1)) *
              (q ^ (NSym.compWeight t - t.length) *
                (t.map fun u : ℕ+ ↦ qInt q⁻¹ (u : ℕ)).prod) := by ring
        _ = qInt q (v : ℕ) * (t.map fun u : ℕ+ ↦ qInt q (u : ℕ)).prod := by
            rw [qInt_inv_mul_pow (mul_inv_cancel₀ hq) hv,
              pow_compWeight_sub_length_mul_prod_qInt_inv hq t]

/-- Diagonal `\mathbf{B}`-basis entry of `\mathbf{V}_n^{(q)}`: for `0 < n`,
`[\mathbf{B}_I] \mathbf{V}_n^{(q)} \mathbf{B}_I = dynkinEigenval k n q I` for all `q : k`. -/
theorem coeffB_dynkinQ_mul_basisB_self (k : Type*) [Field k] {n : ℕ} (hn : 0 < n) (q : k)
    (I : Finset (Fin (n - 1))) :
    coeffB k n I (dynkinQ k n q * basisB k n I) = dynkinEigenval k n q I := by
  by_cases hq : q = 0
  · subst hq
    rw [dynkinQ_zero_param hn, one_mul, coeffB_basisB, ite_eq_left rfl, dynkinEigenval_def,
      sub_zero, one_pow, one_mul]
    symm
    refine List.prod_eq_one fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero v.pos.ne'
    rw [hm, qInt_succ', zero_mul, add_zero]
  · rw [coeffB_dynkinQ_mul_basisB_field k hn hq I I, ite_eq_left Subset.rfl,
      subsetSplitRight_self, dynkinEigenval_def]
    have hcard : I.card ≤ n - 1 := (Finset.card_le_univ I).trans_eq (Fintype.card_fin (n - 1))
    have hpow_neg_one : (-1 : k) ^ I.card * (1 - q⁻¹) ^ I.card =
        (q⁻¹) ^ I.card * (1 - q) ^ I.card := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      have hinv : q⁻¹ * q = 1 := inv_mul_cancel₀ hq
      calc (-1 : k) * (1 - q⁻¹) = q⁻¹ - 1 := by ring
        _ = q⁻¹ - q⁻¹ * q := by rw [hinv]
        _ = q⁻¹ * (1 - q) := by ring
    have hpow_q : q ^ (n - 1) * (q⁻¹) ^ I.card = q ^ (n - 1 - I.card) := by
      have hqsub : q ^ (n - 1) = q ^ (n - 1 - I.card + I.card) := congrArg (q ^ ·) (by omega)
      rw [hqsub, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, mul_one]
    have hcomp_exp : NSym.compWeight (DualEquivalence.descentSetToComp n I) -
        (DualEquivalence.descentSetToComp n I).length = n - 1 - I.card := by
      rw [DualEquivalence.compWeight_descentSetToComp n I, length_descentSetToComp hn I]
      omega
    calc (-1 : k) ^ I.card * q ^ (n - 1) * (1 - q⁻¹) ^ I.card *
          ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod
        = ((-1 : k) ^ I.card * (1 - q⁻¹) ^ I.card) * q ^ (n - 1) *
            ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod := by
            ring
      _ = (1 - q) ^ I.card * ((q ^ (n - 1) * (q⁻¹) ^ I.card) *
            ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod) := by
            rw [hpow_neg_one]; ring
      _ = (1 - q) ^ I.card *
            (q ^ (NSym.compWeight (DualEquivalence.descentSetToComp n I) -
                (DualEquivalence.descentSetToComp n I).length) *
              ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod) := by
            rw [hpow_q, hcomp_exp]
      _ = (1 - q) ^ I.card *
            ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ qInt q (v : ℕ)).prod := by
            rw [pow_compWeight_sub_length_mul_prod_qInt_inv hq]

private noncomputable def subalgebraBasisB (k : Type*) [CommRing k] (n : ℕ) :
    Module.Basis (Finset (Fin (n - 1))) k (descentSubalgebra k n) :=
  (descentBasisB k n).map
    { toFun := fun x ↦ ⟨x.1, (mem_descentSubalgebra_iff k n x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (mem_descentSubalgebra_iff k n x.1).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem subalgebraBasisB_coe (k : Type*) [CommRing k] (n : ℕ)
    (I : Finset (Fin (n - 1))) :
    (subalgebraBasisB k n I : MonoidAlgebra k (Equiv.Perm (Fin n))) = basisB k n I := by
  change ((descentBasisB k n I : MonoidAlgebra k (Equiv.Perm (Fin n)))) = basisB k n I
  exact descentBasisB_apply k n I

private theorem subalgebraBasisB_repr_apply (k : Type*) [CommRing k] (n : ℕ)
    (f : descentSubalgebra k n) (K : Finset (Fin (n - 1))) :
    (subalgebraBasisB k n).repr f K =
      coeffB k n K (f : MonoidAlgebra k (Equiv.Perm (Fin n))) := by
  have hmem : (f : MonoidAlgebra k (Equiv.Perm (Fin n))) ∈ descentSubmodule k n :=
    (mem_descentSubalgebra_iff k n f.1).mp f.2
  have hrep : f = ∑ I : Finset (Fin (n - 1)),
      coeffB k n I (f : MonoidAlgebra k (Equiv.Perm (Fin n))) • subalgebraBasisB k n I := by
    apply Subtype.ext
    conv_lhs => rw [eq_sum_coeffB_smul_basisB k n hmem]
    conv_rhs => rw [← Subalgebra.val_apply, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Subalgebra.val_apply, SetLike.val_smul, subalgebraBasisB_coe]
  conv_lhs => rw [hrep]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem coeffB_dynkinQ_mul_basisB_of_not_subset (k : Type*) [CommRing k] (n : ℕ) (q : k)
    {I K : Finset (Fin (n - 1))} (hIK : ¬ I ⊆ K) :
    coeffB k n K (dynkinQ k n q * basisB k n I) = 0 := by
  rw [dynkinQ_eq_sum_dynkinPiece, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [smul_mul_assoc, map_smul, coeffB_dynkinPiece_mul_basisB_of_not_subset k m.1 I K hIK,
    smul_zero]

private def binSum {m : ℕ} (I : Finset (Fin m)) : ℕ :=
  ∑ x ∈ I, 2 ^ x.1

private theorem sum_pow_two_fin (m : ℕ) : ∑ x : Fin m, 2 ^ x.1 = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]
      omega

private theorem binSum_le {m : ℕ} (I : Finset (Fin m)) : binSum I ≤ 2 ^ m - 1 := by
  rw [binSum, ← sum_pow_two_fin m]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ I)

private theorem binSum_lt {m : ℕ} (I : Finset (Fin m)) : binSum I < 2 ^ m := by
  have hle : binSum I ≤ 2 ^ m - 1 := binSum_le I
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

private theorem binSum_eq_sum_univ_ite {m : ℕ} (I : Finset (Fin m)) :
    binSum I = ∑ x : Fin m, if x ∈ I then 2 ^ x.1 else 0 := by
  rw [binSum, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

private theorem binSum_injective {m : ℕ} : Function.Injective (binSum (m := m)) := by
  induction m with
  | zero =>
      intro I K _
      rw [Finset.eq_empty_of_isEmpty I, Finset.eq_empty_of_isEmpty K]
  | succ m ih =>
      intro I K heq
      let I' : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦ x.castSucc ∈ I
      let K' : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦ x.castSucc ∈ K
      have hI : binSum I = binSum I' + if Fin.last m ∈ I then 2 ^ m else 0 := by
        rw [binSum_eq_sum_univ_ite, Fin.sum_univ_castSucc, binSum_eq_sum_univ_ite]
        simp only [Fin.val_castSucc, Fin.val_last, Finset.mem_filter, Finset.mem_univ, true_and,
          I']
      have hK : binSum K = binSum K' + if Fin.last m ∈ K then 2 ^ m else 0 := by
        rw [binSum_eq_sum_univ_ite, Fin.sum_univ_castSucc, binSum_eq_sum_univ_ite]
        simp only [Fin.val_castSucc, Fin.val_last, Finset.mem_filter, Finset.mem_univ, true_and,
          K']
      have hI'lt : binSum I' < 2 ^ m := binSum_lt I'
      have hK'lt : binSum K' < 2 ^ m := binSum_lt K'
      rw [hI, hK] at heq
      have hlast : Fin.last m ∈ I ↔ Fin.last m ∈ K := by
        by_cases h1 : Fin.last m ∈ I <;> by_cases h2 : Fin.last m ∈ K
        · exact iff_of_true h1 h2
        · simp only [h1, h2, ite_true, ite_false, add_zero] at heq; omega
        · simp only [h1, h2, ite_true, ite_false, add_zero] at heq; omega
        · exact iff_of_false h1 h2
      have heq' : binSum I' = binSum K' := by
        by_cases h1 : Fin.last m ∈ I
        · have h2 : Fin.last m ∈ K := hlast.mp h1
          simp only [h1, h2, ite_true] at heq; omega
        · have h2 : Fin.last m ∉ K := mt hlast.mpr h1
          simp only [h1, h2, ite_false, add_zero] at heq; exact heq
      have hIK' : I' = K' := ih heq'
      ext y
      rcases Fin.eq_castSucc_or_eq_last y with ⟨x, rfl⟩ | rfl
      · have hx : x ∈ I' ↔ x ∈ K' := by rw [hIK']
        simpa [I', K'] using hx
      · exact hlast

private def binIndex {m : ℕ} (K : Finset (Fin m)) : Fin (2 ^ m) :=
  ⟨2 ^ m - 1 - binSum K, by have h := Nat.one_le_two_pow (n := m); omega⟩

private theorem binIndex_injective {m : ℕ} : Function.Injective (binIndex (m := m)) := by
  intro I K heq
  have hval : 2 ^ m - 1 - binSum I = 2 ^ m - 1 - binSum K := congrArg Fin.val heq
  have hI : binSum I ≤ 2 ^ m - 1 := binSum_le I
  have hK : binSum K ≤ 2 ^ m - 1 := binSum_le K
  exact binSum_injective (by omega)

private theorem binIndex_anti {m : ℕ} {I K : Finset (Fin m)} (hIK : I ⊆ K) :
    binIndex K ≤ binIndex I := by
  change 2 ^ m - 1 - binSum K ≤ 2 ^ m - 1 - binSum I
  have hle : binSum I ≤ binSum K := Finset.sum_le_sum_of_subset hIK
  omega

private noncomputable def binIndexEquiv (m : ℕ) : Fin (2 ^ m) ≃ Finset (Fin m) :=
  (Equiv.ofBijective (binIndex (m := m))
    ((Fintype.bijective_iff_injective_and_card (binIndex (m := m))).mpr
      ⟨binIndex_injective, by rw [Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]⟩)).symm

/-- Characteristic polynomial of left multiplication by `\mathbf{V}_n^{(q)}` on `\Sigma_n`:
`\chi(\mathbf{V}_n^{(q)}) = \prod_{I \subseteq [n-1]} (X - e_I)` for all `0 < n` and `q : k`. -/
theorem charpoly_dynkinLeftMul (k : Type*) [Field k] {n : ℕ} (hn : 0 < n) (q : k) :
    (dynkinLeftMul k n q).charpoly =
      ∏ I : Finset (Fin (n - 1)), (Polynomial.X - Polynomial.C (dynkinEigenval k n q I)) := by
  let b := subalgebraBasisB k n
  let e : Fin (2 ^ (n - 1)) ≃ Finset (Fin (n - 1)) := binIndexEquiv (n - 1)
  let M := LinearMap.toMatrix b b (dynkinLeftMul k n q)
  let N := Matrix.reindex e.symm e.symm M
  have hM : ∀ K I : Finset (Fin (n - 1)),
      M K I = coeffB k n K (dynkinQ k n q * basisB k n I) := fun K I ↦ by
    simp only [M, b, LinearMap.toMatrix_apply, subalgebraBasisB_repr_apply,
      dynkinLeftMul_apply, subalgebraBasisB_coe]
  have htri : N.IsUpperTriangular := by
    intro i j hij
    change M (e i) (e j) = 0
    have hnot : ¬ e j ⊆ e i := fun hsub ↦ by
      have hle : e.symm (e i) ≤ e.symm (e j) := binIndex_anti hsub
      rw [e.symm_apply_apply, e.symm_apply_apply] at hle
      exact not_lt_of_ge hle hij
    rw [hM, coeffB_dynkinQ_mul_basisB_of_not_subset k n q hnot]
  rw [← LinearMap.charpoly_toMatrix (f := dynkinLeftMul k n q) b,
    ← Matrix.charpoly_reindex e.symm M, Matrix.charpoly_of_isUpperTriangular N htri]
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  change Polynomial.X - Polynomial.C (M (e i) (e i)) =
    Polynomial.X - Polynomial.C (dynkinEigenval k n q (e i))
  rw [hM, coeffB_dynkinQ_mul_basisB_self k hn q (e i)]

/-- Spectrum characterization of `\mathbf{V}_n^{(q)}` acting on `\Sigma_n`: for `0 < n` and
any `q : k`, `\mu` is an eigenvalue iff `\mu = dynkinEigenval k n q I` for some `I`. -/
theorem hasEigenvalue_dynkinLeftMul_iff (k : Type*) [Field k] {n : ℕ} (hn : 0 < n) (q μ : k) :
    (dynkinLeftMul k n q).HasEigenvalue μ ↔
      ∃ I : Finset (Fin (n - 1)), μ = dynkinEigenval k n q I := by
  have hfree : Module.Free k (descentSubalgebra k n) :=
    Module.Free.of_basis (subalgebraBasisB k n)
  have hfin : Module.Finite k (descentSubalgebra k n) :=
    Module.Finite.of_basis (subalgebraBasisB k n)
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_dynkinLeftMul k hn q,
    Polynomial.isRoot_prod]
  simp only [Finset.mem_univ, true_and, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]

/-- Eigenvalue characterization for `q ≠ 1`: `\mu` is an eigenvalue of `\mathbf{V}_n^{(q)}`
on `\Sigma_n` iff `(1 - q) \mu = \prod_{v \in \comp(I)} (1 - q^v)` for some `I`. -/
theorem hasEigenvalue_dynkinLeftMul_iff_of_ne_one (k : Type*) [Field k] {n : ℕ} (hn : 0 < n)
    {q : k} (hq : q ≠ 1) (μ : k) :
    (dynkinLeftMul k n q).HasEigenvalue μ ↔
      ∃ I : Finset (Fin (n - 1)),
        (1 - q) * μ =
          ((DualEquivalence.descentSetToComp n I).map fun v : ℕ+ ↦ 1 - q ^ (v : ℕ)).prod := by
  rw [hasEigenvalue_dynkinLeftMul_iff k hn q μ]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  refine exists_congr fun I ↦ ?_
  rw [← one_sub_mul_dynkinEigenval k hn q I, mul_right_inj' h1q]

/-- Root-of-unity vanishing criterion for eigenvalues: if `q` is a primitive `p`-th root of
unity with `1 < p` and `0 < n`, then `dynkinEigenval k n q I = 0` iff `comp(I)` contains a
multiple of `p`. -/
theorem dynkinEigenval_eq_zero_iff_of_isPrimitiveRoot (k : Type*) [Field k] {n p : ℕ}
    (hn : 0 < n) (hp : 1 < p) {q : k} (hq : IsPrimitiveRoot q p)
    (I : Finset (Fin (n - 1))) :
    dynkinEigenval k n q I = 0 ↔
      ∃ v ∈ DualEquivalence.descentSetToComp n I, p ∣ (v : ℕ) := by
  have hq1 : q ≠ 1 := hq.ne_one hp
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  rw [← mul_eq_zero_iff_left h1q, one_sub_mul_dynkinEigenval k hn q I, List.prod_eq_zero_iff]
  simp only [List.mem_map]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [sub_eq_zero, eq_comm, hq.pow_eq_one_iff_dvd]

/-- Root-of-unity vanishing criterion for arbitrary (not necessarily primitive) `p`-th roots of
unity: if `0 < n`, `q ≠ 1`, `q ^ p = 1`, and `comp(I)` contains a multiple of `p`, then
`dynkinEigenval k n q I = 0`. -/
theorem dynkinEigenval_eq_zero_of_dvd_of_pow_eq_one (k : Type*) [CommRing k] [IsDomain k]
    {n p : ℕ} (hn : 0 < n) {q : k} (hq1 : q ≠ 1) (hqp : q ^ p = 1)
    (I : Finset (Fin (n - 1)))
    (hdvd : ∃ v ∈ DualEquivalence.descentSetToComp n I, p ∣ (v : ℕ)) :
    dynkinEigenval k n q I = 0 := by
  rcases hdvd with ⟨v, hv, m, hm⟩
  have hqv : q ^ (v : ℕ) = 1 := by rw [hm, pow_mul, hqp, one_pow]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  rw [← mul_eq_zero_iff_left h1q, one_sub_mul_dynkinEigenval k hn q I, List.prod_eq_zero_iff]
  exact List.mem_map.mpr ⟨v, hv, by rw [hqv, sub_self]⟩

private theorem descentSetToComp_eq {n : ℕ} (D : Finset (Fin (n - 1))) (α : List ℕ+)
    (hw : NSym.compWeight α = n) (h : ∀ j : Fin (n - 1), j ∈ D ↔
      ∃ k : Fin α.length, 1 ≤ k.1 ∧ NSym.compWeight (α.take k.1) = j.1 + 1) :
    DualEquivalence.descentSetToComp n D = α := by
  have hsymm : (DualEquivalence.descentSetCompEquiv n).symm ⟨α, hw⟩ = D := by
    ext j
    simp only [DualEquivalence.descentSetCompEquiv_symm_apply, Finset.mem_map,
      DualEquivalence.mem_compToDescentSet_iff, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨_, ⟨k, h1, h2, h3⟩, hfl⟩ ↦ (h j).mpr ⟨⟨k, h2⟩, h1, hfl ▸ h3⟩,
      fun hj ↦ let ⟨k, h1, h3⟩ := (h j).mp hj; ⟨⟨j.1, hw ▸ j.2⟩, ⟨k.1, h1, k.2, h3⟩, rfl⟩⟩
  exact (DualEquivalence.descentSetCompEquiv_apply n D).symm.trans
    (congrArg Subtype.val (hsymm ▸ (DualEquivalence.descentSetCompEquiv n).apply_symm_apply _))

/-- Non-vacuity witness for the root-of-unity vanishing criterion: at `n = 5, p = 2, q = -1` and
`I = {1} : Finset (Fin 4)`, `comp(I) = [2, 3]` contains a multiple of `2`, and
`dynkinEigenval ℚ 5 (-1) {1} = 0`. -/
theorem corollary_eigen_nonvacuous :
    IsPrimitiveRoot (-1 : ℚ) 2 ∧ 1 < 2 ∧
      (∃ v ∈ DualEquivalence.descentSetToComp 5 ({1} : Finset (Fin 4)), 2 ∣ (v : ℕ)) ∧
      dynkinEigenval ℚ 5 (-1) ({1} : Finset (Fin 4)) = 0 := by
  have hcomp : DualEquivalence.descentSetToComp 5 ({1} : Finset (Fin 4)) = [(2 : ℕ+), 3] :=
    descentSetToComp_eq {1} [(2 : ℕ+), 3] rfl (by decide)
  refine ⟨isPrimitiveRoot_neg_one_rat, by decide, ⟨2, ?_, dvd_refl 2⟩, ?_⟩
  · rw [hcomp]; simp
  · rw [dynkinEigenval_eq_zero_iff_of_isPrimitiveRoot ℚ (n := 5) (p := 2) (by decide) (by decide)
      isPrimitiveRoot_neg_one_rat, hcomp]
    exact ⟨2, by simp, dvd_refl 2⟩

end Eigenvalues

end Papers.arxiv_2504_09709
