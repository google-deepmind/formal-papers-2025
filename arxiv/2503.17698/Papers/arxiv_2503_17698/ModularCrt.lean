module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tensor Contraction Encoding, Incremental CRT Enumeration, and 32-Bit Overflow Bounds

This module formalizes the tensor-contraction encoding and modular Chinese Remainder Theorem (CRT)
enumeration infrastructure from *Solving Tiling Enumeration Problems by Tensor Network Contractions*
(`arXiv:2503.17698`), together with disproofs and sharp repairs of two mathematical errata:

1. **Co-lexicographic and lexicographic mixed-radix tensor encodings** (`colexIndex`, `colexEquiv`,
   `colexOrderIso`, `lexIndex`, `lexEquiv`, `lexOrderIso`): low-order-to-high-order indexing
   `a ↦ ∑ k, (∏ j < k, σ j) * a_k` onto `Fin (∏ i, σ i)`, `Fin.cons` and `Fin.snoc` (`b*`-slice)
   recurrences, C-style row-major indexing `lexIndex` with reversal duality along `Fin.rev`
   (`colexIndex_eq_lexIndex_rev`, `lexIndex_eq_colexIndex_rev`), and `Colex` / `Lex` isomorphisms.
2. **Cyclic tensor index rotation, matrix flattening, and contraction** (`rotateTensorIndices`,
   `flattenToMatrix`, `flattenFourTensor`, `contractTensor`): cyclic index rotation of period
   dividing `l + 1`, matrix flattening converting middle-index contraction to matrix multiplication,
   and semiring homomorphism projection compatibility.
3. **Incremental CRT step, multi-prime accumulation, and bounded interval recovery** (`crtStep`,
   `crtStepNat`, `crtAccumulate`, `recoverBounded`): Bézout and `Nat.Coprime` congruence steps,
   folding pairwise-coprime positive moduli from `(0, 1)` to `(R, ∏ p)`, exact recovery of
   `N ∈ [N_low, N_high)` once `N_high - N_low ≤ P`, and invariance under subsequent coprime updates.
4. **Halting invariance criterion, Erratum 1 disproof, and `τ`-round deviation bound**: valid
   divisibility chain `p ∣ (P_inv * P * r + p_inv * p * R) ↔ p ∣ r ↔ p ∣ N`, prime counterexamples
   refuting both directions of `crtStep = R ↔ p ∣ N` (`not_crtStep_eq_self_iff_dvd`), sharp
   repaired criterion `crtStep = R ↔ p ∣ (r - R) ↔ p ∣ (N - R)`, and `τ`-round misjudgment
   deviation lower bound `ps.prod ≤ |N - N_cand|`.
5. **32-bit unsigned and signed prime-selection bounds and Erratum 2** (`unsignedPrimeBound`,
   `posPart`, `negPart`, `signedPrimeBound`): exact unsigned 32-bit bound and sharpness (with
   benchmark `(2^32 - 1) / 3 = 1431655765`), two-column signed overflow disproofs of defining
   `S_col^-` with `max`, and repaired signed 32-bit bound in `[-2^31, 2^31 - 1]`.

## Main declarations

* `colexIndex`, `colexEquiv`, `colexOrderIso`, `colexIndex_snoc`, `colexIndex_snocFinTuple`,
  `colexIndex_cons`, `lexIndex`, `lexEquiv`, `lexOrderIso`, `colexIndex_eq_lexIndex_rev`,
  `lexIndex_eq_colexIndex_rev`.
* `rotateTensorIndices`, `iterate_rotateTensorIndices`, `flattenToMatrix`, `flattenFourTensor`,
  `contractTensor`, `flattenToMatrix_contractTensor`, `flattenFourTensor_mul`.
* `crtStep`, `crtStepNat`, `crtAccumulate`, `recoverBounded`.
* `not_crtStep_eq_self_iff_dvd`, `crtStep_eq_self_iff_dvd_sub`,
  `prod_le_abs_sub_of_halting_misjudgment`.
* `unsignedPrimeBound`, `unsigned_dot_le_u32_max`, `erratum_two_two_col_overflow`,
  `exists_erratum_two_signed_overflow`, `signedPrimeBound`, `signed_dot_mem_i32`.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex`:
  * Section 2.2 (lines 280–298): `colexIndex`, `colexIndex_lt_prod`, `colexIndex_cons`,
    `colexIndex_snoc`, `colexIndex_snocFinTuple`, `colexEquiv`, `colexIndex_lt_colexIndex_iff`,
    `colexOrderIso`.
  * Section 2.2 (lines 299–306): `lexIndex`, `colexIndex_eq_lexIndex_rev`,
    `lexIndex_eq_colexIndex_rev`, `lexIndex_lt_prod`, `lexUnrank`, `lexEquiv`,
    `lexEquiv_strictMono`, `lexOrderIso`, `lexIndex_lt_lexIndex_iff`.
  * Section 2.2 (lines 307–311): `rotateTensorIndices`, `rotateTensorIndices_snoc`,
    `iterate_rotateTensorIndices`.
  * Section 2.2 (lines 337–402) & Section 3.1b (lines 600–602): `flattenToMatrix`,
    `flattenFourTensor`, `contractTensor`, `flattenToMatrix_contractTensor`,
    `flattenFourTensor_mul`, `map_contractTensor`.
  * Section 3.1b (lines 604–647): `crtStep`, `crtStep_bounds`, `crtStep_modEq_left`,
    `crtStep_modEq_right`, `modEq_crtStep`, `crtStepNat`, `crtAccumulate`, `crtAccumulate_spec`,
    `recoverBounded`, `recoverBounded_eq_of_mem_Ico`, `recoverBounded_crtStep_eq_of_mem_Ico`.
  * Section 3.1b (lines 650–657): `dvd_crtLinearComb_iff_dvd_left`,
    `dvd_crtLinearComb_iff_dvd_target`, `exists_crtStep_eq_self_and_not_dvd`,
    `exists_dvd_and_crtStep_ne_self`, `not_crtStep_eq_self_iff_dvd`,
    `crtStep_eq_self_iff_dvd_sub`, `crtStep_eq_self_iff_dvd_target_sub`, `crtStepStates`,
    `prod_dvd_sub_of_halting_const`, `prod_le_abs_sub_of_halting_misjudgment`.
  * Section 3.1b (lines 673–711) & Section 3.4 (line 1051): `unsignedPrimeBound`,
    `mul_col_sum_le_u32_max_iff`, `unsigned_dot_le_u32_max`,
    `unsigned_dot_gt_u32_max_of_eq_succ`, `unsignedPrimeBound_three`, `posPart`, `negPart`,
    `erratum_two_two_col_overflow`, `exists_erratum_two_signed_overflow`, `signedPrimeBound`,
    `signed_dot_mem_i32`.

## Formalization Notes

* **Erratum 1 (`TilEnumbyTNC_prepv1.tex`, Section 3.1b, lines 650–653)**: The paper states that the
  CRT accumulator `R` remains unchanged (`(P^- P r + p^- p R) % (p P) = R`) if and only if
  `p ∣ (P^- P r + p^- p R) ↔ p ∣ r ↔ p ∣ N`. While the two divisibility equivalences hold, equating
  `crtStep = R` with `p ∣ N` fails in both directions under all original CRT hypotheses:
  for `(N, P, R, p, r) = (5, 7, 5, 11, 5)` one has `crtStep = 5 = R` yet `¬ (11 ∣ 5)`
  (`exists_crtStep_eq_self_and_not_dvd`), and for `(N, P, R, p, r) = (11, 7, 4, 11, 0)` one has
  `11 ∣ 11` yet `crtStep = 11 ≠ 4 = R` (`exists_dvd_and_crtStep_ne_self`), refuted together in
  `not_crtStep_eq_self_iff_dvd`. Because `P^- P r + p^- p R - R = P^- P (r - R)`, the sharp
  necessary and sufficient condition for `0 < p`, `0 < P`, and `0 ≤ R < P` is `p ∣ (r - R)`
  (equivalently `p ∣ (N - R)` when `r ≡ N [ZMOD p]`), proved in `crtStep_eq_self_iff_dvd_sub` and
  `crtStep_eq_self_iff_dvd_target_sub`.
* **Erratum 2 (`TilEnumbyTNC_prepv1.tex`, Section 3.1b, lines 701 & 710)**: For signed tile weights,
  line 701 defines `S_col^-` as `max` over columns of the negative-part column sums `∑ (T_i^-) ≤ 0`.
  Taking `max` selects the least negative column sum rather than the most negative column sum: on a
  two-column tensor whose columns have positive-part sums `(1, 0)` and negative-part sums
  `(-1, -2)`, line 701 gives `S_col^- = -1` and line 710 yields `p̄ = 2^31`, yet choosing
  `p = 2^31 - 1 ≤ p̄` and row entry `w = p - 1 = 2^31 - 2` produces column-1 dot product
  `-2^32 + 4 < -2^31` (`erratum_two_two_col_overflow`; and with prime `p = 3` on column sums
  `(-1, -(2^30 + 1))` in `exists_erratum_two_signed_overflow`). Replacing `max` on negative sums
  by `max` on magnitudes `S_neg_abs = max_col ∑ (- negPart)` (equivalently `- min_col ∑ negPart`)
  yields `signedPrimeBound`, which guarantees every column dot product lies in `[-2^31, 2^31 - 1]`
  (`signed_dot_mem_i32`).
-/

@[expose] public section

namespace Papers.arxiv_2503_17698

/-! ### Co-lexicographic and Lexicographic Mixed-Radix Tensor Encodings -/

section ColexEncoding

/-- Co-lexicographic (low-order to high-order from left to right) mixed-radix index
`∑ k, (∏ j < k, σ j) * a_k` of an index tuple `a : (i : Fin l) → Fin (σ i)` with alphabet sizes
`σ : Fin l → ℕ`. -/
def colexIndex {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) : ℕ :=
  ∑ k : Fin l, (∏ j ∈ Finset.univ.filter (· < k), σ j) * (a k).1

lemma colexIndex_def {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    colexIndex σ a = ∑ k : Fin l, (∏ j ∈ Finset.univ.filter (· < k), σ j) * (a k).1 := rfl

@[simp, grind =]
lemma colexIndex_zero (σ : Fin 0 → ℕ) (a : (i : Fin 0) → Fin (σ i)) :
    colexIndex σ a = 0 := by simp [colexIndex]

private lemma filter_lt_zero {l : ℕ} :
    (Finset.univ.filter (· < (0 : Fin (l + 1)))) = ∅ := by ext j; simp

private lemma prod_lt_succ {l : ℕ} (τ : Fin (l + 1) → ℕ) (i : Fin l) :
    (∏ j ∈ Finset.univ.filter (· < i.succ), τ j) =
      τ 0 * ∏ j ∈ Finset.univ.filter (· < i), τ j.succ := by
  have hset : Finset.univ.filter (· < i.succ) =
      insert (0 : Fin (l + 1))
        ((Finset.univ.filter (· < i)).map ⟨Fin.succ, Fin.succ_injective l⟩) := by
    ext j
    cases j using Fin.cases with
    | zero => simp
    | succ m => simp [Fin.succ_lt_succ_iff]
  rw [hset, Finset.prod_insert] <;> simp [Finset.prod_map]

/-- Prefix (`Fin.cons`) recurrence for `colexIndex`: prepending a lowest-order coordinate `a₀`
shifts the remaining mixed-radix index by `τ 0`. -/
@[simp, grind =]
theorem colexIndex_cons {l : ℕ} (τ : Fin (l + 1) → ℕ)
    (a₀ : Fin (τ 0)) (a : (i : Fin l) → Fin (τ i.succ)) :
    colexIndex τ (Fin.cons a₀ a) = a₀.1 + τ 0 * colexIndex (Fin.tail τ) a := by
  rw [colexIndex, Fin.sum_univ_succ, filter_lt_zero]
  simp only [Finset.prod_empty, one_mul, Fin.cons_zero, Fin.cons_succ]
  congr 1
  change _ = τ 0 * ∑ i : Fin l, (∏ j ∈ Finset.univ.filter (· < i), τ j.succ) * (a i).1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prod_lt_succ, mul_assoc]

private lemma filter_lt_castSucc {l : ℕ} (i : Fin l) :
    Finset.univ.filter (· < i.castSucc) =
      (Finset.univ.filter (· < i)).map ⟨Fin.castSucc, Fin.castSucc_injective l⟩ := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, not_lt.mpr (Fin.le_last i.castSucc), false_iff]
    rintro ⟨k, -, hk⟩
    exact (Fin.castSucc_lt_last k).ne hk
  | cast m => simp [Fin.castSucc_lt_castSucc_iff]

private lemma filter_lt_last {l : ℕ} :
    Finset.univ.filter (· < Fin.last l) =
      (Finset.univ : Finset (Fin l)).map ⟨Fin.castSucc, Fin.castSucc_injective l⟩ := by
  ext j
  cases j using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last _).ne]
  | cast m => simp [Fin.castSucc_lt_last]

/-- Suffix (`Fin.snoc`) recurrence for `colexIndex` on a `(l + 1)`-alphabet family `τ`: appending a
highest-order coordinate `b` adds `(∏ i, τ i.castSucc) * b.1`, modeling `b*`-slice concatenation. -/
@[simp, grind =]
theorem colexIndex_snoc {l : ℕ} (τ : Fin (l + 1) → ℕ)
    (a : (i : Fin l) → Fin (τ i.castSucc)) (b : Fin (τ (Fin.last l))) :
    colexIndex τ (Fin.snoc a b) =
      colexIndex (Fin.init τ) a + (∏ i : Fin l, τ i.castSucc) * b.1 := by
  rw [colexIndex, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, filter_lt_last, Finset.prod_map,
    Function.Embedding.coeFn_mk]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [filter_lt_castSucc, Finset.prod_map]
  rfl

/-- Append a final coordinate `b : Fin s` to `a : (i : Fin l) → Fin (σ i)` along `Fin.snoc σ s`. -/
def snocFinTuple {l : ℕ} {σ : Fin l → ℕ} {s : ℕ}
    (a : (i : Fin l) → Fin (σ i)) (b : Fin s) :
    (i : Fin (l + 1)) → Fin ((Fin.snoc σ s : Fin (l + 1) → ℕ) i) :=
  Fin.lastCases (Fin.cast (by simp) b) (fun i ↦ Fin.cast (by simp) (a i))

lemma snocFinTuple_def {l : ℕ} {σ : Fin l → ℕ} {s : ℕ}
    (a : (i : Fin l) → Fin (σ i)) (b : Fin s) :
    snocFinTuple a b =
      Fin.lastCases (Fin.cast (by simp) b) (fun i ↦ Fin.cast (by simp) (a i)) := rfl

@[simp, grind =]
lemma val_snocFinTuple_castSucc {l : ℕ} {σ : Fin l → ℕ} {s : ℕ}
    (a : (i : Fin l) → Fin (σ i)) (b : Fin s) (i : Fin l) :
    (snocFinTuple a b i.castSucc).1 = (a i).1 := by simp [snocFinTuple]

@[simp, grind =]
lemma val_snocFinTuple_last {l : ℕ} {σ : Fin l → ℕ} {s : ℕ}
    (a : (i : Fin l) → Fin (σ i)) (b : Fin s) :
    (snocFinTuple a b (Fin.last l)).1 = b.1 := by simp [snocFinTuple]

/-- Suffix (`Fin.snoc`) recurrence for `colexIndex` with explicit shape extension `Fin.snoc σ s`:
appending `b : Fin s` shifts by `(∏ i, σ i) * b.1`. -/
@[simp, grind =]
theorem colexIndex_snocFinTuple {l : ℕ} (σ : Fin l → ℕ) (s : ℕ)
    (a : (i : Fin l) → Fin (σ i)) (b : Fin s) :
    colexIndex (Fin.snoc σ s : Fin (l + 1) → ℕ) (snocFinTuple a b) =
      colexIndex σ a + (∏ i : Fin l, σ i) * b.1 := by
  have heq : snocFinTuple a b =
      Fin.snoc (fun i ↦ snocFinTuple a b i.castSucc) (snocFinTuple a b (Fin.last l)) := by
    ext j; cases j using Fin.lastCases <;> simp
  rw [heq, colexIndex_snoc]
  simp only [Fin.snoc_castSucc, val_snocFinTuple_last]
  congr 1
  simp only [colexIndex, Fin.init_def, Fin.snoc_castSucc, val_snocFinTuple_castSucc]

/-- Homogeneous suffix (`Fin.snoc`) recurrence for `colexIndex` over a uniform alphabet `Fin m`. -/
theorem colexIndex_snoc_const {l m : ℕ} (a : Fin l → Fin m) (b : Fin m) :
    colexIndex (fun _ : Fin (l + 1) ↦ m) (Fin.snoc a b) =
      colexIndex (fun _ : Fin l ↦ m) a + m ^ l * b.1 := by simp [Fin.init_def]

/-- Every co-lexicographic index `colexIndex σ a` is strictly bounded by `∏ i, σ i`. -/
theorem colexIndex_lt_prod {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    colexIndex σ a < ∏ i : Fin l, σ i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Fin.cons_self_tail a, colexIndex_cons, Fin.prod_univ_succ]
    have h0 : (a 0).1 < σ 0 := (a 0).2
    have htail : colexIndex (Fin.tail σ) (Fin.tail a) < ∏ i : Fin l, σ i.succ :=
      ih (Fin.tail σ) (Fin.tail a)
    calc
      (a 0).1 + σ 0 * colexIndex (Fin.tail σ) (Fin.tail a)
        < σ 0 + σ 0 * colexIndex (Fin.tail σ) (Fin.tail a) := by omega
      _ = σ 0 * (colexIndex (Fin.tail σ) (Fin.tail a) + 1) := by ring
      _ ≤ σ 0 * ∏ i : Fin l, σ i.succ := Nat.mul_le_mul_left _ htail

/-- Mixed-radix digit extraction inverse to `colexIndex`. -/
def colexUnrank {l : ℕ} (σ : Fin l → ℕ) (n : Fin (∏ i : Fin l, σ i)) :
    (i : Fin l) → Fin (σ i) :=
  fun k ↦
    ⟨(n.1 / ∏ j ∈ Finset.univ.filter (· < k), σ j) % σ k,
      Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk0 ↦
        Nat.not_lt_zero n.1 (Finset.prod_eq_zero (Finset.mem_univ k) hk0 ▸ n.2))⟩

lemma colexUnrank_def {l : ℕ} (σ : Fin l → ℕ) (n : Fin (∏ i : Fin l, σ i)) (k : Fin l) :
    (colexUnrank σ n k).1 = (n.1 / ∏ j ∈ Finset.univ.filter (· < k), σ j) % σ k := rfl

@[simp, grind =]
lemma val_colexUnrank_apply {l : ℕ} (σ : Fin l → ℕ) (n : Fin (∏ i : Fin l, σ i)) (k : Fin l) :
    (colexUnrank σ n k).1 = (n.1 / ∏ j ∈ Finset.univ.filter (· < k), σ j) % σ k := rfl

private lemma colexIndex_div_prod_mod {l : ℕ} (σ : Fin l → ℕ)
    (a : (i : Fin l) → Fin (σ i)) (k : Fin l) :
    (colexIndex σ a / ∏ j ∈ Finset.univ.filter (· < k), σ j) % σ k = (a k).1 := by
  induction l with
  | zero => exact k.elim0
  | succ l ih =>
    rw [← Fin.cons_self_tail a, colexIndex_cons]
    have h0pos : 0 < σ 0 := (a 0).pos
    cases k using Fin.cases with
    | zero =>
      rw [filter_lt_zero, Finset.prod_empty, Nat.div_one, Fin.cons_zero,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a 0).2]
    | succ i =>
      rw [prod_lt_succ, Fin.cons_succ, ← Nat.div_div_eq_div_mul]
      have hdiv : ((a 0).1 + σ 0 * colexIndex (Fin.tail σ) (Fin.tail a)) / σ 0 =
          colexIndex (Fin.tail σ) (Fin.tail a) := by
        rw [mul_comm (σ 0), Nat.add_mul_div_right _ _ h0pos, Nat.div_eq_of_lt (a 0).2, zero_add]
      rw [hdiv]
      exact ih (Fin.tail σ) (Fin.tail a) i

private lemma colexIndex_colexUnrank {l : ℕ} (σ : Fin l → ℕ) (n : Fin (∏ i : Fin l, σ i)) :
    colexIndex σ (colexUnrank σ n) = n.1 := by
  induction l with
  | zero =>
    have hn : n.1 < 1 := by simpa using n.2
    simp only [colexIndex_zero]; omega
  | succ l ih =>
    have hprod : ∏ i : Fin (l + 1), σ i = σ 0 * ∏ i : Fin l, σ i.succ := Fin.prod_univ_succ σ
    have h0pos : 0 < σ 0 := (colexUnrank σ n 0).pos
    have hquot : n.1 / σ 0 < ∏ i : Fin l, (Fin.tail σ) i := by
      rw [Nat.div_lt_iff_lt_mul h0pos, mul_comm]; simpa [Fin.tail_def, hprod] using n.2
    rw [← Fin.cons_self_tail (colexUnrank σ n), colexIndex_cons]
    have hzero : (colexUnrank σ n 0).1 = n.1 % σ 0 := by simp [colexUnrank]
    have htail : Fin.tail (colexUnrank σ n) = colexUnrank (Fin.tail σ) ⟨n.1 / σ 0, hquot⟩ := by
      ext i; simp [Fin.tail_def, colexUnrank, prod_lt_succ, Nat.div_div_eq_div_mul]
    rw [hzero, htail, ih (Fin.tail σ) ⟨n.1 / σ 0, hquot⟩]
    exact Nat.mod_add_div n.1 (σ 0)

/-- Co-lexicographic mixed-radix equivalence between index tuples `(i : Fin l) → Fin (σ i)` and
flat indices `Fin (∏ i : Fin l, σ i)`. -/
def colexEquiv {l : ℕ} (σ : Fin l → ℕ) :
    ((i : Fin l) → Fin (σ i)) ≃ Fin (∏ i : Fin l, σ i) where
  toFun a := ⟨colexIndex σ a, colexIndex_lt_prod σ a⟩
  invFun := colexUnrank σ
  left_inv a := by ext k; exact colexIndex_div_prod_mod σ a k
  right_inv n := by ext; exact colexIndex_colexUnrank σ n

lemma colexEquiv_def {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    colexEquiv σ a = ⟨colexIndex σ a, colexIndex_lt_prod σ a⟩ := rfl

@[simp, grind =]
lemma val_colexEquiv_apply {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    (colexEquiv σ a).1 = colexIndex σ a := rfl

@[simp, grind =]
lemma colexEquiv_symm_apply {l : ℕ} (σ : Fin l → ℕ) (n : Fin (∏ i : Fin l, σ i)) :
    (colexEquiv σ).symm n = colexUnrank σ n := rfl

private lemma toColex_lt_toColex_iff {l : ℕ} {σ : Fin l → ℕ}
    (a b : (i : Fin l) → Fin (σ i)) :
    toColex a < toColex b ↔ ∃ k : Fin l, (∀ j : Fin l, k < j → a j = b j) ∧ a k < b k := Iff.rfl

private lemma colexIndex_lt_of_toColex_lt {l : ℕ} {σ : Fin l → ℕ}
    {a b : (i : Fin l) → Fin (σ i)} (h : toColex a < toColex b) :
    colexIndex σ a < colexIndex σ b := by
  induction l with
  | zero => rcases h with ⟨k, -⟩; exact k.elim0
  | succ l ih =>
    rcases h with ⟨k, hgt, hlt⟩
    cases k using Fin.lastCases with
    | last =>
      rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, colexIndex_snoc, colexIndex_snoc]
      have ha_lt : colexIndex (Fin.init σ) (Fin.init a) < ∏ i : Fin l, σ i.castSucc :=
        colexIndex_lt_prod (Fin.init σ) (Fin.init a)
      have hb_le : (a (Fin.last l)).1 + 1 ≤ (b (Fin.last l)).1 := hlt
      calc
        colexIndex (Fin.init σ) (Fin.init a) + (∏ i : Fin l, σ i.castSucc) * (a (Fin.last l)).1
          < (∏ i : Fin l, σ i.castSucc) + (∏ i : Fin l, σ i.castSucc) * (a (Fin.last l)).1 := by
            omega
        _ = (∏ i : Fin l, σ i.castSucc) * ((a (Fin.last l)).1 + 1) := by ring
        _ ≤ (∏ i : Fin l, σ i.castSucc) * (b (Fin.last l)).1 := Nat.mul_le_mul_left _ hb_le
        _ ≤ colexIndex (Fin.init σ) (Fin.init b) +
              (∏ i : Fin l, σ i.castSucc) * (b (Fin.last l)).1 := Nat.le_add_left _ _
    | cast m =>
      have hlast : a (Fin.last l) = b (Fin.last l) := hgt (Fin.last l) (Fin.castSucc_lt_last m)
      have hinit : toColex (Fin.init a) < toColex (Fin.init b) :=
        ⟨m, fun j hj ↦ hgt j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj), hlt⟩
      have hlt_init : colexIndex (Fin.init σ) (Fin.init a) < colexIndex (Fin.init σ) (Fin.init b) :=
        ih hinit
      rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, colexIndex_snoc, colexIndex_snoc, hlast]
      omega

/-- Co-lexicographic encoding is strictly monotone from `Colex ((i : Fin l) → Fin (σ i))` to
`Fin (∏ i, σ i)`. -/
theorem colexEquiv_strictMono {l : ℕ} (σ : Fin l → ℕ) :
    StrictMono (fun x : Colex ((i : Fin l) → Fin (σ i)) ↦ colexEquiv σ (ofColex x)) :=
  fun _ _ h ↦ Fin.lt_def.mpr (colexIndex_lt_of_toColex_lt h)

/-- Bundled computable order isomorphism between `Colex ((i : Fin l) → Fin (σ i))` and
`Fin (∏ i, σ i)`. -/
def colexOrderIso {l : ℕ} (σ : Fin l → ℕ) :
    Colex ((i : Fin l) → Fin (σ i)) ≃o Fin (∏ i : Fin l, σ i) where
  toEquiv := ofColex.trans (colexEquiv σ)
  map_rel_iff' := (colexEquiv_strictMono σ).le_iff_le

lemma colexOrderIso_def {l : ℕ} (σ : Fin l → ℕ) (x : Colex ((i : Fin l) → Fin (σ i))) :
    colexOrderIso σ x = colexEquiv σ (ofColex x) := rfl

@[simp, grind =]
lemma colexOrderIso_apply {l : ℕ} (σ : Fin l → ℕ) (x : Colex ((i : Fin l) → Fin (σ i))) :
    colexOrderIso σ x = colexEquiv σ (ofColex x) := rfl

@[simp, grind =]
lemma colexOrderIso_symm_apply {l : ℕ} (σ : Fin l → ℕ) (n : Fin (∏ i : Fin l, σ i)) :
    (colexOrderIso σ).symm n = toColex ((colexEquiv σ).symm n) := rfl

/-- Exact characterization of `colexIndex σ a < colexIndex σ b` by the highest differing coordinate
`k` (low-order to high-order left-to-right comparison). -/
theorem colexIndex_lt_colexIndex_iff {l : ℕ} {σ : Fin l → ℕ}
    (a b : (i : Fin l) → Fin (σ i)) :
    colexIndex σ a < colexIndex σ b ↔
      ∃ k : Fin l, (∀ j : Fin l, k < j → a j = b j) ∧ a k < b k := by
  rw [← toColex_lt_toColex_iff]
  exact (colexOrderIso σ).lt_iff_lt (x := toColex a) (y := toColex b)

/-- Lexicographic / row-major (high-order to low-order from left to right) mixed-radix index
`∑ k, (∏ j > k, σ j) * a_k` of `a : (i : Fin l) → Fin (σ i)`, modeling `T[a₁]…[a_l]`. -/
def lexIndex {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) : ℕ :=
  ∑ k : Fin l, (∏ j ∈ Finset.univ.filter (k < ·), σ j) * (a k).1

lemma lexIndex_def {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    lexIndex σ a = ∑ k : Fin l, (∏ j ∈ Finset.univ.filter (k < ·), σ j) * (a k).1 := rfl

@[simp, grind =] lemma lexIndex_zero (σ : Fin 0 → ℕ) (a : (i : Fin 0) → Fin (σ i)) :
    lexIndex σ a = 0 := by simp [lexIndex]

private lemma prod_filter_lt_eq_prod_filter_rev_lt {l : ℕ} (σ : Fin l → ℕ) (k : Fin l) :
    (∏ j ∈ Finset.univ.filter (· < k), σ j) =
      ∏ j ∈ Finset.univ.filter (Fin.rev k < ·), σ (Fin.rev j) :=
  Finset.prod_nbij Fin.rev
    (fun _ hj ↦ by simpa using Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun j hj ↦ ⟨j.rev, by simpa using Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hj).2, j.rev_rev⟩)
    fun _ _ ↦ by simp

private lemma prod_comp_rev {l : ℕ} (σ : Fin l → ℕ) :
    (∏ i : Fin l, σ (Fin.rev i)) = ∏ i : Fin l, σ i :=
  Finset.prod_nbij Fin.rev (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun i _ ↦ ⟨i.rev, Finset.mem_univ _, i.rev_rev⟩) fun _ _ ↦ rfl

/-- Co-lexicographic tensor indexing coincides with lexicographic (row-major) indexing on the
reversed shape `σ ∘ Fin.rev` and reversed index tuple `fun k ↦ a (Fin.rev k)`. -/
theorem colexIndex_eq_lexIndex_rev {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    colexIndex σ a = lexIndex (σ ∘ Fin.rev) (fun k ↦ a (Fin.rev k)) :=
  Finset.sum_nbij Fin.rev (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun k _ ↦ ⟨k.rev, Finset.mem_univ _, k.rev_rev⟩) fun k _ ↦
      congrArg₂ (· * ·) (prod_filter_lt_eq_prod_filter_rev_lt σ k)
        (congrArg (fun i ↦ (a i).1) k.rev_rev).symm

/-- Lexicographic (row-major) tensor indexing coincides with co-lexicographic indexing on the
reversed shape `σ ∘ Fin.rev` and reversed index tuple `fun k ↦ a (Fin.rev k)`. -/
theorem lexIndex_eq_colexIndex_rev {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    lexIndex σ a = colexIndex (σ ∘ Fin.rev) (fun k ↦ a (Fin.rev k)) :=
  Finset.sum_nbij Fin.rev (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun k _ ↦ ⟨k.rev, Finset.mem_univ _, k.rev_rev⟩) fun k _ ↦ by
      have hp := prod_filter_lt_eq_prod_filter_rev_lt (σ ∘ Fin.rev) k.rev
      simp only [Function.comp_apply, Fin.rev_rev] at hp
      exact congrArg₂ (· * ·) hp.symm (congrArg (fun i ↦ (a i).1) k.rev_rev).symm

/-- Every lexicographic index `lexIndex σ a` is strictly bounded by `∏ i, σ i`. -/
theorem lexIndex_lt_prod {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    lexIndex σ a < ∏ i : Fin l, σ i := by
  rw [lexIndex_eq_colexIndex_rev, ← prod_comp_rev σ]
  exact colexIndex_lt_prod (σ ∘ Fin.rev) (fun k ↦ a (Fin.rev k))

/-- Mixed-radix digit extraction (high-order to low-order) inverse to `lexIndex`. -/
def lexUnrank {l : ℕ} (σ : Fin l → ℕ) (n : Fin (∏ i : Fin l, σ i)) : (i : Fin l) → Fin (σ i) :=
  fun k ↦ ⟨(n.1 / ∏ j ∈ Finset.univ.filter (k < ·), σ j) % σ k,
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk0 ↦
      Nat.not_lt_zero n.1 (Finset.prod_eq_zero (Finset.mem_univ k) hk0 ▸ n.2))⟩

lemma lexUnrank_def {l : ℕ} (σ : Fin l → ℕ) (n : Fin (∏ i : Fin l, σ i)) (k : Fin l) :
    (lexUnrank σ n k).1 = (n.1 / ∏ j ∈ Finset.univ.filter (k < ·), σ j) % σ k := rfl

@[simp, grind =] lemma val_lexUnrank_apply {l : ℕ} (σ : Fin l → ℕ)
    (n : Fin (∏ i : Fin l, σ i)) (k : Fin l) :
    (lexUnrank σ n k).1 = (n.1 / ∏ j ∈ Finset.univ.filter (k < ·), σ j) % σ k := rfl

/-- Lexicographic mixed-radix equivalence between `(i : Fin l) → Fin (σ i)` and
`Fin (∏ i : Fin l, σ i)`. -/
def lexEquiv {l : ℕ} (σ : Fin l → ℕ) : ((i : Fin l) → Fin (σ i)) ≃ Fin (∏ i : Fin l, σ i) where
  toFun a := ⟨lexIndex σ a, lexIndex_lt_prod σ a⟩
  invFun := lexUnrank σ
  left_inv a := by
    ext k; dsimp only [val_lexUnrank_apply]
    have h := colexIndex_div_prod_mod (σ ∘ Fin.rev) (fun i ↦ a i.rev) k.rev
    have hp := prod_filter_lt_eq_prod_filter_rev_lt (σ ∘ Fin.rev) k.rev
    simp only [Function.comp_apply, Fin.rev_rev] at hp; dsimp only [Function.comp_apply] at h
    rw [show (a k.rev.rev).1 = (a k).1 from congrArg (fun i ↦ (a i).1) k.rev_rev] at h
    simpa only [Fin.rev_rev, hp, ← lexIndex_eq_colexIndex_rev] using h
  right_inv n := by
    ext; dsimp only
    let n' : Fin (∏ i : Fin l, (σ ∘ Fin.rev) i) := ⟨n.1, (prod_comp_rev σ).symm ▸ n.2⟩
    have heq : (fun k : Fin l ↦ lexUnrank σ n k.rev) = colexUnrank (σ ∘ Fin.rev) n' := by
      ext k; have hp := prod_filter_lt_eq_prod_filter_rev_lt (σ ∘ Fin.rev) k
      simp only [Function.comp_apply, Fin.rev_rev] at hp
      simp only [val_lexUnrank_apply, val_colexUnrank_apply, Function.comp_apply, hp, n']
    rw [lexIndex_eq_colexIndex_rev, heq]; exact colexIndex_colexUnrank (σ ∘ Fin.rev) n'

lemma lexEquiv_def {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    lexEquiv σ a = ⟨lexIndex σ a, lexIndex_lt_prod σ a⟩ := rfl

@[simp, grind =] lemma val_lexEquiv_apply {l : ℕ} (σ : Fin l → ℕ) (a : (i : Fin l) → Fin (σ i)) :
    (lexEquiv σ a).1 = lexIndex σ a := rfl

@[simp, grind =] lemma lexEquiv_symm_apply {l : ℕ} (σ : Fin l → ℕ) (n : Fin (∏ i : Fin l, σ i)) :
    (lexEquiv σ).symm n = lexUnrank σ n := rfl

/-- Lexicographic encoding is strictly monotone from `Lex ((i : Fin l) → Fin (σ i))` to
`Fin (∏ i, σ i)`. -/
theorem lexEquiv_strictMono {l : ℕ} (σ : Fin l → ℕ) :
    StrictMono (fun x : Lex ((i : Fin l) → Fin (σ i)) ↦ lexEquiv σ (ofLex x)) := by
  rintro x y ⟨k, hlt_eq, hlt⟩
  rw [Fin.lt_def, val_lexEquiv_apply, val_lexEquiv_apply,
    lexIndex_eq_colexIndex_rev, lexIndex_eq_colexIndex_rev]
  refine colexIndex_lt_of_toColex_lt ⟨k.rev, fun j hj ↦
    hlt_eq j.rev (by simpa using Fin.rev_lt_rev.mpr hj), ?_⟩
  change (ofLex x k.rev.rev).1 < (ofLex y k.rev.rev).1
  rwa [show (ofLex x k.rev.rev).1 = (ofLex x k).1 from congrArg (fun i ↦ (ofLex x i).1) k.rev_rev,
    show (ofLex y k.rev.rev).1 = (ofLex y k).1 from congrArg (fun i ↦ (ofLex y i).1) k.rev_rev]

/-- Bundled computable order isomorphism between `Lex ((i : Fin l) → Fin (σ i))` and
`Fin (∏ i, σ i)`. -/
def lexOrderIso {l : ℕ} (σ : Fin l → ℕ) :
    Lex ((i : Fin l) → Fin (σ i)) ≃o Fin (∏ i : Fin l, σ i) where
  toEquiv := ofLex.trans (lexEquiv σ)
  map_rel_iff' := (lexEquiv_strictMono σ).le_iff_le

lemma lexOrderIso_def {l : ℕ} (σ : Fin l → ℕ) (x : Lex ((i : Fin l) → Fin (σ i))) :
    lexOrderIso σ x = lexEquiv σ (ofLex x) := rfl

@[simp, grind =] lemma lexOrderIso_apply {l : ℕ} (σ : Fin l → ℕ)
    (x : Lex ((i : Fin l) → Fin (σ i))) : lexOrderIso σ x = lexEquiv σ (ofLex x) := rfl

@[simp, grind =] lemma lexOrderIso_symm_apply {l : ℕ} (σ : Fin l → ℕ)
    (n : Fin (∏ i : Fin l, σ i)) : (lexOrderIso σ).symm n = toLex ((lexEquiv σ).symm n) := rfl

/-- Exact characterization of `lexIndex σ a < lexIndex σ b` by the lowest differing coordinate
`k` (high-order to low-order left-to-right comparison). -/
theorem lexIndex_lt_lexIndex_iff {l : ℕ} {σ : Fin l → ℕ} (a b : (i : Fin l) → Fin (σ i)) :
    lexIndex σ a < lexIndex σ b ↔ ∃ k : Fin l, (∀ j : Fin l, j < k → a j = b j) ∧ a k < b k :=
  (lexOrderIso σ).lt_iff_lt (x := toLex a) (y := toLex b)

end ColexEncoding

/-! ### Cyclic Tensor Index Rotation, Matrix Flattening, and Contraction -/

section TensorOperations

/-- Linear equivalence rotating tensor indices `T_{a₀ a₁ … a_l} ↦ T'_{a₁ … a_l a₀}` so that
`rotateTensorIndices T (Fin.snoc v a₀) = T (Fin.cons a₀ v)`. -/
def rotateTensorIndices {K α : Type*} [Semiring K] {l : ℕ} :
    ((Fin (l + 1) → α) → K) ≃ₗ[K] ((Fin (l + 1) → α) → K) where
  toFun T a := T (a ∘ (finRotate (l + 1)).symm)
  invFun T a := T (a ∘ finRotate (l + 1))
  left_inv T := by ext a; simp [Function.comp_def]
  right_inv T := by ext a; simp [Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rotateTensorIndices_def {K α : Type*} [Semiring K] {l : ℕ}
    (T : (Fin (l + 1) → α) → K) (a : Fin (l + 1) → α) :
    rotateTensorIndices T a = T (a ∘ (finRotate (l + 1)).symm) := rfl

@[simp, grind =]
lemma rotateTensorIndices_apply {K α : Type*} [Semiring K] {l : ℕ}
    (T : (Fin (l + 1) → α) → K) (a : Fin (l + 1) → α) :
    rotateTensorIndices T a = T (a ∘ (finRotate (l + 1)).symm) := rfl

@[simp, grind =]
lemma rotateTensorIndices_symm_apply {K α : Type*} [Semiring K] {l : ℕ}
    (T : (Fin (l + 1) → α) → K) (a : Fin (l + 1) → α) :
    rotateTensorIndices.symm T a = T (a ∘ finRotate (l + 1)) := rfl

/-- Rotating indices sends the first index `a₀` of `Fin.cons a₀ v` to the last position of
`Fin.snoc v a₀`. -/
theorem rotateTensorIndices_snoc {K α : Type*} [Semiring K] {l : ℕ}
    (T : (Fin (l + 1) → α) → K) (v : Fin l → α) (a₀ : α) :
    rotateTensorIndices T (Fin.snoc v a₀) = T (Fin.cons a₀ v) := by
  rw [rotateTensorIndices_apply, Fin.snoc_eq_cons_rotate]; congr 1; ext i; simp

private lemma iterate_finRotate_self (l : ℕ) :
    (⇑(finRotate (l + 1)))^[l + 1] = id := by
  funext i
  have hval : ∀ k : ℕ, ((⇑(finRotate (l + 1)))^[k] i).1 = (i.1 + k) % (l + 1) := by
    intro k; induction k with
    | zero => simp [Nat.mod_eq_of_lt i.2]
    | succ k ih =>
      rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih]
      have hone : (1 : Fin (l + 1)).1 = 1 % (l + 1) := rfl
      rw [hone, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  apply Fin.ext
  rw [hval (l + 1), Nat.add_mod_right, Nat.mod_eq_of_lt i.2, id_eq]

private lemma iterate_finRotate_symm_self (l : ℕ) :
    (⇑(finRotate (l + 1)).symm)^[l + 1] = id := by
  funext i
  have hinj : Function.Injective ((⇑(finRotate (l + 1)))^[l + 1]) := by
    rw [iterate_finRotate_self]; exact Function.injective_id
  apply hinj
  have hcancel : ∀ k : ℕ, ∀ x : Fin (l + 1),
      (⇑(finRotate (l + 1)))^[k] ((⇑(finRotate (l + 1)).symm)^[k] x) = x := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        (finRotate (l + 1)).apply_symm_apply]
      exact ih x
  rw [hcancel (l + 1) i, iterate_finRotate_self]; rfl

/-- Iterating `rotateTensorIndices` `l + 1` times restores every `(l + 1)`-index tensor. -/
theorem iterate_rotateTensorIndices {K α : Type*} [Semiring K] (l : ℕ) :
    (⇑(rotateTensorIndices (K := K) (α := α) (l := l)))^[l + 1] = id := by
  funext T a
  have hiter : ∀ k : ℕ, ∀ S : (Fin (l + 1) → α) → K, ∀ b : Fin (l + 1) → α,
      (⇑(rotateTensorIndices (K := K) (α := α) (l := l)))^[k] S b =
        S (b ∘ (⇑(finRotate (l + 1)).symm)^[k]) := by
    intro k; induction k with
    | zero => intro S b; rfl
    | succ k ih =>
      intro S b
      rw [Function.iterate_succ_apply', rotateTensorIndices_apply, ih,
        Function.comp_assoc, ← Function.iterate_succ']
  rw [hiter (l + 1) T a, iterate_finRotate_symm_self, Function.comp_id, id_eq]

/-- Flatten a two-block tensor `I → J → K` into a `Matrix I J K` via a `K`-linear equivalence. -/
def flattenToMatrix {I J K : Type*} [Semiring K] : (I → J → K) ≃ₗ[K] Matrix I J K :=
  Matrix.ofLinearEquiv K

lemma flattenToMatrix_def {I J K : Type*} [Semiring K] :
    (flattenToMatrix : (I → J → K) ≃ₗ[K] Matrix I J K) = Matrix.ofLinearEquiv K := rfl

@[simp, grind =]
lemma flattenToMatrix_apply {I J K : Type*} [Semiring K] (T : I → J → K) (i : I) (j : J) :
    flattenToMatrix T i j = T i j := rfl

@[simp, grind =]
lemma flattenToMatrix_symm_apply {I J K : Type*} [Semiring K] (M : Matrix I J K) (i : I) (j : J) :
    flattenToMatrix.symm M i j = M i j := rfl

/-- Contraction of the shared middle index `M` between `T₁ : I → M → K` and `T₂ : M → L → K`. -/
def contractTensor {I M L K : Type*} [Fintype M] [Semiring K]
    (T₁ : I → M → K) (T₂ : M → L → K) : I → L → K :=
  fun i l ↦ ∑ m : M, T₁ i m * T₂ m l

lemma contractTensor_def {I M L K : Type*} [Fintype M] [Semiring K]
    (T₁ : I → M → K) (T₂ : M → L → K) :
    contractTensor T₁ T₂ = fun i l ↦ ∑ m : M, T₁ i m * T₂ m l := rfl

@[simp, grind =]
lemma contractTensor_apply {I M L K : Type*} [Fintype M] [Semiring K]
    (T₁ : I → M → K) (T₂ : M → L → K) (i : I) (l : L) :
    contractTensor T₁ T₂ i l = ∑ m : M, T₁ i m * T₂ m l := rfl

/-- Flattening converts middle-index tensor contraction into matrix multiplication. -/
@[simp]
theorem flattenToMatrix_contractTensor {I M L K : Type*} [Fintype M] [Semiring K]
    (T₁ : I → M → K) (T₂ : M → L → K) :
    flattenToMatrix (contractTensor T₁ T₂) = flattenToMatrix T₁ * flattenToMatrix T₂ := by
  ext i l; simp [Matrix.mul_apply]

/-- Flatten a four-index tensor `T_{a₁ a₂ a₃ a₄}` into a `Matrix (α₁ × α₂) (α₃ × α₄) K` with
row multi-index `(a₁, a₂)` and column multi-index `(a₃, a₄)`. -/
def flattenFourTensor {α₁ α₂ α₃ α₄ K : Type*} [Semiring K] :
    (α₁ → α₂ → α₃ → α₄ → K) ≃ₗ[K] Matrix (α₁ × α₂) (α₃ × α₄) K where
  toFun T := flattenToMatrix (fun p q ↦ T p.1 p.2 q.1 q.2)
  invFun M a₁ a₂ a₃ a₄ := M (a₁, a₂) (a₃, a₄)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flattenFourTensor_def {α₁ α₂ α₃ α₄ K : Type*} [Semiring K]
    (T : α₁ → α₂ → α₃ → α₄ → K) :
    flattenFourTensor T = flattenToMatrix (fun p q ↦ T p.1 p.2 q.1 q.2) := rfl

@[simp, grind =]
lemma flattenFourTensor_apply {α₁ α₂ α₃ α₄ K : Type*} [Semiring K]
    (T : α₁ → α₂ → α₃ → α₄ → K) (p : α₁ × α₂) (q : α₃ × α₄) :
    flattenFourTensor T p q = T p.1 p.2 q.1 q.2 := rfl

@[simp, grind =]
lemma flattenFourTensor_symm_apply {α₁ α₂ α₃ α₄ K : Type*} [Semiring K]
    (M : Matrix (α₁ × α₂) (α₃ × α₄) K) (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (a₄ : α₄) :
    flattenFourTensor.symm M a₁ a₂ a₃ a₄ = M (a₁, a₂) (a₃, a₄) := rfl

/-- Contracting the shared pair of indices `(a₃, a₄)` between two four-index tensors coincides
with multiplying their flattened matrices `(T₁)_{a₁ a₂}^{a₃ a₄} (T₂)_{a₃ a₄}^{a₅ a₆}`. -/
theorem flattenFourTensor_mul {α₁ α₂ α₃ α₄ α₅ α₆ K : Type*}
    [Fintype α₃] [Fintype α₄] [Semiring K]
    (T₁ : α₁ → α₂ → α₃ → α₄ → K) (T₂ : α₃ → α₄ → α₅ → α₆ → K) :
    flattenFourTensor T₁ * flattenFourTensor T₂ =
      flattenFourTensor (fun a₁ a₂ a₅ a₆ ↦
        ∑ a₃ : α₃, ∑ a₄ : α₄, T₁ a₁ a₂ a₃ a₄ * T₂ a₃ a₄ a₅ a₆) := by
  ext ⟨a₁, a₂⟩ ⟨a₅, a₆⟩
  simp only [Matrix.mul_apply, flattenFourTensor_apply]
  exact Fintype.sum_prod_type _

/-- Projecting tensor entries along any semiring homomorphism commutes with `contractTensor`. -/
theorem map_contractTensor {I M L R S : Type*} [Fintype M] [Semiring R] [Semiring S]
    (φ : R →+* S) (T₁ : I → M → R) (T₂ : M → L → R) (i : I) (l : L) :
    φ (contractTensor T₁ T₂ i l) =
      contractTensor (fun i m ↦ φ (T₁ i m)) (fun m l ↦ φ (T₂ m l)) i l := by
  simp [contractTensor, map_sum, map_mul]

end TensorOperations

/-! ### Incremental CRT Step, Multi-Prime Accumulation, and Bounded Recovery -/

section CrtReconstruction

/-- Single incremental CRT combination step `(P_inv * P * r + p_inv * p * R) % (p * P)`. -/
def crtStep (p P P_inv p_inv r R : ℤ) : ℤ :=
  (P_inv * P * r + p_inv * p * R) % (p * P)

lemma crtStep_def (p P P_inv p_inv r R : ℤ) :
    crtStep p P P_inv p_inv r R = (P_inv * P * r + p_inv * p * R) % (p * P) := rfl

/-- For positive moduli `p > 0` and `P > 0`, `crtStep` produces a residue in `[0, p * P)`. -/
theorem crtStep_bounds {p P : ℤ} (hp : 0 < p) (hP : 0 < P) (P_inv p_inv r R : ℤ) :
    0 ≤ crtStep p P P_inv p_inv r R ∧ crtStep p P P_inv p_inv r R < p * P := by
  have hpP : 0 < p * P := mul_pos hp hP
  exact ⟨Int.emod_nonneg _ hpP.ne', Int.emod_lt_of_pos _ hpP⟩

/-- Under Bézout's identity `P_inv * P + p_inv * p = 1`, `crtStep` is congruent to `r` mod `p`. -/
theorem crtStep_modEq_left {p P P_inv p_inv : ℤ}
    (hbez : P_inv * P + p_inv * p = 1) (r R : ℤ) :
    crtStep p P P_inv p_inv r R ≡ r [ZMOD p] := by
  have hmod : crtStep p P P_inv p_inv r R ≡ P_inv * P * r + p_inv * p * R [ZMOD p] :=
    (Int.mod_modEq _ (p * P)).of_mul_right P
  refine hmod.trans (Int.modEq_iff_dvd.mpr ⟨-p_inv * (R - r), ?_⟩)
  linear_combination -r * hbez

/-- Under Bézout's identity `P_inv * P + p_inv * p = 1`, `crtStep` is congruent to `R` mod `P`. -/
theorem crtStep_modEq_right {p P P_inv p_inv : ℤ}
    (hbez : P_inv * P + p_inv * p = 1) (r R : ℤ) :
    crtStep p P P_inv p_inv r R ≡ R [ZMOD P] := by
  have hmod : crtStep p P P_inv p_inv r R ≡ P_inv * P * r + p_inv * p * R [ZMOD P] :=
    (Int.mod_modEq _ (p * P)).of_mul_left p
  refine hmod.trans (Int.modEq_iff_dvd.mpr ⟨-P_inv * (r - R), ?_⟩)
  linear_combination -R * hbez

/-- Any integer `N` satisfying `N ≡ r [ZMOD p]` and `N ≡ R [ZMOD P]` is congruent to
`crtStep p P P_inv p_inv r R` modulo `p * P`. -/
theorem modEq_crtStep {p P P_inv p_inv N r R : ℤ}
    (hbez : P_inv * P + p_inv * p = 1)
    (hr : N ≡ r [ZMOD p]) (hR : N ≡ R [ZMOD P]) :
    N ≡ crtStep p P P_inv p_inv r R [ZMOD p * P] := by
  have hcomb : N ≡ P_inv * P * r + p_inv * p * R [ZMOD p * P] := by
    rw [Int.modEq_iff_dvd] at hr hR ⊢
    rcases hr with ⟨u, hu⟩; rcases hR with ⟨v, hv⟩
    refine ⟨P_inv * u + p_inv * v, ?_⟩
    linear_combination P_inv * P * hu + p_inv * p * hv + N * hbez
  exact hcomb.trans (Int.mod_modEq _ (p * P)).symm

/-- Bézout identity `Int.gcdA P p * P + Int.gcdB P p * p = 1` from `Nat.Coprime p P`. -/
theorem bezout_int_of_coprime {p P : ℕ} (hcop : Nat.Coprime p P) :
    Int.gcdA P p * (P : ℤ) + Int.gcdB P p * (p : ℤ) = 1 := by
  have hgcd : (Int.gcd (P : ℤ) (p : ℤ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast, hcop.symm.gcd_eq_one, Nat.cast_one]
  linarith [Int.gcd_eq_gcd_ab (P : ℤ) (p : ℤ)]

/-- Canonical CRT step for natural moduli `p` and `P` using Euclidean Bézout coefficients
`Int.gcdA P p` and `Int.gcdB P p`. -/
def crtStepNat (p P : ℕ) (r R : ℤ) : ℤ :=
  crtStep p P (Int.gcdA P p) (Int.gcdB P p) r R

lemma crtStepNat_def (p P : ℕ) (r R : ℤ) :
    crtStepNat p P r R = crtStep p P (Int.gcdA P p) (Int.gcdB P p) r R := rfl

/-- Range bounds `0 ≤ crtStepNat p P r R < p * P` for positive natural moduli. -/
theorem crtStepNat_bounds {p P : ℕ} (hp : 0 < p) (hP : 0 < P) (r R : ℤ) :
    0 ≤ crtStepNat p P r R ∧ crtStepNat p P r R < (p : ℤ) * P :=
  crtStep_bounds (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hP) _ _ r R

/-- For coprime natural moduli `p` and `P`, `crtStepNat p P r R ≡ r [ZMOD p]`. -/
theorem crtStepNat_modEq_left {p P : ℕ} (hcop : Nat.Coprime p P) (r R : ℤ) :
    crtStepNat p P r R ≡ r [ZMOD p] :=
  crtStep_modEq_left (bezout_int_of_coprime hcop) r R

/-- For coprime natural moduli `p` and `P`, `crtStepNat p P r R ≡ R [ZMOD P]`. -/
theorem crtStepNat_modEq_right {p P : ℕ} (hcop : Nat.Coprime p P) (r R : ℤ) :
    crtStepNat p P r R ≡ R [ZMOD P] :=
  crtStep_modEq_right (bezout_int_of_coprime hcop) r R

/-- For coprime natural moduli `p` and `P`, `N ≡ r [ZMOD p]` and `N ≡ R [ZMOD P]` imply
`N ≡ crtStepNat p P r R [ZMOD p * P]`. -/
theorem modEq_crtStepNat {p P : ℕ} (hcop : Nat.Coprime p P) {N r R : ℤ}
    (hr : N ≡ r [ZMOD p]) (hR : N ≡ R [ZMOD P]) :
    N ≡ crtStepNat p P r R [ZMOD (p : ℤ) * P] :=
  modEq_crtStep (bezout_int_of_coprime hcop) hr hR

/-- Multi-modulus CRT accumulation starting from `(R, P) = (0, 1)` and folding `ps : List ℕ` with
modular residues `res : ℕ → ℤ`. -/
def crtAccumulate (res : ℕ → ℤ) (ps : List ℕ) : ℤ × ℕ :=
  ps.foldl (fun acc p ↦ (crtStepNat p acc.2 (res p) acc.1, p * acc.2)) (0, 1)

lemma crtAccumulate_def (res : ℕ → ℤ) (ps : List ℕ) :
    crtAccumulate res ps =
      ps.foldl (fun acc p ↦ (crtStepNat p acc.2 (res p) acc.1, p * acc.2)) (0, 1) := rfl

@[simp, grind =]
lemma crtAccumulate_nil (res : ℕ → ℤ) : crtAccumulate res [] = (0, 1) := rfl

private lemma foldl_crtStepNat_spec (res : ℕ → ℤ) (N : ℤ) :
    ∀ (ps : List ℕ) (R₀ : ℤ) (P₀ : ℕ),
      0 < P₀ → 0 ≤ R₀ → R₀ < P₀ → N ≡ R₀ [ZMOD P₀] →
      (∀ p ∈ ps, 0 < p) → (∀ p ∈ ps, Nat.Coprime p P₀) →
      ps.Pairwise Nat.Coprime → (∀ p ∈ ps, N ≡ res p [ZMOD p]) →
      let out := ps.foldl (fun acc p ↦ (crtStepNat p acc.2 (res p) acc.1, p * acc.2)) (R₀, P₀)
      out.2 = ps.prod * P₀ ∧ (0 ≤ out.1 ∧ out.1 < out.2) ∧ N ≡ out.1 [ZMOD out.2]
  | [], R₀, P₀, _, hR0, hRP, hmod, _, _, _, _ => by simp [hR0, hRP, hmod]
  | p :: ps, R₀, P₀, hP₀, _, _, hmod, hpos, hcop₀, hpair, hres => by
    obtain ⟨hp_pair, hps_pair⟩ := List.pairwise_cons.mp hpair
    have hp_pos : 0 < p := hpos p List.mem_cons_self
    have hp_cop : Nat.Coprime p P₀ := hcop₀ p List.mem_cons_self
    have hbds := crtStepNat_bounds hp_pos hP₀ (res p) R₀
    have hmod₁ : N ≡ crtStepNat p P₀ (res p) R₀ [ZMOD ((p * P₀ : ℕ) : ℤ)] := by
      rw [Nat.cast_mul]; exact modEq_crtStepNat hp_cop (hres p List.mem_cons_self) hmod
    have hih := foldl_crtStepNat_spec res N ps (crtStepNat p P₀ (res p) R₀) (p * P₀)
      (Nat.mul_pos hp_pos hP₀) hbds.1 (by simpa [Nat.cast_mul] using hbds.2) hmod₁
      (fun q hq ↦ hpos q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ ((hp_pair q hq).symm).mul_right (hcop₀ q (List.mem_cons_of_mem p hq)))
      hps_pair (fun q hq ↦ hres q (List.mem_cons_of_mem p hq))
    simp only [List.foldl_cons, List.prod_cons] at hih ⊢
    exact ⟨by rw [hih.1]; ring, hih.2.1, hih.2.2⟩

/-- Folding any list `ps` of positive pairwise-coprime moduli with residues `N % p` starting from
`(R, P) = (0, 1)` yields `P = ps.prod`, `0 ≤ R < P`, and `N ≡ R [ZMOD P]`. -/
theorem crtAccumulate_spec (N : ℤ) {ps : List ℕ}
    (hps_pos : ∀ p ∈ ps, 0 < p) (hps_cop : ps.Pairwise Nat.Coprime) :
    let out := crtAccumulate (fun p : ℕ ↦ N % (p : ℤ)) ps
    out.2 = ps.prod ∧ (0 ≤ out.1 ∧ out.1 < out.2) ∧ N ≡ out.1 [ZMOD out.2] := by
  have h := foldl_crtStepNat_spec (fun p : ℕ ↦ N % (p : ℤ)) N ps 0 1
    Nat.one_pos le_rfl Int.zero_lt_one Int.modEq_one
    hps_pos (fun p _ ↦ Nat.coprime_one_right p) hps_cop (fun p _ ↦ (Int.mod_modEq N p).symm)
  simpa [crtAccumulate] using h

/-- Recover the unique integer in `[N_low, N_low + P)` congruent to `R` modulo `P`. -/
def recoverBounded (N_low P R : ℤ) : ℤ :=
  N_low + (R - N_low) % P

lemma recoverBounded_def (N_low P R : ℤ) :
    recoverBounded N_low P R = N_low + (R - N_low) % P := rfl

/-- `recoverBounded N_low P R` is always congruent to `R` modulo `P`. -/
@[simp]
theorem recoverBounded_modEq (N_low P R : ℤ) :
    recoverBounded N_low P R ≡ R [ZMOD P] := by
  rw [recoverBounded]
  simpa only [add_sub_cancel] using (Int.mod_modEq (R - N_low) P).add_left N_low

/-- For `0 < P`, `recoverBounded N_low P R` lies in `[N_low, N_low + P)`. -/
theorem recoverBounded_bounds {N_low P : ℤ} (hP : 0 < P) (R : ℤ) :
    N_low ≤ recoverBounded N_low P R ∧ recoverBounded N_low P R < N_low + P := by
  rw [recoverBounded]
  have h0 : 0 ≤ (R - N_low) % P := Int.emod_nonneg _ hP.ne'
  have hlt : (R - N_low) % P < P := Int.emod_lt_of_pos _ hP
  omega

/-- Whenever `N ∈ [N_low, N_high)` with `N_high - N_low ≤ P` and `N ≡ R [ZMOD P]`,
`recoverBounded N_low P R` recovers `N` exactly. -/
theorem recoverBounded_eq_of_mem_Ico {N_low N_high P N R : ℤ}
    (hlow : N_low ≤ N) (hhigh : N < N_high) (hlen : N_high - N_low ≤ P)
    (hmod : N ≡ R [ZMOD P]) :
    recoverBounded N_low P R = N := by
  have hsub_mod : N - N_low ≡ R - N_low [ZMOD P] := hmod.sub_right N_low
  rw [recoverBounded, ← hsub_mod.eq, Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Once `N_high - N_low ≤ P`, every subsequent coprime CRT update `(R', p * P)` with
`r ≡ N [ZMOD p]` leaves `recoverBounded N_low (p * P) R' = N` invariant. -/
theorem recoverBounded_crtStep_eq_of_mem_Ico {N_low N_high p P P_inv p_inv N r R : ℤ}
    (hp : 0 < p) (hlow : N_low ≤ N) (hhigh : N < N_high) (hlen : N_high - N_low ≤ P)
    (hbez : P_inv * P + p_inv * p = 1)
    (hr : r ≡ N [ZMOD p]) (hR : N ≡ R [ZMOD P]) :
    recoverBounded N_low (p * P) (crtStep p P P_inv p_inv r R) = N := by
  have hP_pos : 0 < P := by omega
  have hP_le : P ≤ p * P := le_mul_of_one_le_left hP_pos.le hp
  exact recoverBounded_eq_of_mem_Ico hlow hhigh (hlen.trans hP_le) (modEq_crtStep hbez hr.symm hR)

/-- `Nat.Coprime` specialization of `recoverBounded_crtStep_eq_of_mem_Ico`: updating `(R, P)` with
any positive coprime modulus `p` preserves `recoverBounded N_low (p * P) R' = N`. -/
theorem recoverBounded_crtStepNat_eq_of_mem_Ico {p P : ℕ} {N_low N_high N r R : ℤ}
    (hp : 0 < p) (hcop : Nat.Coprime p P)
    (hlow : N_low ≤ N) (hhigh : N < N_high) (hlen : N_high - N_low ≤ P)
    (hr : r ≡ N [ZMOD p]) (hR : N ≡ R [ZMOD P]) :
    recoverBounded N_low ((p : ℤ) * P) (crtStepNat p P r R) = N :=
  recoverBounded_crtStep_eq_of_mem_Ico (Nat.cast_pos.mpr hp) hlow hhigh hlen
    (bezout_int_of_coprime hcop) hr hR

end CrtReconstruction

/-! ### Halting Invariance Criterion and Deviation Bound -/

section HaltingInvariance

/-- Valid divisibility equivalence on the unreduced CRT linear combination: under
`P_inv * P + p_inv * p = 1`, `p` divides `P_inv * P * r + p_inv * p * R` iff `p ∣ r`. -/
theorem dvd_crtLinearComb_iff_dvd_left {p P P_inv p_inv r R : ℤ}
    (hbez : P_inv * P + p_inv * p = 1) :
    p ∣ (P_inv * P * r + p_inv * p * R) ↔ p ∣ r := by
  have hmod : P_inv * P * r + p_inv * p * R ≡ r [ZMOD p] := by
    rw [Int.modEq_iff_dvd]; refine ⟨-p_inv * (R - r), ?_⟩; linear_combination -r * hbez
  exact hmod.dvd_iff

/-- When `r ≡ N [ZMOD p]` and `P_inv * P + p_inv * p = 1`, `p` divides
`P_inv * P * r + p_inv * p * R` iff `p ∣ N`. -/
theorem dvd_crtLinearComb_iff_dvd_target {p P P_inv p_inv N r R : ℤ}
    (hbez : P_inv * P + p_inv * p = 1) (hr : r ≡ N [ZMOD p]) :
    p ∣ (P_inv * P * r + p_inv * p * R) ↔ p ∣ N :=
  (dvd_crtLinearComb_iff_dvd_left hbez).trans hr.dvd_iff

/-- Forward counterexample: witness `(N, P, R, p, r) = (5, 7, 5, 11, 5)` satisfying all CRT
hypotheses where `crtStep p P P_inv p_inv r R = R` holds yet `(p : ℤ) ∣ N` fails. -/
theorem exists_crtStep_eq_self_and_not_dvd :
    ∃ (p P : ℕ) (P_inv p_inv N R r : ℤ),
      Nat.Prime p ∧ 0 < P ∧ Nat.Coprime p P ∧ P_inv * P + p_inv * p = 1 ∧
      0 ≤ R ∧ R < P ∧ N ≡ R [ZMOD P] ∧ r = N % p ∧
      crtStep p P P_inv p_inv r R = R ∧ ¬ ((p : ℤ) ∣ N) := by
  refine ⟨11, 7, -3, 2, 5, 5, 5, by decide, by omega, by decide, by ring,
    by omega, by omega, Int.ModEq.rfl, by norm_num, ?_, by norm_num⟩
  norm_num [crtStep]

/-- Backward counterexample: witness `(N, P, R, p, r) = (11, 7, 4, 11, 0)` satisfying all CRT
hypotheses where `(p : ℤ) ∣ N` holds yet `crtStep p P P_inv p_inv r R ≠ R`. -/
theorem exists_dvd_and_crtStep_ne_self :
    ∃ (p P : ℕ) (P_inv p_inv N R r : ℤ),
      Nat.Prime p ∧ 0 < P ∧ Nat.Coprime p P ∧ P_inv * P + p_inv * p = 1 ∧
      0 ≤ R ∧ R < P ∧ N ≡ R [ZMOD P] ∧ r = N % p ∧
      ((p : ℤ) ∣ N) ∧ crtStep p P P_inv p_inv r R ≠ R := by
  refine ⟨11, 7, -3, 2, 11, 4, 0, by decide, by omega, by decide, by ring,
    by omega, by omega, by decide, by norm_num, by norm_num, ?_⟩
  norm_num [crtStep]

/-- Under the full set of CRT hypotheses, the equivalence
`crtStep p P P_inv p_inv r R = R ↔ (p : ℤ) ∣ N` does not hold universally. -/
theorem not_crtStep_eq_self_iff_dvd :
    ¬ (∀ (p P : ℕ) (P_inv p_inv N R r : ℤ),
      Nat.Prime p → 0 < P → Nat.Coprime p P → P_inv * P + p_inv * p = 1 →
      0 ≤ R → R < P → N ≡ R [ZMOD P] → r = N % p →
      (crtStep p P P_inv p_inv r R = R ↔ (p : ℤ) ∣ N)) := by
  intro hall
  obtain ⟨p, P, P_inv, p_inv, N, R, r, hp, hP, hcop, hbez, hR0, hRP, hmod, hr, heq, hndvd⟩ :=
    exists_crtStep_eq_self_and_not_dvd
  exact hndvd ((hall p P P_inv p_inv N R r hp hP hcop hbez hR0 hRP hmod hr).mp heq)

/-- Exact halting invariance criterion: for `0 < p`, `0 < P`, `0 ≤ R < P`, and
`P_inv * P + p_inv * p = 1`, `crtStep` leaves `R` unchanged if and only if `p ∣ (r - R)`. -/
theorem crtStep_eq_self_iff_dvd_sub {p P P_inv p_inv r R : ℤ}
    (hp : 0 < p) (hP : 0 < P) (hR0 : 0 ≤ R) (hRP : R < P)
    (hbez : P_inv * P + p_inv * p = 1) :
    crtStep p P P_inv p_inv r R = R ↔ p ∣ (r - R) := by
  constructor
  · intro heq
    exact Int.modEq_iff_dvd.mp (heq ▸ crtStep_modEq_left hbez r R)
  · intro hdvd
    have hmod_prod : R ≡ crtStep p P P_inv p_inv r R [ZMOD p * P] :=
      modEq_crtStep hbez (Int.modEq_iff_dvd.mpr hdvd) Int.ModEq.rfl
    have hR_lt : R < p * P := hRP.trans_le (le_mul_of_one_le_left hP.le hp)
    have hbds := crtStep_bounds hp hP P_inv p_inv r R
    have hmod_eq : R % (p * P) = crtStep p P P_inv p_inv r R % (p * P) := hmod_prod.eq
    rw [Int.emod_eq_of_lt hR0 hR_lt, Int.emod_eq_of_lt hbds.1 hbds.2] at hmod_eq
    exact hmod_eq.symm

/-- Target-form halting invariance criterion: when `r ≡ N [ZMOD p]`, `crtStep` leaves `R`
unchanged if and only if `p ∣ (N - R)`. -/
theorem crtStep_eq_self_iff_dvd_target_sub {p P P_inv p_inv N r R : ℤ}
    (hp : 0 < p) (hP : 0 < P) (hR0 : 0 ≤ R) (hRP : R < P)
    (hbez : P_inv * P + p_inv * p = 1) (hr : r ≡ N [ZMOD p]) :
    crtStep p P P_inv p_inv r R = R ↔ p ∣ (N - R) := by
  rw [crtStep_eq_self_iff_dvd_sub hp hP hR0 hRP hbez]
  exact (hr.sub_right R).dvd_iff

/-- Sequence of intermediate `(R_k, P_k)` states produced across each modulus in `ps` starting
from `(R₀, P₀)`. -/
def crtStepStates (res : ℕ → ℤ) : ℤ × ℕ → List ℕ → List (ℤ × ℕ)
  | _, [] => []
  | (R, P), p :: ps =>
    let next := (crtStepNat p P (res p) R, p * P)
    next :: crtStepStates res next ps

lemma crtStepStates_def (res : ℕ → ℤ) (st : ℤ × ℕ) (ps : List ℕ) :
    crtStepStates res st ps =
      match st, ps with
      | _, [] => []
      | (R, P), p :: ps =>
        let next := (crtStepNat p P (res p) R, p * P)
        next :: crtStepStates res next ps := by
  cases st; cases ps <;> rfl

@[simp, grind =]
lemma crtStepStates_nil (res : ℕ → ℤ) (st : ℤ × ℕ) : crtStepStates res st [] = [] := rfl

@[simp, grind =]
lemma crtStepStates_cons (res : ℕ → ℤ) (R : ℤ) (P p : ℕ) (ps : List ℕ) :
    crtStepStates res (R, P) (p :: ps) =
      (crtStepNat p P (res p) R, p * P) ::
        crtStepStates res (crtStepNat p P (res p) R, p * P) ps := rfl

/-- If `N ≡ R₀ [ZMOD P₀]` and across a list `ps` of pairwise-coprime moduli (each coprime to `P₀`)
the bounded candidate `recoverBounded N_low P_k R_k` stays equal to the initial candidate
`N_cand = recoverBounded N_low P₀ R₀` at every step, then `(ps.prod * P₀ : ℤ) ∣ (N - N_cand)`. -/
theorem mul_prod_dvd_sub_of_halting_const {res : ℕ → ℤ} {N N_low R₀ : ℤ} {P₀ : ℕ}
    {ps : List ℕ} (hR₀ : N ≡ R₀ [ZMOD P₀])
    (hps_cop₀ : ∀ p ∈ ps, Nat.Coprime p P₀) (hps_pair : ps.Pairwise Nat.Coprime)
    (hres : ∀ p ∈ ps, N ≡ res p [ZMOD p])
    (hconst : ∀ st ∈ crtStepStates res (R₀, P₀) ps,
      recoverBounded N_low st.2 st.1 = recoverBounded N_low P₀ R₀) :
    ((ps.prod * P₀ : ℕ) : ℤ) ∣ (N - recoverBounded N_low P₀ R₀) := by
  induction ps generalizing R₀ P₀ with
  | nil =>
    simp only [List.prod_nil, one_mul]
    exact Int.modEq_iff_dvd.mp ((recoverBounded_modEq N_low P₀ R₀).trans hR₀.symm)
  | cons p ps ih =>
    obtain ⟨hp_pair, hps_pair'⟩ := List.pairwise_cons.mp hps_pair
    have hp_cop : Nat.Coprime p P₀ := hps_cop₀ p List.mem_cons_self
    let R₁ := crtStepNat p P₀ (res p) R₀
    have hstep_eq : recoverBounded N_low ((p * P₀ : ℕ) : ℤ) R₁ = recoverBounded N_low P₀ R₀ :=
      hconst (R₁, p * P₀) List.mem_cons_self
    have hmod₁ : N ≡ R₁ [ZMOD ((p * P₀ : ℕ) : ℤ)] := by
      rw [Nat.cast_mul]; exact modEq_crtStepNat hp_cop (hres p List.mem_cons_self) hR₀
    have hih := ih hmod₁
      (fun q hq ↦ ((hp_pair q hq).symm).mul_right (hps_cop₀ q (List.mem_cons_of_mem p hq)))
      hps_pair' (fun q hq ↦ hres q (List.mem_cons_of_mem p hq))
      (fun st hst ↦ (hconst st (List.mem_cons_of_mem _ hst)).trans hstep_eq.symm)
    rw [hstep_eq] at hih
    have heq_prod : (p :: ps).prod * P₀ = ps.prod * (p * P₀) := by rw [List.prod_cons]; ring
    rwa [heq_prod]

/-- Across `τ` rounds of pairwise-coprime moduli `ps` (all coprime to `P₀`), constancy of the
candidate `N_cand = recoverBounded N_low P₀ R₀` implies `(ps.prod : ℤ) ∣ (N - N_cand)`. -/
theorem prod_dvd_sub_of_halting_const {res : ℕ → ℤ} {N N_low R₀ : ℤ} {P₀ : ℕ}
    {ps : List ℕ} (hR₀ : N ≡ R₀ [ZMOD P₀])
    (hps_cop₀ : ∀ p ∈ ps, Nat.Coprime p P₀) (hps_pair : ps.Pairwise Nat.Coprime)
    (hres : ∀ p ∈ ps, N ≡ res p [ZMOD p])
    (hconst : ∀ st ∈ crtStepStates res (R₀, P₀) ps,
      recoverBounded N_low st.2 st.1 = recoverBounded N_low P₀ R₀) :
    (ps.prod : ℤ) ∣ (N - recoverBounded N_low P₀ R₀) := by
  have hdvd := mul_prod_dvd_sub_of_halting_const hR₀ hps_cop₀ hps_pair hres hconst
  rw [Nat.cast_mul] at hdvd
  exact (dvd_mul_right (ps.prod : ℤ) P₀).trans hdvd

/-- Halting misjudgment deviation lower bound: if the candidate
`N_cand = recoverBounded N_low P₀ R₀` remains unchanged across `ps` yet `N_cand ≠ N`, then
`(ps.prod : ℤ) ≤ |N - N_cand|`. -/
theorem prod_le_abs_sub_of_halting_misjudgment {res : ℕ → ℤ} {N N_low R₀ : ℤ} {P₀ : ℕ}
    {ps : List ℕ} (hR₀ : N ≡ R₀ [ZMOD P₀])
    (hps_cop₀ : ∀ p ∈ ps, Nat.Coprime p P₀) (hps_pair : ps.Pairwise Nat.Coprime)
    (hres : ∀ p ∈ ps, N ≡ res p [ZMOD p])
    (hconst : ∀ st ∈ crtStepStates res (R₀, P₀) ps,
      recoverBounded N_low st.2 st.1 = recoverBounded N_low P₀ R₀)
    (hne : recoverBounded N_low P₀ R₀ ≠ N) :
    (ps.prod : ℤ) ≤ |N - recoverBounded N_low P₀ R₀| := by
  have hdvd := prod_dvd_sub_of_halting_const hR₀ hps_cop₀ hps_pair hres hconst
  obtain hnonneg | hle := le_total 0 (N - recoverBounded N_low P₀ R₀)
  · rw [abs_of_nonneg hnonneg]; exact Int.le_of_dvd (by omega) hdvd
  · rw [abs_of_nonpos hle]; exact Int.le_of_dvd (by omega) hdvd.neg_right

end HaltingInvariance

/-! ### Unsigned and Signed 32-Bit Overflow Bounds -/

section OverflowBounds

/-- Sharp prime upper bound `⌊(2^32 - 1) / S_col⌋ + 1` preventing 32-bit unsigned integer overflow
during modular row-by-column multiplication with non-negative column sum at most `S_col`. -/
def unsignedPrimeBound (S_col : ℕ) : ℕ :=
  (2 ^ 32 - 1) / S_col + 1

lemma unsignedPrimeBound_def (S_col : ℕ) :
    unsignedPrimeBound S_col = (2 ^ 32 - 1) / S_col + 1 := rfl

/-- Equivalence `(p - 1) * S_col ≤ 2^32 - 1 ↔ p ≤ unsignedPrimeBound S_col` when `0 < S_col`. -/
theorem mul_col_sum_le_u32_max_iff {S_col p : ℕ} (hS : 0 < S_col) :
    (p - 1) * S_col ≤ 2 ^ 32 - 1 ↔ p ≤ unsignedPrimeBound S_col := by
  rw [unsignedPrimeBound, ← Nat.le_div_iff_mul_le hS]
  exact Nat.sub_le_iff_le_add

/-- Unsigned 32-bit non-overflow guarantee: for `p ≤ unsignedPrimeBound S_col`, any dot product
between modular state entries `w j ≤ p - 1` and a non-negative column `t` with `∑ j, t j ≤ S_col`
satisfies `∑ j, w j * t j ≤ 2^32 - 1`. -/
theorem unsigned_dot_le_u32_max {ι : Type*} [Fintype ι] {S_col p : ℕ}
    {w t : ι → ℕ} (hp : p ≤ unsignedPrimeBound S_col)
    (hw : ∀ j : ι, w j ≤ p - 1) (ht : ∑ j : ι, t j ≤ S_col) :
    ∑ j : ι, w j * t j ≤ 2 ^ 32 - 1 := by
  have hle_div : p - 1 ≤ (2 ^ 32 - 1) / S_col := Nat.sub_le_iff_le_add.mpr hp
  calc
    ∑ j : ι, w j * t j
      ≤ ∑ j : ι, (p - 1) * t j := Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right (t j) (hw j)
    _ = (p - 1) * ∑ j : ι, t j := (Finset.mul_sum _ _ _).symm
    _ ≤ (p - 1) * S_col := Nat.mul_le_mul_left _ ht
    _ ≤ ((2 ^ 32 - 1) / S_col) * S_col := Nat.mul_le_mul_right S_col hle_div
    _ ≤ 2 ^ 32 - 1 := Nat.div_mul_le_self _ _

/-- Sharpness of `unsignedPrimeBound`: for `0 < S_col` and any column `t` achieving
`∑ j, t j = S_col`, increasing `p` by `1` to `unsignedPrimeBound S_col + 1` with constant row
`w ≡ p - 1` overflows `2^32 - 1`. -/
theorem unsigned_dot_gt_u32_max_of_eq_succ {ι : Type*} [Fintype ι] {S_col : ℕ}
    (hS : 0 < S_col) {t : ι → ℕ} (ht : ∑ j : ι, t j = S_col) :
    let p := unsignedPrimeBound S_col + 1
    let w : ι → ℕ := fun _ ↦ p - 1
    (∀ j : ι, w j ≤ p - 1) ∧ 2 ^ 32 - 1 < ∑ j : ι, w j * t j := by
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  simp only [← Finset.mul_sum, ht, Nat.add_sub_cancel, unsignedPrimeBound]
  linarith [Nat.lt_mul_div_succ (2 ^ 32 - 1) hS]

/-- Benchmark prime-bound calculation for `S_col = 3`: `(2^32 - 1) / 3 = 1431655765` and
`unsignedPrimeBound 3 = 1431655766`. -/
theorem unsignedPrimeBound_three :
    (2 ^ 32 - 1) / 3 = 1431655765 ∧ unsignedPrimeBound 3 = 1431655766 := by
  norm_num [unsignedPrimeBound]

/-- Positive part `max x 0` of a signed integer tile weight. -/
def posPart (x : ℤ) : ℤ := max x 0

lemma posPart_def (x : ℤ) : posPart x = max x 0 := rfl

/-- Negative part `min x 0` of a signed integer tile weight. -/
def negPart (x : ℤ) : ℤ := min x 0

lemma negPart_def (x : ℤ) : negPart x = min x 0 := rfl

@[simp]
lemma posPart_nonneg (x : ℤ) : 0 ≤ posPart x := le_max_right x 0

@[simp]
lemma negPart_nonpos (x : ℤ) : negPart x ≤ 0 := min_le_right x 0

@[simp, grind =]
lemma posPart_add_negPart (x : ℤ) : posPart x + negPart x = x := by
  simp only [posPart, negPart]; omega

/-- Concrete `[-1, -2]` two-column signed overflow witness: on the `2 × 2` signed matrix `T` with
positive-part column sums `(1, 0)` and negative-part column sums `(-1, -2)`, taking `max` over
negative-part column sums yields `-1` and prime cap `2^31`, yet `p = 2^31 - 1` with modular row
`w = ![0, p - 1]` produces column-1 dot product `-2^32 + 4 < -2^31`. -/
theorem erratum_two_two_col_overflow :
    let T : Fin 2 → Fin 2 → ℤ := fun j c ↦
      if c = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 0 else -2)
    let p : ℕ := 2 ^ 31 - 1
    let w : Fin 2 → ℤ := fun j ↦ if j = 0 then 0 else (p : ℤ) - 1
    let sPos := max (∑ j : Fin 2, posPart (T j 0)) (∑ j : Fin 2, posPart (T j 1))
    let sNegPaper := max (∑ j : Fin 2, negPart (T j 0)) (∑ j : Fin 2, negPart (T j 1))
    let pBarPaper := min ((2 ^ 31 - 1) / sPos) (-(2 ^ 31) / sNegPaper) + 1
    sPos = 1 ∧ sNegPaper = -1 ∧ pBarPaper = 2 ^ 31 ∧
      1 ≤ p ∧ (p : ℤ) ≤ pBarPaper ∧
      (∀ j : Fin 2, 0 ≤ w j ∧ w j ≤ (p : ℤ) - 1) ∧
      ∑ j : Fin 2, w j * T j 1 = -(2 ^ 32 : ℤ) + 4 ∧
      ∑ j : Fin 2, w j * T j 1 < -(2 ^ 31 : ℤ) := by
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two, posPart]
  · norm_num [Fin.sum_univ_two, negPart]
  · norm_num [Fin.sum_univ_two, posPart, negPart]
  · norm_num [Fin.sum_univ_two, posPart, negPart]
  · intro j; fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]

/-- Prime-modulus signed overflow witness: taking `max` over negative-part column sums fails to
prevent negative 32-bit signed overflow `< -2^31` even for a prime modulus `p` (`p = 3 ≤ 2^31` on
negative-part column sums `(-1, -(2^30 + 1))`). -/
theorem exists_erratum_two_signed_overflow :
    ∃ (T : Fin 2 → Fin 2 → ℤ) (p : ℕ) (w : Fin 2 → ℤ),
      (∃ j c : Fin 2, T j c < 0) ∧
      let sPos := max (∑ j : Fin 2, posPart (T j 0)) (∑ j : Fin 2, posPart (T j 1))
      let sNegPaper := max (∑ j : Fin 2, negPart (T j 0)) (∑ j : Fin 2, negPart (T j 1))
      let pBarPaper := min ((2 ^ 31 - 1) / sPos) (-(2 ^ 31) / sNegPaper) + 1
      0 < sPos ∧ sNegPaper < 0 ∧ Nat.Prime p ∧ (p : ℤ) ≤ pBarPaper ∧
      (∀ j : Fin 2, 0 ≤ w j ∧ w j ≤ (p : ℤ) - 1) ∧
      ∑ j : Fin 2, w j * T j 1 < -(2 ^ 31 : ℤ) := by
  let T : Fin 2 → Fin 2 → ℤ := fun j c ↦
    if c = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 0 else -(2 ^ 30 + 1))
  let p : ℕ := 3
  let w : Fin 2 → ℤ := fun j ↦ if j = 0 then 0 else 2
  refine ⟨T, p, w, ⟨1, 0, by norm_num [T]⟩, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · norm_num [T, Fin.sum_univ_two, posPart]
  · norm_num [T, Fin.sum_univ_two, negPart]
  · norm_num [T, p, Fin.sum_univ_two, posPart, negPart]
  · intro j; fin_cases j <;> norm_num [w, p]
  · norm_num [T, w, Fin.sum_univ_two]

/-- Sharp signed 32-bit prime upper bound: given upper bounds `S_pos` on positive-part column sums
`∑ posPart` and `S_neg_abs` on negative-part column magnitudes `∑ (- negPart)`,
`signedPrimeBound S_pos S_neg_abs` equals `min ((2^31 - 1) / S_pos) (2^31 / S_neg_abs) + 1` when
both bounds are positive, handling zero edge cases without division by zero. -/
def signedPrimeBound (S_pos S_neg_abs : ℕ) : ℕ :=
  if S_pos = 0 then
    if S_neg_abs = 0 then 2 ^ 31 else 2 ^ 31 / S_neg_abs + 1
  else if S_neg_abs = 0 then
    (2 ^ 31 - 1) / S_pos + 1
  else
    min ((2 ^ 31 - 1) / S_pos) (2 ^ 31 / S_neg_abs) + 1

lemma signedPrimeBound_def (S_pos S_neg_abs : ℕ) :
    signedPrimeBound S_pos S_neg_abs =
      if S_pos = 0 then
        if S_neg_abs = 0 then 2 ^ 31 else 2 ^ 31 / S_neg_abs + 1
      else if S_neg_abs = 0 then
        (2 ^ 31 - 1) / S_pos + 1
      else
        min ((2 ^ 31 - 1) / S_pos) (2 ^ 31 / S_neg_abs) + 1 := rfl

@[simp, grind =]
theorem signedPrimeBound_of_pos {S_pos S_neg_abs : ℕ}
    (hpos : 0 < S_pos) (hneg : 0 < S_neg_abs) :
    signedPrimeBound S_pos S_neg_abs =
      min ((2 ^ 31 - 1) / S_pos) (2 ^ 31 / S_neg_abs) + 1 := by
  simp [signedPrimeBound, hpos.ne', hneg.ne']

/-- Signed 32-bit non-overflow guarantee: for `1 ≤ p ≤ signedPrimeBound S_pos S_neg_abs` and
modular state entries `0 ≤ w j ≤ p - 1`, every signed column `t : ι → ℤ` with
`∑ j, posPart (t j) ≤ S_pos` and `∑ j, (- negPart (t j)) ≤ S_neg_abs` has dot product
`∑ j, w j * t j` inside `[-2^31, 2^31 - 1]`. -/
theorem signed_dot_mem_i32 {ι : Type*} [Fintype ι] {S_pos S_neg_abs p : ℕ}
    (hp1 : 1 ≤ p) (hp : p ≤ signedPrimeBound S_pos S_neg_abs)
    {w t : ι → ℤ} (hw : ∀ j : ι, 0 ≤ w j ∧ w j ≤ (p : ℤ) - 1)
    (hpos : ∑ j : ι, posPart (t j) ≤ S_pos)
    (hneg : ∑ j : ι, -negPart (t j) ≤ S_neg_abs) :
    -(2 ^ 31 : ℤ) ≤ ∑ j : ι, w j * t j ∧ ∑ j : ι, w j * t j ≤ 2 ^ 31 - 1 := by
  have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
  have hsplit : ∑ j : ι, w j * t j =
      (∑ j : ι, w j * posPart (t j)) - ∑ j : ι, w j * (-negPart (t j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := posPart_add_negPart (t j); linear_combination w j * h.symm
  have hA_nonneg : 0 ≤ ∑ j : ι, w j * posPart (t j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).1 (posPart_nonneg (t j))
  have hB_nonneg : 0 ≤ ∑ j : ι, w j * (-negPart (t j)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).1 (neg_nonneg.mpr (negPart_nonpos (t j)))
  have hsum_le (f : ι → ℤ) (S : ℕ) (hf : ∀ j, 0 ≤ f j) (hS : ∑ j, f j ≤ S) :
      ∑ j, w j * f j ≤ ((p : ℤ) - 1) * S :=
    ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hw j).2 (hf j)).trans_eq
      (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hS hp_nonneg)
  have hA_le := hsum_le (fun j ↦ posPart (t j)) S_pos (fun j ↦ posPart_nonneg (t j)) hpos
  have hB_le := hsum_le (fun j ↦ -negPart (t j)) S_neg_abs
    (fun j ↦ neg_nonneg.mpr (negPart_nonpos (t j))) hneg
  have hcast_le {S B : ℕ} (hdiv : (p - 1) * S ≤ B) : ((p : ℤ) - 1) * S ≤ B := by
    have hcast : (((p - 1) * S : ℕ) : ℤ) ≤ B := Int.ofNat_le.mpr hdiv
    rwa [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one] at hcast
  have hu31 {S : ℕ} (h : (p - 1) * S ≤ 2 ^ 31 - 1) : ((p : ℤ) - 1) * S ≤ 2 ^ 31 - 1 := by
    linarith [hcast_le h, show ((2 ^ 31 - 1 : ℕ) : ℤ) = 2 ^ 31 - 1 by norm_num]
  have hu31_neg {S : ℕ} (h : (p - 1) * S ≤ 2 ^ 31) : ((p : ℤ) - 1) * S ≤ 2 ^ 31 := by
    linarith [hcast_le h, show ((2 ^ 31 : ℕ) : ℤ) = 2 ^ 31 by norm_num]
  have hbounds : ((p : ℤ) - 1) * S_pos ≤ 2 ^ 31 - 1 ∧ ((p : ℤ) - 1) * S_neg_abs ≤ 2 ^ 31 := by
    rw [signedPrimeBound] at hp; split_ifs at hp with h0pos h0neg h0neg'
    · subst h0pos; subst h0neg; norm_num
    · subst h0pos
      exact ⟨by norm_num, hu31_neg ((Nat.mul_le_mul_right S_neg_abs
        (Nat.sub_le_iff_le_add.mpr hp)).trans (Nat.div_mul_le_self _ _))⟩
    · subst h0neg'
      exact ⟨hu31 ((Nat.mul_le_mul_right S_pos
        (Nat.sub_le_iff_le_add.mpr hp)).trans (Nat.div_mul_le_self _ _)), by norm_num⟩
    · have hp_min := Nat.sub_le_iff_le_add.mpr hp
      exact ⟨hu31 ((Nat.mul_le_mul_right S_pos (hp_min.trans (min_le_left _ _))).trans
          (Nat.div_mul_le_self _ _)),
        hu31_neg ((Nat.mul_le_mul_right S_neg_abs (hp_min.trans (min_le_right _ _))).trans
          (Nat.div_mul_le_self _ _))⟩
  rw [hsplit]; omega

end OverflowBounds

end Papers.arxiv_2503_17698
