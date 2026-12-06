module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Ekaterina A. Vassilieva, "A
   permutation based approach to the $q$-deformation of the Dynkin Operator", arXiv:2504.09709,
   https://arxiv.org/abs/2504.09709v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09709.DescentBasis
public import Mathlib.Data.List.Intervals
public import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Data.Fin.Basic

/-!
# V-Permutations, the Dynkin Operator, and its $q$-Deformation

This module formalizes V-permutations, permutations with empty peak sets, the classical Dynkin
operator `\mathbf{V}_n`, its `q`-deformation `\mathbf{V}_n^{(q)}`, the prefix-cycle product
expansion, and the `\mathbf{D}`-basis expansion `\mathbf{V}_n^{(q)} = \sum_{k=1}^n (-q)^{k-1}
\mathbf{D}_{[k-1]}` from Grinberg and Vassilieva (`arXiv:2504.09709`, Sections 1.3 and 2.1),
proving all results under standard Lean axioms.

## Main declarations

- **V-permutations and empty peak sets**: `IsVPerm`, `isVPerm_iff`, `instDecidablePredIsVPerm`,
  `prefixSet`, `mem_prefixSet_iff`, `card_prefixSet`, `isVPerm_valley_iff_permDescentSet_eq`,
  `isVPerm_iff_exists_permDescentSet`, `IsVPerm.valley_apply_eq_zero`, `IsVPerm.inv_zero_eq`,
  `IsEmptyPeakSet`, `isEmptyPeakSet_iff`, `instDecidablePredIsEmptyPeakSet`,
  `isVPerm_iff_isEmptyPeakSet`, `isEmptyPeakSet_one_zero_n_and_not_isVPerm`.
- **Dynkin operator and $q$-deformation**: `dynkinQ`, `dynkinOp`, `dynkinQ_def`, `dynkinOp_def`,
  `dynkinQ_zero_n`, `dynkinOp_zero_n`, `dynkinQ_one`, `dynkinOp_one`, `dynkinQ_zero_param`,
  `dynkinQ_neg_one`, `dynkinQ_zero_param_zero_n_ne_one`,
  `dynkinQ_neg_one_zero_n_ne_emptyPeakSet_sum`.
- **Cycle product formulas**: `prefixCycle`, `prefixCycle_apply_zero`, `prefixCycle_apply_succ`,
  `prefixCycle_apply_ge`, `dynkinQ_eq_prod_cycle`, `dynkinOp_eq_prod_cycle`,
  `dynkinQ_zero_n_ne_prod_cycle`, `dynkinQ_sec13_nonvacuous`.
- **Descent-basis expansion**: `dynkinPiece`, `dynkinPiece_def`, `dynkinQ_eq_sum_basisD`,
  `dynkinQ_eq_sum_dynkinPiece`, `dynkinQ_mem_span_basisD`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709`):
- Section 1.3 (lines 235–312, `eq.Vn=cycs`, `equation.vnq`): `IsVPerm`, `IsEmptyPeakSet`,
  `isVPerm_iff_isEmptyPeakSet`, `dynkinQ`, `dynkinOp`, `dynkinQ_zero_param`, `dynkinQ_neg_one`,
  `prefixCycle`, `dynkinQ_eq_prod_cycle`, `dynkinOp_eq_prod_cycle`, together with `n = 0`
  counterexamples and `0 < n` non-vacuity witness.
- Section 2.1 (lines 337–371, `proposition.vnqd`, `equation.vnqd`): `dynkinPiece`,
  `dynkinQ_eq_sum_basisD`, `dynkinQ_eq_sum_dynkinPiece`, `dynkinQ_mem_span_basisD`.

## Formalization Notes

Under the paper's standing convention `\NN := \mathbb{N} = \{0, 1, 2, \dots\}` (lines 44, 159,
291), Section 1.3 omits explicit `0 < n` guards in:
1. Eq. `(eq.Vn=cycs)` (line 258) and its `q`-deformation at line 298: at `n = 0`, the empty cycle
   product equals `1 ∈ ℚ S_0`, whereas `dynkinQ ℚ 0 q = 0` (`dynkinQ_zero_n_ne_prod_cycle`).
2. The `q = 0` and `q = -1` specializations at lines 310–311: at `n = 0`, `dynkinQ ℚ 0 0 = 0 ≠ 1`
   (`dynkinQ_zero_param_zero_n_ne_one`), the unique element `1 ∈ S_0` has an empty peak set yet
   is not a V-permutation (`isEmptyPeakSet_one_zero_n_and_not_isVPerm`), and `dynkinQ ℚ 0 (-1) = 0`
   differs from the sum `1` of empty-peak-set permutations in `S_0`
   (`dynkinQ_neg_one_zero_n_ne_emptyPeakSet_sum`).
All repaired statements require `hn : 0 < n` (`dynkinQ_sec13_nonvacuous`).
-/

public section

namespace Papers.arxiv_2504_09709

open Finset

/-! ### 1. V-Permutations, Prefix Descent Sets, and Empty Peak Sets -/

section VPermutations

/-- A permutation `w : Equiv.Perm (Fin n)` is a V-permutation if there exists a valley
`k : Fin n` such that `w` strictly decreases on `[0, k]` and strictly increases on
`[k, n - 1]`. -/
@[nolint defsWithUnderscore]
def IsVPerm {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∃ k : Fin n,
    (∀ i j : Fin n, i < j → j ≤ k → w j < w i) ∧ (∀ i j : Fin n, k ≤ i → i < j → w i < w j)

/-- Definitional characterization of `IsVPerm`. -/
theorem isVPerm_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsVPerm w ↔ ∃ k : Fin n,
      (∀ i j : Fin n, i < j → j ≤ k → w j < w i) ∧ (∀ i j : Fin n, k ≤ i → i < j → w i < w j) :=
  Iff.rfl

/-- Decidability of `IsVPerm` on `Equiv.Perm (Fin n)`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsVPerm {n : ℕ} : DecidablePred (IsVPerm (n := n)) := fun w ↦
  decidable_of_iff (∃ k : Fin n,
    (∀ i j : Fin n, i < j → j ≤ k → w j < w i) ∧ (∀ i j : Fin n, k ≤ i → i < j → w i < w j))
    (isVPerm_iff w).symm

/-- The initial prefix `{0, ..., k - 1}` inside `Fin (n - 1)`, corresponding to `[k]` inside
`[n - 1]`. -/
@[nolint defsWithUnderscore]
def prefixSet (n k : ℕ) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun j : Fin (n - 1) ↦ j.1 < k

/-- Membership characterization of `prefixSet n k`. -/
@[simp]
theorem mem_prefixSet_iff {n k : ℕ} {j : Fin (n - 1)} : j ∈ prefixSet n k ↔ j.1 < k := by
  rw [prefixSet]; simp

/-- Empty prefix set `prefixSet n 0 = ∅`. -/
@[simp]
theorem prefixSet_zero (n : ℕ) : prefixSet n 0 = ∅ := by ext j; simp

/-- Cardinality of `prefixSet n k` is `min k (n - 1)`. -/
theorem card_prefixSet (n k : ℕ) : (prefixSet n k).card = min k (n - 1) := by
  rw [prefixSet, Fin.card_filter_val_lt, min_comm]

private theorem rel_of_adj {n : ℕ} {R : Fin n → Fin n → Prop} [IsTrans (Fin n) R]
    (a b : ℕ) (hb : b < n) (hab : a < b)
    (hstep : ∀ i : ℕ, (hi : i + 1 < n) → a ≤ i → i < b → R ⟨i, by omega⟩ ⟨i + 1, hi⟩) :
    R ⟨a, by omega⟩ ⟨b, hb⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a hb le_rfl (Nat.lt_succ_self a)
  | succ d ih =>
      exact IsTrans.trans _ _ _
        (ih (by omega) (by omega) fun i hi hai hib ↦ hstep i hi hai (by omega))
        (hstep (a + d + 1) hb (by omega) (by omega))

/-- A permutation `w : Equiv.Perm (Fin n)` has a V-valley at `k : Fin n` if and only if its
descent set equals `prefixSet n k.1`. -/
theorem isVPerm_valley_iff_permDescentSet_eq {n : ℕ} (w : Equiv.Perm (Fin n)) (k : Fin n) :
    ((∀ i j : Fin n, i < j → j ≤ k → w j < w i) ∧
      (∀ i j : Fin n, k ≤ i → i < j → w i < w j)) ↔ permDescentSet w = prefixSet n k.1 := by
  constructor
  · rintro ⟨hdec, hinc⟩; ext j; rw [mem_permDescentSet_iff, mem_prefixSet_iff]
    refine ⟨fun hd ↦ by_contra fun hge ↦ not_lt_of_gt (hinc ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩
      (Fin.le_def.mpr (not_lt.mp hge)) (Fin.lt_def.mpr (Nat.lt_succ_self j.1))) hd,
      fun hjk ↦ hdec ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩
        (Fin.lt_def.mpr (Nat.lt_succ_self j.1)) (Fin.le_def.mpr hjk)⟩
  · intro hdes; refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
    · refine rel_of_adj (R := fun x y ↦ w y < w x) i.1 j.1 j.isLt (Fin.lt_def.mp hij)
        fun m hm _ hmj ↦ ?_
      have hm_mem : (⟨m, by omega⟩ : Fin (n - 1)) ∈ permDescentSet w := by
        rw [hdes, mem_prefixSet_iff]; exact lt_of_lt_of_le hmj (Fin.le_def.mp hjk)
      exact mem_permDescentSet_iff.mp hm_mem
    · refine rel_of_adj (R := fun x y ↦ w x < w y) i.1 j.1 j.isLt (Fin.lt_def.mp hij)
        fun m hm him _ ↦ ?_
      have hm_nmem : (⟨m, by omega⟩ : Fin (n - 1)) ∉ permDescentSet w := by
        rw [hdes, mem_prefixSet_iff, not_lt]; exact le_trans (Fin.le_def.mp hki) him
      rw [mem_permDescentSet_iff, not_lt] at hm_nmem
      exact lt_of_le_of_ne hm_nmem
        (w.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self m))))

/-- A permutation `w : Equiv.Perm (Fin n)` is a V-permutation if and only if its descent set is
an initial prefix `prefixSet n k.1` for some `k : Fin n`. -/
theorem isVPerm_iff_exists_permDescentSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsVPerm w ↔ ∃ k : Fin n, permDescentSet w = prefixSet n k.1 := by
  rw [isVPerm_iff]; exact exists_congr fun k ↦ isVPerm_valley_iff_permDescentSet_eq w k

/-- At the valley `k` of a V-permutation `w`, necessarily `w k = 0`. -/
theorem IsVPerm.valley_apply_eq_zero {n : ℕ} {w : Equiv.Perm (Fin n)} {k : Fin n}
    (hdec : ∀ i j : Fin n, i < j → j ≤ k → w j < w i)
    (hinc : ∀ i j : Fin n, k ≤ i → i < j → w i < w j) :
    w k = ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ := by
  have hmin : ∀ x : Fin n, w k ≤ w x := fun x ↦ by
    rcases lt_trichotomy x k with hlt | rfl | hgt
    · exact (hdec x k hlt le_rfl).le
    · exact le_rfl
    · exact (hinc k x le_rfl hgt).le
  have h0 := hmin (w⁻¹ ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩)
  rw [show w (w⁻¹ ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩) =
      ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ by simp] at h0
  exact Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp h0))

/-- For `0 < n`, the descent set of a V-permutation `w` is `prefixSet n (w⁻¹ 0).1`. -/
theorem IsVPerm.inv_zero_eq {n : ℕ} (hn : 0 < n) {w : Equiv.Perm (Fin n)} (hw : IsVPerm w) :
    permDescentSet w = prefixSet n (w⁻¹ ⟨0, hn⟩).1 := by
  obtain ⟨k, hdec, hinc⟩ := (isVPerm_iff w).mp hw
  rw [← Equiv.Perm.eq_inv_iff_eq.mpr (IsVPerm.valley_apply_eq_zero hdec hinc)]
  exact (isVPerm_valley_iff_permDescentSet_eq w k).mp ⟨hdec, hinc⟩

/-- A permutation `w : Equiv.Perm (Fin n)` has descent set `prefixSet n m.1` (for `0 < n`) if and
only if `w` is a V-permutation and `w⁻¹ ⟨0, hn⟩ = m`. -/
theorem permDescentSet_eq_prefixSet_iff {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n))
    (m : Fin n) :
    permDescentSet w = prefixSet n m.1 ↔ IsVPerm w ∧ w⁻¹ ⟨0, hn⟩ = m := by
  refine ⟨fun hdes ↦ ?_, fun ⟨hw, hm⟩ ↦ hm ▸ hw.inv_zero_eq hn⟩
  obtain ⟨hdec, hinc⟩ := (isVPerm_valley_iff_permDescentSet_eq w m).mpr hdes
  exact ⟨(isVPerm_iff w).mpr ⟨m, hdec, hinc⟩,
    (Equiv.Perm.eq_inv_iff_eq.mpr (IsVPerm.valley_apply_eq_zero hdec hinc)).symm⟩

/-- A permutation `w : Equiv.Perm (Fin n)` has an empty peak set if no interior index
`1 ≤ j < n - 1` satisfies `w (j - 1) < w j` and `w (j + 1) < w j`. -/
@[nolint defsWithUnderscore]
def IsEmptyPeakSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i.1 + 1 = j.1 → j.1 + 1 = k.1 → ¬ (w i < w j ∧ w k < w j)

/-- Definitional characterization of `IsEmptyPeakSet`. -/
theorem isEmptyPeakSet_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsEmptyPeakSet w ↔
      ∀ i j k : Fin n, i.1 + 1 = j.1 → j.1 + 1 = k.1 → ¬ (w i < w j ∧ w k < w j) :=
  Iff.rfl

/-- Index-based characterization of `IsEmptyPeakSet` matching `1 ≤ j < n - 1`. -/
theorem isEmptyPeakSet_iff_nat {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsEmptyPeakSet w ↔ ∀ j : ℕ, 1 ≤ j → (hj : j < n - 1) →
      ¬ (w ⟨j - 1, by omega⟩ < w ⟨j, by omega⟩ ∧ w ⟨j + 1, by omega⟩ < w ⟨j, by omega⟩) := by
  refine ⟨fun h j h1 hj ↦ h ⟨j - 1, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩
    (by dsimp; omega) rfl, fun h i j k hij hjk ↦ ?_⟩
  have hklt := k.isLt
  have h' := h j.1 (by omega) (by omega)
  rwa [show (⟨j.1 - 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega),
    show (⟨j.1, by omega⟩ : Fin n) = j from Fin.ext rfl,
    show (⟨j.1 + 1, by omega⟩ : Fin n) = k from Fin.ext (by dsimp; omega)] at h'

/-- Decidability of `IsEmptyPeakSet` on `Equiv.Perm (Fin n)`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsEmptyPeakSet {n : ℕ} : DecidablePred (IsEmptyPeakSet (n := n)) :=
  fun w ↦ decidable_of_iff
    (∀ i j k : Fin n, i.1 + 1 = j.1 → j.1 + 1 = k.1 → ¬ (w i < w j ∧ w k < w j))
    (isEmptyPeakSet_iff w).symm

private theorem emptyPeak_dec_step {n : ℕ} {w : Equiv.Perm (Fin n)} (hpeak : IsEmptyPeakSet w)
    {v : Fin n} (hv0 : (w v).1 = 0) : ∀ d m : ℕ, (hm : m + 1 ≤ v.1) → v.1 - (m + 1) = d →
      w ⟨m + 1, lt_of_le_of_lt hm v.isLt⟩ <
        w ⟨m, lt_of_le_of_lt (Nat.le_of_succ_le hm) v.isLt⟩ := by
  have hvlt := v.isLt; intro d; induction d with
  | zero =>
      intro m hm hd; have hv : v.1 = m + 1 := by omega
      have hne : (⟨m, lt_of_le_of_lt (Nat.le_of_succ_le hm) hvlt⟩ : Fin n) ≠ v :=
        Fin.ne_of_lt (Fin.lt_def.mpr (by simp [hv]))
      rw [show (⟨m + 1, lt_of_le_of_lt hm hvlt⟩ : Fin n) = v from Fin.ext (by simp [hv]),
        Fin.lt_def, hv0]
      exact Nat.pos_of_ne_zero fun hz ↦ hne (w.injective (Fin.ext (hz.trans hv0.symm)))
  | succ d ih =>
      intro m hm hd
      have hnot : ¬ w ⟨m, lt_of_le_of_lt (Nat.le_of_succ_le hm) hvlt⟩ <
          w ⟨m + 1, lt_of_le_of_lt hm hvlt⟩ := fun hlt ↦
        hpeak ⟨m, _⟩ ⟨m + 1, _⟩ ⟨m + 2, _⟩ rfl rfl ⟨hlt, ih (m + 1) (by omega) (by omega)⟩
      exact lt_of_le_of_ne (not_lt.mp hnot)
        (w.injective.ne (Fin.ne_of_gt (Fin.lt_def.mpr (Nat.lt_succ_self m))))

private theorem emptyPeak_inc_step {n : ℕ} {w : Equiv.Perm (Fin n)} (hpeak : IsEmptyPeakSet w)
    {v : Fin n} (hv0 : (w v).1 = 0) : ∀ d m : ℕ, v.1 ≤ m → (hm : m + 1 < n) → m - v.1 = d →
      w ⟨m, Nat.lt_of_succ_lt hm⟩ < w ⟨m + 1, hm⟩ := by
  intro d; induction d with
  | zero =>
      intro m hvm hm hd; have hv : v.1 = m := by omega
      have hne : (⟨m + 1, hm⟩ : Fin n) ≠ v := Fin.ne_of_gt (Fin.lt_def.mpr (by simp [hv]))
      rw [show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) = v from Fin.ext (by simp [hv]),
        Fin.lt_def, hv0]
      exact Nat.pos_of_ne_zero fun hz ↦ hne (w.injective (Fin.ext (hz.trans hv0.symm)))
  | succ d ih =>
      intro m hvm hm hd
      have hprev : w ⟨m - 1, by omega⟩ < w ⟨m, Nat.lt_of_succ_lt hm⟩ := by
        have h := ih (m - 1) (by omega) (by omega) (by omega)
        rwa [show (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, Nat.lt_of_succ_lt hm⟩ from
          Fin.ext (by simp; omega)] at h
      have hnot : ¬ w ⟨m + 1, hm⟩ < w ⟨m, Nat.lt_of_succ_lt hm⟩ := fun hlt ↦
        hpeak ⟨m - 1, _⟩ ⟨m, _⟩ ⟨m + 1, hm⟩ (by simp; omega) rfl ⟨hprev, hlt⟩
      exact lt_of_le_of_ne (not_lt.mp hnot)
        (w.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self m))))

/-- For `0 < n`, a permutation is a V-permutation if and only if its peak set is empty. -/
theorem isVPerm_iff_isEmptyPeakSet {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n)) :
    IsVPerm w ↔ IsEmptyPeakSet w := by
  constructor
  · intro hw i j k hij hjk ⟨hlt1, hlt2⟩
    obtain ⟨v, hdec, hinc⟩ := (isVPerm_iff w).mp hw
    rcases le_or_gt j v with hjv | hvj
    · exact not_lt_of_gt (hdec i j (Fin.lt_def.mpr (by omega)) hjv) hlt1
    · exact not_lt_of_gt (hinc j k hvj.le (Fin.lt_def.mpr (by omega))) hlt2
  · intro hpeak; let v : Fin n := w⁻¹ ⟨0, hn⟩; have hv0 : (w v).1 = 0 := by simp [v]
    refine (isVPerm_iff w).mpr ⟨v, fun i j hij hjv ↦ ?_, fun i j hvi hij ↦ ?_⟩
    · exact rel_of_adj (R := fun x y ↦ w y < w x) i.1 j.1 j.isLt (Fin.lt_def.mp hij)
        fun m hm _ hmj ↦
          emptyPeak_dec_step hpeak hv0 (v.1 - (m + 1)) m (le_trans hmj (Fin.le_def.mp hjv)) rfl
    · exact rel_of_adj (R := fun x y ↦ w x < w y) i.1 j.1 j.isLt (Fin.lt_def.mp hij)
        fun m hm him _ ↦
          emptyPeak_inc_step hpeak hv0 (m - v.1) m (le_trans (Fin.le_def.mp hvi) him) hm rfl

end VPermutations

/-! ### 2. The Dynkin Operator $\mathbf{V}_n$ and its $q$-Deformation $\mathbf{V}_n^{(q)}$ -/

section DynkinDefinition

/-- The `q`-deformed Dynkin operator `\mathbf{V}_n^{(q)} \in k S_n`, equal to `0` when `n = 0`
and `\sum_{w \in S_n \text{ V-perm}} (-q)^{w^{-1}(0)} w` for `n = m + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def dynkinQ (k : Type*) [CommRing k] :
    (n : ℕ) → k → MonoidAlgebra k (Equiv.Perm (Fin n))
  | 0, _ => 0
  | m + 1, q =>
      ∑ w : Equiv.Perm (Fin (m + 1)) with IsVPerm w, MonoidAlgebra.single w ((-q) ^ (w⁻¹ 0).1)

/-- The classical Dynkin operator `\mathbf{V}_n = \mathbf{V}_n^{(1)} \in k S_n`. -/
@[nolint defsWithUnderscore]
noncomputable def dynkinOp (k : Type*) [CommRing k] (n : ℕ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  dynkinQ k n 1

/-- Definitional expansion of `dynkinQ` on `Fin (m + 1)`. -/
theorem dynkinQ_def (k : Type*) [CommRing k] (m : ℕ) (q : k) :
    dynkinQ k (m + 1) q =
      ∑ w : Equiv.Perm (Fin (m + 1)) with IsVPerm w, MonoidAlgebra.single w ((-q) ^ (w⁻¹ 0).1) := by
  rw [dynkinQ]

/-- Expansion of `dynkinQ` for any `0 < n`. -/
theorem dynkinQ_eq_sum {k : Type*} [CommRing k] {n : ℕ} (hn : 0 < n) (q : k) :
    dynkinQ k n q =
      ∑ w : Equiv.Perm (Fin n) with IsVPerm w,
        MonoidAlgebra.single w ((-q) ^ (w⁻¹ ⟨0, hn⟩).1) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m => exact dynkinQ_def k m q

/-- Definitional characterization of `dynkinOp`. -/
theorem dynkinOp_def (k : Type*) [CommRing k] (n : ℕ) : dynkinOp k n = dynkinQ k n 1 := by
  rw [dynkinOp]

/-- Vanishing of `dynkinQ` on `S_0`. -/
@[simp]
theorem dynkinQ_zero_n (k : Type*) [CommRing k] (q : k) : dynkinQ k 0 q = 0 := by rw [dynkinQ]

/-- Vanishing of `dynkinOp` on `S_0`. -/
@[simp]
theorem dynkinOp_zero_n (k : Type*) [CommRing k] : dynkinOp k 0 = 0 := by
  rw [dynkinOp_def, dynkinQ_zero_n]

/-- On `S_1`, `\mathbf{V}_1^{(q)} = 1`. -/
@[simp]
theorem dynkinQ_one (k : Type*) [CommRing k] (q : k) : dynkinQ k 1 q = 1 := by
  rw [dynkinQ_def]
  have h1 : IsVPerm (1 : Equiv.Perm (Fin 1)) :=
    (isVPerm_iff_exists_permDescentSet 1).mpr ⟨0, by simp⟩
  have hfilt : (Finset.univ.filter fun w : Equiv.Perm (Fin 1) ↦ IsVPerm w) = {1} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim w 1, fun hw ↦ hw ▸ h1⟩
  rw [hfilt, Finset.sum_singleton, inv_one]; simp [MonoidAlgebra.one_def]

/-- On `S_1`, `\mathbf{V}_1 = 1`. -/
@[simp]
theorem dynkinOp_one (k : Type*) [CommRing k] : dynkinOp k 1 = 1 := by
  rw [dynkinOp_def, dynkinQ_one]

/-- Specialization at `q = 0`: for `0 < n`, `\mathbf{V}_n^{(0)} = 1`. -/
theorem dynkinQ_zero_param {k : Type*} [CommRing k] {n : ℕ} (hn : 0 < n) :
    dynkinQ k n 0 = 1 := by
  rw [dynkinQ_eq_sum hn]
  have h1 : IsVPerm (1 : Equiv.Perm (Fin n)) :=
    (isVPerm_iff_exists_permDescentSet 1).mpr ⟨⟨0, hn⟩, by simp⟩
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [MonoidAlgebra.one_def]
  · intro w hw hne; rw [Finset.mem_filter] at hw
    have hwinv : (w⁻¹ ⟨0, hn⟩).1 ≠ 0 := fun h0 ↦ hne (permDescentSet_eq_empty_iff.mp
      (by rw [hw.2.inv_zero_eq hn, show w⁻¹ ⟨0, hn⟩ = ⟨0, hn⟩ from Fin.ext h0]; simp))
    rw [neg_zero, zero_pow hwinv, MonoidAlgebra.single_zero]
  · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) hmem

/-- Specialization at `q = -1`: for `0 < n`, `\mathbf{V}_n^{(-1)}` is the sum of all
permutations in `S_n` with empty peak set. -/
theorem dynkinQ_neg_one {k : Type*} [CommRing k] {n : ℕ} (hn : 0 < n) :
    dynkinQ k n (-1) =
      ∑ w : Equiv.Perm (Fin n) with IsEmptyPeakSet w, MonoidAlgebra.single w 1 := by
  rw [dynkinQ_eq_sum hn]
  rw [show (Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦ IsVPerm w) =
      Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦ IsEmptyPeakSet w from by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isVPerm_iff_isEmptyPeakSet hn]]
  exact Finset.sum_congr rfl fun w _ ↦ by simp

end DynkinDefinition

/-! ### 3. Prefix Cycles and the Cycle Product Formula -/

section CycleProduct

private def prefixCycleFunVal (n i x : ℕ) : ℕ :=
  if i ≤ n then if x < i then if x = 0 then i - 1 else x - 1 else x else x

private def prefixCycleInvVal (n i x : ℕ) : ℕ :=
  if i ≤ n then if x < i then if x + 1 = i then 0 else x + 1 else x else x

private theorem prefixCycleFunVal_lt {n i x : ℕ} (hx : x < n) : prefixCycleFunVal n i x < n := by
  dsimp [prefixCycleFunVal]; split_ifs <;> omega

private theorem prefixCycleInvVal_lt {n i x : ℕ} (hx : x < n) : prefixCycleInvVal n i x < n := by
  dsimp [prefixCycleInvVal]; split_ifs <;> omega

private theorem prefixCycleInvVal_fun {n i x : ℕ} :
    prefixCycleInvVal n i (prefixCycleFunVal n i x) = x := by
  dsimp [prefixCycleFunVal, prefixCycleInvVal]; split_ifs <;> omega

private theorem prefixCycleFunVal_inv {n i x : ℕ} :
    prefixCycleFunVal n i (prefixCycleInvVal n i x) = x := by
  by_cases hi : i ≤ n <;> by_cases hx : x < i
  · by_cases h1 : x + 1 = i
    · simp [prefixCycleFunVal, prefixCycleInvVal, hi, hx, h1, show 0 < i by omega]; omega
    · simp [prefixCycleFunVal, prefixCycleInvVal, hi, hx, h1, show x + 1 < i by omega]
  · simp [prefixCycleFunVal, prefixCycleInvVal, hi, hx]
  · simp [prefixCycleFunVal, prefixCycleInvVal, hi]
  · simp [prefixCycleFunVal, prefixCycleInvVal, hi]

/-- The descending prefix cycle `\mathrm{cyc}_{i, i-1, \dots, 1}` in `Equiv.Perm (Fin n)`,
mapping `0 ↦ i - 1`, `j ↦ j - 1` for `0 < j < i`, and fixing `j ≥ i` when `i ≤ n` (and equal to
`1` when `n < i` or `i ≤ 1`). -/
@[nolint defsWithUnderscore]
def prefixCycle (n i : ℕ) : Equiv.Perm (Fin n) where
  toFun j := ⟨prefixCycleFunVal n i j.1, prefixCycleFunVal_lt j.isLt⟩
  invFun j := ⟨prefixCycleInvVal n i j.1, prefixCycleInvVal_lt j.isLt⟩
  left_inv _ := Fin.ext prefixCycleInvVal_fun
  right_inv _ := Fin.ext prefixCycleFunVal_inv

/-- Evaluation of `prefixCycle n i` at `0 : Fin n` when `0 < i ≤ n`. -/
@[simp]
theorem prefixCycle_apply_zero {n i : ℕ} [NeZero n] (hi0 : 0 < i) (hin : i ≤ n) :
    prefixCycle n i 0 = ⟨i - 1, by omega⟩ := Fin.ext <| by
  change prefixCycleFunVal n i (0 : Fin n).1 = i - 1; simp [prefixCycleFunVal, hin, hi0]

/-- Evaluation of `prefixCycle n i` at `⟨j + 1, _⟩` when `j + 1 < i ≤ n`. -/
@[simp]
theorem prefixCycle_apply_succ {n i j : ℕ} (hji : j + 1 < i) (hin : i ≤ n) :
    prefixCycle n i ⟨j + 1, lt_of_lt_of_le hji hin⟩ = ⟨j, by omega⟩ := Fin.ext <| by
  change prefixCycleFunVal n i (j + 1) = j; simp [prefixCycleFunVal, hin, hji]

/-- `prefixCycle n i` fixes every `j ≥ i`. -/
@[simp]
theorem prefixCycle_apply_ge {n i : ℕ} {j : Fin n} (hj : i ≤ j.1) : prefixCycle n i j = j :=
  Fin.ext <| by
    change prefixCycleFunVal n i j.1 = j.1; dsimp [prefixCycleFunVal]; split_ifs <;> omega

/-- Evaluation of `prefixCycle n i` at `0 < j.1 < i`. -/
theorem prefixCycle_apply_pos {n i : ℕ} {j : Fin n} (hj0 : 0 < j.1) (hji : j.1 < i)
    (hin : i ≤ n) : prefixCycle n i j = ⟨j.1 - 1, by omega⟩ := Fin.ext <| by
  change prefixCycleFunVal n i j.1 = j.1 - 1; dsimp [prefixCycleFunVal]; split_ifs <;> omega

/-- `prefixCycle n i` is the identity when `i ≤ 1`. -/
@[simp]
theorem prefixCycle_of_le_one {n i : ℕ} (hi : i ≤ 1) : prefixCycle n i = 1 :=
  Equiv.Perm.ext fun j ↦ Fin.ext <| by
    change prefixCycleFunVal n i j.1 = j.1; dsimp [prefixCycleFunVal]; split_ifs <;> omega

/-- `prefixCycle n i` is the identity when `n < i`. -/
@[simp]
theorem prefixCycle_of_gt {n i : ℕ} (hi : n < i) : prefixCycle n i = 1 :=
  Equiv.Perm.ext fun j ↦ Fin.ext <| by
    change prefixCycleFunVal n i j.1 = j.1; dsimp [prefixCycleFunVal]; split_ifs <;> omega

/-- `prefixCycle n n` coincides with `(finRotate n).symm`. -/
theorem prefixCycle_self (n : ℕ) : prefixCycle n n = (finRotate n).symm := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
      ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨x, rfl⟩
      · simp
      · rw [Fin.finRotate_symm_succ, Fin.succ_mk]
        exact congrArg Fin.val (prefixCycle_apply_succ (Nat.succ_lt_succ x.isLt) le_rfl)

private def castSuccPermHom (m : ℕ) : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 1)) where
  toFun u :=
    { toFun := fun j ↦ if hj : j.1 < m then (u ⟨j.1, hj⟩).castSucc else Fin.last m
      invFun := fun j ↦ if hj : j.1 < m then (u.symm ⟨j.1, hj⟩).castSucc else Fin.last m
      left_inv := fun j ↦ by
        have hjlt := j.isLt; by_cases hj : j.1 < m
        · simp [hj]
        · have h : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega); subst h; simp
      right_inv := fun j ↦ by
        have hjlt := j.isLt; by_cases hj : j.1 < m
        · simp [hj]
        · have h : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega); subst h; simp }
  map_one' := by
    ext j; have hjlt := j.isLt; by_cases hj : j.1 < m
    · simp [hj]
    · have h : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega); subst h; simp
  map_mul' u v := by
    ext j; have hjlt := j.isLt; by_cases hj : j.1 < m
    · simp [Equiv.Perm.mul_apply, hj]
    · have h : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      subst h; simp [Equiv.Perm.mul_apply]

private theorem castSuccPermHom_apply_castSucc {m : ℕ} (u : Equiv.Perm (Fin m)) (j : Fin m) :
    castSuccPermHom m u j.castSucc = (u j).castSucc := by
  change (if hj : j.castSucc.1 < m then (u ⟨j.castSucc.1, hj⟩).castSucc else Fin.last m) = _
  simp [j.isLt]

private theorem castSuccPermHom_apply_last {m : ℕ} (u : Equiv.Perm (Fin m)) :
    castSuccPermHom m u (Fin.last m) = Fin.last m := by
  change (if hj : (Fin.last m).1 < m then _ else Fin.last m) = _; simp

private theorem castSuccPermHom_injective {m : ℕ} : Function.Injective (castSuccPermHom m) := by
  intro u v huv; ext j
  simpa [castSuccPermHom_apply_castSucc] using
    congrArg (fun f : Equiv.Perm (Fin (m + 1)) ↦ (f j.castSucc).1) huv

private theorem castSuccPermHom_prefixCycle {m i : ℕ} (hi : i ≤ m) :
    castSuccPermHom m (prefixCycle m i) = prefixCycle (m + 1) i := by
  ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨a, rfl⟩ | rfl
  · rw [castSuccPermHom_apply_castSucc]
    change prefixCycleFunVal m i a.1 = prefixCycleFunVal (m + 1) i a.1
    dsimp [prefixCycleFunVal]; split_ifs <;> omega
  · rw [castSuccPermHom_apply_last, prefixCycle_apply_ge (by simp [Fin.val_last]; omega)]

private theorem isVPerm_castSuccPerm_iff {m : ℕ} (u : Equiv.Perm (Fin (m + 1))) :
    IsVPerm (castSuccPermHom (m + 1) u) ↔ IsVPerm u := by
  constructor
  · intro hw; obtain ⟨v, hdec, hinc⟩ := (isVPerm_iff (castSuccPermHom (m + 1) u)).mp hw
    have hv0 := IsVPerm.valley_apply_eq_zero hdec hinc
    have hv_ne : v ≠ Fin.last (m + 1) := fun hl ↦ Fin.last_ne_zero (Nat.succ_ne_zero m)
      (Fin.ext (congrArg Fin.val (by rwa [hl, castSuccPermHom_apply_last] at hv0)))
    obtain ⟨v', rfl⟩ := Fin.exists_castSucc_eq.mpr hv_ne
    refine (isVPerm_iff u).mpr ⟨v', fun i j hij hjv ↦ ?_, fun i j hvi hij ↦ ?_⟩
    · simpa [castSuccPermHom_apply_castSucc] using hdec i.castSucc j.castSucc hij hjv
    · simpa [castSuccPermHom_apply_castSucc] using hinc i.castSucc j.castSucc hvi hij
  · intro hu; obtain ⟨v, hdec, hinc⟩ := (isVPerm_iff u).mp hu
    refine (isVPerm_iff (castSuccPermHom (m + 1) u)).mpr ⟨v.castSucc, fun i j hij hjv ↦ ?_,
      fun i j hvi hij ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_of_lt (lt_of_lt_of_le hij
        (le_trans hjv (Fin.le_of_lt (Fin.castSucc_lt_last v)))))
      obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.mpr
        (Fin.ne_of_lt (lt_of_le_of_lt hjv (Fin.castSucc_lt_last v)))
      simpa [castSuccPermHom_apply_castSucc] using hdec a b hij hjv
    · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_of_lt (lt_of_lt_of_le hij j.le_last))
      rcases Fin.eq_castSucc_or_eq_last j with ⟨b, rfl⟩ | rfl
      · simpa [castSuccPermHom_apply_castSucc] using hinc a b hvi hij
      · rw [castSuccPermHom_apply_castSucc, castSuccPermHom_apply_last]
        exact Fin.castSucc_lt_last (u a)

private theorem isVPerm_castSuccPerm_mul_rotate_iff {m : ℕ} (u : Equiv.Perm (Fin (m + 1))) :
    IsVPerm (castSuccPermHom (m + 1) u * prefixCycle (m + 2) (m + 2)) ↔ IsVPerm u := by
  set c := prefixCycle (m + 2) (m + 2)
  have hc0 : c 0 = Fin.last (m + 1) := by
    rw [prefixCycle_apply_zero (Nat.zero_lt_succ _) le_rfl]; rfl
  have happ0 : (castSuccPermHom (m + 1) u * c) 0 = Fin.last (m + 1) := by
    rw [Equiv.Perm.mul_apply, hc0, castSuccPermHom_apply_last]
  have happsucc : ∀ x : Fin (m + 1),
      (castSuccPermHom (m + 1) u * c) x.succ = (u x).castSucc := fun x ↦ by
    rw [Equiv.Perm.mul_apply, show c x.succ = x.castSucc from by
      rw [Fin.succ_mk, prefixCycle_apply_succ (Nat.succ_lt_succ x.isLt) le_rfl]; rfl,
      castSuccPermHom_apply_castSucc]
  constructor
  · intro hw; obtain ⟨v, hdec, hinc⟩ := (isVPerm_iff (castSuccPermHom (m + 1) u * c)).mp hw
    have hv0 := IsVPerm.valley_apply_eq_zero hdec hinc
    have hv_ne : v ≠ 0 := fun hz ↦ Fin.last_ne_zero (Nat.succ_ne_zero m)
      (Fin.ext (congrArg Fin.val (by rwa [hz, happ0] at hv0)))
    rcases Fin.eq_zero_or_eq_succ v with h0 | ⟨v', rfl⟩
    · exact absurd h0 hv_ne
    · refine (isVPerm_iff u).mpr ⟨v', fun i j hij hjv ↦ ?_, fun i j hvi hij ↦ ?_⟩
      · simpa [happsucc] using hdec i.succ j.succ
          (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_le_succ_iff.mpr hjv)
      · simpa [happsucc] using hinc i.succ j.succ
          (Fin.succ_le_succ_iff.mpr hvi) (Fin.succ_lt_succ_iff.mpr hij)
  · intro hu; obtain ⟨v, hdec, hinc⟩ := (isVPerm_iff u).mp hu
    refine (isVPerm_iff (castSuccPermHom (m + 1) u * c)).mpr ⟨v.succ, fun i j hij hjv ↦ ?_,
      fun i j hvi hij ↦ ?_⟩
    · rcases Fin.eq_zero_or_eq_succ j with h0 | ⟨b, rfl⟩
      · exact absurd h0 (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
        · rw [happ0, happsucc]; exact Fin.castSucc_lt_last (u b)
        · rw [happsucc, happsucc]
          exact hdec a b (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_le_succ_iff.mp hjv)
    · rcases Fin.eq_zero_or_eq_succ i with h0 | ⟨a, rfl⟩
      · exact absurd h0 (Fin.ne_of_gt (lt_of_lt_of_le (Fin.succ_pos v) hvi))
      · rcases Fin.eq_zero_or_eq_succ j with h0 | ⟨b, rfl⟩
        · exact absurd h0 (Fin.ne_of_gt (lt_trans (Fin.succ_pos v) (lt_of_le_of_lt hvi hij)))
        · rw [happsucc, happsucc]
          exact hinc a b (Fin.succ_le_succ_iff.mp hvi) (Fin.succ_lt_succ_iff.mp hij)

private theorem isVPerm_apply_eq_last_cases {m : ℕ} {w : Equiv.Perm (Fin (m + 2))}
    (hw : IsVPerm w) : w (Fin.last (m + 1)) = Fin.last (m + 1) ∨ w 0 = Fin.last (m + 1) := by
  obtain ⟨v, hdec, hinc⟩ := (isVPerm_iff w).mp hw
  let x := w⁻¹ (Fin.last (m + 1)); have hx : w x = Fin.last (m + 1) := by simp [x]
  by_contra hneither; push Not at hneither
  rcases le_or_gt x v with hxv | hvx
  · have hlt := hdec 0 x (Fin.pos_of_ne_zero fun h0 ↦ hneither.2 (h0 ▸ hx)) hxv
    rw [hx] at hlt; exact not_lt_of_ge (Fin.le_last (w 0)) hlt
  · have hlt := hinc x (Fin.last (m + 1)) hvx.le
      (Fin.lt_last_iff_ne_last.mpr fun hl ↦ hneither.1 (hl ▸ hx))
    rw [hx] at hlt; exact not_lt_of_ge (Fin.le_last (w (Fin.last (m + 1)))) hlt

private theorem exists_castSuccPerm_of_apply_last {m : ℕ} {w : Equiv.Perm (Fin (m + 2))}
    (hw : w (Fin.last (m + 1)) = Fin.last (m + 1)) :
    ∃ u : Equiv.Perm (Fin (m + 1)), castSuccPermHom (m + 1) u = w := by
  have hne : ∀ j : Fin (m + 1), w j.castSucc ≠ Fin.last (m + 1) := fun j h ↦
    (Fin.castSucc_lt_last j).ne (w.injective (h.trans hw.symm))
  have hne_inv : ∀ j : Fin (m + 1), w⁻¹ j.castSucc ≠ Fin.last (m + 1) := fun j h ↦
    (Fin.castSucc_lt_last j).ne ((show j.castSucc = w (Fin.last (m + 1)) by
      simpa using congrArg w h).trans hw)
  refine ⟨⟨fun j ↦ ⟨(w j.castSucc).1, Fin.val_lt_last (hne j)⟩,
    fun j ↦ ⟨(w⁻¹ j.castSucc).1, Fin.val_lt_last (hne_inv j)⟩,
    fun j ↦ Fin.ext (by simp [Fin.castSucc_mk]),
    fun j ↦ Fin.ext (by simp [Fin.castSucc_mk])⟩, ?_⟩
  ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨a, rfl⟩ | rfl
  · rw [castSuccPermHom_apply_castSucc]; rfl
  · rw [castSuccPermHom_apply_last, hw]

private theorem dynkinQ_succ_eq_prod_cycle (k : Type*) [CommRing k] (m : ℕ) (q : k) :
    dynkinQ k (m + 1) q =
      ((List.Ico 2 (m + 2)).map fun i ↦
        1 - q • MonoidAlgebra.single (prefixCycle (m + 1) i) 1).prod := by
  induction m with
  | zero => rw [dynkinQ_one]; simp [List.Ico.self_empty]
  | succ m ih =>
      have hico : List.Ico 2 (m + 3) = List.Ico 2 (m + 2) ++ [m + 2] :=
        List.Ico.succ_top (by omega)
      let φ := MonoidAlgebra.mapDomainAlgHom k k (castSuccPermHom (m + 1))
      have hφ : ∀ u (r : k),
          φ (MonoidAlgebra.single u r) = MonoidAlgebra.single (castSuccPermHom (m + 1) u) r :=
        fun u r ↦ by simp [φ, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
      have hmap_prod :
          ((List.Ico 2 (m + 2)).map fun i ↦
              1 - q • MonoidAlgebra.single (prefixCycle (m + 2) i) 1).prod =
            φ (((List.Ico 2 (m + 2)).map fun i ↦
              1 - q • MonoidAlgebra.single (prefixCycle (m + 1) i) 1).prod) := by
        rw [map_list_prod, List.map_map]; congr 1
        refine List.map_congr_left fun i hi ↦ ?_
        have hi_le : i ≤ m + 1 := Nat.lt_succ_iff.mp (List.Ico.mem.mp hi).2
        simp only [Function.comp_apply, map_sub, map_one, map_smul, hφ,
          castSuccPermHom_prefixCycle hi_le]
      rw [hico, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        hmap_prod, ← ih, dynkinQ_def k m q, map_sum]
      set c := prefixCycle (m + 2) (m + 2)
      have hc0 : c 0 = Fin.last (m + 1) := by
        rw [prefixCycle_apply_zero (Nat.zero_lt_succ _) le_rfl]; rfl
      have hc_inv_last : c⁻¹ (Fin.last (m + 1)) = 0 := Equiv.Perm.inv_eq_iff_eq.mpr hc0.symm
      have hRHS :
          (∑ u : Equiv.Perm (Fin (m + 1)) with IsVPerm u,
              φ (MonoidAlgebra.single u ((-q) ^ (u⁻¹ 0).1))) *
              (1 - q • MonoidAlgebra.single c 1) =
            (∑ u : Equiv.Perm (Fin (m + 1)) with IsVPerm u,
                MonoidAlgebra.single (castSuccPermHom (m + 1) u) ((-q) ^ (u⁻¹ 0).1)) +
              (∑ u : Equiv.Perm (Fin (m + 1)) with IsVPerm u,
                MonoidAlgebra.single (castSuccPermHom (m + 1) u * c) ((-q) ^ ((u⁻¹ 0).1 + 1))) := by
        rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun u _ ↦ hφ u _
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hφ, Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one, ← neg_smul,
            MonoidAlgebra.smul_single, smul_eq_mul, ← pow_succ']
      rw [hRHS, dynkinQ_def]; symm
      let S := Finset.univ.filter fun w : Equiv.Perm (Fin (m + 2)) ↦ IsVPerm w
      rw [← Finset.sum_filter_add_sum_filter_not S
        (fun w : Equiv.Perm (Fin (m + 2)) ↦ w (Fin.last (m + 1)) = Fin.last (m + 1))
        (fun w ↦ MonoidAlgebra.single w ((-q) ^ (w⁻¹ 0).1))]
      have hinv1 (u : Equiv.Perm (Fin (m + 1))) :
          (castSuccPermHom (m + 1) u)⁻¹ 0 = (u⁻¹ 0).castSucc := by
        rw [← map_inv]; exact castSuccPermHom_apply_castSucc u⁻¹ 0
      congr 1
      · refine Finset.sum_bij (fun u _ ↦ castSuccPermHom (m + 1) u)
          (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isVPerm_castSuccPerm_iff u).mpr (Finset.mem_filter.mp hu).2⟩,
            castSuccPermHom_apply_last u⟩)
          (fun _ _ _ _ h ↦ castSuccPermHom_injective h)
          (fun w hw ↦ by
            rw [Finset.mem_filter, Finset.mem_filter] at hw
            obtain ⟨u, rfl⟩ := exists_castSuccPerm_of_apply_last hw.2
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (isVPerm_castSuccPerm_iff u).mp hw.1.2⟩, rfl⟩)
          (fun u _ ↦ by rw [hinv1]; rfl)
      · refine Finset.sum_bij (fun u _ ↦ castSuccPermHom (m + 1) u * c)
          (fun u hu ↦ by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (isVPerm_castSuccPerm_mul_rotate_iff u).mpr (Finset.mem_filter.mp hu).2⟩,
              fun hlast ↦ ?_⟩
            have h0 : (castSuccPermHom (m + 1) u * c) 0 = Fin.last (m + 1) := by
              rw [Equiv.Perm.mul_apply, hc0, castSuccPermHom_apply_last]
            exact Fin.last_ne_zero (Nat.succ_ne_zero m) (Fin.ext (congrArg Fin.val
              ((castSuccPermHom (m + 1) u * c).injective (h0.trans hlast.symm)).symm)))
          (fun _ _ _ _ h ↦ castSuccPermHom_injective (mul_right_cancel h))
          (fun w hw ↦ by
            rw [Finset.mem_filter, Finset.mem_filter] at hw
            have h0 := (isVPerm_apply_eq_last_cases hw.1.2).resolve_left hw.2
            obtain ⟨u, hu⟩ := exists_castSuccPerm_of_apply_last
              (show (w * c⁻¹) (Fin.last (m + 1)) = Fin.last (m + 1) by
                rw [Equiv.Perm.mul_apply, hc_inv_last, h0])
            have hwu : castSuccPermHom (m + 1) u * c = w := by rw [hu, inv_mul_cancel_right]
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (isVPerm_castSuccPerm_mul_rotate_iff u).mp (hwu ▸ hw.1.2)⟩, hwu⟩)
          (fun u _ ↦ by
            have hinv : (castSuccPermHom (m + 1) u * c)⁻¹ 0 = (u⁻¹ 0).succ := by
              rw [mul_inv_rev, Equiv.Perm.mul_apply, hinv1]
              refine Equiv.Perm.inv_eq_iff_eq.mpr ?_
              rw [Fin.succ_mk, prefixCycle_apply_succ (Nat.succ_lt_succ (u⁻¹ 0).isLt) le_rfl]
              rfl
            rw [hinv, Fin.val_succ])

/-- Product-of-cycles formula for the `q`-deformed Dynkin operator (`0 < n`):
`\mathbf{V}_n^{(q)} = (1 - q\,\mathrm{cyc}_{2,1})(1 - q\,\mathrm{cyc}_{3,2,1})\cdots
(1 - q\,\mathrm{cyc}_{n,n-1,\dots,1})`. -/
theorem dynkinQ_eq_prod_cycle (k : Type*) [CommRing k] {n : ℕ} (hn : 0 < n) (q : k) :
    dynkinQ k n q =
      ((List.Ico 2 (n + 1)).map fun i ↦ 1 - q • MonoidAlgebra.single (prefixCycle n i) 1).prod :=
  match n, hn with
  | m + 1, _ => dynkinQ_succ_eq_prod_cycle k m q

/-- Product-of-cycles formula for the classical Dynkin operator (`0 < n`):
`\mathbf{V}_n = (1 - \mathrm{cyc}_{2,1})(1 - \mathrm{cyc}_{3,2,1})\cdots
(1 - \mathrm{cyc}_{n,n-1,\dots,1})`. -/
theorem dynkinOp_eq_prod_cycle (k : Type*) [CommRing k] {n : ℕ} (hn : 0 < n) :
    dynkinOp k n =
      ((List.Ico 2 (n + 1)).map fun i ↦ 1 - MonoidAlgebra.single (prefixCycle n i) 1).prod := by
  rw [dynkinOp_def, dynkinQ_eq_prod_cycle k hn 1]; simp only [one_smul]

end CycleProduct

/-! ### 4. Decomposition in the Descent Basis `(\mathbf{D}_I)` -/

section DescentExpansion

/-- The piece `\mathbf{V}_{n, m+1} := \mathbf{D}_{[m]}` in `k S_n` (indexed by `m : ℕ`
corresponding to `prefixSet n m`). -/
@[nolint defsWithUnderscore]
noncomputable def dynkinPiece (k : Type*) [CommRing k] (n m : ℕ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  basisD k n (prefixSet n m)

/-- Definitional characterization of `dynkinPiece`. -/
theorem dynkinPiece_def (k : Type*) [CommRing k] (n m : ℕ) :
    dynkinPiece k n m = basisD k n (prefixSet n m) := by
  rw [dynkinPiece]

/-- Proposition 2 (`proposition.vnqd`):
`\mathbf{V}_n^{(q)} = \sum_{m=0}^{n-1} (-q)^m \mathbf{D}_{\{0,\dots,m-1\}}`. -/
theorem dynkinQ_eq_sum_basisD (k : Type*) [CommRing k] (n : ℕ) (q : k) :
    dynkinQ k n q = ∑ m : Fin n, (-q) ^ m.1 • basisD k n (prefixSet n m.1) := by
  cases n with
  | zero => simp
  | succ r =>
      rw [dynkinQ_def]
      let S := Finset.univ.filter fun w : Equiv.Perm (Fin (r + 1)) ↦ IsVPerm w
      rw [← Finset.sum_fiberwise S (fun w : Equiv.Perm (Fin (r + 1)) ↦ w⁻¹ 0)
        (fun w ↦ MonoidAlgebra.single w ((-q) ^ (w⁻¹ 0).1))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [basisD_def, Finset.smul_sum]
      have hfilt : (S.filter fun w ↦ w⁻¹ 0 = m) = Finset.univ.filter fun
          w : Equiv.Perm (Fin (r + 1)) ↦ permDescentSet w = prefixSet (r + 1) m.1 := by
        ext w; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          permDescentSet_eq_prefixSet_iff (Nat.zero_lt_succ r) w m]; rfl
      rw [hfilt]; refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Finset.mem_filter] at hw
      have hinv : w⁻¹ 0 = m :=
        ((permDescentSet_eq_prefixSet_iff (Nat.zero_lt_succ r) w m).mp hw.2).2
      rw [hinv, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Decomposition of `\mathbf{V}_n^{(q)}` in terms of the pieces `dynkinPiece k n m`. -/
theorem dynkinQ_eq_sum_dynkinPiece (k : Type*) [CommRing k] (n : ℕ) (q : k) :
    dynkinQ k n q = ∑ m : Fin n, (-q) ^ m.1 • dynkinPiece k n m.1 := by
  rw [dynkinQ_eq_sum_basisD]; exact Finset.sum_congr rfl fun m _ ↦ by rw [dynkinPiece_def]

/-- The `q`-deformed Dynkin operator `\mathbf{V}_n^{(q)}` lies in the descent algebra
`\Sigma_n = \mathrm{span}_k(\mathbf{D}_I)`. -/
theorem dynkinQ_mem_span_basisD (k : Type*) [CommRing k] (n : ℕ) (q : k) :
    dynkinQ k n q ∈ Submodule.span k (Set.range (basisD k n)) := by
  rw [dynkinQ_eq_sum_basisD]
  exact Submodule.sum_mem _ fun m _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨prefixSet n m.1, rfl⟩)

end DescentExpansion

/-! ### 5. Section 1.3 Counterexamples at $n = 0$ and Non-Vacuity Witness -/

section Sec13Counterexamples

private theorem monoidAlgebra_zero_ne_one_perm_zero :
    (0 : MonoidAlgebra ℚ (Equiv.Perm (Fin 0))) ≠ 1 := by
  intro h
  have hc := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 0)) ↦ x.coeff 1) h
  simp [MonoidAlgebra.one_def] at hc

/-- At `n = 0`, the unique permutation `1 ∈ S_0` vacuously has an empty peak set, yet fails
`IsVPerm` because `Fin 0` contains no valley index `k`. -/
theorem isEmptyPeakSet_one_zero_n_and_not_isVPerm :
    IsEmptyPeakSet (1 : Equiv.Perm (Fin 0)) ∧ ¬ IsVPerm (1 : Equiv.Perm (Fin 0)) :=
  ⟨fun i ↦ Fin.elim0 i, fun ⟨k, _⟩ ↦ Fin.elim0 k⟩

/-- At `n = 0`, the `q = 0` specialization `\mathbf{V}_0^{(0)} = 0 \in \mathbb{Q} S_0` does not
equal the identity `1`, falsifying the literal line-311 statement without `0 < n`. -/
theorem dynkinQ_zero_param_zero_n_ne_one :
    dynkinQ ℚ 0 0 = 0 ∧ dynkinQ ℚ 0 0 ≠ (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 0))) := by
  rw [dynkinQ_zero_n]
  exact ⟨rfl, monoidAlgebra_zero_ne_one_perm_zero⟩

/-- At `n = 0`, `\mathbf{V}_0^{(-1)} = 0`, whereas the sum over permutations in `S_0` with
empty peak set equals `1`, falsifying the literal line-311 specialization without `0 < n`. -/
theorem dynkinQ_neg_one_zero_n_ne_emptyPeakSet_sum :
    dynkinQ ℚ 0 (-1) = 0 ∧
      (∑ w : Equiv.Perm (Fin 0) with IsEmptyPeakSet w, MonoidAlgebra.single w (1 : ℚ)) = 1 ∧
      dynkinQ ℚ 0 (-1) ≠
        ∑ w : Equiv.Perm (Fin 0) with IsEmptyPeakSet w, MonoidAlgebra.single w (1 : ℚ) := by
  have h1 : IsEmptyPeakSet (1 : Equiv.Perm (Fin 0)) := fun i ↦ Fin.elim0 i
  have hfilt : (Finset.univ.filter fun w : Equiv.Perm (Fin 0) ↦ IsEmptyPeakSet w) = {1} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim w 1, fun hw ↦ hw ▸ h1⟩
  have hsum :
      (∑ w : Equiv.Perm (Fin 0) with IsEmptyPeakSet w, MonoidAlgebra.single w (1 : ℚ)) = 1 := by
    rw [hfilt, Finset.sum_singleton, MonoidAlgebra.one_def]
  rw [dynkinQ_zero_n, hsum]
  exact ⟨rfl, rfl, monoidAlgebra_zero_ne_one_perm_zero⟩

/-- At `n = 0`, the cycle product `\prod_{i=2}^0 (1 - q\,\mathrm{cyc}_{i,\dots,1})` is empty and
therefore equals `1 \ne 0 = \mathbf{V}_0^{(q)}`, falsifying `(eq.Vn=cycs)` and line 298 without
`0 < n`. -/
theorem dynkinQ_zero_n_ne_prod_cycle (q : ℚ) :
    ((List.Ico 2 (0 + 1)).map fun i ↦ 1 - q • MonoidAlgebra.single (prefixCycle 0 i) 1).prod =
        (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 0))) ∧
      dynkinQ ℚ 0 q ≠
        ((List.Ico 2 (0 + 1)).map fun i ↦
          1 - q • MonoidAlgebra.single (prefixCycle 0 i) 1).prod := by
  have hico : List.Ico 2 (0 + 1) = [] := by decide
  rw [dynkinQ_zero_n, hico, List.map_nil, List.prod_nil]
  exact ⟨rfl, monoidAlgebra_zero_ne_one_perm_zero⟩

/-- Non-vacuity witness for the repaired Section 1.3 statements under `0 < n` (`n = 1, 2`
over `ℚ`): all four repaired formulas (`isVPerm_iff_isEmptyPeakSet`, `dynkinQ_zero_param`,
`dynkinQ_neg_one`, `dynkinQ_eq_prod_cycle`, and `dynkinOp_eq_prod_cycle`) hold cleanly. -/
theorem dynkinQ_sec13_nonvacuous :
    (0 < (1 : ℕ) ∧
      (IsVPerm (1 : Equiv.Perm (Fin 1)) ↔ IsEmptyPeakSet (1 : Equiv.Perm (Fin 1))) ∧
      dynkinQ ℚ 1 0 = 1 ∧
      dynkinQ ℚ 1 (-1) =
        ∑ w : Equiv.Perm (Fin 1) with IsEmptyPeakSet w, MonoidAlgebra.single w (1 : ℚ) ∧
      ∀ q : ℚ, dynkinQ ℚ 1 q =
        ((List.Ico 2 (1 + 1)).map fun i ↦
          1 - q • MonoidAlgebra.single (prefixCycle 1 i) 1).prod) ∧
    (0 < (2 : ℕ) ∧
      dynkinQ ℚ 2 (-1) =
        ∑ w : Equiv.Perm (Fin 2) with IsEmptyPeakSet w, MonoidAlgebra.single w (1 : ℚ) ∧
      dynkinOp ℚ 2 =
        ((List.Ico 2 (2 + 1)).map fun i ↦
          1 - MonoidAlgebra.single (prefixCycle 2 i) 1).prod) :=
  ⟨⟨Nat.one_pos, isVPerm_iff_isEmptyPeakSet Nat.one_pos 1, dynkinQ_zero_param Nat.one_pos,
      dynkinQ_neg_one Nat.one_pos, fun q ↦ dynkinQ_eq_prod_cycle ℚ Nat.one_pos q⟩,
    ⟨by decide, dynkinQ_neg_one (by decide), dynkinOp_eq_prod_cycle ℚ (by decide)⟩⟩

end Sec13Counterexamples

end Papers.arxiv_2504_09709
