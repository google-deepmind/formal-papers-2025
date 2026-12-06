module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Domains, Index Counters, and Partial Sums for Multiple Polylogarithms

Foundational definitions and properties for multiple polylogarithms (`arXiv:2511.00889v1`).

## Main declarations

- `subProd`, `deltaInd`, `qIndex`: sub-products $z_{[i+1, j+1]}$, $\delta(z)$, and $q(\mathbf{z})$.
- `domainU`, `domainUz`, `domainVz`: open convex domains $U_r \subseteq U_r(\mathbf{z}) \subseteq
  V_r(\mathbf{z}) \subseteq \mathbb{C}^r$.
- `qInd`, `indexSetI`, `countQ`, `prefixCountQ`, `sumA`: $q_{[i+1, j+1]}$, $I_{j+1}(\mathbf{z})$,
  $Q_{[i+1, j+1]}(\mathbf{z})$, $Q_{j+1}(\mathbf{z})$, and $A_{[i+1, j+1]}$.
- `polydisc`, `closedPolydisc`: open and closed polydiscs in $\mathbb{C}^r$.
- `mplTupleSet`, `mplTailTupleSet`, `mplTerm`, `mplDerivTerm`, `mplPartialSum`, `mplTailSum`,
  `mplSeries`, `mplDerivPartialSum`, `mplDerivSeries`, `mplTupleSetSuccEquiv`: sums, tails,
  differentiability.
- `mem_domainVz_one_neg_one`, `notMem_domainUz_one_neg_one`,
  `domainUz_ssubset_domainVz_one_neg_one`, `domainUz_neg_one_one_eq_domainVz`,
  `domainUz_neg_one_neg_one_eq_domainVz`: concrete depth-$2$ witnesses.

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Section 1 (lines 121–254): `subProd`, `qIndex`, `domainU`, `domainUz`, `indexSetI`,
  `prefixCountQ`, `domainVz`, `mplSeries`, `mplDerivSeries`, inclusion/equality results, and
  depth-$2$ witnesses.
- Section 3 (lines 462–490, 630–635): `deltaInd`, `polydisc`, `closedPolydisc`, `mplTupleSet`,
  `mplTailTupleSet`, `mplTerm`, `mplPartialSum`, `mplTailSum`, `mplPartialSum_eq_zero_of_le`,
  `mplPartialSum_sub_eq_mplTailSum`.
- Section 4 (lines 832–875): `qInd`, `countQ`, `sumA`, `mplDerivTerm`, `mplDerivPartialSum`,
  `mplTupleSetSuccEquiv`, `mplPartialSum_succ`, `mplDerivPartialSum_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_00889

/-! ### Contiguous Sub-Products -/

/-- Contiguous sub-product $\prod_{k=i}^j z_k$ in $0$-based indexing ($z_{[i+1, j+1]}$). -/
def subProd {r : ℕ} (z : Fin r → ℂ) (i j : ℕ) : ℂ :=
  ∏ k : Fin r, if i ≤ k.1 ∧ k.1 ≤ j then z k else 1
theorem subProd_def {r : ℕ} (z : Fin r → ℂ) (i j : ℕ) :
    subProd z i j = ∏ k : Fin r, if i ≤ k.1 ∧ k.1 ≤ j then z k else 1 := rfl
@[simp, grind =] theorem subProd_of_lt {r : ℕ} (z : Fin r → ℂ) {i j : ℕ} (h : j < i) :
    subProd z i j = 1 := Finset.prod_eq_one fun _ _ ↦ ite_eq_right (by omega)
@[simp, grind =] theorem subProd_self {r : ℕ} (z : Fin r → ℂ) {i : ℕ} (hi : i < r) :
    subProd z i i = z ⟨i, hi⟩ := by
  rw [subProd_def, Finset.prod_eq_single ⟨i, hi⟩]
  · simp
  · exact fun k _ hk ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hk (Fin.ext (le_antisymm h2 h1))
  · simp

/-- Splitting a contiguous `subProd` at an interior index `m`. -/
theorem subProd_split {r : ℕ} (z : Fin r → ℂ) {i m j : ℕ} (him : i ≤ m + 1) (hmj : m ≤ j) :
    subProd z i j = subProd z i m * subProd z (m + 1) j := by
  simp only [subProd_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; split_ifs <;> first | (simp; done) | (exfalso; omega)

/-- Extending the right endpoint of `subProd` by one step multiplies by `z ⟨j + 1, hj⟩`. -/
theorem subProd_succ_right {r : ℕ} (z : Fin r → ℂ) {i j : ℕ} (hi : i ≤ j + 1) (hj : j + 1 < r) :
    subProd z i (j + 1) = subProd z i j * z ⟨j + 1, hj⟩ := by
  rw [subProd_split z hi (Nat.le_succ j), subProd_self z hj]

/-- Full prefix `subProd z 0 (r - 1)` equals the product over all coordinates `Fin r`. -/
theorem subProd_zero_eq_prod {r : ℕ} (z : Fin r → ℂ) :
    subProd z 0 (r - 1) = ∏ k : Fin r, z k :=
  Finset.prod_congr rfl fun k _ ↦ ite_eq_left ⟨Nat.zero_le _, Nat.le_sub_one_of_lt k.2⟩

/-- If every coordinate satisfies `‖z k‖ ≤ 1`, every sub-product satisfies `‖subProd z i j‖ ≤ 1`. -/
theorem norm_subProd_le_one {r : ℕ} {z : Fin r → ℂ} (hz : ∀ k, ‖z k‖ ≤ 1) (i j : ℕ) :
    ‖subProd z i j‖ ≤ 1 := by
  rw [subProd_def, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by split_ifs <;> simp [hz k]

@[simp, grind =] theorem subProd_tail {r : ℕ} (z : Fin (r + 1) → ℂ) (i j : ℕ) :
    subProd (Fin.tail z) i j = subProd z (i + 1) (j + 1) := by
  rw [subProd_def, subProd_def, Fin.prod_univ_succ]; simp [Fin.tail]

@[simp, grind =] theorem subProd_merge_head {r : ℕ} (z : Fin (r + 2) → ℂ) (j : ℕ) :
    subProd (Fin.cons (z 0 * z 1) (Fin.tail (Fin.tail z))) 0 j = subProd z 0 (j + 1) := by
  rw [subProd_def, subProd_def, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_one, zero_le, true_and,
    Fin.val_succ, Nat.add_le_add_iff_right, Fin.tail, ↓reduceIte, Fin.succ_zero_eq_one]
  rw [ite_eq_left (Nat.succ_le_succ (Nat.zero_le j)), ← mul_assoc]

/-! ### Jump Indicator `deltaInd` and First Non-Unit Prefix Index `qIndex` -/

/-- Indicator $\delta(z) \in \{0, 1\}$, equal to $0$ if $z = 1$ and $1$ otherwise. -/
noncomputable def deltaInd (z : ℂ) : ℕ := if z = 1 then 0 else 1
theorem deltaInd_def (z : ℂ) : deltaInd z = if z = 1 then 0 else 1 := rfl
@[simp, grind =] theorem deltaInd_one : deltaInd 1 = 0 := ite_eq_left rfl
@[simp, grind =] theorem deltaInd_of_ne_one {z : ℂ} (hz : z ≠ 1) : deltaInd z = 1 :=
  ite_eq_right hz
/-- Upper bound `deltaInd z ≤ 1`. -/
theorem deltaInd_le_one (z : ℂ) : deltaInd z ≤ 1 := by rw [deltaInd_def]; split_ifs <;> omega

/-- Smallest index $1 \le q \le r$ with $z_{[1, q]} \neq 1$, or $r + 1$ if none exists. -/
noncomputable def qIndex {r : ℕ} (z : Fin r → ℂ) : ℕ :=
  (insert (r + 1) ((Finset.Icc 1 r).filter fun q ↦ subProd z 0 (q - 1) ≠ 1)).min'
    (Finset.insert_nonempty _ _)
theorem qIndex_def {r : ℕ} (z : Fin r → ℂ) :
    qIndex z = (insert (r + 1) ((Finset.Icc 1 r).filter
      fun q ↦ subProd z 0 (q - 1) ≠ 1)).min' (Finset.insert_nonempty _ _) := rfl

/-- Lower bound `1 ≤ qIndex z`. -/
theorem one_le_qIndex {r : ℕ} (z : Fin r → ℂ) : 1 ≤ qIndex z :=
  Finset.le_min' _ _ _ fun _ hq ↦ (Finset.mem_insert.mp hq).elim (fun h ↦ by omega)
    fun hq' ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1

/-- Upper bound `qIndex z ≤ r + 1`. -/
theorem qIndex_le_succ {r : ℕ} (z : Fin r → ℂ) : qIndex z ≤ r + 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

@[simp, grind =] theorem qIndex_zero (z : Fin 0 → ℂ) : qIndex z = 1 := by
  have := one_le_qIndex z; have := qIndex_le_succ z; omega

/-- Every prefix strictly before `qIndex z` has product `1`. -/
theorem subProd_lt_qIndex {r : ℕ} (z : Fin r → ℂ) {i : ℕ} (hi : i + 1 < qIndex z) :
    subProd z 0 i = 1 := by
  have hle : i + 1 ≤ r := by have := qIndex_le_succ z; omega
  have hmem : i + 1 ∉
      insert (r + 1) ((Finset.Icc 1 r).filter fun q ↦ subProd z 0 (q - 1) ≠ 1) := fun hm ↦ by
    have := Finset.min'_le _ _ hm; rw [← qIndex_def] at this; omega
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, not_or, not_and,
    Classical.not_not] at hmem
  exact hmem.2 ⟨by omega, hle⟩

/-- When `qIndex z ≤ r`, the prefix product at `qIndex z` is not equal to `1`. -/
theorem subProd_qIndex_ne_one {r : ℕ} {z : Fin r → ℂ} (hq : qIndex z ≤ r) :
    subProd z 0 (qIndex z - 1) ≠ 1 := by
  rcases Finset.mem_insert.mp (Finset.min'_mem _ (Finset.insert_nonempty (r + 1)
    ((Finset.Icc 1 r).filter fun q ↦ subProd z 0 (q - 1) ≠ 1))) with h | h
  · rw [← qIndex_def] at h; omega
  · exact (Finset.mem_filter.mp h).2

/-- `qIndex z = r + 1` holds if and only if `z i = 1` for every coordinate `i`. -/
theorem qIndex_eq_succ_iff {r : ℕ} (z : Fin r → ℂ) : qIndex z = r + 1 ↔ ∀ i : Fin r, z i = 1 := by
  constructor
  · intro hq ⟨i, hi⟩
    have hcur := subProd_lt_qIndex z (i := i) (by omega)
    cases i with
    | zero => simpa [subProd_self z hi] using hcur
    | succ k =>
      have hprev := subProd_lt_qIndex z (i := k) (by omega)
      rw [subProd_succ_right z (Nat.zero_le _) hi, hprev, one_mul] at hcur; exact hcur
  · intro hz; by_contra hne
    have hle : qIndex z ≤ r := by have := qIndex_le_succ z; omega
    exact subProd_qIndex_ne_one hle
      (Finset.prod_eq_one fun k _ ↦ by split_ifs <;> [exact hz k; rfl])

/-- For `0 < r`, `qIndex z = 1` holds if and only if `z ⟨0, hr⟩ ≠ 1`. -/
theorem qIndex_eq_one_iff {r : ℕ} (hr : 0 < r) (z : Fin r → ℂ) : qIndex z = 1 ↔ z ⟨0, hr⟩ ≠ 1 := by
  constructor
  · intro hq; have hne := subProd_qIndex_ne_one (z := z) (by omega)
    rwa [hq, Nat.sub_self, subProd_self z hr] at hne
  · intro hz
    have hle : qIndex z ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hr⟩, by simpa [subProd_self z hr]⟩))
    have hge := one_le_qIndex z; omega

/-! ### Domains `U_r`, `U_r(z)`, Index Counters, and `V_r(z)` -/

/-- Absolute convergence domain
$U_r = \{s \in \mathbb{C}^r : \forall i,\, \Re(s_1 + \cdots + s_i) > i\}$. -/
def domainU (r : ℕ) : Set (Fin r → ℂ) :=
  {s | ∀ m : Fin r, (m.1 + 1 : ℝ) < ∑ k ∈ Finset.Iic m, (s k).re}
theorem domainU_def (r : ℕ) :
    domainU r = {s | ∀ m : Fin r, (m.1 + 1 : ℝ) < ∑ k ∈ Finset.Iic m, (s k).re} := rfl
@[simp, grind =] theorem mem_domainU_iff {r : ℕ} {s : Fin r → ℂ} :
    s ∈ domainU r ↔ ∀ m : Fin r, (m.1 + 1 : ℝ) < ∑ k ∈ Finset.Iic m, (s k).re := Iff.rfl

/-- Translation-formula open domain $U_r(\mathbf{z}) \subseteq \mathbb{C}^r$. -/
noncomputable def domainUz {r : ℕ} (z : Fin r → ℂ) : Set (Fin r → ℂ) :=
  {s | ∀ m : Fin r,
    (if m.1 + 1 < qIndex z then (m.1 + 1 : ℝ) else (m.1 : ℝ)) < ∑ k ∈ Finset.Iic m, (s k).re}
theorem domainUz_def {r : ℕ} (z : Fin r → ℂ) : domainUz z = {s | ∀ m : Fin r,
    (if m.1 + 1 < qIndex z then (m.1 + 1 : ℝ) else (m.1 : ℝ)) < ∑ k ∈ Finset.Iic m, (s k).re} :=
  rfl
@[simp, grind =] theorem mem_domainUz_iff {r : ℕ} {z s : Fin r → ℂ} : s ∈ domainUz z ↔
    ∀ m : Fin r, (if m.1 + 1 < qIndex z then (m.1 + 1 : ℝ) else (m.1 : ℝ)) <
      ∑ k ∈ Finset.Iic m, (s k).re := Iff.rfl

/-- Indicator $q_{[i+1, j+1]}(\mathbf{z}) \in \{0, 1\}$, equal to $1$ iff $i \le j < r$ and
$z_{[i+1, j+1]} = 1$. -/
noncomputable def qInd {r : ℕ} (z : Fin r → ℂ) (i j : ℕ) : ℕ :=
  if i ≤ j ∧ j < r ∧ subProd z i j = 1 then 1 else 0
theorem qInd_def {r : ℕ} (z : Fin r → ℂ) (i j : ℕ) :
    qInd z i j = if i ≤ j ∧ j < r ∧ subProd z i j = 1 then 1 else 0 := rfl
@[simp, grind =] theorem qInd_of_cond {r : ℕ} {z : Fin r → ℂ} {i j : ℕ}
    (h : i ≤ j ∧ j < r ∧ subProd z i j = 1) : qInd z i j = 1 := ite_eq_left h
@[simp, grind =] theorem qInd_of_not_cond {r : ℕ} {z : Fin r → ℂ} {i j : ℕ}
    (h : ¬(i ≤ j ∧ j < r ∧ subProd z i j = 1)) : qInd z i j = 0 := ite_eq_right h
/-- Upper bound `qInd z i j ≤ 1`. -/
theorem qInd_le_one {r : ℕ} (z : Fin r → ℂ) (i j : ℕ) : qInd z i j ≤ 1 := by
  rw [qInd_def]; split_ifs <;> omega
@[simp, grind =] theorem qInd_tail {r : ℕ} (z : Fin (r + 1) → ℂ) (i j : ℕ) :
    qInd (Fin.tail z) i j = qInd z (i + 1) (j + 1) := by
  simp only [qInd_def, subProd_tail, Nat.add_le_add_iff_right, Nat.add_lt_add_iff_right]

/-- Index set $I_{j+1}(\mathbf{z}) = \{i \le j : j < r \text{ and } z_{[i+1, j+1]} = 1\}$. -/
noncomputable def indexSetI {r : ℕ} (z : Fin r → ℂ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc 0 j).filter fun i ↦ j < r ∧ subProd z i j = 1
theorem indexSetI_def {r : ℕ} (z : Fin r → ℂ) (j : ℕ) :
    indexSetI z j = (Finset.Icc 0 j).filter fun i ↦ j < r ∧ subProd z i j = 1 := rfl
@[simp, grind =] theorem mem_indexSetI_iff {r : ℕ} {z : Fin r → ℂ} {i j : ℕ} :
    i ∈ indexSetI z j ↔ i ≤ j ∧ j < r ∧ subProd z i j = 1 := by simp [indexSetI_def]

/-- Counter $Q_{[i+1, j+1]}(\mathbf{z}) = \sum_{k=i}^j q_{[k+1, j+1]}(\mathbf{z})$, vanishing for
$j < i$. -/
noncomputable def countQ {r : ℕ} (z : Fin r → ℂ) (i j : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc i j, qInd z k j
theorem countQ_def {r : ℕ} (z : Fin r → ℂ) (i j : ℕ) :
    countQ z i j = ∑ k ∈ Finset.Icc i j, qInd z k j := rfl
@[simp, grind =] theorem countQ_of_lt {r : ℕ} (z : Fin r → ℂ) {i j : ℕ} (h : j < i) :
    countQ z i j = 0 := by rw [countQ_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
@[simp, grind =] theorem countQ_tail {r : ℕ} (z : Fin (r + 1) → ℂ) (i j : ℕ) :
    countQ (Fin.tail z) i j = countQ z (i + 1) (j + 1) := by
  rw [countQ_def, countQ_def]
  refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ?_) (fun k _ ↦ qInd_tail z k j)
  · simp only [Finset.mem_Icc] at hk ⊢; omega
  · simp only [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Splitting off the leftmost index of `countQ z i j` when `i ≤ j`. -/
theorem countQ_succ_left {r : ℕ} (z : Fin r → ℂ) {i j : ℕ} (hij : i ≤ j) :
    countQ z i j = qInd z i j + countQ z (i + 1) j := by
  rw [countQ_def, countQ_def, ← Finset.insert_Icc_add_one_left_eq_Icc hij,
    Finset.sum_insert (by simp)]

/-- Prefix counter $Q_{j+1}(\mathbf{z}) = Q_{[1, j+1]}(\mathbf{z}) = |I_{j+1}(\mathbf{z})|$. -/
noncomputable def prefixCountQ {r : ℕ} (z : Fin r → ℂ) (j : ℕ) : ℕ := countQ z 0 j
theorem prefixCountQ_def {r : ℕ} (z : Fin r → ℂ) (j : ℕ) : prefixCountQ z j = countQ z 0 j := rfl

/-- `prefixCountQ z j` equals the cardinality of `indexSetI z j`. -/
theorem prefixCountQ_eq_card_indexSetI {r : ℕ} (z : Fin r → ℂ) (j : ℕ) :
    prefixCountQ z j = (indexSetI z j).card := by
  rw [prefixCountQ_def, countQ_def, indexSetI_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  by_cases hc : j < r ∧ subProd z k j = 1
  · simp [hc, qInd_of_cond ⟨(Finset.mem_Icc.mp hk).2, hc⟩]
  · simp [hc]

/-- `prefixCountQ z j` is bounded above by `j + 1`. -/
theorem prefixCountQ_le_add_one {r : ℕ} (z : Fin r → ℂ) (j : ℕ) : prefixCountQ z j ≤ j + 1 := by
  rw [prefixCountQ_eq_card_indexSetI]
  exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])

/-- Whenever `qIndex z ≤ j + 1`, `prefixCountQ z j ≤ j`. -/
theorem prefixCountQ_le_of_qIndex_le {r : ℕ} {z : Fin r → ℂ} {j : ℕ}
    (hq : qIndex z ≤ j + 1) : prefixCountQ z j ≤ j := by
  by_cases hjr : j < r
  · have hle := prefixCountQ_le_add_one z j; by_contra hgt
    have heq : prefixCountQ z j = j + 1 := by omega
    rw [prefixCountQ_eq_card_indexSetI] at heq
    have hsub : indexSetI z j = Finset.Icc 0 j := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset _ _) (by simpa [Nat.card_Icc] using heq.ge)
    have hall : ∀ k ≤ j, subProd z k j = 1 := fun k hk ↦
      (mem_indexSetI_iff.mp (hsub ▸ Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩)).2.2
    have hsplit : subProd z 0 j = subProd z 0 (qIndex z - 1) * subProd z (qIndex z) j := by
      simpa [Nat.sub_add_cancel (one_le_qIndex z)] using
        subProd_split z (i := 0) (m := qIndex z - 1) (j := j) (Nat.zero_le _) (by omega)
    have htail : subProd z (qIndex z) j = 1 :=
      if hqj : qIndex z ≤ j then hall (qIndex z) hqj else subProd_of_lt z (by omega)
    rw [hall 0 (Nat.zero_le j), htail, mul_one] at hsplit
    exact subProd_qIndex_ne_one (by omega) hsplit.symm
  · rw [prefixCountQ_eq_card_indexSetI]; simp [show indexSetI z j = ∅ by ext i; simp [hjr]]

/-- Contiguous integer sum $A_{[i+1, j+1]} = \sum_{k=i}^j a_k$ in $0$-based indexing. -/
def sumA {r : ℕ} (a : Fin r → ℤ) (i j : ℕ) : ℤ :=
  ∑ k : Fin r, if i ≤ k.1 ∧ k.1 ≤ j then a k else 0
theorem sumA_def {r : ℕ} (a : Fin r → ℤ) (i j : ℕ) :
    sumA a i j = ∑ k : Fin r, if i ≤ k.1 ∧ k.1 ≤ j then a k else 0 := rfl
@[simp, grind =] theorem sumA_of_lt {r : ℕ} (a : Fin r → ℤ) {i j : ℕ} (h : j < i) :
    sumA a i j = 0 := Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)
@[simp, grind =] theorem sumA_self {r : ℕ} (a : Fin r → ℤ) {i : ℕ} (hi : i < r) :
    sumA a i i = a ⟨i, hi⟩ := by
  rw [sumA_def, Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · exact fun k _ hk ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hk (Fin.ext (le_antisymm h2 h1))
  · simp

/-- Splitting a contiguous integer sum `sumA` at an interior index `m`. -/
theorem sumA_split {r : ℕ} (a : Fin r → ℤ) {i m j : ℕ} (him : i ≤ m + 1) (hmj : m ≤ j) :
    sumA a i j = sumA a i m + sumA a (m + 1) j := by
  simp only [sumA_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> first | (simp; done) | (exfalso; omega)

/-- Extending the right endpoint of `sumA` by one step adds `a ⟨j + 1, hj⟩`. -/
theorem sumA_succ_right {r : ℕ} (a : Fin r → ℤ) {i j : ℕ} (hi : i ≤ j + 1) (hj : j + 1 < r) :
    sumA a i (j + 1) = sumA a i j + a ⟨j + 1, hj⟩ := by
  rw [sumA_split a hi (Nat.le_succ j), sumA_self a hj]

@[simp, grind =] theorem sumA_tail {r : ℕ} (a : Fin (r + 1) → ℤ) (i j : ℕ) :
    sumA (Fin.tail a) i j = sumA a (i + 1) (j + 1) := by
  rw [sumA_def, sumA_def, Fin.sum_univ_succ]; simp [Fin.tail]

/-- Prefix sum `sumA a 0 m.1` coincides with `∑ k ∈ Finset.Iic m, a k`. -/
theorem sumA_zero_eq_Iic {r : ℕ} (a : Fin r → ℤ) (m : Fin r) :
    sumA a 0 m.1 = ∑ k ∈ Finset.Iic m, a k := by
  rw [sumA_def, ← Finset.sum_filter]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def,
    Nat.zero_le]

/-- Admissible open domain
$V_r(\mathbf{z}) = \{s \in \mathbb{C}^r : \forall i,\, \Re(\sum_{k \le i} s_k) > Q_i(\mathbf{z})\}$.
-/
noncomputable def domainVz {r : ℕ} (z : Fin r → ℂ) : Set (Fin r → ℂ) :=
  {s | ∀ m : Fin r, (prefixCountQ z m.1 : ℝ) < ∑ k ∈ Finset.Iic m, (s k).re}
theorem domainVz_def {r : ℕ} (z : Fin r → ℂ) : domainVz z = {s | ∀ m : Fin r,
    (prefixCountQ z m.1 : ℝ) < ∑ k ∈ Finset.Iic m, (s k).re} := rfl
@[simp, grind =] theorem mem_domainVz_iff {r : ℕ} {z s : Fin r → ℂ} : s ∈ domainVz z ↔
    ∀ m : Fin r, (prefixCountQ z m.1 : ℝ) < ∑ k ∈ Finset.Iic m, (s k).re := Iff.rfl

private lemma isOpen_prefixSum_gt {r : ℕ} (c : Fin r → ℝ) :
    IsOpen {s : Fin r → ℂ | ∀ m : Fin r, c m < ∑ k ∈ Finset.Iic m, (s k).re} := by
  rw [show {s : Fin r → ℂ | ∀ m : Fin r, c m < ∑ k ∈ Finset.Iic m, (s k).re} =
      ⋂ m : Fin r, {s : Fin r → ℂ | c m < ∑ k ∈ Finset.Iic m, (s k).re} by ext; simp]
  exact isOpen_iInter_of_finite fun m ↦ isOpen_Ioi.preimage
    (continuous_finsetSum _ fun k _ ↦ Complex.continuous_re.comp (continuous_apply k))

private lemma convex_prefixSum_gt {r : ℕ} (c : Fin r → ℝ) :
    Convex ℝ {s : Fin r → ℂ | ∀ m : Fin r, c m < ∑ k ∈ Finset.Iic m, (s k).re} := by
  rw [show {s : Fin r → ℂ | ∀ m : Fin r, c m < ∑ k ∈ Finset.Iic m, (s k).re} =
      ⋂ m : Fin r, {s : Fin r → ℂ | c m < ∑ k ∈ Finset.Iic m, (s k).re} by ext; simp]
  exact convex_iInter fun m ↦ (convex_Ioi (c m)).is_linear_preimage
    { map_add := fun s t ↦ by simp [Finset.sum_add_distrib]
      map_smul := fun a s ↦ by simp [Finset.mul_sum] }

/-- `domainU r` is open in `Fin r → ℂ`. -/
theorem isOpen_domainU (r : ℕ) : IsOpen (domainU r) := isOpen_prefixSum_gt fun m ↦ (m.1 + 1 : ℝ)
/-- `domainU r` is convex in `Fin r → ℂ`. -/
theorem convex_domainU (r : ℕ) : Convex ℝ (domainU r) := convex_prefixSum_gt fun m ↦ (m.1 + 1 : ℝ)
/-- `domainUz z` is open in `Fin r → ℂ`. -/
theorem isOpen_domainUz {r : ℕ} (z : Fin r → ℂ) : IsOpen (domainUz z) :=
  isOpen_prefixSum_gt fun m : Fin r ↦ if m.1 + 1 < qIndex z then (m.1 + 1 : ℝ) else (m.1 : ℝ)
/-- `domainUz z` is convex in `Fin r → ℂ`. -/
theorem convex_domainUz {r : ℕ} (z : Fin r → ℂ) : Convex ℝ (domainUz z) :=
  convex_prefixSum_gt fun m : Fin r ↦ if m.1 + 1 < qIndex z then (m.1 + 1 : ℝ) else (m.1 : ℝ)
/-- `domainVz z` is open in `Fin r → ℂ`. -/
theorem isOpen_domainVz {r : ℕ} (z : Fin r → ℂ) : IsOpen (domainVz z) :=
  isOpen_prefixSum_gt fun m : Fin r ↦ (prefixCountQ z m.1 : ℝ)
/-- `domainVz z` is convex in `Fin r → ℂ`. -/
theorem convex_domainVz {r : ℕ} (z : Fin r → ℂ) : Convex ℝ (domainVz z) :=
  convex_prefixSum_gt fun m : Fin r ↦ (prefixCountQ z m.1 : ℝ)

/-- Inclusion `domainU r ⊆ domainUz z`. -/
theorem domainU_subset_domainUz {r : ℕ} (z : Fin r → ℂ) : domainU r ⊆ domainUz z := fun _ hs m ↦ by
  have hm := hs m; split_ifs <;> linarith

/-- Inclusion `domainUz z ⊆ domainVz z`. -/
theorem domainUz_subset_domainVz {r : ℕ} (z : Fin r → ℂ) : domainUz z ⊆ domainVz z := by
  intro s hs m; have hm := hs m; split_ifs at hm with hq
  · exact lt_of_le_of_lt (by exact_mod_cast prefixCountQ_le_add_one z m.1) hm
  · exact lt_of_le_of_lt (by exact_mod_cast prefixCountQ_le_of_qIndex_le (Nat.not_lt.mp hq)) hm

private lemma exists_witness_gt_bounds_notMem_domainU {r : ℕ} (hr : 1 ≤ r) (c : Fin r → ℝ)
    (hc_lt : ∀ m : Fin r, m.1 < r - 1 → c m ≤ (m.1 : ℝ) + 1)
    (hc_last : c ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ ≤ (r : ℝ) - 1) :
    ∃ s : Fin r → ℂ, (∀ m : Fin r, c m < ∑ k ∈ Finset.Iic m, (s k).re) ∧ s ∉ domainU r := by
  have hlast_lt : r - 1 < r := Nat.sub_lt hr Nat.zero_lt_one
  let s : Fin r → ℂ := fun k ↦ if k.1 = r - 1 then ((3 / 2 : ℝ) - r : ℝ) else (2 : ℂ)
  have hlast : ∑ k ∈ Finset.Iic (⟨r - 1, hlast_lt⟩ : Fin r), (s k).re = (r : ℝ) - 1 / 2 := by
    have huniv : Finset.Iic (⟨r - 1, hlast_lt⟩ : Fin r) = Finset.univ := by
      ext k; simp [Fin.le_def, Nat.le_sub_one_of_lt k.2]
    have hterm : ∀ k ∈ Finset.univ.erase (⟨r - 1, hlast_lt⟩ : Fin r), (s k).re = 2 := fun k hk ↦ by
      simp [s, show k.1 ≠ r - 1 from fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)]
    rw [huniv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨r - 1, hlast_lt⟩),
      Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hr, Nat.cast_one]
    simp [s]; ring
  refine ⟨s, fun m ↦ ?_, fun hs ↦ ?_⟩
  · by_cases hm : m.1 < r - 1
    · have hterm : ∀ k ∈ Finset.Iic m, (s k).re = 2 := fun k hk ↦ by
        have := Fin.le_def.mp (Finset.mem_Iic.mp hk); simp [s, show k.1 ≠ r - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
      push_cast; linarith [hc_lt m hm]
    · have hmeq : m = ⟨r - 1, hlast_lt⟩ := Fin.ext (by dsimp; omega)
      subst hmeq; rw [hlast]; linarith
  · have hlast' := hs ⟨r - 1, hlast_lt⟩; dsimp at hlast'
    rw [hlast, Nat.cast_sub hr, Nat.cast_one] at hlast'; linarith

/-- For `1 ≤ r`, `domainUz z = domainU r` if and only if every `z i = 1`. -/
theorem domainUz_eq_domainU_iff {r : ℕ} (hr : 1 ≤ r) (z : Fin r → ℂ) :
    domainUz z = domainU r ↔ ∀ i : Fin r, z i = 1 := by
  constructor
  · intro hEq; by_contra hne
    have hq_le : qIndex z ≤ r := by
      by_contra hgt; have := qIndex_le_succ z; exact hne ((qIndex_eq_succ_iff z).mp (by omega))
    obtain ⟨s, hsU, hsnot⟩ := exists_witness_gt_bounds_notMem_domainU hr
      (fun m : Fin r ↦ if m.1 + 1 < qIndex z then (m.1 + 1 : ℝ) else (m.1 : ℝ))
      (fun m _ ↦ by split_ifs <;> linarith)
      (by dsimp; rw [ite_eq_right (show ¬((r - 1) + 1 < qIndex z) by omega),
        Nat.cast_sub hr, Nat.cast_one])
    exact hsnot (hEq ▸ hsU)
  · intro hz; ext s; simp [domainUz_def, domainU_def, (qIndex_eq_succ_iff z).mpr hz]

/-- For `1 ≤ r`, `domainVz z = domainU r` if and only if every `z i = 1`. -/
theorem domainVz_eq_domainU_iff {r : ℕ} (hr : 1 ≤ r) (z : Fin r → ℂ) :
    domainVz z = domainU r ↔ ∀ i : Fin r, z i = 1 := by
  constructor
  · intro hEq; by_contra hne
    have hq_last : prefixCountQ z (r - 1) ≤ r - 1 := by
      have hle := prefixCountQ_le_add_one z (r - 1); rw [Nat.sub_add_cancel hr] at hle
      by_contra hgt
      have hsub : indexSetI z (r - 1) = Finset.Icc 0 (r - 1) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          rw [← prefixCountQ_eq_card_indexSetI, Nat.card_Icc, Nat.sub_add_cancel hr]; omega)
      have hall : ∀ k ≤ r - 1, subProd z k (r - 1) = 1 := fun k hk ↦
        (mem_indexSetI_iff.mp (hsub ▸ Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩)).2.2
      refine hne fun i ↦ ?_
      have hi_le : i.1 ≤ r - 1 := Nat.le_sub_one_of_lt i.2
      by_cases hilast : i.1 = r - 1
      · have hcur := hall i.1 hi_le; rwa [← hilast, subProd_self z i.2] at hcur
      · have hsplit := subProd_split z (i := i.1) (m := i.1) (j := r - 1) (Nat.le_succ _) hi_le
        rw [hall i.1 hi_le, hall (i.1 + 1) (by omega), mul_one, subProd_self z i.2] at hsplit
        exact hsplit.symm
    obtain ⟨s, hsV, hsnot⟩ := exists_witness_gt_bounds_notMem_domainU hr
      (fun m : Fin r ↦ (prefixCountQ z m.1 : ℝ))
      (fun m _ ↦ by exact_mod_cast prefixCountQ_le_add_one z m.1) (by
        dsimp; have h := (Nat.cast_le (α := ℝ)).mpr hq_last
        rwa [Nat.cast_sub hr, Nat.cast_one] at h)
    exact hsnot (hEq ▸ hsV)
  · intro hz; ext s
    have hcard : ∀ m : Fin r, prefixCountQ z m.1 = m.1 + 1 := fun m ↦ by
      rw [prefixCountQ_eq_card_indexSetI, show indexSetI z m.1 = Finset.Icc 0 m.1 by
        ext k; simp only [mem_indexSetI_iff, Finset.mem_Icc, Nat.zero_le, true_and,
          and_iff_left_iff_imp]
        intro _; exact ⟨m.2, Finset.prod_eq_one fun t _ ↦ by split_ifs <;> [exact hz t; rfl]⟩,
        Nat.card_Icc]; omega
    simp [mem_domainVz_iff, mem_domainU_iff, hcard]

/-! ### Polydiscs -/

/-- Open polydisc around `a : Fin r → ℂ` with polyradius `ρ : Fin r → ℝ`. -/
noncomputable def polydisc {r : ℕ} (a : Fin r → ℂ) (ρ : Fin r → ℝ) : Set (Fin r → ℂ) :=
  Set.univ.pi fun i ↦ Metric.ball (a i) (ρ i)
theorem polydisc_def {r : ℕ} (a : Fin r → ℂ) (ρ : Fin r → ℝ) :
    polydisc a ρ = Set.univ.pi fun i ↦ Metric.ball (a i) (ρ i) := rfl
@[simp, grind =] theorem mem_polydisc_iff {r : ℕ} {a s : Fin r → ℂ} {ρ : Fin r → ℝ} :
    s ∈ polydisc a ρ ↔ ∀ i : Fin r, dist (s i) (a i) < ρ i := by simp [polydisc_def]

/-- Closed polydisc around `a : Fin r → ℂ` with polyradius `ρ : Fin r → ℝ`. -/
noncomputable def closedPolydisc {r : ℕ} (a : Fin r → ℂ) (ρ : Fin r → ℝ) : Set (Fin r → ℂ) :=
  Set.univ.pi fun i ↦ Metric.closedBall (a i) (ρ i)
theorem closedPolydisc_def {r : ℕ} (a : Fin r → ℂ) (ρ : Fin r → ℝ) :
    closedPolydisc a ρ = Set.univ.pi fun i ↦ Metric.closedBall (a i) (ρ i) := rfl
@[simp, grind =] theorem mem_closedPolydisc_iff {r : ℕ} {a s : Fin r → ℂ} {ρ : Fin r → ℝ} :
    s ∈ closedPolydisc a ρ ↔ ∀ i : Fin r, dist (s i) (a i) ≤ ρ i := by simp [closedPolydisc_def]

/-- Every open polydisc is open in `Fin r → ℂ`. -/
theorem isOpen_polydisc {r : ℕ} (a : Fin r → ℂ) (ρ : Fin r → ℝ) : IsOpen (polydisc a ρ) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
/-- Every closed polydisc is compact in `Fin r → ℂ`. -/
theorem isCompact_closedPolydisc {r : ℕ} (a : Fin r → ℂ) (ρ : Fin r → ℝ) :
    IsCompact (closedPolydisc a ρ) := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
/-- For strictly positive polyradii, `closure (polydisc a ρ) = closedPolydisc a ρ`. -/
theorem closure_polydisc_eq {r : ℕ} (a : Fin r → ℂ) {ρ : Fin r → ℝ} (hρ : ∀ i, 0 < ρ i) :
    closure (polydisc a ρ) = closedPolydisc a ρ := by
  rw [polydisc_def, closure_pi_set]; congr 1; ext1 i; exact closure_ball (a i) (hρ i).ne'

/-! ### Summation Index Sets, Partial Sums, Tails, and Differentiability -/

/-- Finite set of strictly decreasing positive integer tuples `N > n₁ > ⋯ > n_r > 0`. -/
def mplTupleSet (r N : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.Ioo 0 N).filter StrictAnti
theorem mplTupleSet_def (r N : ℕ) :
    mplTupleSet r N = (Fintype.piFinset fun _ : Fin r ↦ Finset.Ioo 0 N).filter StrictAnti := rfl
@[simp, grind =] theorem mem_mplTupleSet_iff {r N : ℕ} {n : Fin r → ℕ} :
    n ∈ mplTupleSet r N ↔ (∀ i : Fin r, 0 < n i ∧ n i < N) ∧ StrictAnti n := by
  simp [mplTupleSet_def]

/-- Finite set of tuples in `mplTupleSet r M` with largest entry at least `N` (when `0 < r`). -/
def mplTailTupleSet (r M N : ℕ) : Finset (Fin r → ℕ) :=
  (mplTupleSet r M).filter fun n ↦ ∀ h : 0 < r, N ≤ n ⟨0, h⟩
theorem mplTailTupleSet_def (r M N : ℕ) :
    mplTailTupleSet r M N = (mplTupleSet r M).filter fun n ↦ ∀ h : 0 < r, N ≤ n ⟨0, h⟩ := rfl
@[simp, grind =] theorem mem_mplTailTupleSet_iff {r M N : ℕ} {n : Fin r → ℕ} :
    n ∈ mplTailTupleSet r M N ↔
      (∀ i : Fin r, 0 < n i ∧ n i < M) ∧ StrictAnti n ∧ ∀ h : 0 < r, N ≤ n ⟨0, h⟩ := by
  simp [mplTailTupleSet_def, and_assoc]

/-- Single summand $\prod_i z_i^{n_i} / n_i^{s_i}$ of the multiple polylogarithm series. -/
noncomputable def mplTerm {r : ℕ} (z s : Fin r → ℂ) (n : Fin r → ℕ) : ℂ :=
  ∏ i : Fin r, z i ^ n i / (n i : ℂ) ^ s i
theorem mplTerm_def {r : ℕ} (z s : Fin r → ℂ) (n : Fin r → ℕ) :
    mplTerm z s n = ∏ i : Fin r, z i ^ n i / (n i : ℂ) ^ s i := rfl
@[simp, grind =] theorem mplTerm_zero (z s : Fin 0 → ℂ) (n : Fin 0 → ℕ) : mplTerm z s n = 1 := by
  simp [mplTerm_def]
@[simp, grind =] theorem mplTerm_succ {r : ℕ} (z s : Fin (r + 1) → ℂ) (n : Fin (r + 1) → ℕ) :
    mplTerm z s n =
      (z 0 ^ n 0 / (n 0 : ℂ) ^ s 0) * mplTerm (Fin.tail z) (Fin.tail s) (Fin.tail n) := by
  simp [mplTerm_def, Fin.prod_univ_succ, Fin.tail, mul_div_mul_comm]

/-- Single summand $\prod_i z_i^{n_i} (\log n_i)^{k_i} / n_i^{s_i}$ for higher-order derivatives. -/
noncomputable def mplDerivTerm {r : ℕ} (z : Fin r → ℂ) (k : Fin r → ℕ) (s : Fin r → ℂ)
    (n : Fin r → ℕ) : ℂ :=
  ∏ i : Fin r, z i ^ n i * ((Real.log (n i : ℝ) : ℂ) ^ k i) / (n i : ℂ) ^ s i
theorem mplDerivTerm_def {r : ℕ} (z : Fin r → ℂ) (k : Fin r → ℕ) (s : Fin r → ℂ) (n : Fin r → ℕ) :
    mplDerivTerm z k s n =
      ∏ i : Fin r, z i ^ n i * ((Real.log (n i : ℝ) : ℂ) ^ k i) / (n i : ℂ) ^ s i := rfl
@[simp, grind =] theorem mplDerivTerm_zero (z : Fin 0 → ℂ) (k : Fin 0 → ℕ) (s : Fin 0 → ℂ)
    (n : Fin 0 → ℕ) : mplDerivTerm z k s n = 1 := by simp [mplDerivTerm_def]
@[simp, grind =] theorem mplDerivTerm_succ {r : ℕ} (z : Fin (r + 1) → ℂ) (k : Fin (r + 1) → ℕ)
    (s : Fin (r + 1) → ℂ) (n : Fin (r + 1) → ℕ) :
    mplDerivTerm z k s n = (z 0 ^ n 0 * ((Real.log (n 0 : ℝ) : ℂ) ^ k 0) / (n 0 : ℂ) ^ s 0) *
      mplDerivTerm (Fin.tail z) (Fin.tail k) (Fin.tail s) (Fin.tail n) := by
  simp [mplDerivTerm_def, Fin.prod_univ_succ, Fin.tail, mul_div_mul_comm]

/-- Partial sum $t_{\mathbf{z}}(\mathbf{s})_N$ over tuples $N > n_1 > \cdots > n_r > 0$. -/
noncomputable def mplPartialSum {r : ℕ} (z s : Fin r → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ mplTupleSet r N, mplTerm z s n
theorem mplPartialSum_def {r : ℕ} (z s : Fin r → ℂ) (N : ℕ) :
    mplPartialSum z s N = ∑ n ∈ mplTupleSet r N, mplTerm z s n := rfl

/-- Partial tail $t_{\mathbf{z}}(\mathbf{s})_{M, N}$ over $M > n_1 > \cdots > n_r > 0$,
$n_1 \ge N$. -/
noncomputable def mplTailSum {r : ℕ} (z s : Fin r → ℂ) (M N : ℕ) : ℂ :=
  ∑ n ∈ mplTailTupleSet r M N, mplTerm z s n
theorem mplTailSum_def {r : ℕ} (z s : Fin r → ℂ) (M N : ℕ) :
    mplTailSum z s M N = ∑ n ∈ mplTailTupleSet r M N, mplTerm z s n := rfl

/-- Multiple polylogarithm series $\mathrm{Li}_{\mathbf{z}}(\mathbf{s})$ via partial-sum limit. -/
noncomputable def mplSeries {r : ℕ} (z s : Fin r → ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (mplPartialSum z s)
theorem mplSeries_def {r : ℕ} (z s : Fin r → ℂ) :
    mplSeries z s = Filter.limUnder Filter.atTop (mplPartialSum z s) := rfl

/-- Partial sum for higher-order log-derivative multiple polylogarithm series. -/
noncomputable def mplDerivPartialSum {r : ℕ} (z : Fin r → ℂ) (k : Fin r → ℕ)
    (s : Fin r → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ mplTupleSet r N, mplDerivTerm z k s n
theorem mplDerivPartialSum_def {r : ℕ} (z : Fin r → ℂ) (k : Fin r → ℕ)
    (s : Fin r → ℂ) (N : ℕ) :
    mplDerivPartialSum z k s N = ∑ n ∈ mplTupleSet r N, mplDerivTerm z k s n := rfl

/-- Higher-order logarithmic-derivative multiple polylogarithm series via partial-sum limit. -/
noncomputable def mplDerivSeries {r : ℕ} (z : Fin r → ℂ) (k : Fin r → ℕ) (s : Fin r → ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (mplDerivPartialSum z k s)
theorem mplDerivSeries_def {r : ℕ} (z : Fin r → ℂ) (k : Fin r → ℕ) (s : Fin r → ℂ) :
    mplDerivSeries z k s = Filter.limUnder Filter.atTop (mplDerivPartialSum z k s) := rfl

/-- For `1 ≤ r` and `N ≤ r`, the partial sum `mplPartialSum z s N` vanishes. -/
theorem mplPartialSum_eq_zero_of_le {r N : ℕ} {z s : Fin r → ℂ} (hr : 1 ≤ r) (hN : N ≤ r) :
    mplPartialSum z s N = 0 := by
  rw [mplPartialSum_def, Finset.sum_eq_zero]
  intro n hn; exfalso; obtain ⟨hbounds, hanti⟩ := mem_mplTupleSet_iff.mp hn
  have hcard : r ≤ N - 1 := calc
    r = (Finset.univ : Finset (Fin r)).card := (Finset.card_fin r).symm
    _ = (Finset.univ.image n).card := (Finset.card_image_of_injective _ hanti.injective).symm
    _ ≤ (Finset.Ioo 0 N).card := Finset.card_le_card fun y hy ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.mem_Ioo.mpr (hbounds i)
    _ = N - 1 := Nat.card_Ioo 0 N
  omega

/-- Difference of partial sums equals the tail sum for `1 ≤ r` and `1 ≤ N ≤ M`. -/
theorem mplPartialSum_sub_eq_mplTailSum {r M N : ℕ} {z s : Fin r → ℂ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hNM : N ≤ M) :
    mplPartialSum z s M - mplPartialSum z s N = mplTailSum z s M N := by
  rw [mplPartialSum_def, mplPartialSum_def, mplTailSum_def]
  have hpart := (Finset.sum_filter_add_sum_filter_not (mplTupleSet r M)
    (fun n ↦ ∀ h : 0 < r, N ≤ n ⟨0, h⟩) (mplTerm z s)).symm
  have hleft : (mplTupleSet r M).filter (fun n ↦ ¬∀ h : 0 < r, N ≤ n ⟨0, h⟩) =
      mplTupleSet r N := by
    ext n; simp only [Finset.mem_filter, mem_mplTupleSet_iff, not_forall, not_le]
    refine ⟨fun ⟨⟨hb, ha⟩, ⟨h0, hlt⟩⟩ ↦ ⟨fun i ↦ ⟨(hb i).1, ?_⟩, ha⟩, fun ⟨hb, ha⟩ ↦ ?_⟩
    · by_cases hi : i.1 = 0
      · exact (Fin.ext hi : i = ⟨0, h0⟩) ▸ hlt
      · exact (ha (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi))).trans hlt
    · have hIco : Finset.Ico 1 N ⊆ Finset.Ico 1 M :=
        Finset.Ico_union_Ico_eq_Ico hN hNM ▸ Finset.subset_union_left
      exact ⟨⟨fun i ↦ Finset.mem_Ico.mp (hIco (Finset.mem_Ico.mpr ⟨(hb i).1, (hb i).2⟩)), ha⟩,
        ⟨hr, (hb ⟨0, hr⟩).2⟩⟩
  rw [hleft] at hpart; exact (eq_sub_of_add_eq hpart.symm).symm

/-- Bijection between `mplTupleSet (r + 1) N` and pairs `(n₀, tail)` with `0 < n₀ < N` and
`tail ∈ mplTupleSet r n₀`. -/
def mplTupleSetSuccEquiv (r N : ℕ) :
    ↥(mplTupleSet (r + 1) N) ≃ Σ n₀ : ↥(Finset.Ioo 0 N), ↥(mplTupleSet r n₀.1) where
  toFun n :=
    ⟨⟨n.1 0, Finset.mem_Ioo.mpr ((mem_mplTupleSet_iff.mp n.2).1 0)⟩,
      ⟨Fin.tail n.1, mem_mplTupleSet_iff.mpr
        ⟨fun i ↦ ⟨((mem_mplTupleSet_iff.mp n.2).1 i.succ).1,
            (mem_mplTupleSet_iff.mp n.2).2 (Fin.succ_pos i)⟩,
          fun _ _ hij ↦ (mem_mplTupleSet_iff.mp n.2).2 (Fin.succ_lt_succ_iff.mpr hij)⟩⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.1 p.2.1, mem_mplTupleSet_iff.mpr
      ⟨fun i ↦ Fin.cases (Finset.mem_Ioo.mp p.1.2) (fun j ↦ ⟨((mem_mplTupleSet_iff.mp p.2.2).1 j).1,
        ((mem_mplTupleSet_iff.mp p.2.2).1 j).2.trans (Finset.mem_Ioo.mp p.1.2).2⟩) i,
        by
          rw [Fin.strictAnti_iff_succ_lt]; intro i; by_cases h0 : i.1 = 0
          · have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) i.2
            rw [show i.castSucc = 0 from Fin.ext h0, show i.succ = (⟨0, hr0⟩ : Fin r).succ from
              Fin.ext (by simp [h0]), Fin.cons_zero, Fin.cons_succ]
            exact ((mem_mplTupleSet_iff.mp p.2.2).1 ⟨0, hr0⟩).2
          · rw [show i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin r).succ from Fin.ext (by simp; omega),
              show i.succ = (⟨i.1, i.2⟩ : Fin r).succ from rfl, Fin.cons_succ, Fin.cons_succ]
            exact (mem_mplTupleSet_iff.mp p.2.2).2 (Fin.mk_lt_mk.mpr (by omega))⟩⟩
  left_inv n := Subtype.ext (Fin.cons_self_tail n.1)
  right_inv p := by rcases p with ⟨⟨n₀, hn₀⟩, ⟨t, ht⟩⟩; ext <;> simp

@[simp, grind =] theorem mplTupleSetSuccEquiv_apply_fst {r N : ℕ}
    (n : ↥(mplTupleSet (r + 1) N)) : (mplTupleSetSuccEquiv r N n).1.1 = n.1 0 := rfl
@[simp, grind =] theorem mplTupleSetSuccEquiv_apply_snd {r N : ℕ}
    (n : ↥(mplTupleSet (r + 1) N)) : (mplTupleSetSuccEquiv r N n).2.1 = Fin.tail n.1 := rfl
@[simp, grind =] theorem mplTupleSetSuccEquiv_symm_apply {r N : ℕ}
    (p : Σ n₀ : ↥(Finset.Ioo 0 N), ↥(mplTupleSet r n₀.1)) :
    ((mplTupleSetSuccEquiv r N).symm p).1 = Fin.cons p.1.1 p.2.1 := rfl

private lemma sum_mplTupleSet_succ {r N : ℕ} (f : ℕ → ℂ) (g : (Fin r → ℕ) → ℂ)
    (F : (Fin (r + 1) → ℕ) → ℂ) (hF : ∀ n, F n = f (n 0) * g (Fin.tail n)) :
    ∑ n ∈ mplTupleSet (r + 1) N, F n =
      ∑ n₀ ∈ Finset.Ioo 0 N, f n₀ * ∑ m ∈ mplTupleSet r n₀, g m := by
  rw [← Finset.sum_coe_sort (mplTupleSet (r + 1) N),
    ← Equiv.sum_comp (mplTupleSetSuccEquiv r N).symm, Fintype.sum_sigma]
  simp only [mplTupleSetSuccEquiv_symm_apply, hF, Fin.cons_zero, Fin.tail_cons]
  rw [← Finset.sum_coe_sort (Finset.Ioo 0 N)]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort (mplTupleSet r n₀)]

/-- Recursive decomposition of `mplPartialSum` in depth `r + 1`. -/
theorem mplPartialSum_succ {r N : ℕ} (z s : Fin (r + 1) → ℂ) :
    mplPartialSum z s N = ∑ n₀ ∈ Finset.Ioo 0 N,
      (z 0 ^ n₀ / (n₀ : ℂ) ^ s 0) * mplPartialSum (Fin.tail z) (Fin.tail s) n₀ :=
  sum_mplTupleSet_succ _ _ _ (fun n ↦ mplTerm_succ z s n)

/-- Recursive decomposition of `mplDerivPartialSum` in depth `r + 1`. -/
theorem mplDerivPartialSum_succ {r N : ℕ} (z : Fin (r + 1) → ℂ) (k : Fin (r + 1) → ℕ)
    (s : Fin (r + 1) → ℂ) :
    mplDerivPartialSum z k s N = ∑ n₀ ∈ Finset.Ioo 0 N,
      (z 0 ^ n₀ * ((Real.log (n₀ : ℝ) : ℂ) ^ k 0) / (n₀ : ℂ) ^ s 0) *
        mplDerivPartialSum (Fin.tail z) (Fin.tail k) (Fin.tail s) n₀ :=
  sum_mplTupleSet_succ _ _ _ (fun n ↦ mplDerivTerm_succ z k s n)

/-- Each summand `s ↦ mplTerm z s n` is entire when every `n i > 0`. -/
theorem differentiable_mplTerm {r : ℕ} (z : Fin r → ℂ) {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) :
    Differentiable ℂ (fun s ↦ mplTerm z s n) := by
  have hprod : ∀ S : Finset (Fin r),
      Differentiable ℂ (fun s : Fin r → ℂ ↦ ∏ i ∈ S, z i ^ n i / (n i : ℂ) ^ s i) := fun S ↦ by
    induction S using Finset.induction with
    | empty => simp [differentiable_const]
    | @insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      have hni : (n i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
      have hi_diff : Differentiable ℂ (fun s : Fin r → ℂ ↦ z i ^ n i / (n i : ℂ) ^ s i) := by
        simpa only [div_eq_mul_inv, ← Complex.cpow_neg] using
          (((differentiable_apply i : Differentiable ℂ fun s : Fin r → ℂ ↦ s i).fun_neg).const_cpow
            (.inl hni)).const_mul (z i ^ n i)
      exact hi_diff.fun_mul ih
  simpa only [mplTerm_def] using hprod Finset.univ

/-- Every finite partial sum `s ↦ mplPartialSum z s N` is entire on `Fin r → ℂ`. -/
theorem differentiable_mplPartialSum {r N : ℕ} (z : Fin r → ℂ) :
    Differentiable ℂ (fun s ↦ mplPartialSum z s N) := by
  simpa [mplPartialSum_def] using Differentiable.fun_sum fun n hn ↦
    differentiable_mplTerm z fun i ↦ ((mem_mplTupleSet_iff.mp hn).1 i).1

/-- Every finite partial tail `s ↦ mplTailSum z s M N` is entire on `Fin r → ℂ`. -/
theorem differentiable_mplTailSum {r M N : ℕ} (z : Fin r → ℂ) :
    Differentiable ℂ (fun s ↦ mplTailSum z s M N) := by
  simpa [mplTailSum_def] using Differentiable.fun_sum fun n hn ↦
    differentiable_mplTerm z fun i ↦ ((mem_mplTailTupleSet_iff.mp hn).1 i).1

/-! ### Concrete Depth-2 Witnesses -/

private lemma prefixCountQ_two_zero {z : Fin 2 → ℂ} (h0 : z 0 ≠ 1) : prefixCountQ z 0 = 0 := by
  rw [prefixCountQ_eq_card_indexSetI, Finset.card_eq_zero]; ext i
  simp only [mem_indexSetI_iff, Finset.notMem_empty, iff_false, not_and]
  intro hi _; obtain rfl : i = 0 := Nat.le_zero.mp hi; rwa [subProd_self _ (by decide)]

private lemma prefixCountQ_two_one_singleton {z : Fin 2 → ℂ} {k : ℕ} (hk : k ≤ 1)
    (hmem : subProd z k 1 = 1) (hother : subProd z (1 - k) 1 ≠ 1) : prefixCountQ z 1 = 1 := by
  rw [prefixCountQ_eq_card_indexSetI, show indexSetI z 1 = {k} by
    ext i; simp only [mem_indexSetI_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hi, _, hprod⟩ ↦ ?_, by rintro rfl; exact ⟨hk, by decide, hmem⟩⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
      first | rfl | exact absurd hprod hother, Finset.card_singleton]

private lemma qIndex_one_neg_one : qIndex ![(1 : ℂ), -1] = 2 := by
  have h1 := one_le_qIndex ![(1 : ℂ), -1]; have h2 := qIndex_le_succ ![(1 : ℂ), -1]
  have hne1 : qIndex ![(1 : ℂ), -1] ≠ 1 := by simp [qIndex_eq_one_iff (by decide : 0 < 2)]
  have hne3 : qIndex ![(1 : ℂ), -1] ≠ 3 := fun h ↦ by
    have := (qIndex_eq_succ_iff _).mp h 1; norm_num at this
  omega

/-- Witness `(2, -1) ∈ V_2(1, -1)`. -/
theorem mem_domainVz_one_neg_one : ![(2 : ℂ), -1] ∈ domainVz ![(1 : ℂ), -1] := by
  have h0 : prefixCountQ ![(1 : ℂ), -1] 0 = 1 := by
    rw [prefixCountQ_eq_card_indexSetI, show indexSetI ![(1 : ℂ), -1] 0 = {0} by
      ext i; simp only [mem_indexSetI_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hi, _⟩ ↦ Nat.le_zero.mp hi,
        (by rintro rfl; refine ⟨le_rfl, by decide, ?_⟩; rw [subProd_self _ (by decide)]; rfl)⟩,
      Finset.card_singleton]
  have h1 : prefixCountQ ![(1 : ℂ), -1] 1 = 0 := by
    rw [prefixCountQ_eq_card_indexSetI, Finset.card_eq_zero]; ext i
    simp only [mem_indexSetI_iff, Finset.notMem_empty, iff_false, not_and]; intro hi _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · rw [subProd_succ_right _ (Nat.zero_le 1) (by decide), subProd_self _ (by decide)]; norm_num
    · rw [subProd_self _ (by decide)]; norm_num
  rw [mem_domainVz_iff]; intro m; fin_cases m
  · simp [h0, show Finset.Iic (0 : Fin 2) = {0} by decide]
  · simp [h1, show Finset.Iic (1 : Fin 2) = {0, 1} by decide]

/-- Witness `(2, -1) ∉ U_2(1, -1)`. -/
theorem notMem_domainUz_one_neg_one : ![(2 : ℂ), -1] ∉ domainUz ![(1 : ℂ), -1] := by
  intro hs; have hm := hs 1
  simp [qIndex_one_neg_one, show Finset.Iic (1 : Fin 2) = {0, 1} by decide] at hm; norm_num at hm

/-- Strict inclusion `U_2(1, -1) ⊂ V_2(1, -1)`. -/
theorem domainUz_ssubset_domainVz_one_neg_one :
    domainUz ![(1 : ℂ), -1] ⊂ domainVz ![(1 : ℂ), -1] :=
  ⟨domainUz_subset_domainVz _,
    fun hsub ↦ notMem_domainUz_one_neg_one (hsub mem_domainVz_one_neg_one)⟩

private lemma domainUz_eq_domainVz_two_of_neg_one {z : Fin 2 → ℂ} (h0 : z 0 ≠ 1)
    (h1 : prefixCountQ z 1 = 1) : domainUz z = domainVz z := by
  have hq : qIndex z = 1 := (qIndex_eq_one_iff (by decide : 0 < 2) z).mpr h0
  have hz0 : prefixCountQ z 0 = 0 := prefixCountQ_two_zero h0
  ext s; simp only [mem_domainUz_iff, mem_domainVz_iff, hq]
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩ <;> fin_cases m <;>
    first | simpa [hz0] using h 0 | simpa [h1] using h 1

/-- Concrete equality `U_2(-1, 1) = V_2(-1, 1)`. -/
theorem domainUz_neg_one_one_eq_domainVz :
    domainUz ![(-1 : ℂ), 1] = domainVz ![(-1 : ℂ), 1] := by
  refine domainUz_eq_domainVz_two_of_neg_one (by norm_num)
    (prefixCountQ_two_one_singleton le_rfl (by rw [subProd_self _ (by decide)]; rfl) (by
      rw [subProd_succ_right _ (Nat.zero_le 1) (by decide), subProd_self _ (by decide)]; norm_num))

/-- Concrete equality `U_2(-1, -1) = V_2(-1, -1)`. -/
theorem domainUz_neg_one_neg_one_eq_domainVz :
    domainUz ![(-1 : ℂ), -1] = domainVz ![(-1 : ℂ), -1] := by
  refine domainUz_eq_domainVz_two_of_neg_one (by norm_num)
    (prefixCountQ_two_one_singleton (Nat.zero_le 1) (by
      rw [subProd_succ_right _ (Nat.zero_le 1) (by decide), subProd_self _ (by decide)]; norm_num)
      (by rw [subProd_self _ (by decide)]; norm_num))

end Papers.arxiv_2511_00889
