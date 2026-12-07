module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polymath Jr. 2020 Collaboration (Hadi Hammoud,
   Andrew D Harsh, Antonio Marino, Assaf Marzan, Daniil Nikolievich Shaposhnikov, Kealan Vasquez,
   Hui Xiao, Yunus Zeytuncu), "Type R $\lambda$-Permutation Approach to Velleman's Open Problem",
   arXiv:2507.20062, https://arxiv.org/abs/2507.20062v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20062.Defs

import Mathlib.Tactic.Linarith

/-!
# Same-Sign Block Structure, Type R Prefix Bounds, and Prepending Zero

This module establishes the finite contiguous interval decomposition of positive and nonpositive
index blocks for series with infinitely many positive and nonpositive terms, derives the partial-sum
sandwich inequalities relating Type R rearrangements with bounded block numbers to the original
series, and proves invariance of all main series properties and achievable Type R
$\lambda$-permutation limits under prepending a leading zero term, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_20062.posBlock`, `Papers.arxiv_2507_20062.negBlock`,
  `Papers.arxiv_2507_20062.iUnion_posBlock`, `Papers.arxiv_2507_20062.iUnion_negBlock`,
  `Papers.arxiv_2507_20062.posBlockStart`, `Papers.arxiv_2507_20062.posBlockEnd`,
  `Papers.arxiv_2507_20062.negBlockStart`, `Papers.arxiv_2507_20062.negBlockEnd`: finite sets
  and endpoints of the `i`-th positive and negative blocks, proved nonempty, strictly monotone in
  `i`, contiguous (`Finset.Icc`), partitioning `posIndices` and `negIndices`, and alternating when
  `a 0 ≤ 0`.
* `Papers.arxiv_2507_20062.permutedSumUpTo_negBlockEnd_bounds`,
  `Papers.arxiv_2507_20062.permutedSumUpTo_negBlockEnd_orig_lower`,
  `Papers.arxiv_2507_20062.permutedSumUpTo_negBlockEnd_orig_upper`: partial-sum bounds for Type R
  permutations with bounded block number `C` at negative block right endpoints.
* `Papers.arxiv_2507_20062.prependZero`,
  `Papers.arxiv_2507_20062.typeRLambdaSumSet_prependZero`: prepending `0` at index `0` so that the
  series starts with a nonpositive block while preserving convergence, conditional divergence,
  alternating blocks, the substantial properties, and `typeRLambdaSumSet`.

## Source correspondence

* `TypeRLambda_draft.tex`, Section 2 (Definition and Notation):
  Definitions 2.1–2.2 and Remark 2.6, including the leading-zero reduction and Inequalities (2.1)
  and (2.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_20062

/-! ### Part A: Finite Interval Structure of Same-Sign Blocks -/

private theorem blockIndexOf_eq_of_no_rightEndpoint {A : Set ℕ} {u v : ℕ} (huv : u ≤ v)
    (hno : ∀ m, u ≤ m → m < v → ¬ (m ∈ A ∧ m + 1 ∉ A)) :
    blockIndexOf A v = blockIndexOf A u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, blockIndexOf_succ_of_not_rightEndpoint (hno (u + d) (by omega) (by omega))]
    exact ih (by omega) fun m h1 h2 ↦ hno m h1 (by omega)

private theorem genBlockSet_finite {A : Set ℕ} (hc : Aᶜ.Infinite) (i : ℕ) :
    {n : ℕ | n ∈ A ∧ blockIndexOf A n = i}.Finite := by
  classical
  by_cases hne : ∃ n₀, n₀ ∈ A ∧ blockIndexOf A n₀ = i
  · obtain ⟨n₀, hn₀A, hn₀i⟩ := hne
    obtain ⟨m, hmA, hmn₀⟩ := Set.infinite_iff_exists_gt.mp hc n₀
    rw [Set.mem_compl_iff] at hmA
    let T := (Finset.Icc (n₀ + 1) m).filter (fun x ↦ x ∉ A)
    have hTne : T.Nonempty :=
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hmA⟩⟩
    let q := T.min' hTne
    have hqT := (Finset.mem_filter.mp (Finset.min'_mem T hTne))
    have hqIcc := Finset.mem_Icc.mp hqT.1
    have hprev : q - 1 ∈ A := by
      rcases eq_or_lt_of_le hqIcc.1 with hqeq | hqgt
      · exact (by omega : q - 1 = n₀).symm ▸ hn₀A
      · by_contra hpA
        have := Finset.min'_le T (q - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpA⟩); omega
    have hqeq : q - 1 + 1 = q := by omega
    have hsucc_idx : blockIndexOf A q = blockIndexOf A (q - 1) + 1 := by
      rw [← hqeq]; exact blockIndexOf_succ_of_rightEndpoint hprev (hqeq.symm ▸ hqT.2)
    refine (Set.finite_lt_nat q).subset fun n ⟨_, hni⟩ ↦ ?_
    change n < q; by_contra! hqn
    have := blockIndexOf_mono A (by omega : n₀ ≤ q - 1)
    have := blockIndexOf_mono A hqn; omega
  · push Not at hne
    exact Set.finite_empty.subset fun n ⟨hnA, hni⟩ ↦ (hne n hnA hni).elim

private theorem genBlockSet_nonempty {A : Set ℕ} (hA : A.Infinite) (hc : Aᶜ.Infinite) (i : ℕ) :
    {n : ℕ | n ∈ A ∧ blockIndexOf A n = i}.Nonempty := by
  classical
  induction i with
  | zero =>
    obtain ⟨m, hmA, _⟩ := Set.infinite_iff_exists_gt.mp hA 0
    let T := (Finset.Iic m).filter (fun x ↦ x ∈ A)
    have hTne : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, hmA⟩⟩
    let n₀ := T.min' hTne
    have hn₀T := Finset.mem_filter.mp (Finset.min'_mem T hTne)
    refine ⟨n₀, hn₀T.2, (blockIndexOf_eq_of_no_rightEndpoint (Nat.zero_le n₀)
      fun k _ hk ⟨hkA, _⟩ ↦ ?_).trans (blockIndexOf_zero A)⟩
    have := Finset.mem_Iic.mp hn₀T.1
    have := Finset.min'_le T k (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hkA⟩); omega
  | succ i ih =>
    obtain ⟨x, hxA, hxi⟩ := ih
    obtain ⟨m, hmA, hmx⟩ := Set.infinite_iff_exists_gt.mp hc x
    rw [Set.mem_compl_iff] at hmA
    let T₁ := (Finset.Icc (x + 1) m).filter (fun z ↦ z ∉ A)
    have hT₁ne : T₁.Nonempty :=
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hmA⟩⟩
    let q := T₁.min' hT₁ne
    have hqT₁ := Finset.mem_filter.mp (Finset.min'_mem T₁ hT₁ne)
    have hqIcc := Finset.mem_Icc.mp hqT₁.1
    have hsubA : ∀ z, x ≤ z → z < q → z ∈ A := fun z hxz hzq ↦ by
      rcases eq_or_lt_of_le hxz with rfl | hgt
      · exact hxA
      · by_contra hzA
        have := Finset.min'_le T₁ z
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hzA⟩); omega
    have hq1_idx : blockIndexOf A (q - 1) = i :=
      (blockIndexOf_eq_of_no_rightEndpoint (by omega) fun z hxz hzq ⟨_, hz1⟩ ↦
        hz1 (hsubA (z + 1) (by omega) (by omega))).trans hxi
    have hqeq : q - 1 + 1 = q := by omega
    have hq_idx : blockIndexOf A q = i + 1 := by
      rw [← hqeq, blockIndexOf_succ_of_rightEndpoint (hsubA (q - 1) (by omega) (by omega))
        (hqeq.symm ▸ hqT₁.2), hq1_idx]
    obtain ⟨r, hrA, hrq⟩ := Set.infinite_iff_exists_gt.mp hA q
    let T₂ := (Finset.Icc q r).filter (fun z ↦ z ∈ A)
    have hT₂ne : T₂.Nonempty :=
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hrA⟩⟩
    let y := T₂.min' hT₂ne
    have hyT₂ := Finset.mem_filter.mp (Finset.min'_mem T₂ hT₂ne)
    have hyIcc := Finset.mem_Icc.mp hyT₂.1
    refine ⟨y, hyT₂.2, (blockIndexOf_eq_of_no_rightEndpoint hyIcc.1 fun z hqz hzy ⟨hzA, _⟩ ↦
      ?_).trans hq_idx⟩
    have := Finset.min'_le T₂ z
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqz, by omega⟩, hzA⟩); omega

private theorem genBlockSet_ordConnected {A : Set ℕ} {i x y z : ℕ}
    (hx : x ∈ A ∧ blockIndexOf A x = i) (hy : y ∈ A ∧ blockIndexOf A y = i)
    (hxz : x ≤ z) (hzy : z ≤ y) : z ∈ A ∧ blockIndexOf A z = i := by
  classical
  refine ⟨?_, le_antisymm (hy.2 ▸ blockIndexOf_mono A hzy) (hx.2 ▸ blockIndexOf_mono A hxz)⟩
  by_contra hzA
  have hlt_xz : x < z := Nat.lt_of_le_of_ne hxz fun h ↦ hzA (h ▸ hx.1)
  have hlt_zy : z < y := Nat.lt_of_le_of_ne hzy fun h ↦ hzA (h.symm ▸ hy.1)
  let T := (Finset.Icc (x + 1) z).filter (fun w ↦ w ∉ A)
  have hTne : T.Nonempty :=
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hzA⟩⟩
  let q := T.min' hTne
  have hqT := Finset.mem_filter.mp (Finset.min'_mem T hTne)
  have hqIcc := Finset.mem_Icc.mp hqT.1
  have hprev : q - 1 ∈ A := by
    rcases eq_or_lt_of_le hqIcc.1 with hqeq | hqgt
    · exact (by omega : q - 1 = x).symm ▸ hx.1
    · by_contra hpA
      have := Finset.min'_le T (q - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpA⟩); omega
  have hqeq : q - 1 + 1 = q := by omega
  have h1 : blockIndexOf A q = blockIndexOf A (q - 1) + 1 := by
    rw [← hqeq]; exact blockIndexOf_succ_of_rightEndpoint hprev (hqeq.symm ▸ hqT.2)
  have := blockIndexOf_mono A (by omega : x ≤ q - 1)
  have := blockIndexOf_mono A (by omega : q ≤ y); omega

private theorem compl_posIndices (a : ℕ → ℝ) : (posIndices a)ᶜ = negIndices a := by
  ext n; simp [Set.mem_compl_iff]

private theorem compl_negIndices (a : ℕ → ℝ) : (negIndices a)ᶜ = posIndices a := by
  ext n; rw [← compl_posIndices, compl_compl]

theorem HasAlternatingBlocks.posIndices_infinite {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    (posIndices a).Infinite := (hasAlternatingBlocks_def a).mp ha |>.1

theorem HasAlternatingBlocks.negIndices_infinite {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    (negIndices a).Infinite := (hasAlternatingBlocks_def a).mp ha |>.2

/-- Under `HasAlternatingBlocks a`, every positive block `posBlockSet a i` is finite. -/
theorem HasAlternatingBlocks.posBlockSet_finite {a : ℕ → ℝ}
    (ha : HasAlternatingBlocks a) (i : ℕ) : (posBlockSet a i).Finite := by
  rw [posBlockSet_def]
  have hc : (posIndices a)ᶜ.Infinite := by rw [compl_posIndices]; exact ha.negIndices_infinite
  simpa [mem_posIndices_iff] using genBlockSet_finite hc i

/-- Under `HasAlternatingBlocks a`, every negative block `negBlockSet a i` is finite. -/
theorem HasAlternatingBlocks.negBlockSet_finite {a : ℕ → ℝ}
    (ha : HasAlternatingBlocks a) (i : ℕ) : (negBlockSet a i).Finite := by
  rw [negBlockSet_def]
  have hc : (negIndices a)ᶜ.Infinite := by rw [compl_negIndices]; exact ha.posIndices_infinite
  simpa [mem_negIndices_iff] using genBlockSet_finite hc i

/-- Under `HasAlternatingBlocks a`, every positive block `posBlockSet a i` is nonempty. -/
theorem HasAlternatingBlocks.posBlockSet_nonempty {a : ℕ → ℝ}
    (ha : HasAlternatingBlocks a) (i : ℕ) : (posBlockSet a i).Nonempty := by
  rw [posBlockSet_def]
  simpa [mem_posIndices_iff] using genBlockSet_nonempty ha.posIndices_infinite
    (by rw [compl_posIndices]; exact ha.negIndices_infinite) i

/-- Under `HasAlternatingBlocks a`, every negative block `negBlockSet a i` is nonempty. -/
theorem HasAlternatingBlocks.negBlockSet_nonempty {a : ℕ → ℝ}
    (ha : HasAlternatingBlocks a) (i : ℕ) : (negBlockSet a i).Nonempty := by
  rw [negBlockSet_def]
  simpa [mem_negIndices_iff] using genBlockSet_nonempty ha.negIndices_infinite
    (by rw [compl_negIndices]; exact ha.posIndices_infinite) i

/-- Finite-set version of the `i`-th positive block of `a` (empty if infinite). -/
noncomputable def posBlock (a : ℕ → ℝ) (i : ℕ) : Finset ℕ := by
  classical exact if h : (posBlockSet a i).Finite then h.toFinset else ∅

/-- Unfolding identity for `posBlock` under a `Decidable` instance. -/
theorem posBlock_def (a : ℕ → ℝ) (i : ℕ) [Decidable (posBlockSet a i).Finite] :
    posBlock a i = if h : (posBlockSet a i).Finite then h.toFinset else ∅ := by
  classical unfold posBlock; split_ifs <;> rfl

theorem posBlock_eq_toFinset {a : ℕ → ℝ} {i : ℕ} (h : (posBlockSet a i).Finite) :
    posBlock a i = h.toFinset := by
  classical rw [posBlock_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Finite-set version of the `i`-th negative block of `a` (empty if infinite). -/
noncomputable def negBlock (a : ℕ → ℝ) (i : ℕ) : Finset ℕ := by
  classical exact if h : (negBlockSet a i).Finite then h.toFinset else ∅

/-- Unfolding identity for `negBlock` under a `Decidable` instance. -/
theorem negBlock_def (a : ℕ → ℝ) (i : ℕ) [Decidable (negBlockSet a i).Finite] :
    negBlock a i = if h : (negBlockSet a i).Finite then h.toFinset else ∅ := by
  classical unfold negBlock; split_ifs <;> rfl

theorem negBlock_eq_toFinset {a : ℕ → ℝ} {i : ℕ} (h : (negBlockSet a i).Finite) :
    negBlock a i = h.toFinset := by
  classical rw [negBlock_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Left endpoint (minimum index) of `posBlock a i`, or `0` if empty. -/
noncomputable def posBlockStart (a : ℕ → ℝ) (i : ℕ) : ℕ :=
  if h : (posBlock a i).Nonempty then (posBlock a i).min' h else 0

/-- Unfolding identity for `posBlockStart`. -/
theorem posBlockStart_def (a : ℕ → ℝ) (i : ℕ) :
    posBlockStart a i = if h : (posBlock a i).Nonempty then (posBlock a i).min' h else 0 := by rfl

/-- Right endpoint (maximum index) of `posBlock a i`, or `0` if empty. -/
noncomputable def posBlockEnd (a : ℕ → ℝ) (i : ℕ) : ℕ :=
  if h : (posBlock a i).Nonempty then (posBlock a i).max' h else 0

/-- Unfolding identity for `posBlockEnd`. -/
theorem posBlockEnd_def (a : ℕ → ℝ) (i : ℕ) :
    posBlockEnd a i = if h : (posBlock a i).Nonempty then (posBlock a i).max' h else 0 := by rfl

/-- Left endpoint (minimum index) of `negBlock a i`, or `0` if empty. -/
noncomputable def negBlockStart (a : ℕ → ℝ) (i : ℕ) : ℕ :=
  if h : (negBlock a i).Nonempty then (negBlock a i).min' h else 0

/-- Unfolding identity for `negBlockStart`. -/
theorem negBlockStart_def (a : ℕ → ℝ) (i : ℕ) :
    negBlockStart a i = if h : (negBlock a i).Nonempty then (negBlock a i).min' h else 0 := by rfl

/-- Right endpoint (maximum index) of `negBlock a i`, or `0` if empty. -/
noncomputable def negBlockEnd (a : ℕ → ℝ) (i : ℕ) : ℕ :=
  if h : (negBlock a i).Nonempty then (negBlock a i).max' h else 0

/-- Unfolding identity for `negBlockEnd`. -/
theorem negBlockEnd_def (a : ℕ → ℝ) (i : ℕ) :
    negBlockEnd a i = if h : (negBlock a i).Nonempty then (negBlock a i).max' h else 0 := by rfl

theorem coe_posBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    (posBlock a i : Set ℕ) = posBlockSet a i := by
  rw [posBlock_eq_toFinset (ha.posBlockSet_finite i), Set.Finite.coe_toFinset]

theorem mem_posBlock_iff {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i n : ℕ} :
    n ∈ posBlock a i ↔ n ∈ posBlockSet a i := by rw [← Finset.mem_coe, coe_posBlock ha i]

theorem coe_negBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    (negBlock a i : Set ℕ) = negBlockSet a i := by
  rw [negBlock_eq_toFinset (ha.negBlockSet_finite i), Set.Finite.coe_toFinset]

theorem mem_negBlock_iff {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i n : ℕ} :
    n ∈ negBlock a i ↔ n ∈ negBlockSet a i := by rw [← Finset.mem_coe, coe_negBlock ha i]

theorem posBlock_nonempty {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    (posBlock a i).Nonempty := by
  rw [← Finset.coe_nonempty, coe_posBlock ha i]; exact ha.posBlockSet_nonempty i

theorem negBlock_nonempty {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    (negBlock a i).Nonempty := by
  rw [← Finset.coe_nonempty, coe_negBlock ha i]; exact ha.negBlockSet_nonempty i

theorem posBlockStart_mem_posBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    posBlockStart a i ∈ posBlock a i := by
  have hne := posBlock_nonempty ha i
  rw [posBlockStart_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.min'_mem _ hne

theorem posBlockEnd_mem_posBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    posBlockEnd a i ∈ posBlock a i := by
  have hne := posBlock_nonempty ha i
  rw [posBlockEnd_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.max'_mem _ hne

theorem negBlockStart_mem_negBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    negBlockStart a i ∈ negBlock a i := by
  have hne := negBlock_nonempty ha i
  rw [negBlockStart_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.min'_mem _ hne

theorem negBlockEnd_mem_negBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    negBlockEnd a i ∈ negBlock a i := by
  have hne := negBlock_nonempty ha i
  rw [negBlockEnd_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.max'_mem _ hne

theorem posBlockStart_le_of_mem {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i n : ℕ}
    (hn : n ∈ posBlock a i) : posBlockStart a i ≤ n := by
  have hne := posBlock_nonempty ha i
  rw [posBlockStart_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.min'_le _ n hn

theorem le_posBlockEnd_of_mem {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i n : ℕ}
    (hn : n ∈ posBlock a i) : n ≤ posBlockEnd a i := by
  have hne := posBlock_nonempty ha i
  rw [posBlockEnd_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.le_max' _ n hn

theorem negBlockStart_le_of_mem {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i n : ℕ}
    (hn : n ∈ negBlock a i) : negBlockStart a i ≤ n := by
  have hne := negBlock_nonempty ha i
  rw [negBlockStart_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.min'_le _ n hn

theorem le_negBlockEnd_of_mem {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i n : ℕ}
    (hn : n ∈ negBlock a i) : n ≤ negBlockEnd a i := by
  have hne := negBlock_nonempty ha i
  rw [negBlockEnd_def, dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.le_max' _ n hn

theorem posBlockStart_le_posBlockEnd {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    posBlockStart a i ≤ posBlockEnd a i :=
  posBlockStart_le_of_mem ha (posBlockEnd_mem_posBlock ha i)

theorem negBlockStart_le_negBlockEnd {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    negBlockStart a i ≤ negBlockEnd a i :=
  negBlockStart_le_of_mem ha (negBlockEnd_mem_negBlock ha i)

theorem posBlock_eq_icc {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    posBlock a i = Finset.Icc (posBlockStart a i) (posBlockEnd a i) := by
  ext n; rw [Finset.mem_Icc]
  refine ⟨fun hn ↦ ⟨posBlockStart_le_of_mem ha hn, le_posBlockEnd_of_mem ha hn⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [mem_posBlock_iff ha, mem_posBlockSet_iff, ← mem_posIndices_iff]
  have hs := (mem_posBlock_iff ha).mp (posBlockStart_mem_posBlock ha i)
  have he := (mem_posBlock_iff ha).mp (posBlockEnd_mem_posBlock ha i)
  rw [mem_posBlockSet_iff, ← mem_posIndices_iff] at hs he
  exact genBlockSet_ordConnected hs he h1 h2

theorem negBlock_eq_icc {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    negBlock a i = Finset.Icc (negBlockStart a i) (negBlockEnd a i) := by
  ext n; rw [Finset.mem_Icc]
  refine ⟨fun hn ↦ ⟨negBlockStart_le_of_mem ha hn, le_negBlockEnd_of_mem ha hn⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [mem_negBlock_iff ha, mem_negBlockSet_iff, ← mem_negIndices_iff]
  have hs := (mem_negBlock_iff ha).mp (negBlockStart_mem_negBlock ha i)
  have he := (mem_negBlock_iff ha).mp (negBlockEnd_mem_negBlock ha i)
  rw [mem_negBlockSet_iff, ← mem_negIndices_iff] at hs he
  exact genBlockSet_ordConnected hs he h1 h2

theorem pos_of_mem_posBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i n : ℕ}
    (hn : n ∈ posBlock a i) : 0 < a n :=
  ((mem_posBlockSet_iff).mp ((mem_posBlock_iff ha).mp hn)).1

theorem nonpos_of_mem_negBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i n : ℕ}
    (hn : n ∈ negBlock a i) : a n ≤ 0 :=
  ((mem_negBlockSet_iff).mp ((mem_negBlock_iff ha).mp hn)).1

theorem posBlockEnd_succ_mem_negIndices {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    posBlockEnd a i + 1 ∈ negIndices a := by
  rw [← not_mem_posIndices_iff_mem_negIndices]; intro hpos
  have he := (mem_posBlockSet_iff).mp ((mem_posBlock_iff ha).mp (posBlockEnd_mem_posBlock ha i))
  have hidx : blockIndexOf (posIndices a) (posBlockEnd a i + 1) = i := by
    rw [blockIndexOf_succ_of_not_rightEndpoint (fun ⟨_, hn⟩ ↦ hn hpos), he.2]
  have := le_posBlockEnd_of_mem ha
    ((mem_posBlock_iff ha).mpr (mem_posBlockSet_iff.mpr ⟨mem_posIndices_iff.mp hpos, hidx⟩))
  omega

theorem negBlockEnd_succ_mem_posIndices {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    negBlockEnd a i + 1 ∈ posIndices a := by
  rw [mem_posIndices_iff]; by_contra! hle
  have he := (mem_negBlockSet_iff).mp ((mem_negBlock_iff ha).mp (negBlockEnd_mem_negBlock ha i))
  have hidx : blockIndexOf (negIndices a) (negBlockEnd a i + 1) = i := by
    rw [blockIndexOf_succ_of_not_rightEndpoint
      (fun ⟨_, hn⟩ ↦ hn (mem_negIndices_iff.mpr hle)), he.2]
  have := le_negBlockEnd_of_mem ha
    ((mem_negBlock_iff ha).mpr (mem_negBlockSet_iff.mpr ⟨hle, hidx⟩))
  omega

theorem blockIndexOf_posBlockEnd_succ {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    blockIndexOf (posIndices a) (posBlockEnd a i + 1) = i + 1 := by
  have he := (mem_posBlockSet_iff).mp ((mem_posBlock_iff ha).mp (posBlockEnd_mem_posBlock ha i))
  rw [blockIndexOf_succ_of_rightEndpoint (mem_posIndices_iff.mpr he.1)
    (not_mem_posIndices_iff_mem_negIndices.mpr (posBlockEnd_succ_mem_negIndices ha i)), he.2]

theorem blockIndexOf_negBlockEnd_succ {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    blockIndexOf (negIndices a) (negBlockEnd a i + 1) = i + 1 := by
  have he := (mem_negBlockSet_iff).mp ((mem_negBlock_iff ha).mp (negBlockEnd_mem_negBlock ha i))
  have hnot : negBlockEnd a i + 1 ∉ negIndices a := by
    rw [← not_mem_posIndices_iff_mem_negIndices, not_not]
    exact negBlockEnd_succ_mem_posIndices ha i
  rw [blockIndexOf_succ_of_rightEndpoint (mem_negIndices_iff.mpr he.1) hnot, he.2]

theorem posBlockEnd_lt_posBlockStart_of_lt {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i j : ℕ}
    (hij : i < j) : posBlockEnd a i < posBlockStart a j := by
  by_contra! hle
  have he := ((mem_posBlockSet_iff).mp ((mem_posBlock_iff ha).mp (posBlockEnd_mem_posBlock ha i))).2
  have hs :=
    ((mem_posBlockSet_iff).mp ((mem_posBlock_iff ha).mp (posBlockStart_mem_posBlock ha j))).2
  have := blockIndexOf_mono (posIndices a) hle; omega

theorem negBlockEnd_lt_negBlockStart_of_lt {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i j : ℕ}
    (hij : i < j) : negBlockEnd a i < negBlockStart a j := by
  by_contra! hle
  have he := ((mem_negBlockSet_iff).mp ((mem_negBlock_iff ha).mp (negBlockEnd_mem_negBlock ha i))).2
  have hs :=
    ((mem_negBlockSet_iff).mp ((mem_negBlock_iff ha).mp (negBlockStart_mem_negBlock ha j))).2
  have := blockIndexOf_mono (negIndices a) hle; omega

theorem strictMono_posBlockStart {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    StrictMono (posBlockStart a) :=
  fun i _ hij ↦ (posBlockStart_le_posBlockEnd ha i).trans_lt
    (posBlockEnd_lt_posBlockStart_of_lt ha hij)

theorem strictMono_posBlockEnd {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    StrictMono (posBlockEnd a) :=
  fun _ j hij ↦ (posBlockEnd_lt_posBlockStart_of_lt ha hij).trans_le
    (posBlockStart_le_posBlockEnd ha j)

theorem strictMono_negBlockStart {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    StrictMono (negBlockStart a) :=
  fun i _ hij ↦ (negBlockStart_le_negBlockEnd ha i).trans_lt
    (negBlockEnd_lt_negBlockStart_of_lt ha hij)

theorem strictMono_negBlockEnd {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    StrictMono (negBlockEnd a) :=
  fun _ j hij ↦ (negBlockEnd_lt_negBlockStart_of_lt ha hij).trans_le
    (negBlockStart_le_negBlockEnd ha j)

theorem pairwise_disjoint_posBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    Pairwise (Function.onFun Disjoint (posBlock a)) := fun i j hij ↦ by
  change Disjoint (posBlock a i) (posBlock a j)
  rw [← Finset.disjoint_coe, coe_posBlock ha i, coe_posBlock ha j]
  exact pairwise_disjoint_posBlockSet a hij

theorem pairwise_disjoint_negBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    Pairwise (Function.onFun Disjoint (negBlock a)) := fun i j hij ↦ by
  change Disjoint (negBlock a i) (negBlock a j)
  rw [← Finset.disjoint_coe, coe_negBlock ha i, coe_negBlock ha j]
  exact pairwise_disjoint_negBlockSet a hij

theorem disjoint_posBlock_negBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i j : ℕ) :
    Disjoint (posBlock a i) (negBlock a j) := by
  rw [← Finset.disjoint_coe, coe_posBlock ha i, coe_negBlock ha j]
  exact Disjoint.mono (posBlockSet_subset_posIndices a i) (negBlockSet_subset_negIndices a j)
    (posIndices_disjoint_negIndices a)

theorem iUnion_posBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    (⋃ i : ℕ, (posBlock a i : Set ℕ)) = posIndices a := by
  simp_rw [coe_posBlock ha]
  exact iUnion_posBlockSet a

theorem iUnion_negBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    (⋃ i : ℕ, (negBlock a i : Set ℕ)) = negIndices a := by
  simp_rw [coe_negBlock ha]
  exact iUnion_negBlockSet a

theorem posBlockSum_eq_sum_posBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    posBlockSum a i = ∑ n ∈ posBlock a i, a n := by
  rw [posBlockSum_eq_sum_toFinset (ha.posBlockSet_finite i),
    posBlock_eq_toFinset (ha.posBlockSet_finite i)]

theorem negBlockSum_eq_sum_negBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    negBlockSum a i = ∑ n ∈ negBlock a i, a n := by
  rw [negBlockSum_eq_sum_toFinset (ha.negBlockSet_finite i),
    negBlock_eq_toFinset (ha.negBlockSet_finite i)]

theorem posBlockSum_pos {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    0 < posBlockSum a i := by
  rw [posBlockSum_eq_sum_posBlock ha i]
  exact Finset.sum_pos (fun _ hn ↦ pos_of_mem_posBlock ha hn) (posBlock_nonempty ha i)

theorem negBlockSum_nonpos {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i : ℕ) :
    negBlockSum a i ≤ 0 := by
  rw [negBlockSum_eq_sum_negBlock ha i]
  exact Finset.sum_nonpos fun _ hn ↦ nonpos_of_mem_negBlock ha hn

theorem posBlockRangeSum_eq_sum {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i j : ℕ) :
    posBlockRangeSum a i j = ∑ k ∈ Finset.Icc i j, posBlockSum a k :=
  posBlockRangeSum_eq_sum_icc fun k _ ↦ ha.posBlockSet_finite k

theorem negBlockRangeSum_eq_sum {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i j : ℕ) :
    negBlockRangeSum a i j = ∑ k ∈ Finset.Icc i j, negBlockSum a k :=
  negBlockRangeSum_eq_sum_icc fun k _ ↦ ha.negBlockSet_finite k

theorem negBlockStart_zero {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (ha0 : a 0 ≤ 0) :
    negBlockStart a 0 = 0 := by
  have h0 : 0 ∈ negBlock a 0 :=
    (mem_negBlock_iff ha).mpr (mem_negBlockSet_iff.mpr ⟨ha0, blockIndexOf_zero (negIndices a)⟩)
  exact Nat.eq_zero_of_le_zero (negBlockStart_le_of_mem ha h0)

private theorem negBlockStart_succ_of_posBlockStart_eq {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    {i : ℕ} (hps : posBlockStart a i = negBlockEnd a i + 1) :
    negBlockStart a (i + 1) = posBlockEnd a i + 1 := by
  have hsub : ∀ m, negBlockEnd a i + 1 ≤ m → m ≤ posBlockEnd a i → m ∉ negIndices a :=
    fun m h1 h2 hm ↦ not_lt_of_ge (mem_negIndices_iff.mp hm) <| pos_of_mem_posBlock ha <| by
      rw [posBlock_eq_icc ha i, hps, Finset.mem_Icc]; exact ⟨h1, h2⟩
  have hle_p := posBlockStart_le_posBlockEnd ha i
  have hidx : blockIndexOf (negIndices a) (posBlockEnd a i + 1) = i + 1 :=
    (blockIndexOf_eq_of_no_rightEndpoint (by omega) fun m h1 h2 ⟨hmA, _⟩ ↦
      hsub m h1 (by omega) hmA).trans (blockIndexOf_negBlockEnd_succ ha i)
  have hmem : posBlockEnd a i + 1 ∈ negBlock a (i + 1) :=
    (mem_negBlock_iff ha).mpr (mem_negBlockSet_iff.mpr
      ⟨mem_negIndices_iff.mp (posBlockEnd_succ_mem_negIndices ha i), hidx⟩)
  refine le_antisymm (negBlockStart_le_of_mem ha hmem) ?_
  by_contra! hlt
  have hgt : negBlockEnd a i < negBlockStart a (i + 1) :=
    negBlockEnd_lt_negBlockStart_of_lt ha (by omega : i < i + 1)
  exact hsub (negBlockStart a (i + 1)) (by omega) (by omega)
    (mem_negIndices_iff.mpr (nonpos_of_mem_negBlock ha (negBlockStart_mem_negBlock ha (i + 1))))

private theorem alternating_endpoints_aux {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    (ha0 : a 0 ≤ 0) :
    ∀ i : ℕ, posBlockStart a i = negBlockEnd a i + 1 ∧
      negBlockStart a (i + 1) = posBlockEnd a i + 1 := by
  intro i
  induction i with
  | zero =>
    have hps0 : posBlockStart a 0 = negBlockEnd a 0 + 1 := by
      have hsub : ∀ m ≤ negBlockEnd a 0, m ∉ posIndices a := fun m hm ↦ by
        rw [not_mem_posIndices_iff_mem_negIndices, mem_negIndices_iff]
        refine nonpos_of_mem_negBlock ha (i := 0) ?_
        rw [negBlock_eq_icc ha 0, negBlockStart_zero ha ha0, Finset.mem_Icc]
        exact ⟨Nat.zero_le m, hm⟩
      have hidx : blockIndexOf (posIndices a) (negBlockEnd a 0 + 1) = 0 :=
        (blockIndexOf_eq_of_no_rightEndpoint (Nat.zero_le _) fun m _ hm ⟨hmA, _⟩ ↦
          hsub m (by omega) hmA).trans (blockIndexOf_zero (posIndices a))
      have hmem : negBlockEnd a 0 + 1 ∈ posBlock a 0 :=
        (mem_posBlock_iff ha).mpr (mem_posBlockSet_iff.mpr
          ⟨mem_posIndices_iff.mp (negBlockEnd_succ_mem_posIndices ha 0), hidx⟩)
      refine le_antisymm (posBlockStart_le_of_mem ha hmem) ?_
      by_contra! hlt
      exact hsub (posBlockStart a 0) (by omega)
        (mem_posIndices_iff.mpr (pos_of_mem_posBlock ha (posBlockStart_mem_posBlock ha 0)))
    exact ⟨hps0, negBlockStart_succ_of_posBlockStart_eq ha hps0⟩
  | succ i ih =>
    have hns_i : negBlockStart a (i + 1) = posBlockEnd a i + 1 := ih.2
    have hps : posBlockStart a (i + 1) = negBlockEnd a (i + 1) + 1 := by
      have hsub : ∀ m, posBlockEnd a i + 1 ≤ m → m ≤ negBlockEnd a (i + 1) → m ∉ posIndices a :=
        fun m h1 h2 hm ↦ not_lt_of_ge
          (nonpos_of_mem_negBlock ha (i := i + 1) (by
            rw [negBlock_eq_icc ha (i + 1), hns_i, Finset.mem_Icc]; exact ⟨h1, h2⟩))
          (mem_posIndices_iff.mp hm)
      have hle_n := negBlockStart_le_negBlockEnd ha (i + 1)
      have hidx : blockIndexOf (posIndices a) (negBlockEnd a (i + 1) + 1) = i + 1 :=
        (blockIndexOf_eq_of_no_rightEndpoint (by omega) fun m h1 h2 ⟨hmA, _⟩ ↦
          hsub m h1 (by omega) hmA).trans (blockIndexOf_posBlockEnd_succ ha i)
      have hmem : negBlockEnd a (i + 1) + 1 ∈ posBlock a (i + 1) :=
        (mem_posBlock_iff ha).mpr (mem_posBlockSet_iff.mpr
          ⟨mem_posIndices_iff.mp (negBlockEnd_succ_mem_posIndices ha (i + 1)), hidx⟩)
      refine le_antisymm (posBlockStart_le_of_mem ha hmem) ?_
      by_contra! hlt
      have hgt : posBlockEnd a i < posBlockStart a (i + 1) :=
        posBlockEnd_lt_posBlockStart_of_lt ha (by omega : i < i + 1)
      exact hsub (posBlockStart a (i + 1)) (by omega) (by omega)
        (mem_posIndices_iff.mpr (pos_of_mem_posBlock ha (posBlockStart_mem_posBlock ha (i + 1))))
    exact ⟨hps, negBlockStart_succ_of_posBlockStart_eq ha hps⟩

theorem posBlockStart_eq_negBlockEnd_succ {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    (ha0 : a 0 ≤ 0) (i : ℕ) : posBlockStart a i = negBlockEnd a i + 1 :=
  (alternating_endpoints_aux ha ha0 i).1

theorem negBlockStart_succ_eq_posBlockEnd_succ {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    (ha0 : a 0 ≤ 0) (i : ℕ) : negBlockStart a (i + 1) = posBlockEnd a i + 1 :=
  (alternating_endpoints_aux ha ha0 i).2

private theorem iic_pos_of_iic_neg {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (ha0 : a 0 ≤ 0)
    (i : ℕ) (hn : Finset.Iic (negBlockEnd a i) =
      (Finset.range (i + 1)).biUnion (negBlock a) ∪ (Finset.range i).biUnion (posBlock a)) :
    Finset.Iic (posBlockEnd a i) =
      (Finset.range (i + 1)).biUnion (negBlock a) ∪
        (Finset.range (i + 1)).biUnion (posBlock a) := by
  have hps := posBlockStart_eq_negBlockEnd_succ ha ha0 i
  have hple := posBlockStart_le_posBlockEnd ha i
  have hp_step : Finset.Iic (posBlockEnd a i) = Finset.Iic (negBlockEnd a i) ∪ posBlock a i := by
    ext x; rw [Finset.mem_Iic, Finset.mem_union, Finset.mem_Iic, posBlock_eq_icc ha i, hps,
      Finset.mem_Icc]; omega
  rw [hp_step, hn, Finset.range_add_one (n := i), Finset.biUnion_insert]
  ext x; simp [or_comm]

theorem iic_negBlockEnd_eq {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (ha0 : a 0 ≤ 0) (i : ℕ) :
    Finset.Iic (negBlockEnd a i) =
      (Finset.range (i + 1)).biUnion (negBlock a) ∪ (Finset.range i).biUnion (posBlock a) := by
  induction i with
  | zero =>
    have hn0 : Finset.Iic (negBlockEnd a 0) = negBlock a 0 := by
      rw [negBlock_eq_icc ha 0, negBlockStart_zero ha ha0]; ext x; simp
    simp [hn0]
  | succ i ih =>
    have hns := negBlockStart_succ_eq_posBlockEnd_succ ha ha0 i
    have hnle := negBlockStart_le_negBlockEnd ha (i + 1)
    have hn_step : Finset.Iic (negBlockEnd a (i + 1)) =
        Finset.Iic (posBlockEnd a i) ∪ negBlock a (i + 1) := by
      ext x; rw [Finset.mem_Iic, Finset.mem_union, Finset.mem_Iic, negBlock_eq_icc ha (i + 1), hns,
        Finset.mem_Icc]; omega
    rw [hn_step, iic_pos_of_iic_neg ha ha0 i ih, Finset.range_add_one (n := i + 1),
      Finset.biUnion_insert]
    ext x; simp [or_left_comm, or_comm]

theorem iic_posBlockEnd_eq {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (ha0 : a 0 ≤ 0) (i : ℕ) :
    Finset.Iic (posBlockEnd a i) =
      (Finset.range (i + 1)).biUnion (negBlock a) ∪ (Finset.range (i + 1)).biUnion (posBlock a) :=
  iic_pos_of_iic_neg ha ha0 i (iic_negBlockEnd_eq ha ha0 i)

theorem sum_biUnion_negBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (s : Finset ℕ) :
    (∑ n ∈ s.biUnion (negBlock a), a n) = ∑ k ∈ s, negBlockSum a k := by
  rw [Finset.sum_biUnion ((pairwise_disjoint_negBlock ha).set_pairwise _)]
  exact Finset.sum_congr rfl fun k _ ↦ (negBlockSum_eq_sum_negBlock ha k).symm

theorem sum_biUnion_posBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (s : Finset ℕ) :
    (∑ n ∈ s.biUnion (posBlock a), a n) = ∑ k ∈ s, posBlockSum a k := by
  rw [Finset.sum_biUnion ((pairwise_disjoint_posBlock ha).set_pairwise _)]
  exact Finset.sum_congr rfl fun k _ ↦ (posBlockSum_eq_sum_posBlock ha k).symm

private theorem disjoint_biUnion_negBlock_posBlock {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    (s t : Finset ℕ) : Disjoint (s.biUnion (negBlock a)) (t.biUnion (posBlock a)) := by
  rw [Finset.disjoint_biUnion_left]; intro u _
  rw [Finset.disjoint_biUnion_right]; intro v _; exact (disjoint_posBlock_negBlock ha v u).symm

theorem partialSumIic_negBlockEnd {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    (ha0 : a 0 ≤ 0) (i : ℕ) :
    partialSumIic a (negBlockEnd a i) =
      (∑ k ∈ Finset.range (i + 1), negBlockSum a k) + (∑ k ∈ Finset.range i, posBlockSum a k) := by
  rw [partialSumIic_def, iic_negBlockEnd_eq ha ha0 i,
    Finset.sum_union (disjoint_biUnion_negBlock_posBlock ha _ _),
    sum_biUnion_negBlock ha, sum_biUnion_posBlock ha]

theorem partialSumIic_posBlockEnd {a : ℕ → ℝ} (ha : HasAlternatingBlocks a)
    (ha0 : a 0 ≤ 0) (i : ℕ) :
    partialSumIic a (posBlockEnd a i) =
      (∑ k ∈ Finset.range (i + 1), negBlockSum a k) +
        (∑ k ∈ Finset.range (i + 1), posBlockSum a k) := by
  rw [partialSumIic_def, iic_posBlockEnd_eq ha ha0 i,
    Finset.sum_union (disjoint_biUnion_negBlock_posBlock ha _ _),
    sum_biUnion_negBlock ha, sum_biUnion_posBlock ha]

/-! ### Part B: Type R Initial-Segment Lemmas and Sandwich Inequalities -/

theorem mem_biUnion_range_posBlock_iff_lt {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {j x : ℕ}
    (hx : 0 < a x) :
    x ∈ (Finset.range j).biUnion (posBlock a) ↔ x < posBlockStart a j := by
  let m := blockIndexOf (posIndices a) x
  have hxm : x ∈ posBlock a m := (mem_posBlock_iff ha).mpr (mem_posBlockSet_iff.mpr ⟨hx, rfl⟩)
  have hmem_iff : x ∈ (Finset.range j).biUnion (posBlock a) ↔ m < j := by
    rw [Finset.mem_biUnion]
    refine ⟨fun ⟨k, hk, hxk⟩ ↦ ?_, fun hmj ↦ ⟨m, Finset.mem_range.mpr hmj, hxm⟩⟩
    have hkm : k = m := by
      by_contra hne; exact Finset.disjoint_left.mp (pairwise_disjoint_posBlock ha hne) hxk hxm
    exact hkm ▸ Finset.mem_range.mp hk
  rw [hmem_iff]
  refine ⟨fun hmj ↦ (le_posBlockEnd_of_mem ha hxm).trans_lt
    (posBlockEnd_lt_posBlockStart_of_lt ha hmj), fun hlt ↦ ?_⟩
  by_contra! hjm
  have := (strictMono_posBlockStart ha).monotone hjm
  have := posBlockStart_le_of_mem ha hxm; omega

theorem mem_biUnion_range_succ_posBlock_iff_le {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i x : ℕ}
    (hx : 0 < a x) :
    x ∈ (Finset.range (i + 1)).biUnion (posBlock a) ↔ x ≤ posBlockEnd a i := by
  let m := blockIndexOf (posIndices a) x
  have hxm : x ∈ posBlock a m := (mem_posBlock_iff ha).mpr (mem_posBlockSet_iff.mpr ⟨hx, rfl⟩)
  rw [mem_biUnion_range_posBlock_iff_lt ha hx]
  refine ⟨fun hlt ↦ (le_posBlockEnd_of_mem ha hxm).trans ((strictMono_posBlockEnd ha).monotone ?_),
    fun hle ↦ hle.trans_lt (posBlockEnd_lt_posBlockStart_of_lt ha (by omega : i < i + 1))⟩
  by_contra! him
  have := (strictMono_posBlockStart ha).monotone (by omega : i + 1 ≤ m)
  have := posBlockStart_le_of_mem ha hxm; omega

theorem mem_biUnion_range_negBlock_iff_lt {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {j z : ℕ}
    (hz : a z ≤ 0) :
    z ∈ (Finset.range j).biUnion (negBlock a) ↔ z < negBlockStart a j := by
  let m := blockIndexOf (negIndices a) z
  have hzm : z ∈ negBlock a m := (mem_negBlock_iff ha).mpr (mem_negBlockSet_iff.mpr ⟨hz, rfl⟩)
  have hmem_iff : z ∈ (Finset.range j).biUnion (negBlock a) ↔ m < j := by
    rw [Finset.mem_biUnion]
    refine ⟨fun ⟨k, hk, hzk⟩ ↦ ?_, fun hmj ↦ ⟨m, Finset.mem_range.mpr hmj, hzm⟩⟩
    have hkm : k = m := by
      by_contra hne; exact Finset.disjoint_left.mp (pairwise_disjoint_negBlock ha hne) hzk hzm
    exact hkm ▸ Finset.mem_range.mp hk
  rw [hmem_iff]
  refine ⟨fun hmj ↦ (le_negBlockEnd_of_mem ha hzm).trans_lt
    (negBlockEnd_lt_negBlockStart_of_lt ha hmj), fun hlt ↦ ?_⟩
  by_contra! hjm
  have := (strictMono_negBlockStart ha).monotone hjm
  have := negBlockStart_le_of_mem ha hzm; omega

theorem mem_biUnion_range_succ_negBlock_iff_le {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) {i z : ℕ}
    (hz : a z ≤ 0) :
    z ∈ (Finset.range (i + 1)).biUnion (negBlock a) ↔ z ≤ negBlockEnd a i := by
  let m := blockIndexOf (negIndices a) z
  have hzm : z ∈ negBlock a m := (mem_negBlock_iff ha).mpr (mem_negBlockSet_iff.mpr ⟨hz, rfl⟩)
  rw [mem_biUnion_range_negBlock_iff_lt ha hz]
  refine ⟨fun hlt ↦ (le_negBlockEnd_of_mem ha hzm).trans ((strictMono_negBlockEnd ha).monotone ?_),
    fun hle ↦ hle.trans_lt (negBlockEnd_lt_negBlockStart_of_lt ha (by omega : i < i + 1))⟩
  by_contra! him
  have := (strictMono_negBlockStart ha).monotone (by omega : i + 1 ≤ m)
  have := negBlockStart_le_of_mem ha hzm; omega

private theorem mem_image_range_iff_symm_lt (σ : Equiv.Perm ℕ) (k x : ℕ) :
    x ∈ (Finset.range k).image σ ↔ σ.symm x < k := by
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ by simpa using hm, fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩⟩

theorem IsTypeRPerm.lt_of_pos_notMem_image_range {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (hR : IsTypeRPerm a σ) {k x y : ℕ} (hx : x ∈ posIndices a)
    (hxS : x ∉ (Finset.range k).image σ) (hyS : y ∈ (Finset.range k).image σ) (hy : 0 < a y) :
    y < x := by
  rw [mem_posIndices_iff] at hx; rw [mem_image_range_iff_symm_lt] at hxS hyS; by_contra! hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact hxS hyS
  · exact hxS ((hR.symm_lt_of_pos hlt hx hy).trans hyS)

theorem IsTypeRPerm.lt_of_nonpos_notMem_image_range {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (hR : IsTypeRPerm a σ) {k y z : ℕ} (hy : y ∈ negIndices a)
    (hyS : y ∉ (Finset.range k).image σ) (hzS : z ∈ (Finset.range k).image σ) (hz : a z ≤ 0) :
    z < y := by
  rw [mem_negIndices_iff] at hy; rw [mem_image_range_iff_symm_lt] at hyS hzS; by_contra! hyz
  rcases eq_or_lt_of_le hyz with rfl | hlt
  · exact hyS hzS
  · exact hyS ((hR.symm_lt_of_nonpos hlt hy hz).trans hzS)

theorem IsTypeRPerm.mem_permPrefix_of_le_pos {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (hR : IsTypeRPerm a σ) {n x y : ℕ} (hy : y ∈ permPrefix σ n) (hypos : 0 < a y)
    (hxy : x ≤ y) (hxpos : 0 < a x) : x ∈ permPrefix σ n := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact hy
  · rw [mem_permPrefix_iff] at hy ⊢; exact (hR.symm_lt_of_pos hlt hxpos hypos).le.trans hy

theorem IsTypeRPerm.mem_permPrefix_of_le_nonpos {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (hR : IsTypeRPerm a σ) {n x y : ℕ} (hy : y ∈ permPrefix σ n) (hynonpos : a y ≤ 0)
    (hxy : x ≤ y) (hxnonpos : a x ≤ 0) : x ∈ permPrefix σ n := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact hy
  · rw [mem_permPrefix_iff] at hy ⊢; exact (hR.symm_lt_of_nonpos hlt hxnonpos hynonpos).le.trans hy

theorem filter_nonpos_permPrefix_negBlockEnd {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (ha : HasAlternatingBlocks a) (hR : IsTypeRPerm a σ) (i : ℕ) :
    (permPrefix σ (σ.symm (negBlockEnd a i))).filter (fun x ↦ a x ≤ 0) =
      (Finset.range (i + 1)).biUnion (negBlock a) := by
  let m := negBlockEnd a i
  have hm_nonpos : a m ≤ 0 := nonpos_of_mem_negBlock ha (negBlockEnd_mem_negBlock ha i)
  have hm_mem : m ∈ permPrefix σ (σ.symm m) := mem_permPrefix_iff.mpr le_rfl
  ext z; rw [Finset.mem_filter]
  refine ⟨fun ⟨hzF, hz⟩ ↦ (mem_biUnion_range_succ_negBlock_iff_le ha hz).mpr ?_, fun hzB ↦ ?_⟩
  · by_contra! hgt
    have := hR.symm_lt_of_nonpos hgt hm_nonpos hz; have := mem_permPrefix_iff.mp hzF; omega
  · obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hzB
    have hz : a z ≤ 0 := nonpos_of_mem_negBlock ha hzk
    exact ⟨hR.mem_permPrefix_of_le_nonpos hm_mem hm_nonpos
      ((mem_biUnion_range_succ_negBlock_iff_le ha hz).mp hzB) hz, hz⟩

theorem filter_nonpos_image_range_of_eq_negBlockStart {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (ha : HasAlternatingBlocks a) (hR : IsTypeRPerm a σ) {k j : ℕ}
    (hσk : σ k = negBlockStart a j) :
    ((Finset.range k).image σ).filter (fun z ↦ a z ≤ 0) =
      (Finset.range j).biUnion (negBlock a) := by
  let y := negBlockStart a j
  have hy_nonpos : a y ≤ 0 := nonpos_of_mem_negBlock ha (negBlockStart_mem_negBlock ha j)
  have hsymm_y : σ.symm y = k := by
    change σ.symm (negBlockStart a j) = k; rw [← hσk, σ.symm_apply_apply]
  have hy_notMem : y ∉ (Finset.range k).image σ := by rw [mem_image_range_iff_symm_lt]; omega
  ext z; rw [Finset.mem_filter]
  refine ⟨fun ⟨hzS, hz⟩ ↦ (mem_biUnion_range_negBlock_iff_lt ha hz).mpr
    (hR.lt_of_nonpos_notMem_image_range (mem_negIndices_iff.mpr hy_nonpos) hy_notMem hzS hz),
    fun hzB ↦ ?_⟩
  obtain ⟨m, _, hzm⟩ := Finset.mem_biUnion.mp hzB
  have hz : a z ≤ 0 := nonpos_of_mem_negBlock ha hzm
  refine ⟨(mem_image_range_iff_symm_lt σ k z).mpr ?_, hz⟩
  rw [← hsymm_y]
  exact hR.symm_lt_of_nonpos ((mem_biUnion_range_negBlock_iff_lt ha hz).mp hzB) hz hy_nonpos

theorem filter_pos_image_range_of_eq_posBlockStart {a : ℕ → ℝ} {σ : Equiv.Perm ℕ}
    (ha : HasAlternatingBlocks a) (hR : IsTypeRPerm a σ) {k j : ℕ}
    (hσk : σ k = posBlockStart a j) :
    ((Finset.range k).image σ).filter (fun x ↦ 0 < a x) =
      (Finset.range j).biUnion (posBlock a) := by
  let y := posBlockStart a j
  have hy_pos : 0 < a y := pos_of_mem_posBlock ha (posBlockStart_mem_posBlock ha j)
  have hsymm_y : σ.symm y = k := by
    change σ.symm (posBlockStart a j) = k; rw [← hσk, σ.symm_apply_apply]
  have hy_notMem : y ∉ (Finset.range k).image σ := by rw [mem_image_range_iff_symm_lt]; omega
  ext x; rw [Finset.mem_filter]
  refine ⟨fun ⟨hxS, hx⟩ ↦ (mem_biUnion_range_posBlock_iff_lt ha hx).mpr
    (hR.lt_of_pos_notMem_image_range (mem_posIndices_iff.mpr hy_pos) hy_notMem hxS hx),
    fun hxB ↦ ?_⟩
  obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp hxB
  have hx : 0 < a x := pos_of_mem_posBlock ha hxm
  refine ⟨(mem_image_range_iff_symm_lt σ k x).mpr ?_, hx⟩
  rw [← hsymm_y]
  exact hR.symm_lt_of_pos ((mem_biUnion_range_posBlock_iff_lt ha hx).mp hxB) hx hy_pos

private theorem card_le_finsetBlockCount_of_strict_sep {F : Finset ℕ} (M : ℕ) (g : ℕ → Finset ℕ)
    (hne : ∀ u < M, (g u).Nonempty) (hsub : (Finset.range M).biUnion g = F)
    (hgap : ∀ u v, u < v → v < M → ∀ x ∈ g u, ∀ y ∈ g v, x + 1 < y) :
    M ≤ finsetBlockCount F := by
  rw [← Finset.card_range M]
  refine card_le_finsetBlockCount_of_separated_subsets (Finset.range M) g
    (fun u hu ↦ hne u (Finset.mem_range.mp hu)) hsub fun u hu v hv huv ↦ ?_
  rw [Finset.mem_range] at hu hv
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · refine ⟨Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_, fun x hxu hx1 ↦ ?_⟩
    · have := hgap u v hlt hv x hxu x hxv; omega
    · have := hgap u v hlt hv x hxu (x + 1) hx1; omega
  · refine ⟨Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_, fun x hxu hx1 ↦ ?_⟩
    · have := hgap v u hgt hu x hxv x hxu; omega
    · have := hgap v u hgt hu (x + 1) hx1 x hxu; omega

/-- Sandwich bounds for the permuted partial sum `permutedSumUpTo a σ (negBlockEnd a i)` at the
right endpoint of the `i`-th negative block under a Type R permutation `σ` with bounded block
number `C` when `a 0 ≤ 0`. -/
theorem permutedSumUpTo_negBlockEnd_bounds {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} {C : ℕ}
    (ha : HasAlternatingBlocks a) (ha0 : a 0 ≤ 0)
    (hR : IsTypeRPerm a σ) (hB : IsBoundedBlockNumber σ C) (i : ℕ) :
    (∑ k ∈ Finset.range (i + 1), negBlockSum a k) +
        (∑ k ∈ Finset.range (i + 1 - C), posBlockSum a k) ≤
      permutedSumUpTo a σ (negBlockEnd a i) ∧
    permutedSumUpTo a σ (negBlockEnd a i) ≤
      (∑ k ∈ Finset.range (i + 1), negBlockSum a k) +
        (∑ k ∈ Finset.range (i + C), posBlockSum a k) := by
  let m := negBlockEnd a i
  let F := permPrefix σ (σ.symm m)
  have hF_cnt : finsetBlockCount F ≤ C := hB.finsetBlockCount_permPrefix_le (σ.symm m)
  have hC1 : 1 ≤ C := hB.one_le
  have hF_neg : F.filter (fun x ↦ a x ≤ 0) = (Finset.range (i + 1)).biUnion (negBlock a) :=
    filter_nonpos_permPrefix_negBlockEnd ha hR i
  have hsum_split : permutedSumUpTo a σ m =
      (∑ k ∈ Finset.range (i + 1), negBlockSum a k) + ∑ x ∈ F.filter (fun x ↦ 0 < a x), a x := by
    rw [permutedSumUpTo_eq_sum_permPrefix,
      ← Finset.sum_filter_add_sum_filter_not F (fun x ↦ a x ≤ 0) a]
    simp only [not_le]; rw [hF_neg, sum_biUnion_negBlock ha]
  rw [hsum_split]
  refine ⟨add_le_add_right ?_ _, add_le_add_right ?_ _⟩
  · by_cases hCi : C ≤ i
    · have hq_mem : posBlockEnd a (i - C) ∈ F := by
        by_contra hq_notMem
        let q := posBlockEnd a (i - C)
        have hq_pos : 0 < a q := pos_of_mem_posBlock ha (posBlockEnd_mem_posBlock ha (i - C))
        have hpos_lt_q : ∀ x ∈ F, 0 < a x → x < q := fun x hxF hxpos ↦ by
          by_contra! hqx; exact hq_notMem (hR.mem_permPrefix_of_le_pos hxF hxpos hqx hq_pos)
        let g : ℕ → Finset ℕ := fun u ↦
          if u = 0 then F.filter (fun x ↦ x < q) else negBlock a (i - C + u)
        have h0_mem_F : 0 ∈ F := by
          have h0B : 0 ∈ (Finset.range (i + 1)).biUnion (negBlock a) :=
            Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega),
              (mem_negBlock_iff ha).mpr
                (mem_negBlockSet_iff.mpr ⟨ha0, blockIndexOf_zero (negIndices a)⟩)⟩
          rw [← hF_neg] at h0B; exact (Finset.mem_filter.mp h0B).1
        have h0_lt_q : 0 < q := by
          have := posBlockStart_eq_negBlockEnd_succ ha ha0 (i - C)
          have := posBlockStart_le_posBlockEnd ha (i - C); omega
        have hne : ∀ u < C + 1, (g u).Nonempty := fun u _ ↦ by
          by_cases hu0 : u = 0
          · subst hu0; simp only [g, ↓reduceIte]
            exact ⟨0, Finset.mem_filter.mpr ⟨h0_mem_F, h0_lt_q⟩⟩
          · simp only [g, hu0, ↓reduceIte]; exact negBlock_nonempty ha _
        have hsub : (Finset.range (C + 1)).biUnion g = F := by
          ext x; rw [Finset.mem_biUnion]
          refine ⟨fun ⟨u, hu, hxu⟩ ↦ ?_, fun hxF ↦ ?_⟩
          · rw [Finset.mem_range] at hu
            by_cases hu0 : u = 0
            · subst hu0; simp only [g, ↓reduceIte, Finset.mem_filter] at hxu; exact hxu.1
            · simp only [g, hu0, ↓reduceIte] at hxu
              have hFB : x ∈ (Finset.range (i + 1)).biUnion (negBlock a) :=
                Finset.mem_biUnion.mpr ⟨i - C + u, Finset.mem_range.mpr (by omega), hxu⟩
              rw [← hF_neg] at hFB; exact (Finset.mem_filter.mp hFB).1
          · rcases lt_or_ge 0 (a x) with hxpos | hxneg
            · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
              simp only [g, ↓reduceIte, Finset.mem_filter]; exact ⟨hxF, hpos_lt_q x hxF hxpos⟩
            · have hxB : x ∈ (Finset.range (i + 1)).biUnion (negBlock a) := by
                rw [← hF_neg]; exact Finset.mem_filter.mpr ⟨hxF, hxneg⟩
              obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hxB
              rw [Finset.mem_range] at hk
              by_cases hki : k ≤ i - C
              · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
                simp only [g, ↓reduceIte, Finset.mem_filter]
                have := le_negBlockEnd_of_mem ha hxk
                have := (strictMono_negBlockEnd ha).monotone hki
                have := posBlockStart_eq_negBlockEnd_succ ha ha0 (i - C)
                have := posBlockStart_le_posBlockEnd ha (i - C); exact ⟨hxF, by omega⟩
              · refine ⟨k - (i - C), Finset.mem_range.mpr (by omega), ?_⟩
                have hne0 : k - (i - C) ≠ 0 := by omega
                simp only [g, hne0, ↓reduceIte]
                exact (by omega : i - C + (k - (i - C)) = k).symm ▸ hxk
        have hgap : ∀ u v, u < v → v < C + 1 → ∀ x ∈ g u, ∀ y ∈ g v, x + 1 < y := by
          intro u v huv hv x hxu y hyv
          have hv0 : v ≠ 0 := by omega
          simp only [g, hv0, ↓reduceIte] at hyv
          have hy_ge : negBlockStart a (i - C + v) ≤ y := negBlockStart_le_of_mem ha hyv
          by_cases hu0 : u = 0
          · subst hu0; simp only [g, ↓reduceIte, Finset.mem_filter] at hxu
            have := (strictMono_negBlockStart ha).monotone (by omega : i - C + 1 ≤ i - C + v)
            have h2 := negBlockStart_succ_eq_posBlockEnd_succ ha ha0 (i - C)
            have : x < q := hxu.2; change negBlockStart a (i - C + 1) = q + 1 at h2; omega
          · simp only [g, hu0, ↓reduceIte] at hxu
            have := le_negBlockEnd_of_mem ha hxu
            have := posBlockStart_eq_negBlockEnd_succ ha ha0 (i - C + u)
            have := posBlockStart_le_posBlockEnd ha (i - C + u)
            have := negBlockStart_succ_eq_posBlockEnd_succ ha ha0 (i - C + u)
            have := (strictMono_negBlockStart ha).monotone (by omega : i - C + u + 1 ≤ i - C + v)
            omega
        have := card_le_finsetBlockCount_of_strict_sep (C + 1) g hne hsub hgap; omega
      have hsub_pos : (Finset.range (i + 1 - C)).biUnion (posBlock a) ⊆
          F.filter (fun x ↦ 0 < a x) := fun x hxB ↦ by
        rw [(by omega : i + 1 - C = (i - C) + 1)] at hxB
        obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hxB
        have hxpos : 0 < a x := pos_of_mem_posBlock ha hxk
        exact Finset.mem_filter.mpr ⟨hR.mem_permPrefix_of_le_pos hq_mem
          (pos_of_mem_posBlock ha (posBlockEnd_mem_posBlock ha (i - C)))
          ((mem_biUnion_range_succ_posBlock_iff_le ha hxpos).mp hxB) hxpos, hxpos⟩
      rw [← sum_biUnion_posBlock ha]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_pos
        fun _ hx _ ↦ le_of_lt (Finset.mem_filter.mp hx).2
    · rw [(by omega : i + 1 - C = 0), Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ hx ↦ le_of_lt (Finset.mem_filter.mp hx).2
  · have hp_notMem : posBlockStart a (i + C) ∉ F := by
      intro hp_mem
      let p := posBlockStart a (i + C)
      have hp_pos : 0 < a p := pos_of_mem_posBlock ha (posBlockStart_mem_posBlock ha (i + C))
      have hpos_in_F : ∀ k < i + C, posBlock a k ⊆ F := fun k hk x hxk ↦ by
        have hxpos : 0 < a x := pos_of_mem_posBlock ha hxk
        exact hR.mem_permPrefix_of_le_pos hp_mem hp_pos
          ((mem_biUnion_range_posBlock_iff_lt ha hxpos).mp
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, hxk⟩)).le hxpos
      let g : ℕ → Finset ℕ := fun u ↦
        if u = 0 then Finset.Iic (posBlockEnd a i)
        else if u < C then posBlock a (i + u) else F.filter (fun x ↦ p ≤ x)
      have hg0_sub : Finset.Iic (posBlockEnd a i) ⊆ F := by
        rw [iic_posBlockEnd_eq ha ha0 i]; intro x hx
        rcases Finset.mem_union.mp hx with hxn | hxp'
        · rw [← hF_neg] at hxn; exact (Finset.mem_filter.mp hxn).1
        · obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hxp'
          exact hpos_in_F k (by have := Finset.mem_range.mp hk; omega) hxk
      have hne : ∀ u < C + 1, (g u).Nonempty := fun u _ ↦ by
        by_cases hu0 : u = 0
        · subst hu0; simp only [g, ↓reduceIte]; exact ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
        · by_cases huC : u < C
          · simp only [g, hu0, huC, ↓reduceIte]; exact posBlock_nonempty ha _
          · simp only [g, hu0, huC, ↓reduceIte]; exact ⟨p, Finset.mem_filter.mpr ⟨hp_mem, le_rfl⟩⟩
      have hsub : (Finset.range (C + 1)).biUnion g = F := by
        ext x; rw [Finset.mem_biUnion]
        refine ⟨fun ⟨u, hu, hxu⟩ ↦ ?_, fun hxF ↦ ?_⟩
        · rw [Finset.mem_range] at hu
          by_cases hu0 : u = 0
          · subst hu0; simp only [g, ↓reduceIte] at hxu; exact hg0_sub hxu
          · by_cases huC : u < C
            · simp only [g, hu0, huC, ↓reduceIte] at hxu; exact hpos_in_F (i + u) (by omega) hxu
            · simp only [g, hu0, huC, ↓reduceIte, Finset.mem_filter] at hxu; exact hxu.1
        · by_cases hxi : x ≤ posBlockEnd a i
          · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [g, ↓reduceIte, Finset.mem_Iic]; exact hxi
          · by_cases hpx : p ≤ x
            · refine ⟨C, Finset.mem_range.mpr (by omega), ?_⟩
              have hC0 : C ≠ 0 := by omega
              simp only [g, hC0, lt_irrefl C, ↓reduceIte, Finset.mem_filter]; exact ⟨hxF, hpx⟩
            · have hxpos : 0 < a x := by
                by_contra! hxneg
                have hxB : x ∈ (Finset.range (i + 1)).biUnion (negBlock a) := by
                  rw [← hF_neg]; exact Finset.mem_filter.mpr ⟨hxF, hxneg⟩
                have := (mem_biUnion_range_succ_negBlock_iff_le ha hxneg).mp hxB
                have := posBlockStart_eq_negBlockEnd_succ ha ha0 i
                have := posBlockStart_le_posBlockEnd ha i; omega
              obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp
                ((mem_biUnion_range_posBlock_iff_lt ha (j := i + C) hxpos).mpr (by omega))
              rw [Finset.mem_range] at hk
              have hik : i < k := by
                by_contra! hki
                have := le_posBlockEnd_of_mem ha hxk
                have := (strictMono_posBlockEnd ha).monotone hki; omega
              refine ⟨k - i, Finset.mem_range.mpr (by omega), ?_⟩
              have hne0 : k - i ≠ 0 := by omega
              have hltC : k - i < C := by omega
              simp only [g, hne0, hltC, ↓reduceIte]; exact (by omega : i + (k - i) = k).symm ▸ hxk
      have hgap : ∀ u v, u < v → v < C + 1 → ∀ x ∈ g u, ∀ y ∈ g v, x + 1 < y := by
        intro u v huv hv x hxu y hyv
        have hx_le : x ≤ posBlockEnd a (i + u) := by
          by_cases hu0 : u = 0
          · subst hu0; simp only [g, ↓reduceIte, Finset.mem_Iic] at hxu; simpa using hxu
          · have huC : u < C := by omega
            simp only [g, hu0, huC, ↓reduceIte] at hxu; exact le_posBlockEnd_of_mem ha hxu
        have hv0 : v ≠ 0 := by omega
        have hy_ge : posBlockStart a (i + v) ≤ y := by
          by_cases hvC : v < C
          · simp only [g, hv0, hvC, ↓reduceIte] at hyv; exact posBlockStart_le_of_mem ha hyv
          · have hv_eq : v = C := by omega
            have hC0 : C ≠ 0 := by omega
            rw [hv_eq] at hyv ⊢
            simp only [g, hC0, lt_irrefl C, ↓reduceIte, Finset.mem_filter] at hyv; exact hyv.2
        have := (strictMono_posBlockStart ha).monotone (by omega : i + u + 1 ≤ i + v)
        have := posBlockStart_eq_negBlockEnd_succ ha ha0 (i + u + 1)
        have := negBlockStart_le_negBlockEnd ha (i + u + 1)
        have := negBlockStart_succ_eq_posBlockEnd_succ ha ha0 (i + u); omega
      have := card_le_finsetBlockCount_of_strict_sep (C + 1) g hne hsub hgap; omega
    have hsub_pos : F.filter (fun x ↦ 0 < a x) ⊆
        (Finset.range (i + C)).biUnion (posBlock a) := fun x hxF ↦ by
      rw [Finset.mem_filter] at hxF
      refine (mem_biUnion_range_posBlock_iff_lt ha hxF.2).mpr ?_
      by_contra! hle
      exact hp_notMem (hR.mem_permPrefix_of_le_pos hxF.1 hxF.2 hle
        (pos_of_mem_posBlock ha (posBlockStart_mem_posBlock ha (i + C))))
    rw [← sum_biUnion_posBlock ha]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_pos fun x hx _ ↦ by
      obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx; exact le_of_lt (pos_of_mem_posBlock ha hxk)

/-- Range-sum formulation of `permutedSumUpTo_negBlockEnd_bounds` when `C ≤ i`. -/
theorem permutedSumUpTo_negBlockEnd_rangeSum_bounds {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} {C i : ℕ}
    (ha : HasAlternatingBlocks a) (ha0 : a 0 ≤ 0)
    (hR : IsTypeRPerm a σ) (hB : IsBoundedBlockNumber σ C) (hCi : C ≤ i) :
    negBlockRangeSum a 0 i + posBlockRangeSum a 0 (i - C) ≤
      permutedSumUpTo a σ (negBlockEnd a i) ∧
    permutedSumUpTo a σ (negBlockEnd a i) ≤
      negBlockRangeSum a 0 i + posBlockRangeSum a 0 (i + C - 1) := by
  have hC1 : 1 ≤ C := hB.one_le
  have h1 : Finset.Icc 0 i = Finset.range (i + 1) := by ext k; simp
  have h2 : Finset.Icc 0 (i - C) = Finset.range (i + 1 - C) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  have h3 : Finset.Icc 0 (i + C - 1) = Finset.range (i + C) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [negBlockRangeSum_eq_sum ha 0 i, posBlockRangeSum_eq_sum ha 0 (i - C),
    posBlockRangeSum_eq_sum ha 0 (i + C - 1), h1, h2, h3]
  exact permutedSumUpTo_negBlockEnd_bounds ha ha0 hR hB i

/-- Lower bound relating `permutedSumUpTo a σ (negBlockEnd a i)` to the original partial sum
`partialSumIic a (posBlockEnd a (i - C))` and trailing negative block sum for `C ≤ i`. -/
theorem permutedSumUpTo_negBlockEnd_orig_lower {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} {C i : ℕ}
    (ha : HasAlternatingBlocks a) (ha0 : a 0 ≤ 0)
    (hR : IsTypeRPerm a σ) (hB : IsBoundedBlockNumber σ C) (hCi : C ≤ i) :
    partialSumIic a (posBlockEnd a (i - C)) + negBlockRangeSum a (i - C + 1) i ≤
      permutedSumUpTo a σ (negBlockEnd a i) := by
  have hsplit : Finset.range (i + 1) = Finset.range (i - C + 1) ∪ Finset.Icc (i - C + 1) i := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (i - C + 1)) (Finset.Icc (i - C + 1) i) := by
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
  have hlow := (permutedSumUpTo_negBlockEnd_bounds ha ha0 hR hB i).1
  rw [partialSumIic_posBlockEnd ha ha0 (i - C), negBlockRangeSum_eq_sum ha (i - C + 1) i]
  rw [hsplit, Finset.sum_union hdisj, ← (by omega : i - C + 1 = i + 1 - C)] at hlow; linarith

/-- Upper bound relating `permutedSumUpTo a σ (negBlockEnd a i)` to the original partial sum
`partialSumIic a (negBlockEnd a i)` and leading positive block sum for every `i : ℕ`. -/
theorem permutedSumUpTo_negBlockEnd_orig_upper {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} {C : ℕ}
    (ha : HasAlternatingBlocks a) (ha0 : a 0 ≤ 0)
    (hR : IsTypeRPerm a σ) (hB : IsBoundedBlockNumber σ C) (i : ℕ) :
    permutedSumUpTo a σ (negBlockEnd a i) ≤
      partialSumIic a (negBlockEnd a i) + posBlockRangeSum a i (i + C - 1) := by
  have hC1 : 1 ≤ C := hB.one_le
  have hsplit : Finset.range (i + C) = Finset.range i ∪ Finset.Icc i (i + C - 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range i) (Finset.Icc i (i + C - 1)) := by
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
  have hupp := (permutedSumUpTo_negBlockEnd_bounds ha ha0 hR hB i).2
  rw [partialSumIic_negBlockEnd ha ha0 i, posBlockRangeSum_eq_sum ha i (i + C - 1)]
  rw [hsplit, Finset.sum_union hdisj] at hupp; linarith

/-! ### Part C: Prepending Zero Without Loss of Generality -/

/-- Prepends `0` at index `0` to `a : ℕ → ℝ`, shifting all original terms up by `1` so that the
resulting series begins with a nonpositive term while preserving its behavior. -/
def prependZero (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a n

/-- Unfolding identity for `prependZero`. -/
theorem prependZero_def (a : ℕ → ℝ) (n : ℕ) :
    prependZero a n = match n with | 0 => 0 | k + 1 => a k := by cases n <;> rfl

@[simp]
theorem prependZero_zero (a : ℕ → ℝ) : prependZero a 0 = 0 := by rfl

@[simp]
theorem prependZero_succ (a : ℕ → ℝ) (n : ℕ) : prependZero a (n + 1) = a n := by rfl

theorem prependZero_zero_nonpos (a : ℕ → ℝ) : prependZero a 0 ≤ 0 := by simp

theorem partialSum_prependZero_succ (a : ℕ → ℝ) (n : ℕ) :
    partialSum (prependZero a) (n + 1) = partialSum a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [partialSum_succ, ih, prependZero_succ, partialSum_succ]

theorem seriesTendsto_prependZero_iff {a : ℕ → ℝ} {L : ℝ} :
    SeriesTendsto (prependZero a) L ↔ SeriesTendsto a L := by
  rw [seriesTendsto_def, seriesTendsto_def, ← Filter.tendsto_add_atTop_iff_nat 1]
  simp_rw [partialSum_prependZero_succ]

theorem seriesConverges_prependZero_iff {a : ℕ → ℝ} :
    SeriesConverges (prependZero a) ↔ SeriesConverges a := by
  simp_rw [seriesConverges_def, seriesTendsto_prependZero_iff]

theorem seriesDiverges_prependZero_iff {a : ℕ → ℝ} :
    SeriesDiverges (prependZero a) ↔ SeriesDiverges a := by
  simp_rw [seriesDiverges_def, seriesConverges_prependZero_iff]

private def liftPerm (σ : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun | 0 => 0 | k + 1 => σ k + 1
  invFun | 0 => 0 | m + 1 => σ.symm m + 1
  left_inv := by rintro (_ | k) <;> simp
  right_inv := by rintro (_ | m) <;> simp

private theorem comp_liftPerm (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) :
    prependZero a ∘ liftPerm σ = prependZero (a ∘ σ) := by ext (_ | k) <;> rfl

private theorem isTypeRPerm_liftPerm {a : ℕ → ℝ} {σ : Equiv.Perm ℕ} (hR : IsTypeRPerm a σ) :
    IsTypeRPerm (prependZero a) (liftPerm σ) := by
  rw [isTypeRPerm_def] at hR ⊢; rintro (_ | i) (_ | j) hij hsign
  · simp [liftPerm] at hij
  · exact Nat.zero_lt_succ j
  · simp [liftPerm] at hij
  · simp only [liftPerm, Equiv.coe_fn_mk, add_lt_add_iff_right, prependZero_succ] at hij hsign
    exact Nat.succ_lt_succ (hR i j hij hsign)

private theorem hasBoundedBlockNumber_liftPerm {σ : Equiv.Perm ℕ} (hB : HasBoundedBlockNumber σ) :
    HasBoundedBlockNumber (liftPerm σ) := by
  obtain ⟨C, hC⟩ := (hasBoundedBlockNumber_def σ).mp hB
  rw [hasBoundedBlockNumber_def]; refine ⟨C + 1, (isBoundedBlockNumber_def _ _).mpr ?_⟩
  rintro (_ | m)
  · simp
  · rw [blockNumberSeq_def]
    have hpre : permPrefix (liftPerm σ) (m + 1) = {0} ∪ (permPrefix σ m).image (· + 1) := by
      ext x; simp only [permPrefix_eq_image_range_succ, Finset.mem_image, Finset.mem_range,
        Finset.mem_union, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨_ | k, hk, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨σ k, ⟨k, by omega, rfl⟩, rfl⟩
      · rcases h with rfl | ⟨_, ⟨k, hk, rfl⟩, rfl⟩ <;> [exact ⟨0, by omega, rfl⟩;
          exact ⟨k + 1, by omega, rfl⟩]
    have hle := finsetBlockCount_union_le {0} ((permPrefix σ m).image (· + 1))
    rw [hpre]; rw [finsetBlockCount_singleton, finsetBlockCount_image_add_right] at hle
    have := hC.finsetBlockCount_permPrefix_le m; omega

private def dropPerm (τ : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun k := if k < τ.symm 0 then τ k - 1 else τ (k + 1) - 1
  invFun m := if τ.symm (m + 1) < τ.symm 0 then τ.symm (m + 1) else τ.symm (m + 1) - 1
  left_inv k := by
    dsimp only; by_cases hk : k < τ.symm 0
    · have : τ k ≠ 0 := fun h ↦ by have := congrArg τ.symm h; simp at this; omega
      simp [hk, (by omega : τ k - 1 + 1 = τ k)]
    · have : τ (k + 1) ≠ 0 := fun h ↦ by have := congrArg τ.symm h; simp at this; omega
      simp [hk, (by omega : τ (k + 1) - 1 + 1 = τ (k + 1))]; omega
  right_inv m := by
    dsimp only; have : τ.symm (m + 1) ≠ τ.symm 0 := fun h ↦ by have := τ.symm.injective h; omega
    by_cases hm : τ.symm (m + 1) < τ.symm 0
    · simp [hm]
    · simp [hm, (by omega : τ.symm (m + 1) - 1 + 1 = τ.symm (m + 1))]; omega

private theorem dropPerm_add_one (τ : Equiv.Perm ℕ) (k : ℕ) :
    dropPerm τ k + 1 = if k < τ.symm 0 then τ k else τ (k + 1) := by
  change (if k < τ.symm 0 then τ k - 1 else τ (k + 1) - 1) + 1 = _
  split_ifs with hk
  · have : τ k ≠ 0 := fun h ↦ by have := congrArg τ.symm h; simp at this; omega
    omega
  · have : τ (k + 1) ≠ 0 := fun h ↦ by have := congrArg τ.symm h; simp at this; omega
    omega

private theorem seriesTendsto_dropPerm_iff (a : ℕ → ℝ) (τ : Equiv.Perm ℕ) (r : ℝ) :
    SeriesTendsto (a ∘ dropPerm τ) r ↔ SeriesTendsto (prependZero a ∘ τ) r := by
  let k₀ := τ.symm 0
  have hshift : ∀ d : ℕ,
      partialSum (a ∘ dropPerm τ) (k₀ + d) = partialSum (prependZero a ∘ τ) (k₀ + d + 1) := by
    intro d; induction d with
    | zero =>
      have hcongr : partialSum (a ∘ dropPerm τ) k₀ = partialSum (prependZero a ∘ τ) k₀ := by
        refine partialSum_congr fun k hk ↦ ?_
        have h1 := dropPerm_add_one τ k; rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim] at h1
        change a (dropPerm τ k) = prependZero a (τ k); rw [← h1, prependZero_succ]
      simp [partialSum_succ, hcongr, k₀]
    | succ d ih =>
      have h1 := dropPerm_add_one τ (k₀ + d); rw [ite_eq_right_iff.mpr fun h ↦ by omega] at h1
      have hterm : (a ∘ dropPerm τ) (k₀ + d) = (prependZero a ∘ τ) (k₀ + d + 1) := by
        change a (dropPerm τ (k₀ + d)) = prependZero a (τ (k₀ + d + 1)); rw [← h1, prependZero_succ]
      rw [Nat.add_succ k₀ d, partialSum_succ, ih, hterm, ← partialSum_succ]
  rw [seriesTendsto_def, seriesTendsto_def,
    ← Filter.tendsto_add_atTop_iff_nat k₀ (f := partialSum (a ∘ dropPerm τ)),
    ← Filter.tendsto_add_atTop_iff_nat (k₀ + 1) (f := partialSum (prependZero a ∘ τ))]
  have hfun : (fun d ↦ partialSum (a ∘ dropPerm τ) (d + k₀)) =
      (fun d ↦ partialSum (prependZero a ∘ τ) (d + (k₀ + 1))) := by
    ext d; simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hshift d
  rw [hfun]

private theorem isTypeRPerm_dropPerm {a : ℕ → ℝ} {τ : Equiv.Perm ℕ}
    (hR : IsTypeRPerm (prependZero a) τ) : IsTypeRPerm a (dropPerm τ) := by
  rw [isTypeRPerm_def] at hR ⊢; intro i j hij hsign
  let i' := if i < τ.symm 0 then i else i + 1
  let j' := if j < τ.symm 0 then j else j + 1
  have hi' : τ i' = dropPerm τ i + 1 := by
    dsimp only [i']; split_ifs with hi <;> simpa [hi] using (dropPerm_add_one τ i).symm
  have hj' : τ j' = dropPerm τ j + 1 := by
    dsimp only [j']; split_ifs with hj <;> simpa [hj] using (dropPerm_add_one τ j).symm
  have hij' : i' < j' := hR i' j' (by omega) (by simpa [hi', hj'] using hsign)
  dsimp only [i', j'] at hij'; split_ifs at hij' <;> omega

private theorem hasBoundedBlockNumber_dropPerm {τ : Equiv.Perm ℕ}
    (hB : HasBoundedBlockNumber τ) : HasBoundedBlockNumber (dropPerm τ) := by
  obtain ⟨C, hC⟩ := (hasBoundedBlockNumber_def τ).mp hB
  rw [hasBoundedBlockNumber_def]; refine ⟨C, (isBoundedBlockNumber_def _ _).mpr fun n ↦ ?_⟩
  rw [blockNumberSeq_def, permPrefix_eq_image_range_succ, ← finsetBlockCount_image_add_right _ 1]
  let m := if n < τ.symm 0 then n + 1 else n + 2
  have himg : (((Finset.range (n + 1)).image (dropPerm τ)).image (· + 1)) =
      ((Finset.range m).image τ).erase 0 := by
    ext y; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; rw [dropPerm_add_one]; split_ifs with hk0
      · refine ⟨fun h0 ↦ ?_, k, by dsimp [m]; split_ifs <;> omega, rfl⟩
        have := congrArg τ.symm h0; simp at this; omega
      · refine ⟨fun h0 ↦ ?_, k + 1, by dsimp [m]; split_ifs <;> omega, rfl⟩
        have := congrArg τ.symm h0; simp at this; omega
    · rintro ⟨hy0, t, ht, rfl⟩
      have ht_ne : t ≠ τ.symm 0 := fun h ↦ hy0 (by rw [h, τ.apply_symm_apply])
      by_cases ht0 : t < τ.symm 0
      · refine ⟨dropPerm τ t, ⟨t, by dsimp [m] at ht; split_ifs at ht <;> omega, rfl⟩, ?_⟩
        have h1 := dropPerm_add_one τ t; rwa [ite_eq_left_iff.mpr fun h ↦ (h ht0).elim] at h1
      · refine ⟨dropPerm τ (t - 1),
          ⟨t - 1, by dsimp [m] at ht; split_ifs at ht <;> omega, rfl⟩, ?_⟩
        have h1 := dropPerm_add_one τ (t - 1)
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, (by omega : t - 1 + 1 = t)] at h1; exact h1
  rw [himg]; exact (finsetBlockCount_erase_zero_le _).trans (hC.finsetBlockCount_image_range_le m)

theorem isConditionallyDivergent_prependZero_iff {a : ℕ → ℝ} :
    IsConditionallyDivergent (prependZero a) ↔ IsConditionallyDivergent a := by
  rw [isConditionallyDivergent_def, isConditionallyDivergent_def, seriesDiverges_prependZero_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := (seriesConverges_def _).mp ((fixesSeries_def _ _).mp hτ)
    exact ⟨dropPerm τ, (fixesSeries_def _ _).mpr ((seriesConverges_def _).mpr
      ⟨r, (seriesTendsto_dropPerm_iff a τ r).mpr hr⟩)⟩
  · obtain ⟨r, hr⟩ := (seriesConverges_def _).mp ((fixesSeries_def _ _).mp hσ)
    refine ⟨liftPerm σ, (fixesSeries_def _ _).mpr ((seriesConverges_def _).mpr ⟨r, ?_⟩)⟩
    rwa [comp_liftPerm, seriesTendsto_prependZero_iff]

theorem typeRLambdaSumSet_prependZero (a : ℕ → ℝ) :
    typeRLambdaSumSet (prependZero a) = typeRLambdaSumSet a := by
  ext r; rw [mem_typeRLambdaSumSet_iff, mem_typeRLambdaSumSet_iff]
  refine ⟨fun ⟨τ, hR, hB, hlim⟩ ↦ ⟨dropPerm τ, isTypeRPerm_dropPerm hR,
    hasBoundedBlockNumber_dropPerm hB, (seriesTendsto_dropPerm_iff a τ r).mpr hlim⟩,
    fun ⟨σ, hR, hB, hlim⟩ ↦ ⟨liftPerm σ, isTypeRPerm_liftPerm hR,
      hasBoundedBlockNumber_liftPerm hB, ?_⟩⟩
  rwa [comp_liftPerm, seriesTendsto_prependZero_iff]

private theorem posIndices_prependZero (a : ℕ → ℝ) :
    posIndices (prependZero a) = (· + 1) '' posIndices a := by ext (_ | n) <;> simp

private theorem negIndices_prependZero (a : ℕ → ℝ) :
    negIndices (prependZero a) = {0} ∪ ((· + 1) '' negIndices a) := by ext (_ | n) <;> simp

theorem hasAlternatingBlocks_prependZero_iff {a : ℕ → ℝ} :
    HasAlternatingBlocks (prependZero a) ↔ HasAlternatingBlocks a := by
  rw [hasAlternatingBlocks_def, hasAlternatingBlocks_def, posIndices_prependZero,
    negIndices_prependZero, Set.infinite_union,
    or_iff_right (Set.finite_singleton 0).not_infinite,
    Set.infinite_image_iff (add_left_injective 1).injOn,
    Set.infinite_image_iff (add_left_injective 1).injOn]

private theorem blockIndexOf_shift (A B : Set ℕ)
    (hre_iff : ∀ k, (k + 1 ∈ B ∧ k + 2 ∉ B) ↔ (k ∈ A ∧ k + 1 ∉ A)) (n : ℕ) :
    blockIndexOf B (n + 1) = blockIndexOf B 1 + blockIndexOf A n := by
  induction n with
  | zero => simp [blockIndexOf_zero]
  | succ n ih =>
    by_cases hre : n ∈ A ∧ n + 1 ∉ A
    · have hre' := (hre_iff n).mpr hre
      rw [blockIndexOf_succ_of_rightEndpoint hre'.1 hre'.2, ih,
        blockIndexOf_succ_of_rightEndpoint hre.1 hre.2, Nat.add_assoc]
    · have hre' := mt (hre_iff n).mp hre
      rw [blockIndexOf_succ_of_not_rightEndpoint hre', ih,
        blockIndexOf_succ_of_not_rightEndpoint hre]

private theorem blockIndexOf_posIndices_prependZero (a : ℕ → ℝ) (n : ℕ) :
    blockIndexOf (posIndices (prependZero a)) (n + 1) = blockIndexOf (posIndices a) n := by
  rw [blockIndexOf_shift (posIndices a) (posIndices (prependZero a)) (fun k ↦ by simp) n,
    blockIndexOf_succ_of_not_rightEndpoint (by simp), blockIndexOf_zero, zero_add]

theorem posBlockRangeSum_prependZero {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) (i j : ℕ) :
    posBlockRangeSum (prependZero a) i j = posBlockRangeSum a i j := by
  have ha' : HasAlternatingBlocks (prependZero a) := hasAlternatingBlocks_prependZero_iff.mpr ha
  have hblk : ∀ k, posBlock (prependZero a) k = (posBlock a k).image (· + 1) := fun k ↦ by
    ext (_ | n) <;> simp [mem_posBlock_iff ha', mem_posBlock_iff ha,
      blockIndexOf_posIndices_prependZero]
  have hsum : ∀ k, posBlockSum (prependZero a) k = posBlockSum a k := fun k ↦ by
    rw [posBlockSum_eq_sum_posBlock ha', hblk k,
      Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective 1 h), posBlockSum_eq_sum_posBlock ha]
    rfl
  rw [posBlockRangeSum_eq_sum ha', posBlockRangeSum_eq_sum ha]
  exact Finset.sum_congr rfl fun k _ ↦ hsum k

theorem hasPosSubstantialProp_prependZero_iff {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    HasPosSubstantialProp (prependZero a) ↔ HasPosSubstantialProp a := by
  simp_rw [hasPosSubstantialProp_def, posBlockRangeSum_prependZero ha]

private theorem blockIndexOf_negIndices_prependZero_of_nonpos {a : ℕ → ℝ} (ha0 : a 0 ≤ 0) (n : ℕ) :
    blockIndexOf (negIndices (prependZero a)) (n + 1) = blockIndexOf (negIndices a) n := by
  rw [blockIndexOf_shift (negIndices a) (negIndices (prependZero a)) (fun k ↦ by simp) n,
    blockIndexOf_succ_of_not_rightEndpoint (by simp [ha0]), blockIndexOf_zero, zero_add]

private theorem blockIndexOf_negIndices_prependZero_of_pos {a : ℕ → ℝ} (ha0 : 0 < a 0) (n : ℕ) :
    blockIndexOf (negIndices (prependZero a)) (n + 1) = blockIndexOf (negIndices a) n + 1 := by
  rw [blockIndexOf_shift (negIndices a) (negIndices (prependZero a)) (fun k ↦ by simp) n,
    blockIndexOf_succ_of_rightEndpoint (by simp) (by simp [not_le.mpr ha0]), blockIndexOf_zero,
    zero_add, Nat.add_comm]

theorem hasNegSubstantialProp_prependZero_iff {a : ℕ → ℝ} (ha : HasAlternatingBlocks a) :
    HasNegSubstantialProp (prependZero a) ↔ HasNegSubstantialProp a := by
  have ha' : HasAlternatingBlocks (prependZero a) := hasAlternatingBlocks_prependZero_iff.mpr ha
  rcases le_or_gt (a 0) 0 with ha0 | ha0
  · have hsum : ∀ k, negBlockSum (prependZero a) k = negBlockSum a k := by
      rintro (_ | k)
      · have hblk0 : negBlock (prependZero a) 0 = insert 0 ((negBlock a 0).image (· + 1)) := by
          ext (_ | n) <;> simp [mem_negBlock_iff ha', mem_negBlock_iff ha,
            blockIndexOf_negIndices_prependZero_of_nonpos ha0]
        rw [negBlockSum_eq_sum_negBlock ha', hblk0, Finset.sum_insert (by simp), prependZero_zero,
          zero_add, Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective 1 h),
          negBlockSum_eq_sum_negBlock ha]; rfl
      · have hblkk : negBlock (prependZero a) (k + 1) = (negBlock a (k + 1)).image (· + 1) := by
          ext (_ | n) <;> simp [mem_negBlock_iff ha', mem_negBlock_iff ha,
            blockIndexOf_negIndices_prependZero_of_nonpos ha0]
        rw [negBlockSum_eq_sum_negBlock ha', hblkk,
          Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective 1 h),
          negBlockSum_eq_sum_negBlock ha]; rfl
    have hrng : ∀ i j, negBlockRangeSum (prependZero a) i j = negBlockRangeSum a i j := fun i j ↦ by
      rw [negBlockRangeSum_eq_sum ha', negBlockRangeSum_eq_sum ha]
      exact Finset.sum_congr rfl fun k _ ↦ hsum k
    simp_rw [hasNegSubstantialProp_def, hrng]
  · have hsum : ∀ k, negBlockSum (prependZero a) (k + 1) = negBlockSum a k := fun k ↦ by
      have hblkk : negBlock (prependZero a) (k + 1) = (negBlock a k).image (· + 1) := by
        ext (_ | n) <;> simp [mem_negBlock_iff ha', mem_negBlock_iff ha,
          blockIndexOf_negIndices_prependZero_of_pos ha0]
      rw [negBlockSum_eq_sum_negBlock ha', hblkk,
        Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective 1 h),
        negBlockSum_eq_sum_negBlock ha]; rfl
    have hrng : ∀ i j, negBlockRangeSum (prependZero a) (i + 1) (j + 1) = negBlockRangeSum a i j :=
      fun i j ↦ by
        rw [negBlockRangeSum_eq_sum ha', negBlockRangeSum_eq_sum ha]
        have himg : Finset.Icc (i + 1) (j + 1) = (Finset.Icc i j).image (· + 1) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_image]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
          rintro ⟨t, ⟨h1, h2⟩, rfl⟩; omega
        rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective 1 h)]
        exact Finset.sum_congr rfl fun k _ ↦ hsum k
    rw [hasNegSubstantialProp_def, hasNegSubstantialProp_def]
    refine ⟨fun ⟨k, ε, hε, i₀, hi₀⟩ ↦ ⟨k, ε, hε, i₀, fun i hi ↦ ?_⟩,
      fun ⟨k, ε, hε, i₀, hi₀⟩ ↦ ⟨k, ε, hε, i₀ + 1, fun i hi ↦ ?_⟩⟩
    · rw [← hrng i (i + k)]; simpa [Nat.add_right_comm] using hi₀ (i + 1) (by omega)
    · have harg : negBlockRangeSum (prependZero a) i (i + k) =
          negBlockRangeSum (prependZero a) ((i - 1) + 1) ((i - 1 + k) + 1) := by congr 1 <;> omega
      rw [harg, hrng (i - 1) (i - 1 + k)]; exact hi₀ (i - 1) (by omega)

end Papers.arxiv_2507_20062
