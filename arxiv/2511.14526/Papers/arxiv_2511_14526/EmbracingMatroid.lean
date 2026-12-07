module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi and Benedek Nádor, "A note on embracing exchange sequences in oriented matroids",
arXiv:2511.14526v2, https://arxiv.org/abs/2511.14526v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.OrientedMatroid.VectorMatroid

/-!
# Embracing Bases, Exchange Distance, and Conjecture 1.2 in Oriented Matroids

This module formalizes the oriented-matroid definitions and conjecture introduced in Sections 1.1,
1.2, and 2 of Bérczi and Nádor (*A note on embracing exchange sequences in oriented matroids*,
arXiv:2511.14526v2): `e`-embracing bases, `e`-embracing exchange sequences, monotone and strictly
monotone embracing exchange sequences, the `e`-embracing exchange distance, Conjecture 1.2, the
monotone embracing exchange question of Section 2, unconditional
low-rank (`r = 0, 1`) verifications, a concrete rank-`2` witness on $U_{2,3}$, and the conical-hull
and convex-hull characterizations of `e`-embracing bases in vector and affine oriented matroids.

## Main declarations

- `Papers.arxiv_2511_14526.IsEmbracing`,
  `Papers.arxiv_2511_14526.isEmbracing_iff_neg_eq_singleton`: `e`-embracing bases of a
  signed-circuit oriented matroid `M : OrientedMatroid.SignedMatroid α`.
- `Papers.arxiv_2511_14526.IsEmbracingExchangeSeq`,
  `Papers.arxiv_2511_14526.IsMonotoneEmbracingSeq`,
  `Papers.arxiv_2511_14526.IsStrictlyMonotoneEmbracingSeq`,
  `Papers.arxiv_2511_14526.embracingExchangeDist`: `e`-embracing exchange sequences, monotone and
  strictly monotone refinements, and `ℕ∞`-valued exchange distance (`_refl`, `_symm`, `_trans`,
  `_self`, `_le_iff_exists`, `_triangle`).
- `Papers.arxiv_2511_14526.EmbracingExchangeConjectureFor`,
  `Papers.arxiv_2511_14526.EmbracingExchangeConjecture`,
  `Papers.arxiv_2511_14526.MonotoneEmbracingExchangeQuestion`,
  `Papers.arxiv_2511_14526.embracingExchangeConjectureFor_zero`,
  `Papers.arxiv_2511_14526.embracingExchangeConjectureFor_one`,
  `Papers.arxiv_2511_14526.uniformTwoThreeSignedMatroid_conjectureFor_two`: Conjecture 1.2,
  the monotone existence question of Section 2, unconditional rank `0` and `1` proofs, and the
  rank-`2` $U_{2,3}$ witness.
- `Papers.arxiv_2511_14526.vectorSignedMatroid_isEmbracing_iff`,
  `Papers.arxiv_2511_14526.affineSignedMatroid_isEmbracing_iff`: conical-hull and convex-hull
  characterizations of `e`-embracing bases in realizable vector and affine oriented matroids.

## Source correspondence

Source file `simplex.tex`:
- Section 1.1 (line 220): `IsEmbracing`, `IsEmbracingExchangeSeq`,
  `embracingExchangeDist`.
- Section 1.2 (lines 229–233; Conjecture 1.2):
  `vectorSignedMatroid_isEmbracing_iff`, `affineSignedMatroid_isEmbracing_iff`,
  `EmbracingExchangeConjectureFor`, `EmbracingExchangeConjecture`.
- Section 2 (line 295): `IsMonotoneEmbracingSeq`,
  `IsStrictlyMonotoneEmbracingSeq`, `IsStrictlyMonotoneEmbracingSeq.isMonotoneEmbracingSeq`,
  `MonotoneEmbracingExchangeQuestion`.

## Formalization Notes

In Section 1.1 (`simplex.tex`, line 220), the prose writes `|T_i △ T_{i-1}| = 1` for a single
basis exchange, whereas swapping one element out and one distinct element in gives symmetric
difference of cardinality `2` (as correctly written in Section 2, Theorem 2.2, line 274).
`IsEmbracingExchangeSeq` uses `(symmDiff (T i.castSucc) (T i.succ)).ncard = 2`; see
`README.md#formalization-notes`
Note 2 and `SymmetricExchangeCounterexample.lean` for the compiling disproof of cardinality `1`.
-/

public section

namespace Papers.arxiv_2511_14526

open Set OrientedMatroid

/-! ### 1. Embracing Bases in Signed-Circuit Oriented Matroids (Section 1.1) -/

section EmbracingDefs

variable {α : Type*} {M : SignedMatroid α} {e : α} {A B : Set α}

/-- A basis `B` of `M.toMatroid` avoiding `e ∈ M.E` is **`e`-embracing** if every element of
`M.anchoredFundCircuit e B` distinct from `e` lies in its positive part. -/
@[nolint defsWithUnderscore]
def IsEmbracing (M : SignedMatroid α) (e : α) (B : Set α) : Prop :=
  M.toMatroid.IsBase B ∧ e ∈ M.E \ B ∧
    ∀ x ∈ (M.anchoredFundCircuit e B).support, x ≠ e → x ∈ (M.anchoredFundCircuit e B).pos

/-- Unfolded definition of `IsEmbracing`. -/
theorem isEmbracing_def (M : SignedMatroid α) (e : α) (B : Set α) :
    IsEmbracing M e B =
      (M.toMatroid.IsBase B ∧ e ∈ M.E \ B ∧
        ∀ x ∈ (M.anchoredFundCircuit e B).support, x ≠ e → x ∈ (M.anchoredFundCircuit e B).pos) :=
  by rfl

@[simp, grind =]
theorem isEmbracing_iff :
    IsEmbracing M e B ↔
      M.toMatroid.IsBase B ∧ e ∈ M.E \ B ∧
        ∀ x ∈ (M.anchoredFundCircuit e B).support, x ≠ e → x ∈ (M.anchoredFundCircuit e B).pos :=
  by rfl

/-- Characterization of `e`-embracing bases via the negative part of the anchored fundamental
circuit: `IsEmbracing M e B ↔ (M.anchoredFundCircuit e B).neg = {e}`. -/
@[grind =]
theorem isEmbracing_iff_neg_eq_singleton :
    IsEmbracing M e B ↔ (M.anchoredFundCircuit e B).neg = {e} :=
  M.anchoredFundCircuit_neg_eq_singleton_iff.symm

/-- Every `e`-embracing set is a basis of `M.toMatroid`. -/
theorem IsEmbracing.isBase (h : IsEmbracing M e B) : M.toMatroid.IsBase B := by exact h.1

/-- If `B` is `e`-embracing, then `e ∈ M.E \ B`. -/
theorem IsEmbracing.mem_ground_sdiff (h : IsEmbracing M e B) : e ∈ M.E \ B := by exact h.2.1

/-- If `B` is `e`-embracing, then `(M.anchoredFundCircuit e B).neg = {e}`. -/
theorem IsEmbracing.neg_eq_singleton (h : IsEmbracing M e B) :
    (M.anchoredFundCircuit e B).neg = {e} :=
  isEmbracing_iff_neg_eq_singleton.mp h

/-! ### 2. Embracing Exchange Sequences, Monotonicity, and Distance (Sections 1.1 & 2) -/

/-- An **`e`-embracing exchange sequence** of length `q` from `A` to `B` is a sequence
`T : Fin (q + 1) → Set α` of `e`-embracing bases starting at `A` and ending at `B` such that
consecutive bases have symmetric difference of cardinality `2`. -/
@[nolint defsWithUnderscore]
def IsEmbracingExchangeSeq (M : SignedMatroid α) (e : α) (A B : Set α)
    {q : ℕ} (T : Fin (q + 1) → Set α) : Prop :=
  T 0 = A ∧ T (Fin.last q) = B ∧ (∀ i : Fin (q + 1), IsEmbracing M e (T i)) ∧
    ∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2

/-- Unfolded definition of `IsEmbracingExchangeSeq`. -/
theorem isEmbracingExchangeSeq_def (M : SignedMatroid α) (e : α) (A B : Set α)
    {q : ℕ} (T : Fin (q + 1) → Set α) :
    IsEmbracingExchangeSeq M e A B T =
      (T 0 = A ∧ T (Fin.last q) = B ∧ (∀ i : Fin (q + 1), IsEmbracing M e (T i)) ∧
        ∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) := by rfl

@[simp, grind =]
theorem isEmbracingExchangeSeq_iff {q : ℕ} {T : Fin (q + 1) → Set α} :
    IsEmbracingExchangeSeq M e A B T ↔
      T 0 = A ∧ T (Fin.last q) = B ∧ (∀ i : Fin (q + 1), IsEmbracing M e (T i)) ∧
        ∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2 := by rfl

/-- An `e`-embracing exchange sequence `T` to `B` is **monotone** if `(T i ∩ B).ncard` is
nondecreasing along the sequence. -/
@[nolint defsWithUnderscore]
def IsMonotoneEmbracingSeq (M : SignedMatroid α) (e : α) (A B : Set α)
    {q : ℕ} (T : Fin (q + 1) → Set α) : Prop :=
  IsEmbracingExchangeSeq M e A B T ∧
    ∀ i : Fin q, (T i.castSucc ∩ B).ncard ≤ (T i.succ ∩ B).ncard

/-- Unfolded definition of `IsMonotoneEmbracingSeq`. -/
theorem isMonotoneEmbracingSeq_def (M : SignedMatroid α) (e : α) (A B : Set α)
    {q : ℕ} (T : Fin (q + 1) → Set α) :
    IsMonotoneEmbracingSeq M e A B T =
      (IsEmbracingExchangeSeq M e A B T ∧
        ∀ i : Fin q, (T i.castSucc ∩ B).ncard ≤ (T i.succ ∩ B).ncard) := by rfl

@[simp, grind =]
theorem isMonotoneEmbracingSeq_iff {q : ℕ} {T : Fin (q + 1) → Set α} :
    IsMonotoneEmbracingSeq M e A B T ↔
      IsEmbracingExchangeSeq M e A B T ∧
        ∀ i : Fin q, (T i.castSucc ∩ B).ncard ≤ (T i.succ ∩ B).ncard := by rfl

/-- An `e`-embracing exchange sequence `T` from `A` to `B` is **strictly monotone** if its
length equals `(A \ B).ncard`. -/
@[nolint defsWithUnderscore]
def IsStrictlyMonotoneEmbracingSeq (M : SignedMatroid α) (e : α) (A B : Set α)
    {q : ℕ} (T : Fin (q + 1) → Set α) : Prop :=
  IsEmbracingExchangeSeq M e A B T ∧ q = (A \ B).ncard

/-- Unfolded definition of `IsStrictlyMonotoneEmbracingSeq`. -/
theorem isStrictlyMonotoneEmbracingSeq_def (M : SignedMatroid α) (e : α) (A B : Set α)
    {q : ℕ} (T : Fin (q + 1) → Set α) :
    IsStrictlyMonotoneEmbracingSeq M e A B T =
      (IsEmbracingExchangeSeq M e A B T ∧ q = (A \ B).ncard) := by rfl

@[simp, grind =]
theorem isStrictlyMonotoneEmbracingSeq_iff {q : ℕ} {T : Fin (q + 1) → Set α} :
    IsStrictlyMonotoneEmbracingSeq M e A B T ↔
      IsEmbracingExchangeSeq M e A B T ∧ q = (A \ B).ncard := by rfl

/-- Every `e`-embracing basis `A` admits a length-`0` `e`-embracing exchange sequence to itself. -/
theorem isEmbracingExchangeSeq_refl (hA : IsEmbracing M e A) :
    IsEmbracingExchangeSeq M e A A (fun _ : Fin (0 + 1) ↦ A) := by
  exact ⟨rfl, rfl, fun _ ↦ hA, fun i ↦ Fin.elim0 i⟩

/-- Reversing an `e`-embracing exchange sequence from `A` to `B` gives an `e`-embracing exchange
sequence of the same length from `B` to `A`. -/
theorem isEmbracingExchangeSeq_symm {q : ℕ} {T : Fin (q + 1) → Set α}
    (hT : IsEmbracingExchangeSeq M e A B T) :
    IsEmbracingExchangeSeq M e B A (fun i ↦ T i.rev) := by
  refine ⟨?_, ?_, fun i ↦ hT.2.2.1 i.rev, fun i ↦ ?_⟩
  · simpa using hT.2.1
  · simpa using hT.1
  · dsimp only
    have hcast : i.castSucc.rev = i.rev.succ := Fin.ext (by simp; omega)
    have hsucc : i.succ.rev = i.rev.castSucc := Fin.ext (by simp)
    rw [hcast, hsucc, symmDiff_comm]
    exact hT.2.2.2 i.rev

/-- Concatenating an `e`-embracing exchange sequence from `A` to `B` of length `q₁` with one from
`B` to `C` of length `q₂` yields an `e`-embracing exchange sequence from `A` to `C` of length
`q₁ + q₂`. -/
theorem isEmbracingExchangeSeq_trans {C : Set α} {q₁ q₂ : ℕ}
    {T₁ : Fin (q₁ + 1) → Set α} {T₂ : Fin (q₂ + 1) → Set α}
    (hT₁ : IsEmbracingExchangeSeq M e A B T₁) (hT₂ : IsEmbracingExchangeSeq M e B C T₂) :
    ∃ T : Fin (q₁ + q₂ + 1) → Set α, IsEmbracingExchangeSeq M e A C T := by
  let T : Fin (q₁ + q₂ + 1) → Set α := fun i ↦
    if h : i.val ≤ q₁ then T₁ ⟨i.val, Nat.lt_succ_of_le h⟩
    else T₂ ⟨i.val - q₁, by omega⟩
  refine ⟨T, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [T, hT₁.1]
  · by_cases hq₂ : q₂ = 0
    · subst hq₂
      simp only [T, Fin.last, Nat.add_zero, le_refl, ↓reduceDIte]
      rw [show (⟨q₁, Nat.lt_succ_of_le (le_refl q₁)⟩ : Fin (q₁ + 1)) = Fin.last q₁ from rfl,
        hT₁.2.1, ← hT₂.1]
      exact hT₂.2.1
    · have hn : ¬ (Fin.last (q₁ + q₂)).val ≤ q₁ := by simp; omega
      dsimp only [T]
      rw [dite_eq_right hn]
      rw [show (⟨(Fin.last (q₁ + q₂)).val - q₁, by omega⟩ : Fin (q₂ + 1)) = Fin.last q₂ from
        Fin.ext (by simp)]
      exact hT₂.2.1
  · by_cases h : i.val ≤ q₁
    · dsimp only [T]; rw [dite_eq_left h]; exact hT₁.2.2.1 _
    · dsimp only [T]; rw [dite_eq_right h]; exact hT₂.2.2.1 _
  · by_cases hlt : i.val < q₁
    · have h1 : i.castSucc.val ≤ q₁ := by simp; omega
      have h2 : i.succ.val ≤ q₁ := by simp; omega
      dsimp only [T]
      rw [dite_eq_left h1, dite_eq_left h2]
      exact hT₁.2.2.2 ⟨i.val, hlt⟩
    · have hge : q₁ ≤ i.val := Nat.le_of_not_lt hlt
      have h2 : ¬ i.succ.val ≤ q₁ := by simp; omega
      rcases eq_or_lt_of_le hge with h_eq | h_gt
      · have h1 : i.castSucc.val ≤ q₁ := by simp; omega
        dsimp only [T]
        rw [dite_eq_left h1, dite_eq_right h2]
        have h_left : T₁ ⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ = B := by
          rw [show (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (q₁ + 1)) = Fin.last q₁ from
            Fin.ext (by simp [h_eq])]
          exact hT₁.2.1
        have h_right : T₂ ⟨i.succ.val - q₁, by omega⟩ = T₂ ⟨1, by omega⟩ := by
          congr 1; exact Fin.ext (by simp [h_eq])
        rw [h_left, h_right, ← hT₂.1]
        exact hT₂.2.2.2 ⟨0, by omega⟩
      · have h1 : ¬ i.castSucc.val ≤ q₁ := by simp; omega
        dsimp only [T]
        rw [dite_eq_right h1, dite_eq_right h2]
        have heq1 : (⟨i.castSucc.val - q₁, by omega⟩ : Fin (q₂ + 1)) =
            (⟨i.val - q₁, by omega⟩ : Fin q₂).castSucc := Fin.ext (by simp)
        have heq2 : (⟨i.succ.val - q₁, by omega⟩ : Fin (q₂ + 1)) =
            (⟨i.val - q₁, by omega⟩ : Fin q₂).succ := Fin.ext (by simp; omega)
        rw [heq1, heq2]
        exact hT₂.2.2.2 ⟨i.val - q₁, by omega⟩

/-- Every strictly monotone `e`-embracing exchange sequence is monotone. -/
theorem IsStrictlyMonotoneEmbracingSeq.isMonotoneEmbracingSeq {q : ℕ} {T : Fin (q + 1) → Set α}
    (hT : IsStrictlyMonotoneEmbracingSeq M e A B T) :
    IsMonotoneEmbracingSeq M e A B T := by
  refine ⟨hT.1, fun i ↦ ?_⟩
  have hstep : ∀ j : Fin q, (T j.succ ∩ B).ncard ≤ (T j.castSucc ∩ B).ncard + 1 := by
    intro j
    obtain ⟨x, _, y, _, h_eq⟩ := (symmDiff_ncard_eq_two_iff_exists_exchange
      (hT.1.2.2.1 j.castSucc).isBase (hT.1.2.2.1 j.succ).isBase).mp (hT.1.2.2.2 j)
    have hsub : T j.succ ∩ B ⊆ insert y (T j.castSucc ∩ B) := by
      intro z hz; rw [h_eq] at hz
      rcases hz.1 with rfl | ⟨hzT, _⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨hzT, hz.2⟩
    have hfin : (insert y (T j.castSucc ∩ B)).Finite :=
      ((M.finite_ground.subset (hT.1.2.2.1 j.castSucc).isBase.subset_ground).inter_of_left B
        ).insert y
    exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_insert_le _ _)
  have h_tel : ∀ k : ℕ, (hk : k ≤ q) →
      (T ⟨k, Nat.lt_succ_of_le hk⟩ ∩ B).ncard ≤ (A ∩ B).ncard + k := by
    intro k hk; induction k with
    | zero => rw [show T ⟨0, Nat.lt_succ_of_le hk⟩ = A from hT.1.1, add_zero]
    | succ m ih =>
      have hm : m ≤ q := Nat.le_of_lt hk
      have h_prev := ih hm
      have h_step := hstep ⟨m, hk⟩
      have heq_cs : (⟨m, hk⟩ : Fin q).castSucc = ⟨m, Nat.lt_succ_of_le hm⟩ := rfl
      have heq_sc : (⟨m, hk⟩ : Fin q).succ = ⟨m + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [heq_cs, heq_sc] at h_step; omega
  have h_upper : ∀ k : ℕ, (hk : k ≤ q) →
      (B ∩ B).ncard ≤ (T ⟨k, Nat.lt_succ_of_le hk⟩ ∩ B).ncard + (q - k) := by
    intro k hk
    have h_rec : ∀ d : ℕ, (hd : k + d ≤ q) →
        (T ⟨k + d, Nat.lt_succ_of_le hd⟩ ∩ B).ncard ≤
          (T ⟨k, Nat.lt_succ_of_le hk⟩ ∩ B).ncard + d := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have hd' : k + d ≤ q := by omega
        have h_st := hstep ⟨k + d, hd⟩
        have h_ih := ih hd'
        have heq1 : (⟨k + (d + 1), Nat.lt_succ_of_le hd⟩ : Fin (q + 1)) =
            (⟨k + d, hd⟩ : Fin q).succ := Fin.ext (by simp; omega)
        have heq2 : (⟨k + d, Nat.lt_succ_of_le hd'⟩ : Fin (q + 1)) =
            (⟨k + d, hd⟩ : Fin q).castSucc := rfl
        rw [heq1]; rw [heq2] at h_ih; omega
    have h_full := h_rec (q - k) (by omega)
    have h_last : (⟨k + (q - k), Nat.lt_succ_of_le (by omega)⟩ : Fin (q + 1)) = Fin.last q :=
      Fin.ext (by simp; omega)
    rwa [h_last, hT.1.2.1] at h_full
  have hA_fin : A.Finite := M.finite_ground.subset (hT.1.1 ▸ (hT.1.2.2.1 0).isBase.subset_ground)
  have hAB_eq : A.ncard = B.ncard := by
    rw [← hT.1.1, ← hT.1.2.1, (hT.1.2.2.1 0).isBase.ncard_eq_rank,
      (hT.1.2.2.1 (Fin.last q)).isBase.ncard_eq_rank]
  have h_split : (A ∩ B).ncard + (A \ B).ncard = A.ncard := by
    have hdisj : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
    rw [← Set.ncard_union_eq hdisj (hA_fin.inter_of_left B) hA_fin.sdiff, Set.inter_union_sdiff]
  have h_sum_eq : (A ∩ B).ncard + q = (B ∩ B).ncard := by
    rw [Set.inter_self, hT.2, h_split, hAB_eq]
  have h1 := h_tel i.val (Nat.le_of_lt i.isLt)
  have h2 := h_upper (i.val + 1) i.isLt
  have heq_cs : T i.castSucc = T ⟨i.val, Nat.lt_succ_of_le (Nat.le_of_lt i.isLt)⟩ := rfl
  have heq_sc : T i.succ = T ⟨i.val + 1, Nat.lt_succ_of_le i.isLt⟩ := rfl
  rw [heq_cs, heq_sc]; omega

/-- The **`e`-embracing exchange distance** between `A` and `B` in `M`, taking values in `ℕ∞`
(`⊤` when no `e`-embracing exchange sequence connects `A` and `B`). -/
@[nolint defsWithUnderscore]
noncomputable def embracingExchangeDist (M : SignedMatroid α) (e : α) (A B : Set α) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ (q : ℕ) (T : Fin (q + 1) → Set α),
    (q : ℕ∞) = d ∧ IsEmbracingExchangeSeq M e A B T}

/-- Unfolded definition of `embracingExchangeDist`. -/
theorem embracingExchangeDist_def (M : SignedMatroid α) (e : α) (A B : Set α) :
    embracingExchangeDist M e A B =
      sInf {d : ℕ∞ | ∃ (q : ℕ) (T : Fin (q + 1) → Set α),
        (q : ℕ∞) = d ∧ IsEmbracingExchangeSeq M e A B T} := by rfl

/-- Any `e`-embracing exchange sequence of length `q` bounds `embracingExchangeDist M e A B ≤ q`. -/
theorem embracingExchangeDist_le_of_isEmbracingExchangeSeq {q : ℕ} {T : Fin (q + 1) → Set α}
    (hT : IsEmbracingExchangeSeq M e A B T) :
    embracingExchangeDist M e A B ≤ q := by
  exact sInf_le ⟨q, T, rfl, hT⟩

/-- Every `e`-embracing basis `A` has `e`-embracing exchange distance `0` to itself. -/
theorem embracingExchangeDist_self (hA : IsEmbracing M e A) :
    embracingExchangeDist M e A A = 0 :=
  le_antisymm
    (embracingExchangeDist_le_of_isEmbracingExchangeSeq (isEmbracingExchangeSeq_refl hA))
    zero_le

/-- Symmetry of the `e`-embracing exchange distance. -/
theorem embracingExchangeDist_symm (M : SignedMatroid α) (e : α) (A B : Set α) :
    embracingExchangeDist M e A B = embracingExchangeDist M e B A := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_) <;>
  · rintro d ⟨q, T, rfl, hT⟩
    exact embracingExchangeDist_le_of_isEmbracingExchangeSeq (isEmbracingExchangeSeq_symm hT)

/-- Characterization of finite upper bounds on `embracingExchangeDist M e A B`: for `k : ℕ`,
`embracingExchangeDist M e A B ≤ k` iff there exists an `e`-embracing exchange sequence from `A`
to `B` of length `q ≤ k`. -/
theorem embracingExchangeDist_le_iff_exists (k : ℕ) :
    embracingExchangeDist M e A B ≤ k ↔
      ∃ (q : ℕ) (T : Fin (q + 1) → Set α), q ≤ k ∧ IsEmbracingExchangeSeq M e A B T := by
  constructor
  · intro hle
    let S : Set ℕ∞ := {d : ℕ∞ | ∃ (q : ℕ) (T : Fin (q + 1) → Set α),
      (q : ℕ∞) = d ∧ IsEmbracingExchangeSeq M e A B T}
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : embracingExchangeDist M e A B = (⊤ : ℕ∞) := by
        rw [embracingExchangeDist_def]
        change sInf S = (⊤ : ℕ∞)
        rw [hempty, sInf_empty]
      rw [htop] at hle
      exact (ENat.natCast_lt_top k).not_ge hle
    obtain ⟨q, T, hq, hT⟩ := csInf_mem hSne
    exact ⟨q, T, Nat.cast_le.mp (hq.trans_le hle), hT⟩
  · rintro ⟨q, T, hqk, hT⟩
    exact (embracingExchangeDist_le_of_isEmbracingExchangeSeq hT).trans (Nat.cast_le.mpr hqk)

/-- Triangle inequality for the `e`-embracing exchange distance. -/
theorem embracingExchangeDist_triangle (M : SignedMatroid α) (e : α) (A B C : Set α) :
    embracingExchangeDist M e A C ≤
      embracingExchangeDist M e A B + embracingExchangeDist M e B C := by
  rcases eq_or_ne (embracingExchangeDist M e A B) ⊤ with hAB | hAB
  · simp [hAB]
  rcases eq_or_ne (embracingExchangeDist M e B C) ⊤ with hBC | hBC
  · simp [hBC]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hAB
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hBC
  obtain ⟨q₁, T₁, hq₁, hT₁⟩ := (embracingExchangeDist_le_iff_exists m).mp hm.symm.le
  obtain ⟨q₂, T₂, hq₂, hT₂⟩ := (embracingExchangeDist_le_iff_exists n).mp hn.symm.le
  obtain ⟨T, hT⟩ := isEmbracingExchangeSeq_trans hT₁ hT₂
  have hle : embracingExchangeDist M e A C ≤ (q₁ + q₂ : ℕ) :=
    embracingExchangeDist_le_of_isEmbracingExchangeSeq hT
  have hadd : ((q₁ + q₂ : ℕ) : ℕ∞) ≤ (m : ℕ∞) + (n : ℕ∞) := by
    exact_mod_cast Nat.add_le_add hq₁ hq₂
  rw [← hm, ← hn]
  exact hle.trans hadd

end EmbracingDefs

/-! ### 3. Conjecture 1.2, Low-Rank Cases, and Rank-2 $U_{2,3}$ Witness -/

section Conjecture

variable {α : Type*}

/-- **Conjecture 1.2** specialized to a signed-circuit oriented matroid
`M` of rank `r : ℕ`: if `M.toMatroid.rank = r`, then for every element `e` and any two
`e`-embracing bases `A` and `B`, `embracingExchangeDist M e A B ≤ r`. -/
@[nolint defsWithUnderscore]
def EmbracingExchangeConjectureFor (M : SignedMatroid α) (r : ℕ) : Prop :=
  M.toMatroid.rank = r →
    ∀ (e : α) (A B : Set α), IsEmbracing M e A → IsEmbracing M e B →
      embracingExchangeDist M e A B ≤ r

/-- Unfolded definition of `EmbracingExchangeConjectureFor`. -/
theorem embracingExchangeConjectureFor_def (M : SignedMatroid α) (r : ℕ) :
    EmbracingExchangeConjectureFor M r =
      (M.toMatroid.rank = r →
        ∀ (e : α) (A B : Set α), IsEmbracing M e A → IsEmbracing M e B →
          embracingExchangeDist M e A B ≤ r) := by rfl

@[simp, grind =]
theorem embracingExchangeConjectureFor_iff (M : SignedMatroid α) (r : ℕ) :
    EmbracingExchangeConjectureFor M r ↔
      (M.toMatroid.rank = r →
        ∀ (e : α) (A B : Set α), IsEmbracing M e A → IsEmbracing M e B →
          embracingExchangeDist M e A B ≤ r) := by rfl

/-- At rank `0`, Conjecture 1.2 holds unconditionally for every signed-circuit oriented matroid. -/
theorem embracingExchangeConjectureFor_zero (M : SignedMatroid α) :
    EmbracingExchangeConjectureFor M 0 := by
  intro hr e A B hA hB
  have hA0 : A.ncard = 0 := by rw [hA.isBase.ncard_eq_rank, hr]
  have hB0 : B.ncard = 0 := by rw [hB.isBase.ncard_eq_rank, hr]
  have hAfin : A.Finite := M.finite_ground.subset hA.isBase.subset_ground
  have hBfin : B.Finite := M.finite_ground.subset hB.isBase.subset_ground
  have hAe : A = ∅ := (Set.ncard_eq_zero hAfin).mp hA0
  have hBe : B = ∅ := (Set.ncard_eq_zero hBfin).mp hB0
  subst hAe hBe
  rw [embracingExchangeDist_self hA]
  exact zero_le

/-- At rank `1`, Conjecture 1.2 holds unconditionally for every signed-circuit oriented matroid. -/
theorem embracingExchangeConjectureFor_one (M : SignedMatroid α) :
    EmbracingExchangeConjectureFor M 1 := by
  intro hr e A B hA hB
  have hA1 : A.ncard = 1 := by rw [hA.isBase.ncard_eq_rank, hr]
  have hB1 : B.ncard = 1 := by rw [hB.isBase.ncard_eq_rank, hr]
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hA1
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp hB1
  by_cases hab : a = b
  · subst hab
    rw [embracingExchangeDist_self hA]
    exact zero_le
  · let T : Fin (1 + 1) → Set α := fun i ↦ if i = 0 then {a} else {b}
    have hT : IsEmbracingExchangeSeq M e {a} {b} T := by
      refine ⟨rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
      · match i with
        | 0 => exact hA
        | 1 => exact hB
      · rw [Fin.eq_zero i]
        have hsymm : symmDiff (T (0 : Fin 1).castSucc) (T (0 : Fin 1).succ) = {a, b} := by
          ext z
          simp only [T, Fin.castSucc_zero, ↓reduceIte, Fin.succ_zero_eq_one,
            show (1 : Fin 2) ≠ 0 by decide, Set.mem_symmDiff, Set.mem_singleton_iff,
            Set.mem_insert_iff]
          have hza : z = a → z ≠ b := fun h ↦ h ▸ hab
          have hzb : z = b → z ≠ a := fun h ↦ h ▸ Ne.symm hab
          tauto
        rw [hsymm, Set.ncard_pair hab]
    exact embracingExchangeDist_le_of_isEmbracingExchangeSeq hT

universe u

/-- **Conjecture 1.2** (Section 1.2, Bérczi and Nádor, `arXiv:2511.14526v2`): for every
finite signed-circuit oriented matroid `M`, every element `e`, and any two `e`-embracing bases `A`
and `B`, the `e`-embracing exchange distance between `A` and `B` is at most `M.toMatroid.rank`. -/
@[nolint defsWithUnderscore]
def EmbracingExchangeConjecture : Prop :=
  ∀ (α : Type u) (M : SignedMatroid α) (e : α) (A B : Set α),
    IsEmbracing M e A → IsEmbracing M e B →
      embracingExchangeDist M e A B ≤ M.toMatroid.rank

/-- Unfolded definition of `EmbracingExchangeConjecture`. -/
theorem embracingExchangeConjecture_def :
    EmbracingExchangeConjecture.{u} =
      (∀ (α : Type u) (M : SignedMatroid α) (e : α) (A B : Set α),
        IsEmbracing M e A → IsEmbracing M e B →
          embracingExchangeDist M e A B ≤ M.toMatroid.rank) := by rfl

@[simp, grind =]
theorem embracingExchangeConjecture_iff :
    EmbracingExchangeConjecture.{u} ↔
      ∀ (α : Type u) (M : SignedMatroid α) (e : α) (A B : Set α),
        IsEmbracing M e A → IsEmbracing M e B →
          embracingExchangeDist M e A B ≤ M.toMatroid.rank := by rfl

/-- `EmbracingExchangeConjecture` implies `EmbracingExchangeConjectureFor M r` at every rank `r`. -/
theorem EmbracingExchangeConjecture.embracingExchangeConjectureFor
    (h : EmbracingExchangeConjecture.{u}) {α : Type u} (M : SignedMatroid α) (r : ℕ) :
    EmbracingExchangeConjectureFor M r := by
  intro hr e A B hA hB
  simpa [hr] using h α M e A B hA hB

/-- **Monotone Embracing Exchange Question** (`simplex.tex`, Section 2, line 295): whether every
pair of `e`-embracing bases `A` and `B` of a finite oriented matroid `M` admits a monotone
`e`-embracing exchange sequence transforming `A` into `B`. -/
@[nolint defsWithUnderscore]
def MonotoneEmbracingExchangeQuestion : Prop :=
  ∀ (α : Type u) (M : SignedMatroid α) (e : α) (A B : Set α),
    IsEmbracing M e A → IsEmbracing M e B →
      ∃ (q : ℕ) (T : Fin (q + 1) → Set α), IsMonotoneEmbracingSeq M e A B T

/-- Unfolded definition of `MonotoneEmbracingExchangeQuestion`. -/
theorem monotoneEmbracingExchangeQuestion_def :
    MonotoneEmbracingExchangeQuestion.{u} =
      (∀ (α : Type u) (M : SignedMatroid α) (e : α) (A B : Set α),
        IsEmbracing M e A → IsEmbracing M e B →
          ∃ (q : ℕ) (T : Fin (q + 1) → Set α), IsMonotoneEmbracingSeq M e A B T) := by rfl

@[simp, grind =]
theorem monotoneEmbracingExchangeQuestion_iff :
    MonotoneEmbracingExchangeQuestion.{u} ↔
      ∀ (α : Type u) (M : SignedMatroid α) (e : α) (A B : Set α),
        IsEmbracing M e A → IsEmbracing M e B →
          ∃ (q : ℕ) (T : Fin (q + 1) → Set α), IsMonotoneEmbracingSeq M e A B T := by rfl

/-- Positive embracing witness on $U_{2,3}$: `{0, 1}` is `2`-embracing in
`uniformTwoThreeSignedMatroid`. -/
theorem uniformTwoThreeSignedMatroid_isEmbracing :
    IsEmbracing uniformTwoThreeSignedMatroid 2 {0, 1} :=
  isEmbracing_iff_neg_eq_singleton.mpr uniformTwoThreeSignedMatroid_anchoredFundCircuit_two.2

/-- Negative embracing witness on $U_{2,3}$: `{0, 2}` is not `1`-embracing in
`uniformTwoThreeSignedMatroid`. -/
theorem uniformTwoThreeSignedMatroid_not_isEmbracing :
    ¬ IsEmbracing uniformTwoThreeSignedMatroid 1 {0, 2} := by
  rw [isEmbracing_iff_neg_eq_singleton]
  exact uniformTwoThreeSignedMatroid_anchoredFundCircuit_one.2.2

/-- For the non-`1`-embracing basis `{0, 2}`, the `1`-embracing exchange distance is `⊤`. -/
theorem uniformTwoThreeSignedMatroid_embracingExchangeDist_nonEmbracing :
    embracingExchangeDist uniformTwoThreeSignedMatroid 1 {0, 2} {0, 2} = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  obtain ⟨_, T, _, hT⟩ := (embracingExchangeDist_le_iff_exists k).mp hk.symm.le
  exact uniformTwoThreeSignedMatroid_not_isEmbracing (hT.1 ▸ hT.2.2.1 0)

/-- `uniformTwoThreeSignedMatroid` satisfies `EmbracingExchangeConjectureFor` at rank `2`. -/
theorem uniformTwoThreeSignedMatroid_conjectureFor_two :
    EmbracingExchangeConjectureFor uniformTwoThreeSignedMatroid 2 := by
  intro hr e A B hA hB
  have hfin3 : ∀ x : Fin 3, (Set.univ \ {x} : Set (Fin 3)).encard = 2 := fun x ↦ by
    have hadd := Set.encard_sdiff_singleton_add_one (Set.mem_univ x)
    rw [show (Set.univ : Set (Fin 3)).encard = 3 by simp] at hadd
    have hfin : ((Set.univ : Set (Fin 3)) \ {x}).Finite := Set.toFinite _
    rw [← hfin.cast_ncard_eq] at hadd ⊢
    have hn : ((Set.univ : Set (Fin 3)) \ {x}).ncard + 1 = 3 := by exact_mod_cast hadd
    exact_mod_cast (by omega : ((Set.univ : Set (Fin 3)) \ {x}).ncard = 2)
  have heq_univ : ∀ X : Set (Fin 3), IsEmbracing uniformTwoThreeSignedMatroid e X →
      X = Set.univ \ {e} := fun X hX ↦ by
    have hX_ncard : X.ncard = 2 := by rw [hX.isBase.ncard_eq_rank, hr]
    have hX_card : X.encard = 2 := by rw [← (Set.toFinite X).cast_ncard_eq, hX_ncard]; rfl
    exact (Set.toFinite _).eq_of_subset_of_encard_le'
      (Set.subset_sdiff_singleton (Set.subset_univ X) hX.mem_ground_sdiff.2)
      (le_of_eq ((hfin3 e).trans hX_card.symm))
  rw [heq_univ A hA, heq_univ B hB, embracingExchangeDist_self (heq_univ A hA ▸ hA)]
  exact zero_le

end Conjecture

/-! ### 4. Vector and Affine Oriented Matroid Embracing Characterizations (Section 1.2) -/

section RealizableEmbracing

variable {α K W V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]

/-- **Conical-hull characterization of `e`-embracing bases in a vector oriented matroid**:
`IsEmbracing (vectorSignedMatroid K w E hE) e B` holds if and only if `B` is a basis of
`Matroid.vectorMatroid K w E`, `e ∈ E \ B`, and `w e` belongs to `PointedCone.hull K (w '' B)`. -/
theorem vectorSignedMatroid_isEmbracing_iff {w : α → W} {E B : Set α} {e : α} (hE : E.Finite) :
    IsEmbracing (vectorSignedMatroid K w E hE) e B ↔
      (Matroid.vectorMatroid K w E).IsBase B ∧ e ∈ E \ B ∧
        w e ∈ (PointedCone.hull K (w '' B) : Set W) :=
  isEmbracing_iff_neg_eq_singleton.trans
    (vectorSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff hE)

/-- **Convex-hull characterization of `e`-embracing bases in an affine oriented matroid**
(`simplex.tex`, Section 1.2, line 229): `IsEmbracing (affineSignedMatroid K v E hE) e B` holds if
and only if `B` is a basis of `(affineSignedMatroid K v E hE).toMatroid`, `e ∈ E \ B`, and
`v e ∈ convexHull K (v '' B)`. -/
theorem affineSignedMatroid_isEmbracing_iff {v : α → V} {E B : Set α} {e : α} (hE : E.Finite) :
    IsEmbracing (affineSignedMatroid K v E hE) e B ↔
      (affineSignedMatroid K v E hE).toMatroid.IsBase B ∧ e ∈ E \ B ∧
        v e ∈ convexHull K (v '' B) :=
  isEmbracing_iff_neg_eq_singleton.trans
    (affineSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff hE)

end RealizableEmbracing

end Papers.arxiv_2511_14526
