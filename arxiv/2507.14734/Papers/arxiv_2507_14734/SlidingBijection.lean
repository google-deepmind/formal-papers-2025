module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14734.RankVectors
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sliding Operation and Weighted Rogers–Ramanujan Identities

Defines the column-to-row sliding operation `slideDiagram`, proves its invariance of partition
size, Durfee square size, and main-diagonal hook lengths, constructs the sliding bijection
`slidingEquivBasis`, and derives Theorems 1, 2, 4(i), 4(ii), and 5 of Alladi
(`arXiv:2507.14734v2`).

## Main declarations

- `Papers.«arxiv-2507.14734».slideDiagram`, `Papers.«arxiv-2507.14734».slidingEquivBasis`,
  `Papers.«arxiv-2507.14734».partSignature_slidingEquivBasis`: sliding operation and its
  bijection with basis partitions.
- `Papers.«arxiv-2507.14734».theorem_4_ii`, `Papers.«arxiv-2507.14734».theorem_4_i`,
  `Papers.«arxiv-2507.14734».theorem_2`, `Papers.«arxiv-2507.14734».theorem_1`,
  `Papers.«arxiv-2507.14734».theorem_5`: weighted signature and binomial identities.

## Source correspondence

Corresponds to Sections 2, 3, 5, and 7 (`thm:1`, `thm:2`, `thm:4`, `thm:5`, `eq:2.7`, `eq:3.1`,
`eq:5.4`, `eq:5.5`) of K. Alladi, *Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

private theorem sum_powerset_pow_card {R : Type*} [CommSemiring R] (A : Finset ℕ) (z : R) :
    ∑ S ∈ A.powerset, z ^ S.card = (1 + z) ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha,
      pow_succ, mul_add, mul_one, ih]
    · congr 1
      rw [Finset.sum_image]
      · rw [← ih, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hnot : a ∉ t := fun hmem ↦ ha (Finset.mem_powerset.mp ht hmem)
        rw [Finset.card_insert_of_notMem hnot, pow_succ]
      · intro x hx y hy hxy
        have hx' : a ∉ x := fun hmem ↦ ha (Finset.mem_powerset.mp hx hmem)
        have hy' : a ∉ y := fun hmem ↦ ha (Finset.mem_powerset.mp hy hmem)
        have := congrArg (fun u ↦ u.erase a) hxy
        simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this
    · rw [Finset.disjoint_left]
      intro t ht hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨u, _, rfl⟩ := hmem
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))

/-- Slide all columns of lengths in `S` from the right arm to the bottom leg of `μ`. -/
def slideDiagram (μ : YoungDiagram) (S : Finset ℕ) : YoungDiagram :=
  YoungDiagram.ofDurfeeDecomp μ.durfee
    (ofPartMult μ.durfee fun l ↦ if l ∈ S then 0 else rightColMult μ l)
    (ofPartMult μ.durfee fun l ↦ bottomRowMult μ l + if l ∈ S then rightColMult μ l else 0)
    (rowLen_zero_ofPartMult_le _ _)
    (rowLen_zero_ofPartMult_le _ _)

theorem slideDiagram_def (μ : YoungDiagram) (S : Finset ℕ) :
    slideDiagram μ S =
      YoungDiagram.ofDurfeeDecomp μ.durfee
        (ofPartMult μ.durfee fun l ↦ if l ∈ S then 0 else rightColMult μ l)
        (ofPartMult μ.durfee fun l ↦ bottomRowMult μ l + if l ∈ S then rightColMult μ l else 0)
        (rowLen_zero_ofPartMult_le _ _)
        (rowLen_zero_ofPartMult_le _ _) := by
  rfl

/-- Sliding preserves the Durfee square side length. -/
theorem durfee_slideDiagram (μ : YoungDiagram) (S : Finset ℕ) :
    (slideDiagram μ S).durfee = μ.durfee := by
  rw [slideDiagram_def, YoungDiagram.durfee_ofDurfeeDecomp]

/-- Right-arm column multiplicity after sliding columns with lengths in `S`. -/
theorem rightColMult_slideDiagram (μ : YoungDiagram) (S : Finset ℕ) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ μ.durfee) :
    rightColMult (slideDiagram μ S) l = if l ∈ S then 0 else rightColMult μ l := by
  rw [slideDiagram_def, rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp,
    count_rowLens_ofPartMult]
  simp [hl1, hl2]

/-- Bottom-leg row multiplicity after sliding columns with lengths in `S`. -/
theorem bottomRowMult_slideDiagram (μ : YoungDiagram) (S : Finset ℕ) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ μ.durfee) :
    bottomRowMult (slideDiagram μ S) l =
      bottomRowMult μ l + if l ∈ S then rightColMult μ l else 0 := by
  rw [slideDiagram_def, bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp,
    count_rowLens_ofPartMult]
  simp [hl1, hl2]

/-- Sliding preserves total partition size. -/
theorem card_slideDiagram (μ : YoungDiagram) (S : Finset ℕ) :
    (slideDiagram μ S).card = μ.card := by
  rw [card_eq_durfee_sq_add_sum_mult, card_eq_durfee_sq_add_sum_mult, durfee_slideDiagram]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [rightColMult_slideDiagram μ S hl.1 hl.2, bottomRowMult_slideDiagram μ S hl.1 hl.2]
  split_ifs <;> ring

/-- Sliding preserves every main-diagonal hook length `hookLength μ (i, i)` for `i < μ.durfee`. -/
theorem hookLength_slideDiagram (μ : YoungDiagram) (S : Finset ℕ) {i : ℕ} (hi : i < μ.durfee) :
    YoungDiagram.hookLength (slideDiagram μ S) (i, i) = YoungDiagram.hookLength μ (i, i) := by
  have hi' : i < (slideDiagram μ S).durfee := by rwa [durfee_slideDiagram]
  rw [diag_hookLength_eq _ hi', diag_hookLength_eq μ hi, durfee_slideDiagram]
  congr 1
  have h1 := colLen_eq_sum_count (slideDiagram μ S).durfeeRightArm_rowLen_zero_le i
  have h2 := colLen_eq_sum_count (slideDiagram μ S).durfeeBottomLeg_rowLen_zero_le i
  have h3 := colLen_eq_sum_count μ.durfeeRightArm_rowLen_zero_le i
  have h4 := colLen_eq_sum_count μ.durfeeBottomLeg_rowLen_zero_le i
  rw [durfee_slideDiagram] at h1 h2
  rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hR := rightColMult_slideDiagram μ S (by omega) hl.2
  have hB := bottomRowMult_slideDiagram μ S (by omega) hl.2
  rw [rightColMult_def, rightColMult_def] at hR
  rw [bottomRowMult_def, bottomRowMult_def, rightColMult_def] at hB
  rw [hR, hB]
  split_ifs <;> omega

private theorem bottomRowMult_eq_zero_of_bot {μ : YoungDiagram} (h : μ.durfeeBottomLeg = ⊥)
    (l : ℕ) : bottomRowMult μ l = 0 := by
  rw [bottomRowMult_def, h, List.count_eq_zero]
  intro hmem
  have hlen : (⊥ : YoungDiagram).rowLens.length = 0 := by
    rw [YoungDiagram.length_rowLens]
    by_contra hne
    have h0 : (0, 0) ∈ (⊥ : YoungDiagram) :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
    exact YoungDiagram.notMem_bot (0, 0) h0
  rw [List.length_eq_zero_iff.mp hlen] at hmem
  exact List.not_mem_nil hmem

private theorem isBasisDiagram_slideDiagram {μ : YoungDiagram} (h : μ.durfeeBottomLeg = ⊥)
    (S : Finset ℕ) : IsBasisDiagram (slideDiagram μ S) := by
  rw [isBasisDiagram_iff_basisChar, basisChar_iff]
  intro l hlR hlB
  have hbd := rowLens_mem_bounds
    ((slideDiagram μ S).durfeeRightArm_rowLen_zero_le.trans_eq (durfee_slideDiagram μ S)) hlR
  have hRpos : 0 < rightColMult (slideDiagram μ S) l := by
    rw [rightColMult_def]; exact List.count_pos_iff.mpr hlR
  have hBpos : 0 < bottomRowMult (slideDiagram μ S) l := by
    rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hlB
  rw [rightColMult_slideDiagram μ S hbd.1 hbd.2] at hRpos
  rw [bottomRowMult_slideDiagram μ S hbd.1 hbd.2, bottomRowMult_eq_zero_of_bot h l] at hBpos
  split_ifs at hRpos hBpos <;> omega

private theorem bottomLeg_toFinset_slideDiagram {μ : YoungDiagram} (h : μ.durfeeBottomLeg = ⊥)
    {S : Finset ℕ} (hS : S ⊆ μ.durfeeRightArm.rowLens.toFinset) :
    (slideDiagram μ S).durfeeBottomLeg.rowLens.toFinset = S := by
  ext l
  rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def]
  constructor
  · intro hpos
    have hmem : l ∈ (slideDiagram μ S).durfeeBottomLeg.rowLens := by
      rw [← List.count_pos_iff, ← bottomRowMult_def]; exact hpos
    have hbd := rowLens_mem_bounds
      ((slideDiagram μ S).durfeeBottomLeg_rowLen_zero_le.trans_eq (durfee_slideDiagram μ S)) hmem
    rw [bottomRowMult_slideDiagram μ S hbd.1 hbd.2, bottomRowMult_eq_zero_of_bot h l] at hpos
    by_contra hnot
    simp [hnot] at hpos
  · intro hl
    have hlR : l ∈ μ.durfeeRightArm.rowLens := List.mem_toFinset.mp (hS hl)
    have hbd := rowLens_mem_bounds μ.durfeeRightArm_rowLen_zero_le hlR
    rw [bottomRowMult_slideDiagram μ S hbd.1 hbd.2, bottomRowMult_eq_zero_of_bot h l]
    simp only [hl, ↓reduceIte, zero_add, rightColMult_def]
    exact List.count_pos_iff.mpr hlR

private def unslideDiagram (ν : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofDurfeeDecomp ν.durfee
    (ofPartMult ν.durfee fun l ↦ rightColMult ν l + bottomRowMult ν l)
    ⊥
    (rowLen_zero_ofPartMult_le _ _)
    (by simp)

private theorem durfee_unslideDiagram (ν : YoungDiagram) :
    (unslideDiagram ν).durfee = ν.durfee :=
  YoungDiagram.durfee_ofDurfeeDecomp _ _ _ _ _

private theorem bottomLeg_unslideDiagram (ν : YoungDiagram) :
    (unslideDiagram ν).durfeeBottomLeg = ⊥ :=
  YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp _ _ _ _ _

private theorem rightColMult_unslideDiagram (ν : YoungDiagram) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ ν.durfee) :
    rightColMult (unslideDiagram ν) l = rightColMult ν l + bottomRowMult ν l := by
  dsimp only [unslideDiagram]
  rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
  simp [hl1, hl2]

private theorem card_unslideDiagram (ν : YoungDiagram) :
    (unslideDiagram ν).card = ν.card := by
  rw [card_eq_durfee_sq_add_sum_mult, card_eq_durfee_sq_add_sum_mult, durfee_unslideDiagram]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [rightColMult_unslideDiagram ν hl.1 hl.2,
    bottomRowMult_eq_zero_of_bot (bottomLeg_unslideDiagram ν) l, add_zero]

/-- Scoped `Fintype` instance on `{S : Finset ℕ // S ⊆ A}` via `A.powerset`. -/
scoped instance instFintypeSubsetFinset (A : Finset ℕ) : Fintype {S : Finset ℕ // S ⊆ A} :=
  Fintype.ofEquiv A.powerset (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset)

/-- Dependent-pair extensionality for subtype-indexed subset pairs. -/
theorem sigma_subtype_ext {α : Type*} {P : α → Prop} {Q : α → Finset ℕ}
    {x y : Σ p : {a : α // P a}, {S : Finset ℕ // S ⊆ Q p.1}}
    (h1 : x.1.1 = y.1.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨⟨p1, hp1⟩, ⟨S1, hS1⟩⟩
  rcases y with ⟨⟨p2, hp2⟩, ⟨S2, hS2⟩⟩
  dsimp only at h1 h2
  subst h1; subst h2
  rfl

/-- Bijection between pairs `(p, S)` (a primary partition `p` of `n` into `k` parts together
with a subset `S` of distinct column lengths to the right of its Durfee square) and basis
partitions of `n` with a `k × k` Durfee square. -/
def slidingEquivBasis (n k : ℕ) :
    (Σ p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k},
      {S : Finset ℕ // S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset}) ≃
      {q : Nat.Partition n // IsBasisPartition q ∧ q.durfee = k} where
  toFun x :=
    let μ := YoungDiagram.ofPartition x.1.1
    let ν := slideDiagram μ x.2.1
    have hcard : ν.card = n := (card_slideDiagram μ x.2.1).trans (YoungDiagram.card_ofPartition _)
    ⟨ν.toPartition hcard, by
      refine ⟨?_, ?_⟩
      · rw [isBasisPartition_iff, YoungDiagram.ofPartition_toPartition]
        exact isBasisDiagram_slideDiagram ((isPrimary_iff x.1.1).mp x.1.2.1) x.2.1
      · rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
          durfee_slideDiagram, Nat.Partition.durfee_ofPartition,
          ← (isPrimary_iff_rowLens_length_eq_durfee x.1.1).mp x.1.2.1,
          rowLens_length_ofPartition, x.1.2.2]⟩
  invFun q :=
    let ν := YoungDiagram.ofPartition q.1
    let μ := unslideDiagram ν
    have hcard : μ.card = n := (card_unslideDiagram ν).trans (YoungDiagram.card_ofPartition _)
    let p := μ.toPartition hcard
    have hp_prim : IsPrimary p := by
      rw [isPrimary_iff, YoungDiagram.ofPartition_toPartition]
      exact bottomLeg_unslideDiagram ν
    have hp_dur : p.durfee = k := by
      rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
        durfee_unslideDiagram, Nat.Partition.durfee_ofPartition, q.2.2]
    have hp_len : p.parts.card = k := by
      rw [← rowLens_length_ofPartition, (isPrimary_iff_rowLens_length_eq_durfee p).mp hp_prim,
        hp_dur]
    ⟨⟨p, hp_prim, hp_len⟩, ⟨ν.durfeeBottomLeg.rowLens.toFinset, by
      intro l hl
      rw [List.mem_toFinset] at hl ⊢
      rw [YoungDiagram.ofPartition_toPartition, ← List.count_pos_iff, ← rightColMult_def]
      have hbd := rowLens_mem_bounds ν.durfeeBottomLeg_rowLen_zero_le hl
      rw [rightColMult_unslideDiagram ν hbd.1 hbd.2]
      have hBpos : 0 < bottomRowMult ν l := by
        rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hl
      omega⟩⟩
  left_inv x := by
    obtain ⟨p, S⟩ := x
    let μ := YoungDiagram.ofPartition p.1
    have hp_bot : μ.durfeeBottomLeg = ⊥ := (isPrimary_iff p.1).mp p.2.1
    have hp_eq : (unslideDiagram (slideDiagram μ S.1)).toPartition
        ((card_unslideDiagram _).trans ((card_slideDiagram μ S.1).trans
          (YoungDiagram.card_ofPartition p.1))) = p.1 := by
      apply YoungDiagram.ofPartition_injective
      rw [YoungDiagram.ofPartition_toPartition]
      apply eq_of_durfee_mult_eq
      · rw [durfee_unslideDiagram, durfee_slideDiagram]
      · intro l hl1 hl2
        rw [durfee_unslideDiagram, durfee_slideDiagram] at hl2
        rw [rightColMult_unslideDiagram _ hl1 (by rwa [durfee_slideDiagram]),
          rightColMult_slideDiagram μ S.1 hl1 hl2,
          bottomRowMult_slideDiagram μ S.1 hl1 hl2,
          bottomRowMult_eq_zero_of_bot hp_bot l]
        dsimp only [μ]
        split_ifs <;> omega
      · intro l _ _
        rw [bottomRowMult_eq_zero_of_bot (bottomLeg_unslideDiagram _) l,
          bottomRowMult_eq_zero_of_bot hp_bot l]
    have hS_eq : (slideDiagram μ S.1).durfeeBottomLeg.rowLens.toFinset = S.1 :=
      bottomLeg_toFinset_slideDiagram hp_bot S.2
    refine sigma_subtype_ext
      (Q := fun a ↦ (YoungDiagram.ofPartition a).durfeeRightArm.rowLens.toFinset) ?_ ?_
    · dsimp only
      simpa only [YoungDiagram.ofPartition_toPartition] using hp_eq
    · dsimp only
      simpa only [YoungDiagram.ofPartition_toPartition] using hS_eq
  right_inv q := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    dsimp only
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition]
    set ν := YoungDiagram.ofPartition q.1
    have hbasis : IsBasisDiagram ν := (isBasisPartition_iff q.1).mp q.2.1
    apply eq_of_durfee_mult_eq
    · rw [durfee_slideDiagram, durfee_unslideDiagram]
    · intro l hl1 hl2
      rw [durfee_slideDiagram, durfee_unslideDiagram] at hl2
      rw [rightColMult_slideDiagram _ _ hl1 (by rwa [durfee_unslideDiagram]),
        rightColMult_unslideDiagram ν hl1 hl2]
      have hdisj := basisChar_mult_zero hbasis l
      by_cases hmem : l ∈ ν.durfeeBottomLeg.rowLens.toFinset
      · rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def] at hmem
        simp only [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def, hmem, ↓reduceIte]
        omega
      · simp only [hmem, ↓reduceIte]
        rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def] at hmem
        omega
    · intro l hl1 hl2
      rw [durfee_slideDiagram, durfee_unslideDiagram] at hl2
      rw [bottomRowMult_slideDiagram _ _ hl1 (by rwa [durfee_unslideDiagram]),
        bottomRowMult_eq_zero_of_bot (bottomLeg_unslideDiagram ν) l,
        rightColMult_unslideDiagram ν hl1 hl2]
      have hdisj := basisChar_mult_zero hbasis l
      by_cases hmem : l ∈ ν.durfeeBottomLeg.rowLens.toFinset
      · simp only [hmem, ↓reduceIte, zero_add]
        rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def] at hmem
        omega
      · simp only [hmem, ↓reduceIte, add_zero]
        rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def] at hmem
        omega

/-- Under the sliding bijection `slidingEquivBasis`, the signature of the resulting basis
partition equals the cardinality of the slidden column-length subset `S`. -/
theorem partSignature_slidingEquivBasis (n k : ℕ)
    (p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k})
    (S : {S : Finset ℕ // S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset}) :
    partSignature (slidingEquivBasis n k ⟨p, S⟩).1 = S.1.card := by
  have hbasis := (isBasisPartition_iff _).mp (slidingEquivBasis n k ⟨p, S⟩).2.1
  rw [partSignature_def, signature_eq_bottomDistinctCount hbasis, bottomDistinctCount_def]
  simp only [slidingEquivBasis, Equiv.coe_fn_mk, YoungDiagram.ofPartition_toPartition]
  rw [bottomLeg_toFinset_slideDiagram ((isPrimary_iff p.1).mp p.2.1) S.2]

/-! ### Weighted Signature and Binomial Identities -/

/-- No basis partition with a `k × k` Durfee square has signature strictly greater than `k`. -/
theorem basisSigCount_eq_zero_of_gt {n k s : ℕ} (hs : k < s) :
    basisSigCount n k s = 0 := by
  rw [basisSigCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hle : partSignature p ≤ k := by
    rw [partSignature_def, signature_def]
    calc (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition p).durfee ↦
            rankDiff (YoungDiagram.ofPartition p) i < 0).card
        ≤ (Finset.univ : Finset (Fin (YoungDiagram.ofPartition p).durfee)).card :=
          Finset.card_filter_le _ _
      _ = (YoungDiagram.ofPartition p).durfee := Finset.card_fin _
      _ = k := by rw [Nat.Partition.durfee_ofPartition, hp.2.1]
  omega

/-- Signature-weighted polynomial sum over basis partitions of `n` with Durfee size `k` equals
the `(1 + z)^t` weighted sum over primary partitions of `n` into `k` parts. -/
theorem theorem_4_ii {R : Type*} [CommSemiring R] (n k : ℕ) (z : R) :
    ∑ s ∈ Finset.range (k + 1), (basisSigCount n k s : R) * z ^ s =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsPrimary p ∧ p.parts.card = k),
        (1 + z) ^ primaryStrictCount p := by
  classical
  have hlhs :
      ∑ s ∈ Finset.range (k + 1), (basisSigCount n k s : R) * z ^ s =
        ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsBasisPartition q ∧ q.durfee = k),
          z ^ partSignature q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := partSignature) (t := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hfilt :
          (Finset.univ.filter (fun q : Nat.Partition n ↦ IsBasisPartition q ∧ q.durfee = k)).filter
            (fun q ↦ partSignature q = s) =
            Finset.univ.filter (fun q : Nat.Partition n ↦
              IsBasisPartition q ∧ q.durfee = k ∧ partSignature q = s) := by
        ext q
        simp [and_assoc]
      rw [hfilt, Finset.sum_congr rfl (fun q hq ↦ by
        rw [(Finset.mem_filter.mp hq).2.2.2]), Finset.sum_const, nsmul_eq_mul, basisSigCount_def]
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_range]
      have hle : partSignature q ≤ k := by
        rw [partSignature_def, signature_def]
        calc (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition q).durfee ↦
                rankDiff (YoungDiagram.ofPartition q) i < 0).card
            ≤ (Finset.univ : Finset (Fin (YoungDiagram.ofPartition q).durfee)).card :=
              Finset.card_filter_le _ _
          _ = (YoungDiagram.ofPartition q).durfee := Finset.card_fin _
          _ = k := by rw [Nat.Partition.durfee_ofPartition, hq.2.2]
      omega
  rw [hlhs]
  have hsub1 :
      ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsBasisPartition q ∧ q.durfee = k),
        z ^ partSignature q =
        ∑ q : {q : Nat.Partition n // IsBasisPartition q ∧ q.durfee = k},
          z ^ partSignature q.1 :=
    Finset.sum_subtype (p := fun q : Nat.Partition n ↦ IsBasisPartition q ∧ q.durfee = k)
      (Finset.univ.filter _) (fun _ ↦ by simp) (fun q ↦ z ^ partSignature q)
  rw [hsub1]
  rw [← Fintype.sum_equiv (slidingEquivBasis n k)
    (fun x ↦ z ^ x.2.1.card)
    (fun q ↦ z ^ partSignature q.1)
    (fun x ↦ by
      obtain ⟨p, S⟩ := x
      rw [partSignature_slidingEquivBasis])]
  rw [Fintype.sum_sigma]
  have hinner : ∀ p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k},
      (∑ S : {S : Finset ℕ //
          S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset},
        z ^ S.1.card) = (1 + z) ^ primaryStrictCount p.1 := by
    intro p
    set A := (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset
    have hpow :
        ∑ S : {S : Finset ℕ // S ⊆ A}, z ^ S.1.card = ∑ S ∈ A.powerset, z ^ S.card :=
      (Finset.sum_subtype (p := fun S : Finset ℕ ↦ S ⊆ A) A.powerset
        (fun _ ↦ Finset.mem_powerset) (fun S ↦ z ^ S.card)).symm
    rw [hpow, sum_powerset_pow_card, primaryStrictCount_eq_rightColDistinct p.2.1]
  simp_rw [hinner]
  exact (Finset.sum_subtype (p := fun p : Nat.Partition n ↦ IsPrimary p ∧ p.parts.card = k)
    (Finset.univ.filter _) (fun _ ↦ by simp) (fun p ↦ (1 + z) ^ primaryStrictCount p)).symm

/-- Signature-weighted polynomial sum over basis partitions of `n` with Durfee size `k` equals
the `(1 + z)^t` weighted sum over Rogers–Ramanujan partitions of `n` into `k` parts. -/
theorem theorem_4_i {R : Type*} [CommSemiring R] (n k : ℕ) (z : R) :
    ∑ s ∈ Finset.range (k + 1), (basisSigCount n k s : R) * z ^ s =
      ∑ p ∈ Finset.univ.filter
        (fun p : Nat.Partition n ↦ IsRogersRamanujan p ∧ p.parts.card = k),
        (1 + z) ^ rrStrictCount p := by
  classical
  rw [theorem_4_ii n k z]
  have h1 :
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsPrimary p ∧ p.parts.card = k),
        (1 + z) ^ primaryStrictCount p =
        ∑ p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k},
          (1 + z) ^ primaryStrictCount p.1 :=
    Finset.sum_subtype (p := fun p : Nat.Partition n ↦ IsPrimary p ∧ p.parts.card = k)
      (Finset.univ.filter _) (fun _ ↦ by simp) (fun p ↦ (1 + z) ^ primaryStrictCount p)
  have h2 :
      ∑ p ∈ Finset.univ.filter
        (fun p : Nat.Partition n ↦ IsRogersRamanujan p ∧ p.parts.card = k),
        (1 + z) ^ rrStrictCount p =
        ∑ q : {q : Nat.Partition n // IsRogersRamanujan q ∧ q.parts.card = k},
          (1 + z) ^ rrStrictCount q.1 :=
    Finset.sum_subtype (p := fun q : Nat.Partition n ↦ IsRogersRamanujan q ∧ q.parts.card = k)
      (Finset.univ.filter _) (fun _ ↦ by simp) (fun q ↦ (1 + z) ^ rrStrictCount q)
  rw [h1, h2]
  exact Fintype.sum_equiv (primaryEquivRogersRamanujan n k) _ _ fun p ↦ by
    rw [rrStrictCount_primaryEquivRogersRamanujan]

/-- Total count `basisCount n k` decomposes as the sum of `basisSigCount n k s` over `s ≤ k`. -/
theorem basisCount_eq_sum_basisSigCount (n k : ℕ) :
    basisCount n k = ∑ s ∈ Finset.range (k + 1), basisSigCount n k s := by
  rw [basisCount_def]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun q : Nat.Partition n ↦ IsBasisPartition q ∧ q.durfee = k))
    (t := Finset.range (k + 1)) (f := partSignature) (by
      intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      rw [Finset.mem_coe, Finset.mem_range]
      have hle : partSignature q ≤ k := by
        rw [partSignature_def, signature_def]
        calc (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition q).durfee ↦
                rankDiff (YoungDiagram.ofPartition q) i < 0).card
            ≤ (Finset.univ : Finset (Fin (YoungDiagram.ofPartition q).durfee)).card :=
              Finset.card_filter_le _ _
          _ = (YoungDiagram.ofPartition q).durfee := Finset.card_fin _
          _ = k := by rw [Nat.Partition.durfee_ofPartition, hq.2.2]
      omega)
  rw [h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [basisSigCount_def]
  congr 1
  ext q
  simp [and_assoc]

/-- The number of basis partitions of `n` with a `k × k` Durfee square equals the sum of
`2 ^ primaryStrictCount p` over primary partitions of `n` into `k` parts. -/
theorem theorem_2 (n k : ℕ) :
    basisCount n k =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsPrimary p ∧ p.parts.card = k),
        2 ^ primaryStrictCount p := by
  rw [basisCount_eq_sum_basisSigCount]
  simpa using theorem_4_ii (R := ℕ) n k 1

/-- Hirschhorn's identity: the number of basis partitions of `n` with a `k × k` Durfee square
equals the sum of `2 ^ rrStrictCount p` over Rogers–Ramanujan partitions of `n` into `k` parts. -/
theorem theorem_1 (n k : ℕ) :
    basisCount n k =
      ∑ p ∈ Finset.univ.filter
        (fun p : Nat.Partition n ↦ IsRogersRamanujan p ∧ p.parts.card = k),
        2 ^ rrStrictCount p := by
  rw [basisCount_eq_sum_basisSigCount]
  simpa using theorem_4_i (R := ℕ) n k 1

/-- The number of basis partitions of `n` with a `k × k` Durfee square and signature `j`
equals the sum of `Nat.choose (rrStrictCount p) j` over Rogers–Ramanujan partitions of `n`
into `k` parts. -/
theorem theorem_5 (n k j : ℕ) :
    basisSigCount n k j =
      ∑ p ∈ Finset.univ.filter
        (fun p : Nat.Partition n ↦ IsRogersRamanujan p ∧ p.parts.card = k),
        Nat.choose (rrStrictCount p) j := by
  classical
  rw [basisSigCount_def]
  have h1 :
      (Finset.univ.filter fun p : Nat.Partition n ↦
          IsBasisPartition p ∧ p.durfee = k ∧ partSignature p = j).card =
        (Finset.univ.filter fun q : {q : Nat.Partition n // IsBasisPartition q ∧ q.durfee = k} ↦
          partSignature q.1 = j).card := by
    refine Finset.card_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2.1,
      (Finset.mem_filter.mp hp).2.2.1⟩) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2.2.2⟩
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro q hq
      rw [Finset.mem_filter] at hq
      exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2.1, q.2.2, hq.2⟩, rfl⟩
  rw [h1]
  have h2 :
      (Finset.univ.filter fun q : {q : Nat.Partition n // IsBasisPartition q ∧ q.durfee = k} ↦
          partSignature q.1 = j).card =
        (Finset.univ.filter
          fun x : (Σ p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k},
            {S : Finset ℕ //
              S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset}) ↦
            x.2.1.card = j).card := by
    refine Finset.card_bij (fun q _ ↦ (slidingEquivBasis n k).symm q) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsig := partSignature_slidingEquivBasis n k
        ((slidingEquivBasis n k).symm q).1 ((slidingEquivBasis n k).symm q).2
      rw [Sigma.eta, Equiv.apply_symm_apply] at hsig
      omega
    · intro _ _ _ _ h
      exact (slidingEquivBasis n k).symm.injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨slidingEquivBasis n k x, ?_, (slidingEquivBasis n k).symm_apply_apply x⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨p, S⟩ := x
      rw [partSignature_slidingEquivBasis]
      exact hx.2
  rw [h2]
  have h3 :
      (Finset.univ.filter
        fun x : (Σ p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k},
          {S : Finset ℕ // S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset}) ↦
          x.2.1.card = j).card =
        ∑ p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k},
          Nat.choose (primaryStrictCount p.1) j := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hsigma :
        ∑ x : (Σ p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k},
          {S : Finset ℕ // S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset}),
          (if x.2.1.card = j then 1 else 0) =
          ∑ p : {p : Nat.Partition n // IsPrimary p ∧ p.parts.card = k},
            ∑ S : {S : Finset ℕ //
                S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset},
              (if S.1.card = j then 1 else 0) :=
      Fintype.sum_sigma _
    rw [hsigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    set A := (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset
    have hpow :
        ∑ S : {S : Finset ℕ // S ⊆ A}, (if S.1.card = j then 1 else 0) =
          ∑ S ∈ A.powerset, (if S.card = j then 1 else 0) :=
      (Finset.sum_subtype (p := fun S : Finset ℕ ↦ S ⊆ A) A.powerset
        (fun _ ↦ Finset.mem_powerset) (fun S ↦ if S.card = j then 1 else 0)).symm
    rw [hpow, Finset.sum_boole, Nat.cast_id]
    have hcard : (A.powerset.filter fun S ↦ S.card = j) = A.powersetCard j := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hcard, Finset.card_powersetCard, primaryStrictCount_eq_rightColDistinct p.2.1]
  rw [h3]
  rw [Fintype.sum_equiv (primaryEquivRogersRamanujan n k)
    (fun p ↦ Nat.choose (primaryStrictCount p.1) j)
    (fun q ↦ Nat.choose (rrStrictCount q.1) j)
    (fun p ↦ by rw [rrStrictCount_primaryEquivRogersRamanujan])]
  exact (Finset.sum_subtype
    (p := fun q : Nat.Partition n ↦ IsRogersRamanujan q ∧ q.parts.card = k)
    (Finset.univ.filter _) (fun _ ↦ by simp)
    (fun q ↦ Nat.choose (rrStrictCount q) j)).symm

/-- Formula for `rrStrictCount` in terms of an explicit row-length list `L`, free of dependent
index bounds. -/
theorem rrStrictCount_of_rowLens_eq {n : ℕ} {p : Nat.Partition n} {L : List ℕ}
    (hL : (YoungDiagram.ofPartition p).rowLens = L) :
    rrStrictCount p =
      ((Finset.range L.length).filter fun i ↦
        if i + 1 < L.length then L.getD (i + 1) 0 + 2 < L.getD i 0
        else 1 < L.getD i 0).card := by
  rw [rrStrictCount_def]
  refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    have hil : i.1 < L.length := by rw [← hL]; exact i.2
    refine ⟨Finset.mem_range.mpr hil, ?_⟩
    have hcond := hi.2
    have hg0 : (YoungDiagram.ofPartition p).rowLens[i.1] = L.getD i.1 0 := by
      simp [hL, List.getD_eq_getElem?_getD, hil]
    split_ifs at hcond with h1
    · have h2 : i.1 + 1 < L.length := by rwa [← hL]
      have hg1 : (YoungDiagram.ofPartition p).rowLens[i.1 + 1]'h1 = L.getD (i.1 + 1) 0 := by
        simp [hL, List.getD_eq_getElem?_getD, h2]
      simp only [h2, ↓reduceIte]
      omega
    · have h2 : ¬ (i.1 + 1 < L.length) := by rwa [← hL]
      simp only [h2, ↓reduceIte]
      omega
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hjl : j < (YoungDiagram.ofPartition p).rowLens.length := by rw [hL]; exact hj.1
    refine ⟨⟨j, hjl⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcond := hj.2
    have hg0 : (YoungDiagram.ofPartition p).rowLens[j]'hjl = L.getD j 0 := by
      simp [hL, List.getD_eq_getElem?_getD, hj.1]
    split_ifs at hcond with h1
    · have h2 : j + 1 < (YoungDiagram.ofPartition p).rowLens.length := by rwa [hL]
      have hg1 : (YoungDiagram.ofPartition p).rowLens[j + 1]'h2 = L.getD (j + 1) 0 := by
        simp [hL, List.getD_eq_getElem?_getD, h1]
      simp only [h2, ↓reduceDIte]
      omega
    · have h2 : ¬ (j + 1 < (YoungDiagram.ofPartition p).rowLens.length) := by rwa [hL]
      simp only [h2, ↓reduceDIte]
      omega

/-- Concrete non-vacuity check: `basisCount 6 2 = 4` and `basisSigCount 6 2 1 = 2`. -/
theorem basisCount_six_two : basisCount 6 2 = 4 ∧ basisSigCount 6 2 1 = 2 := by
  let q₁ : Nat.Partition 6 :=
    { parts := ([5, 1] : List ℕ)
      parts_pos := by
        intro x hx
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
      parts_sum := by simp }
  let q₂ : Nat.Partition 6 :=
    { parts := ([4, 2] : List ℕ)
      parts_pos := by
        intro x hx
        simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
      parts_sum := by simp }
  have hL1 : (YoungDiagram.ofPartition q₁).rowLens = [5, 1] := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    have hsorted : ([5, 1] : List ℕ).SortedGE := by
      rw [List.sortedGE_iff_pairwise]; simp
    have hperm : (q₁.parts.sort (· ≥ ·)).Perm [5, 1] :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq q₁.parts (· ≥ ·))
    exact hperm.eq_of_pairwise (fun a _ b _ hab hba ↦ le_antisymm hba hab)
      (Multiset.pairwise_sort _ _) (List.sortedGE_iff_pairwise.mp hsorted)
  have hL2 : (YoungDiagram.ofPartition q₂).rowLens = [4, 2] := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    have hsorted : ([4, 2] : List ℕ).SortedGE := by
      rw [List.sortedGE_iff_pairwise]; simp
    have hperm : (q₂.parts.sort (· ≥ ·)).Perm [4, 2] :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq q₂.parts (· ≥ ·))
    exact hperm.eq_of_pairwise (fun a _ b _ hab hba ↦ le_antisymm hba hab)
      (Multiset.pairwise_sort _ _) (List.sortedGE_iff_pairwise.mp hsorted)
  have hrr_set :
      Finset.univ.filter
          (fun p : Nat.Partition 6 ↦ IsRogersRamanujan p ∧ p.parts.card = 2) =
        {q₁, q₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hrr, hcard⟩
      have hlen : (YoungDiagram.ofPartition p).rowLens.length = 2 := by
        rw [rowLens_length_ofPartition, hcard]
      have hL : (YoungDiagram.ofPartition p).rowLens =
          [(YoungDiagram.ofPartition p).rowLen 0, (YoungDiagram.ofPartition p).rowLen 1] := by
        apply List.ext_getElem
        · rw [hlen]; rfl
        · intro i hi1 hi2
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
            rw [YoungDiagram.get_rowLens] <;> rfl
      have hsum : (YoungDiagram.ofPartition p).rowLen 0 +
          (YoungDiagram.ofPartition p).rowLen 1 = 6 := by
        have hs := YoungDiagram.sum_rowLens_eq_card (YoungDiagram.ofPartition p)
        rw [hL, YoungDiagram.card_ofPartition] at hs
        simpa using hs
      have hdiff := (isDiffAtLeast_iff 2 p).mp ((isRogersRamanujan_iff p).mp hrr) 0 (by omega)
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hdiff
      simp only [Nat.zero_add] at hdiff
      have hpos : 0 < (YoungDiagram.ofPartition p).rowLen 1 := by
        have hmem : (YoungDiagram.ofPartition p).rowLens[1]'(by omega) ∈
            (YoungDiagram.ofPartition p).rowLens := List.getElem_mem _
        have hp := YoungDiagram.pos_of_mem_rowLens _ _ hmem
        rwa [YoungDiagram.get_rowLens] at hp
      have hcases :
          ((YoungDiagram.ofPartition p).rowLen 0 = 5 ∧
            (YoungDiagram.ofPartition p).rowLen 1 = 1) ∨
          ((YoungDiagram.ofPartition p).rowLen 0 = 4 ∧
            (YoungDiagram.ofPartition p).rowLen 1 = 2) := by
        omega
      have hparts : p.parts = ((YoungDiagram.ofPartition p).rowLens : Multiset ℕ) := by
        rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left
        ext1
        rw [hparts, hL, h0, h1]
      · right
        ext1
        rw [hparts, hL, h0, h1]
    · rintro (rfl | rfl)
      · refine ⟨?_, by simp [q₁]⟩
        rw [isRogersRamanujan_iff, isDiffAtLeast_iff]
        intro i hi
        have hi0 : i = 0 := by rw [hL1] at hi; simp at hi; omega
        subst hi0
        have hg0 : (YoungDiagram.ofPartition q₁).rowLens[0] = 5 := by simp [hL1]
        have hg1 : (YoungDiagram.ofPartition q₁).rowLens[1] = 1 := by simp [hL1]
        simp only [Nat.zero_add]
        omega
      · refine ⟨?_, by simp [q₂]⟩
        rw [isRogersRamanujan_iff, isDiffAtLeast_iff]
        intro i hi
        have hi0 : i = 0 := by rw [hL2] at hi; simp at hi; omega
        subst hi0
        have hg0 : (YoungDiagram.ofPartition q₂).rowLens[0] = 4 := by simp [hL2]
        have hg1 : (YoungDiagram.ofPartition q₂).rowLens[1] = 2 := by simp [hL2]
        simp only [Nat.zero_add]
        omega
  have hsc51 : rrStrictCount q₁ = 1 := by
    rw [rrStrictCount_of_rowLens_eq hL1]
    decide
  have hsc42 : rrStrictCount q₂ = 1 := by
    rw [rrStrictCount_of_rowLens_eq hL2]
    decide
  have hne : q₁ ≠ q₂ := by
    intro h
    have := congrArg (fun p : Nat.Partition 6 ↦ (YoungDiagram.ofPartition p).rowLens) h
    rw [hL1, hL2] at this
    simp at this
  constructor
  · rw [theorem_1, hrr_set, Finset.sum_pair hne, hsc51, hsc42]; decide
  · rw [theorem_5, hrr_set, Finset.sum_pair hne, hsc51, hsc42]; decide

end Papers.arxiv_2507_14734
