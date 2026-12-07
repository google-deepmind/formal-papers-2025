module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2508_18658.ForestMatrices

import Mathlib.Data.Finset.Powerset

/-!
# Inverse Forest Matrix Map, Shuffles, and Quasi-Shuffle Matrix Sets

This module formalizes the constructive inverse $M^{-1}$ from forest-representable matrices
$\mathcal{FM}(X, \Omega)$ to decorated planar rooted forests $\mathcal{F}(X, \Omega)$, the
resulting bijection $F \mapsto M(F)$, $(k, l)$-shuffles $\mathrm{Sh}(k, l)$ and shuffle matrix
sets $\mathcal{FM}_\sigma(A, B)$, and $(k, l)$-quasi-shuffles $\mathrm{QSh}(k, l)$ and
quasi-shuffle matrix sets in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2508.18658».firstTreeSubweight`, `childrenSubmatrix`, `tailSubmatrix`,
  `ofForestMatrixN`, `ofForestMatrix`, `weight_ofForestMatrixN`, `ofForestMatrixN_toForestMatrixN`,
  `toForestMatrixN_ofForestMatrixN`, `forestEquivMatrixWeight`, `forestEquivMatrix`,
  `toForestMatrix_bijective`: constructive inverse from forest-representable matrices to
  decorated planar rooted forests and two-sided equivalences.
- `Papers.«arxiv-2508.18658».IsShuffle`, `shuffles`, `mem_shuffles_iff`,
  `shufflePermOfSubset`, `shuffleEquivPowersetCard`, `card_shuffles`, `IsShuffleMatrixMatch`,
  `assembleRawMatrix`, `assembleEmbedding`, `shuffleMatrices`, `mem_shuffleMatrices_iff`:
  $(k, l)$-shuffles, subset bijection, binomial cardinality $\binom{k+l}{k}$, and finite shuffle
  matrix sets without finiteness assumptions on $X$ or $\Omega$.
- `Papers.«arxiv-2508.18658».IsQuasiShuffleMap`, `QuasiShuffle`, `QuasiShuffle.ofShuffle`,
  `IsQuasiShuffleMatrixMatch`, `quasiShufflePreimage`, `quasiShuffleMatrices`,
  `mem_quasiShuffleMatrices_iff`: $(k, l)$-quasi-shuffles with `Fintype` structure and finite
  quasi-shuffle matrix sets $\mathcal{FM}_\sigma(A, B)$.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.5, Proposition 2.17 (lines 1296–1356): `ofForestMatrixN`, `ofForestMatrix`,
    `weight_ofForestMatrixN`, `ofForestMatrixN_toForestMatrixN`, `toForestMatrixN_ofForestMatrixN`,
    `forestEquivMatrixWeight`, `forestEquivMatrix`, `toForestMatrix_bijective`.
  - Section 2.5, Definition 2.18 (lines 1358–1375): `IsShuffle`, `shuffles`, `mem_shuffles_iff`,
    `shuffleEquivPowersetCard`, `card_shuffles`, `IsShuffleMatrixMatch`, `shuffleMatrices`,
    `mem_shuffleMatrices_iff`.
  - Section 2.5, Remark 2.24 (lines 1742–1756): `QuasiShuffle`, `instFintypeQuasiShuffle`,
    `IsQuasiShuffleMatrixMatch`, `quasiShuffleMatrices`, `mem_quasiShuffleMatrices_iff`.
-/

public section

namespace Papers.arxiv_2508_18658

/-! ### 3. Constructive Inverse `ofForestMatrixN` and Bijection -/

private theorem downward_closed_fin_iff {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hdown : ∀ i j : Fin n, i ≤ j → P j → P i) (j : Fin n) :
    P j ↔ j.val < (Finset.univ.filter P).card := by
  constructor
  · intro hj
    let emb : Fin (j.val + 1) ↪ Fin n :=
      ⟨fun k ↦ ⟨k.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hsub : Finset.univ.map emb ⊆ Finset.univ.filter P := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hdown (emb k) j (Fin.mk_le_mk.mpr (by omega)) hj⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard; omega
  · intro hlt; by_contra hnj
    let emb : Fin j.val ↪ Fin n :=
      ⟨fun k ↦ ⟨k.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hsub : Finset.univ.filter P ⊆ Finset.univ.map emb := fun i hi ↦ by
      have hiP := (Finset.mem_filter.mp hi).2
      have hij : i < j := by by_contra hge; exact hnj (hdown j i (not_lt.mp hge) hiP)
      exact Finset.mem_map.mpr ⟨⟨i.val, hij⟩, Finset.mem_univ _, rfl⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- Number of non-root descendants (`A_{0, j+1} = h`) of row `0` in `A`. -/
def firstTreeSubweight {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω (n + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ relAt A 0 j.succ = .ancH).card

/-- Bound `firstTreeSubweight A ≤ n` on an `(n + 1)`-row forest-representable matrix. -/
theorem firstTreeSubweight_le {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω (n + 1)) :
    firstTreeSubweight A ≤ n := by
  unfold firstTreeSubweight
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem relAt_zero_succ_eq_ancH_iff {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) (j : Fin n) :
    relAt A 0 j.succ = .ancH ↔ j.val < firstTreeSubweight A := by
  refine downward_closed_fin_iff (P := fun j : Fin n ↦ relAt A 0 j.succ = .ancH)
    (fun a b hab hb ↦ ?_) j
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hb
  · rcases relAt_of_lt A (Fin.succ_pos a) with ha | ha
    · exact ha
    · have hr := A.2.rightR_right (Fin.succ_pos a) (Fin.succ_lt_succ_iff.mpr hlt)
        ((relAt_eq_iff A 0 a.succ .rightR).mp ha)
      have hb' := (relAt_eq_iff A 0 b.succ .ancH).mp hb; rw [hr] at hb'; cases hb'

private theorem relAt_zero_succ_eq_rightR_iff {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) (j : Fin n) :
    relAt A 0 j.succ = .rightR ↔ firstTreeSubweight A ≤ j.val := by
  rw [← not_lt, ← relAt_zero_succ_eq_ancH_iff]
  rcases relAt_of_lt A (Fin.succ_pos j) with h | h <;> simp [h]

private theorem firstTreeSubweight_eq_zero_of_inl {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) {x : X} (hx : decorAt A 0 = Sum.inl x) :
    firstTreeSubweight A = 0 := by
  by_contra hne
  have hm_pos : 0 < firstTreeSubweight A := Nat.pos_of_ne_zero hne
  let j₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le hm_pos (firstTreeSubweight_le A)⟩
  have hanc : relAt A 0 j₀.succ = .ancH := (relAt_zero_succ_eq_ancH_iff A j₀).mpr hm_pos
  have hright : relAt A 0 j₀.succ = .rightR :=
    (relAt_eq_iff A 0 j₀.succ .rightR).mpr
      (A.2.leafX_rightR ((decorAt_eq_iff A 0 (Sum.inl x)).mp hx) (Fin.succ_pos j₀))
  rw [hanc] at hright; cases hright

private theorem cross_block_relAt_eq_rightR {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) {r s : Fin (n + 1)}
    (hr : r.val < firstTreeSubweight A + 1) (hs : firstTreeSubweight A + 1 ≤ s.val) :
    relAt A r s = .rightR := by
  refine Fin.cases ?_ (fun i hi ↦ ?_) r hr
  · refine Fin.cases (fun h ↦ by simp at h) (fun j hj _ ↦ ?_) s hs
    exact (relAt_zero_succ_eq_rightR_iff A j).mpr (by simp only [Fin.val_succ] at hj; omega)
  · refine Fin.cases (fun h ↦ by simp at h) (fun j hj ↦ ?_) s hs
    have hi' : i.val < firstTreeSubweight A := by simp only [Fin.val_succ] at hi; omega
    have hj' : firstTreeSubweight A ≤ j.val := by simp only [Fin.val_succ] at hj; omega
    have h0i := (relAt_eq_iff A 0 i.succ .ancH).mp ((relAt_zero_succ_eq_ancH_iff A i).mpr hi')
    have h0j := (relAt_eq_iff A 0 j.succ .rightR).mp ((relAt_zero_succ_eq_rightR_iff A j).mpr hj')
    have hij : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr (Fin.mk_lt_mk.mpr (by omega))
    have hsub := A.2.submatrix_two (Fin.succ_pos i) hij; rw [h0i, h0j, A.2.diag i.succ] at hsub
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false, false_and, false_or, true_and] at hsub
    exact (relAt_eq_iff A i.succ j.succ .rightR).mpr hsub

/-- Submatrix of descendants `{1, ..., m}` of the first tree's root in `A`. -/
def childrenSubmatrix {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω (n + 1)) :
    ForestRepMatrixN X Ω (firstTreeSubweight A) :=
  submatrixForest A
    (fun p ↦ ⟨p.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le p.isLt (firstTreeSubweight_le A))⟩)
    (by intro _ _ h; exact Fin.mk_lt_mk.mpr (by omega))

@[simp] theorem decorAt_childrenSubmatrix {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) (p : Fin (firstTreeSubweight A)) :
    decorAt (childrenSubmatrix A) p =
      decorAt A
        ⟨p.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le p.isLt (firstTreeSubweight_le A))⟩ :=
  decorAt_submatrixForest _ _ _ p

@[simp] theorem relAt_childrenSubmatrix {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) (p q : Fin (firstTreeSubweight A)) :
    relAt (childrenSubmatrix A) p q =
      relAt A ⟨p.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le p.isLt (firstTreeSubweight_le A))⟩
        ⟨q.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le q.isLt (firstTreeSubweight_le A))⟩ :=
  relAt_submatrixForest _ _ _ p q

/-- Submatrix of remaining component trees `{m + 1, ..., n}` in `A`. -/
def tailSubmatrix {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω (n + 1)) :
    ForestRepMatrixN X Ω (n - firstTreeSubweight A) :=
  submatrixForest A
    (fun q ↦ ⟨firstTreeSubweight A + 1 + q.val,
      by have := firstTreeSubweight_le A; have := q.isLt; omega⟩)
    (by intro _ _ h; exact Fin.mk_lt_mk.mpr (by omega))

@[simp] theorem decorAt_tailSubmatrix {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) (q : Fin (n - firstTreeSubweight A)) :
    decorAt (tailSubmatrix A) q =
      decorAt A ⟨firstTreeSubweight A + 1 + q.val,
        by have := firstTreeSubweight_le A; have := q.isLt; omega⟩ :=
  decorAt_submatrixForest _ _ _ q

@[simp] theorem relAt_tailSubmatrix {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) (p q : Fin (n - firstTreeSubweight A)) :
    relAt (tailSubmatrix A) p q =
      relAt A ⟨firstTreeSubweight A + 1 + p.val,
          by have := firstTreeSubweight_le A; have := p.isLt; omega⟩
        ⟨firstTreeSubweight A + 1 + q.val,
          by have := firstTreeSubweight_le A; have := q.isLt; omega⟩ :=
  relAt_submatrixForest _ _ _ p q

private def firstTreeSubmatrix {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω (n + 1)) :
    ForestRepMatrixN X Ω (firstTreeSubweight A + 1) :=
  submatrixForest A
    (fun p ↦ ⟨p.val, by have := firstTreeSubweight_le A; have := p.isLt; omega⟩)
    (by intro _ _ h; exact Fin.mk_lt_mk.mpr h)

private theorem decorAt_firstTreeSubmatrix {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) (p : Fin (firstTreeSubweight A + 1)) :
    decorAt (firstTreeSubmatrix A) p =
      decorAt A ⟨p.val, by have := firstTreeSubweight_le A; have := p.isLt; omega⟩ :=
  decorAt_submatrixForest _ _ _ p

private theorem relAt_firstTreeSubmatrix {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) (p q : Fin (firstTreeSubweight A + 1)) :
    relAt (firstTreeSubmatrix A) p q =
      relAt A ⟨p.val, by have := firstTreeSubweight_le A; have := p.isLt; omega⟩
        ⟨q.val, by have := firstTreeSubweight_le A; have := q.isLt; omega⟩ :=
  relAt_submatrixForest _ _ _ p q

private theorem decompose_first_tree {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω (n + 1)) :
    A = (concatMatrix (firstTreeSubmatrix A) (tailSubmatrix A)).castWeight
      (by have := firstTreeSubweight_le A; omega) := by
  symm; refine ForestRepMatrixN.ext_decorAt_relAt (fun r ↦ ?_) (fun r s ↦ ?_)
  · rw [decorAt_castWeight, decorAt_concatMatrix_val]; simp only [Fin.val_cast]
    split_ifs with hr
    · rw [decorAt_firstTreeSubmatrix]
    · rw [decorAt_tailSubmatrix]; congr 1; exact Fin.ext (by simp; omega)
  · rw [relAt_castWeight, relAt_concatMatrix_val]; simp only [Fin.val_cast]
    split_ifs with hr hs hs
    · rw [relAt_firstTreeSubmatrix]
    · exact (cross_block_relAt_eq_rightR A hr (by omega)).symm
    · exact (relAt_of_gt A (Fin.mk_lt_mk.mpr (by omega))).symm
    · rw [relAt_tailSubmatrix]; congr 1 <;> exact Fin.ext (by simp; omega)

private theorem firstTreeSubmatrix_of_inl {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) {x : X} (hx : decorAt A 0 = Sum.inl x) :
    firstTreeSubmatrix A =
      (leafXMatrix x).castWeight (by rw [firstTreeSubweight_eq_zero_of_inl A hx]) := by
  have hm0 := firstTreeSubweight_eq_zero_of_inl A hx
  refine ForestRepMatrixN.ext_decorAt_relAt (fun p ↦ ?_) (fun p q ↦ ?_)
  · have hp : p.val = 0 := by have := p.isLt; omega
    rw [decorAt_firstTreeSubmatrix, decorAt_castWeight, decorAt_leafXMatrix]
    have hp0 : (⟨p.val, by have := firstTreeSubweight_le A; have := p.isLt; omega⟩ : Fin (n + 1)) =
        0 := Fin.ext hp
    rw [hp0, hx]
  · have hp : p.val = 0 := by have := p.isLt; omega
    have hq : q.val = 0 := by have := q.isLt; omega
    obtain rfl : p = q := Fin.ext (hp.trans hq.symm); simp

private theorem firstTreeSubmatrix_of_inr {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω (n + 1)) {ω : Ω} (hω : decorAt A 0 = Sum.inr ω) :
    firstTreeSubmatrix A = graftMatrix ω (childrenSubmatrix A) := by
  refine ForestRepMatrixN.ext_decorAt_relAt (fun p ↦ ?_) (fun p q ↦ ?_)
  · refine Fin.cases ?_ (fun i ↦ ?_) p
    · rw [decorAt_firstTreeSubmatrix, decorAt_graftMatrix_zero]; exact hω
    · rw [decorAt_firstTreeSubmatrix, decorAt_graftMatrix_succ, decorAt_childrenSubmatrix]; rfl
  · refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q
    · simp
    · rw [relAt_firstTreeSubmatrix, relAt_graftMatrix_zero_succ]
      exact (relAt_zero_succ_eq_ancH_iff A ⟨j.val,
        Nat.lt_of_lt_of_le j.isLt (firstTreeSubweight_le A)⟩).mpr j.isLt
    · rw [relAt_firstTreeSubmatrix, relAt_graftMatrix_succ_zero]
      exact relAt_of_gt A (Fin.succ_pos _)
    · rw [relAt_firstTreeSubmatrix, relAt_graftMatrix_succ_succ, relAt_childrenSubmatrix]; rfl

/-- Constructive inverse reconstructing a decorated planar rooted forest from a forest-representable
matrix `A : ForestRepMatrixN X Ω n` by strong recursion on `n`. -/
def ofForestMatrixN {X Ω : Type*} : {n : ℕ} → ForestRepMatrixN X Ω n → DecoratedForest X Ω
  | 0, _ => 1
  | _ + 1, A =>
    have : firstTreeSubweight A ≤ _ := firstTreeSubweight_le A
    match decorAt A 0 with
    | Sum.inl x => leafXForest x * ofForestMatrixN (tailSubmatrix A)
    | Sum.inr ω =>
      graftForest ω (ofForestMatrixN (childrenSubmatrix A)) * ofForestMatrixN (tailSubmatrix A)
termination_by n _ => n
decreasing_by all_goals omega

/-- Constructive inverse from `ForestRepMatrix X Ω` to `DecoratedForest X Ω`. -/
@[expose] def ofForestMatrix {X Ω : Type*} (M : ForestRepMatrix X Ω) : DecoratedForest X Ω :=
  ofForestMatrixN M.2

/-- Definitional unfolding of `ofForestMatrix`. -/
theorem ofForestMatrix_def {X Ω : Type*} (M : ForestRepMatrix X Ω) :
    ofForestMatrix M = ofForestMatrixN M.2 := rfl

@[simp, grind =] theorem ofForestMatrixN_zero {X Ω : Type*} (A : ForestRepMatrixN X Ω 0) :
    ofForestMatrixN A = 1 := by simp [ofForestMatrixN]

@[simp, grind =] theorem ofForestMatrixN_castWeight {X Ω : Type*} {m n : ℕ} (h : m = n)
    (A : ForestRepMatrixN X Ω m) : ofForestMatrixN (A.castWeight h) = ofForestMatrixN A := by
  subst h; rw [ForestRepMatrixN.castWeight_rfl]

/-- The vertex weight of `ofForestMatrixN A` equals the row count `n` of `A`. -/
@[simp, grind =] theorem weight_ofForestMatrixN {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω n) : (ofForestMatrixN A).weight = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hm := firstTreeSubweight_le A
      rw [ofForestMatrixN]; split
      · rename_i x hx; have := firstTreeSubweight_eq_zero_of_inl A hx
        rw [DecoratedForest.weight_mul, DecoratedForest.weight_leafXForest,
          ih (n - firstTreeSubweight A) (by omega)]; omega
      · rw [DecoratedForest.weight_mul, DecoratedForest.weight_graftForest,
          ih (firstTreeSubweight A) (by omega), ih (n - firstTreeSubweight A) (by omega)]; omega

/-- Right-inverse theorem: `toForestMatrixN (ofForestMatrixN A)` recovers `A` up to
`weight_ofForestMatrixN A`. -/
theorem toForestMatrixN_ofForestMatrixN {X Ω : Type*} {n : ℕ} (A : ForestRepMatrixN X Ω n) :
    (toForestMatrixN (ofForestMatrixN A)).castWeight (weight_ofForestMatrixN A) = A := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact (eq_emptyForestMatrix _).trans (eq_emptyForestMatrix A).symm
    | succ n =>
      have hm := firstTreeSubweight_le A
      have hstep : ofForestMatrixN A =
          match decorAt A 0 with
          | Sum.inl x => leafXForest x * ofForestMatrixN (tailSubmatrix A)
          | Sum.inr ω =>
            graftForest ω (ofForestMatrixN (childrenSubmatrix A)) *
              ofForestMatrixN (tailSubmatrix A) := by rw [ofForestMatrixN]
      have hsig : toForestMatrix (ofForestMatrixN A) = ⟨n + 1, A⟩ := by
        rcases hdec : decorAt A 0 with x | ω
        · rw [hdec] at hstep; rw [hstep, toForestMatrix_mul]
          have hm0 := firstTreeSubweight_eq_zero_of_inl A hdec
          have h0 := ih (n - firstTreeSubweight A) (by omega) (tailSubmatrix A)
          have iht : toForestMatrixN (ofForestMatrixN (tailSubmatrix A)) =
              (tailSubmatrix A).castWeight (weight_ofForestMatrixN _).symm := by
            have h1 := congrArg
              (fun M : ForestRepMatrixN X Ω (n - firstTreeSubweight A) ↦
                M.castWeight (weight_ofForestMatrixN (tailSubmatrix A)).symm) h0
            simpa [ForestRepMatrixN.castWeight_trans] using h1
          refine ForestRepMatrix.ext_iff.mpr
            ⟨by rw [DecoratedForest.weight_leafXForest, weight_ofForestMatrixN]; omega, ?_⟩
          rw [toForestMatrixN_leafXForest, iht, concatMatrix_castWeight_left,
            concatMatrix_castWeight_right, ForestRepMatrixN.castWeight_trans,
            ForestRepMatrixN.castWeight_trans]
          conv_rhs => rw [decompose_first_tree A, firstTreeSubmatrix_of_inl A hdec,
            concatMatrix_castWeight_left, ForestRepMatrixN.castWeight_trans]
        · rw [hdec] at hstep; rw [hstep, toForestMatrix_mul]
          have h0c := ih (firstTreeSubweight A) (by omega) (childrenSubmatrix A)
          have ihc : toForestMatrixN (ofForestMatrixN (childrenSubmatrix A)) =
              (childrenSubmatrix A).castWeight (weight_ofForestMatrixN _).symm := by
            have h1 := congrArg
              (fun M : ForestRepMatrixN X Ω (firstTreeSubweight A) ↦
                M.castWeight (weight_ofForestMatrixN (childrenSubmatrix A)).symm) h0c
            simpa [ForestRepMatrixN.castWeight_trans] using h1
          have h0t := ih (n - firstTreeSubweight A) (by omega) (tailSubmatrix A)
          have iht : toForestMatrixN (ofForestMatrixN (tailSubmatrix A)) =
              (tailSubmatrix A).castWeight (weight_ofForestMatrixN _).symm := by
            have h1 := congrArg
              (fun M : ForestRepMatrixN X Ω (n - firstTreeSubweight A) ↦
                M.castWeight (weight_ofForestMatrixN (tailSubmatrix A)).symm) h0t
            simpa [ForestRepMatrixN.castWeight_trans] using h1
          refine ForestRepMatrix.ext_iff.mpr
            ⟨by rw [DecoratedForest.weight_graftForest, weight_ofForestMatrixN,
              weight_ofForestMatrixN]; omega, ?_⟩
          rw [toForestMatrixN_graftForest, ihc, graftMatrix_castWeight,
            ForestRepMatrixN.castWeight_trans, iht, concatMatrix_castWeight_left,
            concatMatrix_castWeight_right, ForestRepMatrixN.castWeight_trans,
            ForestRepMatrixN.castWeight_trans]
          conv_rhs => rw [decompose_first_tree A, firstTreeSubmatrix_of_inr A hdec]
      obtain ⟨_, hmat⟩ := ForestRepMatrix.ext_iff.mp hsig
      exact hmat

@[simp, grind =] theorem toForestMatrix_ofForestMatrixN {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω n) : toForestMatrix (ofForestMatrixN A) = ⟨n, A⟩ :=
  ForestRepMatrix.ext_iff.mpr ⟨weight_ofForestMatrixN A, toForestMatrixN_ofForestMatrixN A⟩

@[simp, grind =] theorem toForestMatrix_ofForestMatrix {X Ω : Type*} (M : ForestRepMatrix X Ω) :
    toForestMatrix (ofForestMatrix M) = M := by
  rcases M with ⟨n, A⟩; exact toForestMatrix_ofForestMatrixN A

private theorem ofForestMatrixN_concat_leafX {X Ω : Type*} (x : X) {k : ℕ}
    (B : ForestRepMatrixN X Ω k) :
    ofForestMatrixN (concatMatrix (leafXMatrix x) B) = leafXForest x * ofForestMatrixN B := by
  let M : ForestRepMatrixN X Ω (k + 1) :=
    (concatMatrix (leafXMatrix x) B).castWeight (Nat.add_comm 1 k)
  have hM : ofForestMatrixN (concatMatrix (leafXMatrix x) B) = ofForestMatrixN M :=
    (ofForestMatrixN_castWeight (Nat.add_comm 1 k) _).symm
  have hd0 : decorAt M 0 = Sum.inl x := by simp [M, decorAt_concatMatrix_val]
  have hm0 : firstTreeSubweight M = 0 := firstTreeSubweight_eq_zero_of_inl M hd0
  have htail : tailSubmatrix M = B.castWeight (by omega) := by
    refine ForestRepMatrixN.ext_decorAt_relAt (fun q ↦ ?_) (fun p q ↦ ?_)
    · rw [decorAt_tailSubmatrix, decorAt_castWeight]
      simp only [M, decorAt_castWeight, decorAt_concatMatrix_val, Fin.val_cast, hm0,
        show ¬ (0 + 1 + q.val < 1) by omega, ↓reduceDIte]
      exact congrArg (decorAt B) (Fin.ext (by simp))
    · rw [relAt_tailSubmatrix, relAt_castWeight]
      simp only [M, relAt_castWeight, relAt_concatMatrix_val, Fin.val_cast, hm0,
        show ¬ (0 + 1 + p.val < 1) by omega, show ¬ (0 + 1 + q.val < 1) by omega, ↓reduceDIte]
      exact congrArg₂ (relAt B) (Fin.ext (by simp)) (Fin.ext (by simp))
  rw [hM, ofForestMatrixN]; split
  · rename_i y hy; cases Sum.inl.inj (hd0.symm.trans hy); rw [htail, ofForestMatrixN_castWeight]
  · rename_i ω hω; rw [hd0] at hω; cases hω

private theorem ofForestMatrixN_concat_graft {X Ω : Type*} (ω : Ω) {m k : ℕ}
    (G : ForestRepMatrixN X Ω m) (B : ForestRepMatrixN X Ω k) :
    ofForestMatrixN (concatMatrix (graftMatrix ω G) B) =
      graftForest ω (ofForestMatrixN G) * ofForestMatrixN B := by
  let M : ForestRepMatrixN X Ω ((m + k) + 1) :=
    (concatMatrix (graftMatrix ω G) B).castWeight (by omega)
  have hM : ofForestMatrixN (concatMatrix (graftMatrix ω G) B) = ofForestMatrixN M :=
    (ofForestMatrixN_castWeight _ _).symm
  have hd0 : decorAt M 0 = Sum.inr ω := by
    simp only [M, decorAt_castWeight, decorAt_concatMatrix_val, Fin.val_cast, Fin.val_zero,
      Nat.zero_lt_succ, ↓reduceDIte]; exact decorAt_graftMatrix_zero ω G
  have hm_eq : firstTreeSubweight M = m := by
    have hiff : ∀ j : Fin (m + k), j.val < firstTreeSubweight M ↔ j.val < m := fun j ↦ by
      rw [← relAt_zero_succ_eq_ancH_iff]
      simp only [M, relAt_castWeight, relAt_concatMatrix_val, Fin.val_cast, Fin.val_zero,
        Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte]
      by_cases hj : j.val < m
      · rw [dite_eq_left (by omega)]
        have hs : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨j.val, hj⟩ := rfl
        have hz : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
        rw [hz, hs, relAt_graftMatrix_zero_succ]; simp [hj]
      · rw [dite_eq_right (by omega)]; simp [hj]
    have hle := firstTreeSubweight_le M
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ ((hiff ⟨firstTreeSubweight M, by omega⟩).mpr hlt)
    · exact lt_irrefl _ ((hiff ⟨m, by omega⟩).mp hgt)
  have hchild : childrenSubmatrix M = G.castWeight hm_eq.symm := by
    refine ForestRepMatrixN.ext_decorAt_relAt (fun p ↦ ?_) (fun p q ↦ ?_)
    · have hp : p.val + 1 < m + 1 := by have := p.isLt; omega
      rw [decorAt_childrenSubmatrix, decorAt_castWeight]
      simp only [M, decorAt_castWeight, decorAt_concatMatrix_val, Fin.val_cast, hp, ↓reduceDIte]
      have hs : (⟨p.val + 1, hp⟩ : Fin (m + 1)) = Fin.succ (p.cast hm_eq) := rfl
      rw [hs, decorAt_graftMatrix_succ]
    · have hp : p.val + 1 < m + 1 := by have := p.isLt; omega
      have hq : q.val + 1 < m + 1 := by have := q.isLt; omega
      rw [relAt_childrenSubmatrix, relAt_castWeight]
      simp only [M, relAt_castWeight, relAt_concatMatrix_val, Fin.val_cast, hp, hq, ↓reduceDIte]
      have hsp : (⟨p.val + 1, hp⟩ : Fin (m + 1)) = Fin.succ (p.cast hm_eq) := rfl
      have hsq : (⟨q.val + 1, hq⟩ : Fin (m + 1)) = Fin.succ (q.cast hm_eq) := rfl
      rw [hsp, hsq, relAt_graftMatrix_succ_succ]
  have htail : tailSubmatrix M = B.castWeight (by omega) := by
    refine ForestRepMatrixN.ext_decorAt_relAt (fun q ↦ ?_) (fun p q ↦ ?_)
    · have hq : ¬ (firstTreeSubweight M + 1 + q.val < m + 1) := by omega
      rw [decorAt_tailSubmatrix, decorAt_castWeight]
      simp only [M, decorAt_castWeight, decorAt_concatMatrix_val, Fin.val_cast, hq, ↓reduceDIte]
      exact congrArg (decorAt B) (Fin.ext (by
        have hlt : firstTreeSubweight M + 1 + q.val - (m + 1) = q.val := by omega
        exact hlt))
    · have hp : ¬ (firstTreeSubweight M + 1 + p.val < m + 1) := by omega
      have hq : ¬ (firstTreeSubweight M + 1 + q.val < m + 1) := by omega
      rw [relAt_tailSubmatrix, relAt_castWeight]
      simp only [M, relAt_castWeight, relAt_concatMatrix_val, Fin.val_cast, hp, hq, ↓reduceDIte]
      exact congrArg₂ (relAt B)
        (Fin.ext (by have hlt : firstTreeSubweight M + 1 + p.val - (m + 1) = p.val := by omega
                     exact hlt))
        (Fin.ext (by have hlt : firstTreeSubweight M + 1 + q.val - (m + 1) = q.val := by omega
                     exact hlt))
  rw [hM, ofForestMatrixN]; split
  · rename_i x hx; rw [hd0] at hx; cases hx
  · rename_i ω' hω'; cases Sum.inr.inj (hd0.symm.trans hω')
    rw [hchild, htail, ofForestMatrixN_castWeight, ofForestMatrixN_castWeight]

/-- Left-inverse theorem: `ofForestMatrixN (toForestMatrixN F) = F` for every decorated forest
`F`. -/
@[simp, grind =] theorem ofForestMatrixN_toForestMatrixN {X Ω : Type*}
    (F : DecoratedForest X Ω) : ofForestMatrixN (toForestMatrixN F) = F := by
  have hList : ∀ ts : List (DecoratedTree X Ω),
      (∀ T ∈ ts, ∀ xs : List (DecoratedTree X Ω),
        ofForestMatrixN (toListMatrixN xs) = ⟨xs⟩ →
          ofForestMatrixN (concatMatrix (toTreeMatrixN T) (toListMatrixN xs)) =
            DecoratedForest.ofTree T * ⟨xs⟩) →
      ofForestMatrixN (toListMatrixN ts) = ⟨ts⟩ := by
    intro ts; induction ts with
    | nil => intro _; exact ofForestMatrixN_zero emptyForestMatrix
    | cons T ts ih =>
      intro h; simp only [toListMatrixN, ofForestMatrixN_castWeight]; rw [DecoratedForest.mk_cons]
      exact h T List.mem_cons_self ts (ih fun S hS ↦ h S (List.mem_cons_of_mem T hS))
  have hTree : ∀ (T : DecoratedTree X Ω) (xs : List (DecoratedTree X Ω)),
      ofForestMatrixN (toListMatrixN xs) = ⟨xs⟩ →
      ofForestMatrixN (concatMatrix (toTreeMatrixN T) (toListMatrixN xs)) =
        DecoratedForest.ofTree T * ⟨xs⟩ := by
    intro T; induction T with
    | leafX x =>
      intro xs hxs; simp only [toTreeMatrixN]
      rw [concatMatrix_castWeight_left, ofForestMatrixN_castWeight,
        ofForestMatrixN_concat_leafX, hxs, leafXForest_def]
    | nodeΩ ω cs ih =>
      intro xs hxs; simp only [toTreeMatrixN]
      rw [concatMatrix_castWeight_left, ofForestMatrixN_castWeight,
        ofForestMatrixN_concat_graft, hList cs ih, hxs]; rfl
  rcases F with ⟨ts⟩
  rw [toForestMatrixN_def, ofForestMatrixN_castWeight]
  exact hList ts fun T _ ↦ hTree T

@[simp, grind =] theorem ofForestMatrix_toForestMatrix {X Ω : Type*} (F : DecoratedForest X Ω) :
    ofForestMatrix (toForestMatrix F) = F := ofForestMatrixN_toForestMatrixN F

/-- Weight-graded equivalence between decorated planar rooted forests of weight `n` and
`n × (n + 1)` forest-representable matrices `ForestRepMatrixN X Ω n`. -/
@[expose] def forestEquivMatrixWeight (X Ω : Type*) (n : ℕ) :
    { F : DecoratedForest X Ω // F.weight = n } ≃ ForestRepMatrixN X Ω n where
  toFun F := (toForestMatrixN F.1).castWeight F.2
  invFun A := ⟨ofForestMatrixN A, weight_ofForestMatrixN A⟩
  left_inv F := Subtype.ext (by simp)
  right_inv A := toForestMatrixN_ofForestMatrixN A

@[simp, grind =] theorem forestEquivMatrixWeight_apply {X Ω : Type*} {n : ℕ}
    (F : { F : DecoratedForest X Ω // F.weight = n }) :
    forestEquivMatrixWeight X Ω n F = (toForestMatrixN F.1).castWeight F.2 := rfl

@[simp, grind =] theorem forestEquivMatrixWeight_symm_apply {X Ω : Type*} {n : ℕ}
    (A : ForestRepMatrixN X Ω n) :
    (forestEquivMatrixWeight X Ω n).symm A = ⟨ofForestMatrixN A, weight_ofForestMatrixN A⟩ := rfl

/-- Equivalence $F \mapsto M(F)$ between $\mathcal{F}(X, \Omega)$ (`DecoratedForest X Ω`) and
$\mathcal{FM}(X, \Omega)$ (`ForestRepMatrix X Ω`). -/
@[expose] def forestEquivMatrix (X Ω : Type*) : DecoratedForest X Ω ≃ ForestRepMatrix X Ω where
  toFun := toForestMatrix
  invFun := ofForestMatrix
  left_inv := ofForestMatrix_toForestMatrix
  right_inv := toForestMatrix_ofForestMatrix

@[simp, grind =] theorem forestEquivMatrix_apply {X Ω : Type*} (F : DecoratedForest X Ω) :
    forestEquivMatrix X Ω F = toForestMatrix F := rfl

@[simp, grind =] theorem forestEquivMatrix_symm_apply {X Ω : Type*} (M : ForestRepMatrix X Ω) :
    (forestEquivMatrix X Ω).symm M = ofForestMatrix M := rfl

/-- The matrix representation map `toForestMatrix : DecoratedForest X Ω → ForestRepMatrix X Ω` is
bijective. -/
theorem toForestMatrix_bijective (X Ω : Type*) : Function.Bijective (@toForestMatrix X Ω) :=
  (forestEquivMatrix X Ω).bijective

/-! ### 4. `(k, l)`-Shuffles `Sh(k, l)` and Shuffle Matrix Sets `ℱℳ_σ(A, B)` -/

/-- A permutation `σ : Equiv.Perm (Fin (k + l))` is a `(k, l)`-shuffle if it is strictly increasing
on `Fin.castAdd l` and strictly increasing on `Fin.natAdd k`. -/
@[expose] def IsShuffle (k l : ℕ) (σ : Equiv.Perm (Fin (k + l))) : Prop :=
  (StrictMono fun i : Fin k ↦ σ (Fin.castAdd l i)) ∧
    (StrictMono fun j : Fin l ↦ σ (Fin.natAdd k j))

/-- Definitional unfolding of `IsShuffle`. -/
theorem isShuffle_def (k l : ℕ) (σ : Equiv.Perm (Fin (k + l))) :
    IsShuffle k l σ ↔
      (StrictMono fun i : Fin k ↦ σ (Fin.castAdd l i)) ∧
        (StrictMono fun j : Fin l ↦ σ (Fin.natAdd k j)) := Iff.rfl

/-- Decidability of `IsShuffle k l`. -/
instance instDecidablePredIsShuffle (k l : ℕ) : DecidablePred (IsShuffle k l) := fun σ ↦
  decidable_of_iff
    ((∀ a b : Fin k, a < b → σ (Fin.castAdd l a) < σ (Fin.castAdd l b)) ∧
      (∀ a b : Fin l, a < b → σ (Fin.natAdd k a) < σ (Fin.natAdd k b)))
    Iff.rfl

/-- Finite set $\mathrm{Sh}(k, l) \subseteq \mathfrak{S}_{k+l}$ of all `(k, l)`-shuffles. -/
def shuffles (k l : ℕ) : Finset (Equiv.Perm (Fin (k + l))) :=
  Finset.univ.filter (IsShuffle k l)

@[simp, grind =] theorem mem_shuffles_iff {k l : ℕ} {σ : Equiv.Perm (Fin (k + l))} :
    σ ∈ shuffles k l ↔ IsShuffle k l σ :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ σ))

private theorem shuffleFunOfSubset_injective (k l : ℕ) (I : Finset (Fin (k + l)))
    (hI : I.card = k) (hIc : Iᶜ.card = l) :
    Function.Injective
      (fun u : Fin (k + l) ↦
        (Fin.addCases (I.orderEmbOfFin hI) (Iᶜ.orderEmbOfFin hIc) u : Fin (k + l))) := by
  intro u v huv
  let g₁ : Fin k → Fin (k + l) := fun i ↦ I.orderEmbOfFin hI i
  let g₂ : Fin l → Fin (k + l) := fun j ↦ Iᶜ.orderEmbOfFin hIc j
  have hL : ∀ i : Fin k,
      (Fin.addCases g₁ g₂ (Fin.castAdd l i) : Fin (k + l)) = g₁ i := fun i ↦
    Fin.addCases_left i
  have hR : ∀ j : Fin l,
      (Fin.addCases g₁ g₂ (Fin.natAdd k j) : Fin (k + l)) = g₂ j := fun j ↦
    Fin.addCases_right j
  have h1 :
      (Fin.addCases g₁ g₂ u : Fin (k + l)) = Fin.addCases g₁ g₂ v := huv
  by_cases hu : u.val < k <;> by_cases hv : v.val < k
  · have hu' : u = Fin.castAdd l ⟨u.val, hu⟩ := Fin.ext rfl
    have hv' : v = Fin.castAdd l ⟨v.val, hv⟩ := Fin.ext rfl
    have heq : g₁ ⟨u.val, hu⟩ = g₁ ⟨v.val, hv⟩ := by
      rw [← hL ⟨u.val, hu⟩, ← hL ⟨v.val, hv⟩, ← hu', ← hv']; exact h1
    have hij := congrArg Fin.val ((I.orderEmbOfFin hI).injective heq)
    exact Fin.ext (by simpa using hij)
  · exfalso
    have hu' : u = Fin.castAdd l ⟨u.val, hu⟩ := Fin.ext rfl
    have hv' : v = Fin.natAdd k ⟨v.val - k, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have heq : g₁ ⟨u.val, hu⟩ = g₂ ⟨v.val - k, by omega⟩ := by
      rw [← hL ⟨u.val, hu⟩, ← hR ⟨v.val - k, by omega⟩, ← hu', ← hv']; exact h1
    have hm₁ := Finset.orderEmbOfFin_mem I hI ⟨u.val, hu⟩
    have hm₂ := Finset.orderEmbOfFin_mem Iᶜ hIc ⟨v.val - k, by omega⟩
    have heq' : I.orderEmbOfFin hI ⟨u.val, hu⟩ = Iᶜ.orderEmbOfFin hIc ⟨v.val - k, by omega⟩ := heq
    rw [← heq'] at hm₂; exact (Finset.mem_compl.mp hm₂) hm₁
  · exfalso
    have hu' : u = Fin.natAdd k ⟨u.val - k, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have hv' : v = Fin.castAdd l ⟨v.val, hv⟩ := Fin.ext rfl
    have heq : g₂ ⟨u.val - k, by omega⟩ = g₁ ⟨v.val, hv⟩ := by
      rw [← hR ⟨u.val - k, by omega⟩, ← hL ⟨v.val, hv⟩, ← hu', ← hv']; exact h1
    have hm₁ := Finset.orderEmbOfFin_mem Iᶜ hIc ⟨u.val - k, by omega⟩
    have hm₂ := Finset.orderEmbOfFin_mem I hI ⟨v.val, hv⟩
    have heq' : Iᶜ.orderEmbOfFin hIc ⟨u.val - k, by omega⟩ = I.orderEmbOfFin hI ⟨v.val, hv⟩ := heq
    rw [heq'] at hm₁; exact (Finset.mem_compl.mp hm₁) hm₂
  · have hu' : u = Fin.natAdd k ⟨u.val - k, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have hv' : v = Fin.natAdd k ⟨v.val - k, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have heq : g₂ ⟨u.val - k, by omega⟩ = g₂ ⟨v.val - k, by omega⟩ := by
      rw [← hR ⟨u.val - k, by omega⟩, ← hR ⟨v.val - k, by omega⟩, ← hu', ← hv']; exact h1
    have hij := congrArg Fin.val ((Iᶜ.orderEmbOfFin hIc).injective heq)
    exact Fin.ext (by dsimp at hij; omega)

/-- Reconstructs the unique `(k, l)`-shuffle permutation whose first `k` values form `I`. -/
noncomputable def shufflePermOfSubset (k l : ℕ) (I : Finset (Fin (k + l)))
    (hI : I.card = k) : Equiv.Perm (Fin (k + l)) :=
  let hIc : Iᶜ.card = l := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
  Equiv.ofBijective
    (fun u : Fin (k + l) ↦
      (Fin.addCases (I.orderEmbOfFin hI) (Iᶜ.orderEmbOfFin hIc) u : Fin (k + l)))
    (Finite.injective_iff_bijective.mp (shuffleFunOfSubset_injective k l I hI hIc))

@[simp] private theorem shufflePermOfSubset_castAdd (k l : ℕ) (I : Finset (Fin (k + l)))
    (hI : I.card = k) (i : Fin k) :
    shufflePermOfSubset k l I hI (Fin.castAdd l i) = I.orderEmbOfFin hI i := by
  change (Fin.addCases (I.orderEmbOfFin hI)
    (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]; omega))
    (Fin.castAdd l i) : Fin (k + l)) = _
  exact Fin.addCases_left i

@[simp] private theorem shufflePermOfSubset_natAdd (k l : ℕ) (I : Finset (Fin (k + l)))
    (hI : I.card = k) (j : Fin l) :
    shufflePermOfSubset k l I hI (Fin.natAdd k j) =
      Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]; omega) j := by
  change (Fin.addCases (I.orderEmbOfFin hI)
    (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hI]; omega))
    (Fin.natAdd k j) : Fin (k + l)) = _
  exact Fin.addCases_right j

/-- Equivalence between `(k, l)`-shuffles and `k`-element subsets of `Fin (k + l)`, sending `σ` to
`{σ(0), ..., σ(k - 1)}` and reconstructing `σ` via `Finset.orderEmbOfFin` on `I` and `Iᶜ`. -/
@[expose] noncomputable def shuffleEquivPowersetCard (k l : ℕ) :
    { σ : Equiv.Perm (Fin (k + l)) // IsShuffle k l σ } ≃
      { I : Finset (Fin (k + l)) // I.card = k } where
  toFun σ :=
    ⟨Finset.univ.image (fun i : Fin k ↦ σ.1 (Fin.castAdd l i)), by
      rw [Finset.card_image_of_injective _
        (fun a b h ↦ Fin.castAdd_injective k l (σ.1.injective h)),
        Finset.card_univ, Fintype.card_fin]⟩
  invFun I :=
    ⟨shufflePermOfSubset k l I.1 I.2,
      ⟨fun a b hab ↦ by
         simp only [shufflePermOfSubset_castAdd]; exact (I.1.orderEmbOfFin I.2).strictMono hab,
       fun a b hab ↦ by
         simp only [shufflePermOfSubset_natAdd]
         exact (I.1ᶜ.orderEmbOfFin
           (by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega)).strictMono hab⟩⟩
  left_inv := fun ⟨σ, hσ₁, hσ₂⟩ ↦ by
    let I : Finset (Fin (k + l)) := Finset.univ.image (fun i : Fin k ↦ σ (Fin.castAdd l i))
    have hI : I.card = k := by
      rw [Finset.card_image_of_injective _
        (fun a b h ↦ Fin.castAdd_injective k l (σ.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hIc : Iᶜ.card = l := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    have hleft : (fun i : Fin k ↦ σ (Fin.castAdd l i)) = I.orderEmbOfFin hI :=
      Finset.orderEmbOfFin_unique hI
        (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hσ₁
    have hright : (fun j : Fin l ↦ σ (Fin.natAdd k j)) = Iᶜ.orderEmbOfFin hIc :=
      Finset.orderEmbOfFin_unique hIc (fun j ↦ Finset.mem_compl.mpr fun hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        have := congrArg Fin.val (σ.injective hi)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega) hσ₂
    refine Subtype.ext (Equiv.ext fun u ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u)
    · rw [shufflePermOfSubset_castAdd]; exact (congrFun hleft i).symm
    · rw [shufflePermOfSubset_natAdd]; exact (congrFun hright j).symm
  right_inv := fun ⟨I, hI⟩ ↦ Subtype.ext (by
    change Finset.univ.image (fun i : Fin k ↦ shufflePermOfSubset k l I hI (Fin.castAdd l i)) = I
    simp only [shufflePermOfSubset_castAdd]
    exact Finset.image_orderEmbOfFin_univ I hI)

/-- The number of `(k, l)`-shuffles equals the binomial coefficient `(k + l).choose k`. -/
@[simp, grind =] theorem card_shuffles (k l : ℕ) : (shuffles k l).card = (k + l).choose k := by
  have h1 : (shuffles k l).card =
      Fintype.card { σ : Equiv.Perm (Fin (k + l)) // IsShuffle k l σ } := by
    rw [shuffles, Fintype.card_subtype]
  have h2 : Fintype.card { I : Finset (Fin (k + l)) // I.card = k } =
      ((Finset.univ : Finset (Fin (k + l))).powersetCard k).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun I ↦ ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩,
       fun I ↦ ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [h1, Fintype.card_congr (shuffleEquivPowersetCard k l), h2, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Shuffle matrix matching condition `C ∈ ℱℳ_σ(A, B)`. -/
@[expose] def IsShuffleMatrixMatch {X Ω : Type*} {k l : ℕ} (σ : Equiv.Perm (Fin (k + l)))
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l)
    (C : ForestRepMatrixN X Ω (k + l)) : Prop :=
  (∀ i : Fin k, C.1 (σ (Fin.castAdd l i)) 0 = A.1 i 0) ∧
  (∀ i : Fin l, C.1 (σ (Fin.natAdd k i)) 0 = B.1 i 0) ∧
  (∀ i j : Fin k, C.1 (σ (Fin.castAdd l i)) (σ (Fin.castAdd l j)).succ = A.1 i j.succ) ∧
  (∀ i j : Fin l, C.1 (σ (Fin.natAdd k i)) (σ (Fin.natAdd k j)).succ = B.1 i j.succ)

/-- Definitional unfolding of `IsShuffleMatrixMatch`. -/
theorem isShuffleMatrixMatch_def {X Ω : Type*} {k l : ℕ} (σ : Equiv.Perm (Fin (k + l)))
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l)
    (C : ForestRepMatrixN X Ω (k + l)) :
    IsShuffleMatrixMatch σ A B C ↔
      (∀ i : Fin k, C.1 (σ (Fin.castAdd l i)) 0 = A.1 i 0) ∧
      (∀ i : Fin l, C.1 (σ (Fin.natAdd k i)) 0 = B.1 i 0) ∧
      (∀ i j : Fin k, C.1 (σ (Fin.castAdd l i)) (σ (Fin.castAdd l j)).succ = A.1 i j.succ) ∧
      (∀ i j : Fin l, C.1 (σ (Fin.natAdd k i)) (σ (Fin.natAdd k j)).succ = B.1 i j.succ) :=
  Iff.rfl

/-- Whenever `σ` is a `(k, l)`-shuffle, `IsShuffleMatrixMatch σ A B C` holds iff the induced
submatrices of `C` on `{σ(0), ..., σ(k - 1)}` and `{σ(k), ..., σ(k + l - 1)}` equal `A` and `B`. -/
theorem isShuffleMatrixMatch_iff_submatrixForest {X Ω : Type*} {k l : ℕ}
    {σ : Equiv.Perm (Fin (k + l))} (hσ : IsShuffle k l σ)
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l)
    (C : ForestRepMatrixN X Ω (k + l)) :
    IsShuffleMatrixMatch σ A B C ↔
      submatrixForest C (fun i ↦ σ (Fin.castAdd l i)) hσ.1 = A ∧
        submatrixForest C (fun j ↦ σ (Fin.natAdd k j)) hσ.2 = B := by
  constructor
  · rintro ⟨hA₀, hB₀, hA₁, hB₁⟩
    exact ⟨ForestRepMatrixN.ext_decorAt_relAt
        (fun i ↦ by rw [decorAt_submatrixForest, decorAt_eq_iff, hA₀, inl_decorAt])
        (fun i j ↦ by rw [relAt_submatrixForest, relAt_eq_iff, hA₁, inr_relAt]),
      ForestRepMatrixN.ext_decorAt_relAt
        (fun i ↦ by rw [decorAt_submatrixForest, decorAt_eq_iff, hB₀, inl_decorAt])
        (fun i j ↦ by rw [relAt_submatrixForest, relAt_eq_iff, hB₁, inr_relAt])⟩
  · rintro ⟨hA, hB⟩; subst hA hB
    exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Assembles a `RawForestMatrix X Ω n` from column-`0` decorations `d` and relation table `R`. -/
def assembleRawMatrix {X Ω : Type*} {n : ℕ} (d : Fin n → X ⊕ Ω)
    (R : Fin n → Fin n → ForestRelSym) : RawForestMatrix X Ω n :=
  Matrix.of fun r c ↦ Fin.cases (Sum.inl (d r)) (fun s ↦ Sum.inr (R r s)) c

private theorem assembleRawMatrix_decorAt_relAt {X Ω : Type*} {n : ℕ}
    (C : ForestRepMatrixN X Ω n) : assembleRawMatrix (decorAt C) (relAt C) = C.1 := by
  ext r c
  exact Fin.cases (by simp [assembleRawMatrix]) (fun s ↦ by simp [assembleRawMatrix]) c

/-- Embedding of valid `ForestRelSym` tables at fixed column-`0` vector `d` into
`ForestRepMatrixN X Ω n`. -/
def assembleEmbedding {X Ω : Type*} {n : ℕ} (d : Fin n → X ⊕ Ω) :
    { R : Fin n → Fin n → ForestRelSym // IsForestRepresentable (assembleRawMatrix d R) } ↪
      ForestRepMatrixN X Ω n where
  toFun R := ⟨assembleRawMatrix d R.1, R.2⟩
  inj' _ _ h := Subtype.ext (funext fun r ↦ funext fun s ↦ by
    have hs := congrFun (congrFun (congrArg Subtype.val h) r) s.succ
    simpa [assembleRawMatrix] using hs)

@[simp] private theorem assembleEmbedding_val {X Ω : Type*} {n : ℕ} (d : Fin n → X ⊕ Ω)
    (R : { R : Fin n → Fin n → ForestRelSym // IsForestRepresentable (assembleRawMatrix d R) }) :
    (assembleEmbedding d R).1 = assembleRawMatrix d R.1 := rfl

/-- Finite set $\mathcal{FM}_\sigma(A, B)$ of forest-representable `(k + l) × (k + l + 1)` matrices
matching `A` and `B` along `σ` (computable with zero `Fintype` or `DecidableEq` assumptions on `X`
or `Ω`). -/
def shuffleMatrices {X Ω : Type*} {k l : ℕ} (σ : Equiv.Perm (Fin (k + l)))
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l) :
    Finset (ForestRepMatrixN X Ω (k + l)) :=
  (Finset.univ.filter fun R :
      { R : Fin (k + l) → Fin (k + l) → ForestRelSym //
        IsForestRepresentable
          (assembleRawMatrix (fun r ↦ Fin.addCases (decorAt A) (decorAt B) (σ.symm r)) R) } ↦
    (∀ i j : Fin k, R.1 (σ (Fin.castAdd l i)) (σ (Fin.castAdd l j)) = relAt A i j) ∧
      (∀ i j : Fin l, R.1 (σ (Fin.natAdd k i)) (σ (Fin.natAdd k j)) = relAt B i j)).map
    (assembleEmbedding (fun r ↦ Fin.addCases (decorAt A) (decorAt B) (σ.symm r)))

@[simp, grind =] theorem mem_shuffleMatrices_iff {X Ω : Type*} {k l : ℕ}
    {σ : Equiv.Perm (Fin (k + l))} {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l}
    {C : ForestRepMatrixN X Ω (k + l)} :
    C ∈ shuffleMatrices σ A B ↔ IsShuffleMatrixMatch σ A B C := by
  unfold shuffleMatrices
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨R, hR⟩, ⟨hRA, hRB⟩, rfl⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [assembleEmbedding_val]; simp [assembleRawMatrix]
    · rw [assembleEmbedding_val]; simp [assembleRawMatrix]
    · rw [assembleEmbedding_val]; simp only [assembleRawMatrix, Matrix.of_apply, Fin.cases_succ]
      rw [show R (σ (Fin.castAdd l i)) (σ (Fin.castAdd l j)) = relAt A i j from hRA i j,
        inr_relAt]
    · rw [assembleEmbedding_val]; simp only [assembleRawMatrix, Matrix.of_apply, Fin.cases_succ]
      rw [show R (σ (Fin.natAdd k i)) (σ (Fin.natAdd k j)) = relAt B i j from hRB i j,
        inr_relAt]
  · rintro ⟨hA₀, hB₀, hA₁, hB₁⟩
    have hd : decorAt C = fun r ↦ Fin.addCases (decorAt A) (decorAt B) (σ.symm r) :=
      funext fun r ↦ by
        have hsymm : σ (σ.symm r) = r := σ.apply_symm_apply r
        generalize hu : σ.symm r = u at hsymm ⊢; subst hsymm
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
        · rw [Fin.addCases_left, decorAt_eq_iff]
          exact (hA₀ i).trans (inl_decorAt A i).symm
        · rw [Fin.addCases_right, decorAt_eq_iff]
          exact (hB₀ j).trans (inl_decorAt B j).symm
    have hraw : assembleRawMatrix
        (fun r ↦ Fin.addCases (decorAt A) (decorAt B) (σ.symm r)) (relAt C) = C.1 := by
      rw [← hd, assembleRawMatrix_decorAt_relAt]
    refine ⟨⟨relAt C, hraw.symm ▸ C.2⟩, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, Subtype.ext hraw⟩
    · exact (relAt_eq_iff C _ _ _).mpr ((hA₁ i j).trans (inr_relAt A i j).symm)
    · exact (relAt_eq_iff C _ _ _).mpr ((hB₁ i j).trans (inr_relAt B i j).symm)

/-! ### 5. `(k, l)`-Quasi-Shuffles `QSh(k, l)` and Quasi-Shuffle Matrix Sets -/

/-- Predicate asserting that `f : Fin (k + l) → Fin n` is surjective and strictly increasing on
both `Fin.castAdd l` and `Fin.natAdd k`. -/
@[expose] def IsQuasiShuffleMap {k l n : ℕ} (f : Fin (k + l) → Fin n) : Prop :=
  Function.Surjective f ∧
    (StrictMono fun i : Fin k ↦ f (Fin.castAdd l i)) ∧
    (StrictMono fun j : Fin l ↦ f (Fin.natAdd k j))

/-- Decidability of `IsQuasiShuffleMap`. -/
instance instDecidablePredIsQuasiShuffleMap (k l n : ℕ) :
    DecidablePred (@IsQuasiShuffleMap k l n) := fun f ↦
  decidable_of_iff
    ((∀ y : Fin n, ∃ x : Fin (k + l), f x = y) ∧
      (∀ a b : Fin k, a < b → f (Fin.castAdd l a) < f (Fin.castAdd l b)) ∧
      (∀ a b : Fin l, a < b → f (Fin.natAdd k a) < f (Fin.natAdd k b)))
    Iff.rfl

/-- A `(k, l)`-quasi-shuffle in $\mathrm{QSh}(k, l)$: a pair `⟨n, σ⟩` where
`σ : Fin (k + l) → Fin n` is surjective and strictly increasing on both `Fin.castAdd l` and
`Fin.natAdd k`. -/
abbrev QuasiShuffle (k l : ℕ) : Type :=
  Σ n : ℕ, { σ : Fin (k + l) → Fin n //
    Function.Surjective σ ∧
      (StrictMono fun i : Fin k ↦ σ (Fin.castAdd l i)) ∧
      (StrictMono fun j : Fin l ↦ σ (Fin.natAdd k j)) }

/-- Target size `n = max(σ)` of any `(k, l)`-quasi-shuffle is at most `k + l`. -/
theorem QuasiShuffle.fst_le {k l : ℕ} (σ : QuasiShuffle k l) : σ.1 ≤ k + l := by
  simpa using Fintype.card_le_of_surjective σ.2.1 σ.2.2.1

/-- Target size `n = max(σ)` of any `(k, l)`-quasi-shuffle is at least `max k l`. -/
theorem QuasiShuffle.max_le_fst {k l : ℕ} (σ : QuasiShuffle k l) : max k l ≤ σ.1 := by
  refine max_le ?_ ?_
  · simpa using Fintype.card_le_of_injective _ σ.2.2.2.1.injective
  · simpa using Fintype.card_le_of_injective _ σ.2.2.2.2.injective

/-- Canonical `Fintype` instance on `QuasiShuffle k l`, bounded via `σ.1 ≤ k + l`. -/
instance instFintypeQuasiShuffle (k l : ℕ) : Fintype (QuasiShuffle k l) :=
  Fintype.ofEquiv
    (Σ m : Fin (k + l + 1), { f : Fin (k + l) → Fin m.val // IsQuasiShuffleMap f })
    { toFun := fun ⟨m, f⟩ ↦ ⟨m.val, f⟩
      invFun := fun σ ↦ ⟨⟨σ.1, Nat.lt_succ_of_le σ.fst_le⟩, σ.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Embedding of `(k, l)`-shuffles into `QuasiShuffle k l` with target size `k + l`. -/
@[expose] def QuasiShuffle.ofShuffle {k l : ℕ} (σ : Equiv.Perm (Fin (k + l)))
    (hσ : IsShuffle k l σ) : QuasiShuffle k l :=
  ⟨k + l, ⟨σ, σ.surjective, hσ.1, hσ.2⟩⟩

/-- A `(k, l)`-quasi-shuffle has target size `σ.1 = k + l` if and only if `σ.2.1` is bijective. -/
theorem QuasiShuffle.fst_eq_add_iff_bijective {k l : ℕ} (σ : QuasiShuffle k l) :
    σ.1 = k + l ↔ Function.Bijective σ.2.1 := by
  rcases σ with ⟨n, f, hf_surj, _, _⟩
  exact ⟨fun hn ↦ by subst hn; exact Finite.surjective_iff_bijective.mp hf_surj,
    fun hbij ↦ by simpa using (Fintype.card_of_bijective hbij).symm⟩

/-- Quasi-shuffle matrix matching condition `C ∈ ℱℳ_σ(A, B)` for `σ : QuasiShuffle k l`,
`A : ForestRepMatrixN X Ω k`, `B : ForestRepMatrixN X Ω l`, and `C : ForestRepMatrixN X Ω σ.1`. -/
@[expose] def IsQuasiShuffleMatrixMatch {X Ω : Type*} {k l : ℕ} (σ : QuasiShuffle k l)
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l)
    (C : ForestRepMatrixN X Ω σ.1) : Prop :=
  (∀ i : Fin k, C.1 (σ.2.1 (Fin.castAdd l i)) 0 = A.1 i 0) ∧
  (∀ j : Fin l, C.1 (σ.2.1 (Fin.natAdd k j)) 0 = B.1 j 0) ∧
  (∀ i j : Fin k,
    C.1 (σ.2.1 (Fin.castAdd l i)) (σ.2.1 (Fin.castAdd l j)).succ = A.1 i j.succ) ∧
  (∀ i j : Fin l,
    C.1 (σ.2.1 (Fin.natAdd k i)) (σ.2.1 (Fin.natAdd k j)).succ = B.1 i j.succ) ∧
  (∀ (i : Fin k) (j : Fin l),
    σ.2.1 (Fin.castAdd l i) = σ.2.1 (Fin.natAdd k j) →
      ∃ x : X, A.1 i 0 = Sum.inl (Sum.inl x) ∧ B.1 j 0 = Sum.inl (Sum.inl x))

/-- Definitional unfolding of `IsQuasiShuffleMatrixMatch`. -/
theorem isQuasiShuffleMatrixMatch_def {X Ω : Type*} {k l : ℕ} (σ : QuasiShuffle k l)
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l)
    (C : ForestRepMatrixN X Ω σ.1) :
    IsQuasiShuffleMatrixMatch σ A B C ↔
      (∀ i : Fin k, C.1 (σ.2.1 (Fin.castAdd l i)) 0 = A.1 i 0) ∧
      (∀ j : Fin l, C.1 (σ.2.1 (Fin.natAdd k j)) 0 = B.1 j 0) ∧
      (∀ i j : Fin k,
        C.1 (σ.2.1 (Fin.castAdd l i)) (σ.2.1 (Fin.castAdd l j)).succ = A.1 i j.succ) ∧
      (∀ i j : Fin l,
        C.1 (σ.2.1 (Fin.natAdd k i)) (σ.2.1 (Fin.natAdd k j)).succ = B.1 i j.succ) ∧
      (∀ (i : Fin k) (j : Fin l),
        σ.2.1 (Fin.castAdd l i) = σ.2.1 (Fin.natAdd k j) →
          ∃ x : X, A.1 i 0 = Sum.inl (Sum.inl x) ∧ B.1 j 0 = Sum.inl (Sum.inl x)) :=
  Iff.rfl

/-- Canonical minimum preimage in `Fin (k + l)` of `r : Fin σ.1` under `σ : QuasiShuffle k l`. -/
def quasiShufflePreimage {k l : ℕ} (σ : QuasiShuffle k l) (r : Fin σ.1) : Fin (k + l) :=
  (Finset.univ.filter fun u : Fin (k + l) ↦ σ.2.1 u = r).min'
    (let ⟨u, hu⟩ := σ.2.2.1 r; ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)

private theorem apply_quasiShufflePreimage {k l : ℕ} (σ : QuasiShuffle k l) (r : Fin σ.1) :
    σ.2.1 (quasiShufflePreimage σ r) = r := by
  have hmem : quasiShufflePreimage σ r ∈
      Finset.univ.filter (fun u : Fin (k + l) ↦ σ.2.1 u = r) := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- Finite set $\mathcal{FM}_\sigma(A, B)$ of forest-representable `σ.1 × (σ.1 + 1)` matrices
matching `A` and `B` along a `(k, l)`-quasi-shuffle `σ` (requiring zero `Fintype` or `DecidableEq`
assumptions on `X` or `Ω`). -/
noncomputable def quasiShuffleMatrices {X Ω : Type*} {k l : ℕ} (σ : QuasiShuffle k l)
    (A : ForestRepMatrixN X Ω k) (B : ForestRepMatrixN X Ω l) :
    Finset (ForestRepMatrixN X Ω σ.1) := by
  classical
  exact
    if ∀ (i : Fin k) (j : Fin l),
        σ.2.1 (Fin.castAdd l i) = σ.2.1 (Fin.natAdd k j) →
          ∃ x : X, A.1 i 0 = Sum.inl (Sum.inl x) ∧ B.1 j 0 = Sum.inl (Sum.inl x) then
      (Finset.univ.filter fun R :
          { R : Fin σ.1 → Fin σ.1 → ForestRelSym //
            IsForestRepresentable
              (assembleRawMatrix
                (fun r ↦ Fin.addCases (decorAt A) (decorAt B) (quasiShufflePreimage σ r)) R) } ↦
        (∀ i j : Fin k,
          R.1 (σ.2.1 (Fin.castAdd l i)) (σ.2.1 (Fin.castAdd l j)) = relAt A i j) ∧
        (∀ i j : Fin l,
          R.1 (σ.2.1 (Fin.natAdd k i)) (σ.2.1 (Fin.natAdd k j)) = relAt B i j)).map
        (assembleEmbedding
          (fun r ↦ Fin.addCases (decorAt A) (decorAt B) (quasiShufflePreimage σ r)))
    else ∅

@[simp, grind =] theorem mem_quasiShuffleMatrices_iff {X Ω : Type*} {k l : ℕ}
    {σ : QuasiShuffle k l} {A : ForestRepMatrixN X Ω k} {B : ForestRepMatrixN X Ω l}
    {C : ForestRepMatrixN X Ω σ.1} :
    C ∈ quasiShuffleMatrices σ A B ↔ IsQuasiShuffleMatrixMatch σ A B C := by
  classical
  unfold quasiShuffleMatrices
  split_ifs with hcompat
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨R, hR⟩, ⟨hRA, hRB⟩, rfl⟩
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, hcompat⟩
      · rw [assembleEmbedding_val]; simp only [assembleRawMatrix, Matrix.of_apply, Fin.cases_zero]
        have hp := apply_quasiShufflePreimage σ (σ.2.1 (Fin.castAdd l i))
        generalize hu : quasiShufflePreimage σ (σ.2.1 (Fin.castAdd l i)) = u at hp ⊢
        refine Fin.addCases (fun i' hi' ↦ ?_) (fun j' hj' ↦ ?_) u hp
        · rw [Fin.addCases_left, σ.2.2.2.1.injective hi', inl_decorAt]
        · obtain ⟨x, hxA, hxB⟩ := hcompat i j' hj'.symm
          rw [Fin.addCases_right, inl_decorAt, hxB, hxA]
      · rw [assembleEmbedding_val]; simp only [assembleRawMatrix, Matrix.of_apply, Fin.cases_zero]
        have hp := apply_quasiShufflePreimage σ (σ.2.1 (Fin.natAdd k j))
        generalize hu : quasiShufflePreimage σ (σ.2.1 (Fin.natAdd k j)) = u at hp ⊢
        refine Fin.addCases (fun i' hi' ↦ ?_) (fun j' hj' ↦ ?_) u hp
        · obtain ⟨x, hxA, hxB⟩ := hcompat i' j hi'
          rw [Fin.addCases_left, inl_decorAt, hxA, hxB]
        · rw [Fin.addCases_right, σ.2.2.2.2.injective hj', inl_decorAt]
      · rw [assembleEmbedding_val]; simp only [assembleRawMatrix, Matrix.of_apply, Fin.cases_succ]
        rw [show R (σ.2.1 (Fin.castAdd l i)) (σ.2.1 (Fin.castAdd l j)) = relAt A i j from
          hRA i j, inr_relAt]
      · rw [assembleEmbedding_val]; simp only [assembleRawMatrix, Matrix.of_apply, Fin.cases_succ]
        rw [show R (σ.2.1 (Fin.natAdd k i)) (σ.2.1 (Fin.natAdd k j)) = relAt B i j from
          hRB i j, inr_relAt]
    · rintro ⟨hA₀, hB₀, hA₁, hB₁, _⟩
      have hd : decorAt C =
          fun r ↦ Fin.addCases (decorAt A) (decorAt B) (quasiShufflePreimage σ r) :=
        funext fun r ↦ by
          have hp := apply_quasiShufflePreimage σ r
          generalize hu : quasiShufflePreimage σ r = u at hp ⊢
          refine Fin.addCases (fun i hi ↦ ?_) (fun j hj ↦ ?_) u hp
          · subst hi; rw [Fin.addCases_left, decorAt_eq_iff]
            exact (hA₀ i).trans (inl_decorAt A i).symm
          · subst hj; rw [Fin.addCases_right, decorAt_eq_iff]
            exact (hB₀ j).trans (inl_decorAt B j).symm
      have hraw : assembleRawMatrix
          (fun r ↦ Fin.addCases (decorAt A) (decorAt B) (quasiShufflePreimage σ r))
          (relAt C) = C.1 := by rw [← hd, assembleRawMatrix_decorAt_relAt]
      refine ⟨⟨relAt C, hraw.symm ▸ C.2⟩, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, Subtype.ext hraw⟩
      · exact (relAt_eq_iff C _ _ _).mpr ((hA₁ i j).trans (inr_relAt A i j).symm)
      · exact (relAt_eq_iff C _ _ _).mpr ((hB₁ i j).trans (inr_relAt B i j).symm)
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨_, _, _, _, hc⟩; exact hcompat hc

end Papers.arxiv_2508_18658
