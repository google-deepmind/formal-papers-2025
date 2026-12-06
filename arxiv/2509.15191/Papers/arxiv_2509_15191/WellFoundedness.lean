module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.LTClosed
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.WellFounded

/-!
# Pairing Subsets $\mathcal{V}_k$, Closure $\mathcal{W}_k$, and Well-Foundedness of $\prec$

This module formalizes the second part of Section 4 Part 1 (`cantor_robinson.tex`,
lines 1868–2068) for Juvenal Murwanashyaka, *"A non-sequential arithmetical theory with pairing"*
(`arXiv:2509.15191v1`):

1. **Pairing descendant sets $\mathcal{V}_k(X)$, $\mathcal{V}(X)$, and $\mathcal{W}_k(X)$**:
   `tChildren`, `vSet`, `vSetFinset`, the cardinality bound `(vSet k X).ncard ≤ (2^(k+1) - 1) *
   X.ncard`, `vUnion`, `wSet`, backward eliminators (`bPair_mem_wSet_elim`, `rMap_mem_wSet_elim`,
   `aMap_mem_wSet_elim`), and fresh-row avoidance (`exists_fresh_dConst_row_notMem_vUnion`,
   `exists_fresh_dConst_row_notMem_finite`).
2. **Acyclic subterm order $\prec$ and well-foundedness**:
   `BProperSub`, `not_bProperSub_self`, `tPrec`, `tPrecEq`, shift invariance
   (`tPrec_tSuccZ_iff`), transitivity (`tPrec_trans`), `not_tPrec_tSuccZ`,
   `wellFoundedness_wSet_chain`, and `wellFounded_tPrec_wSet`.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

open FirstOrder FirstOrder.Language

/-! ### Immediate pairing children and $\mathcal{V}_k(X)$ -/

private noncomputable def tPairOpt (w : ↥TSet) : Option (↥TSet × ↥TSet) :=
  @dite _ (∃ g₀ g₁ : ↥TSet, w.1 = bPair g₀.1 g₁.1) (Classical.propDecidable _)
    (fun h ↦ some (h.choose, h.choose_spec.choose))
    (fun _ ↦ none)

private theorem tPairOpt_dConst (n : ℕ) (m : ℤ) :
    tPairOpt ⟨dConst n m, dConst_mem_TSet n m⟩ = none := by
  rw [tPairOpt, dite_eq_right]
  rintro ⟨g₀, g₁, heq⟩
  exact absurd heq (dConst_ne_bPair n m g₀.1 g₁.1)

private theorem tPairOpt_bPair (g₀ g₁ : ↥TSet) :
    tPairOpt ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ = some (g₀, g₁) := by
  have hex : ∃ a b : ↥TSet,
      (⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ : ↥TSet).1 = bPair a.1 b.1 := ⟨g₀, g₁, rfl⟩
  rw [tPairOpt]
  split_ifs
  congr 1
  have hspec := hex.choose_spec.choose_spec
  dsimp only at hspec
  rw [bPair_inj] at hspec
  exact Prod.ext (Subtype.ext hspec.1.symm) (Subtype.ext hspec.2.symm)

/-- The finite set of immediate pairing children of `w : ↥TSet` (empty on constants, `{g₀, g₁}` on
`bPair g₀ g₁`). -/
noncomputable def tChildren (w : ↥TSet) : Finset ↥TSet := by
  classical
  exact match tPairOpt w with
    | none => ∅
    | some p => {p.1, p.2}

@[simp]
theorem tChildren_dConst (n : ℕ) (m : ℤ) :
    tChildren ⟨dConst n m, dConst_mem_TSet n m⟩ = ∅ := by
  rw [tChildren, tPairOpt_dConst]

theorem mem_tChildren_bPair_iff (g₀ g₁ u : ↥TSet) :
    u ∈ tChildren ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ ↔ u = g₀ ∨ u = g₁ := by
  rw [tChildren, tPairOpt_bPair]
  simp

theorem mem_tChildren_iff {u w : ↥TSet} :
    u ∈ tChildren w ↔ ∃ v : ↥TSet, w.1 = bPair u.1 v.1 ∨ w.1 = bPair v.1 u.1 := by
  rcases TSet_eq_dConst_or_bPair w.2 with ⟨n, m, hw⟩ | ⟨g₀, g₁, hw⟩
  · have hw' : w = ⟨dConst n m, dConst_mem_TSet n m⟩ := Subtype.ext hw
    rw [hw', tChildren_dConst]
    simp [dConst_ne_bPair]
  · have hw' : w = ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ := Subtype.ext hw
    rw [hw', mem_tChildren_bPair_iff]
    simp only [bPair_inj, Subtype.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro (hu | hu)
      · exact ⟨g₁, Or.inl ⟨hu.symm, rfl⟩⟩
      · exact ⟨g₀, Or.inr ⟨rfl, hu.symm⟩⟩
    · rintro ⟨v, ⟨h₁, _⟩ | ⟨_, h₂⟩⟩
      · exact Or.inl h₁.symm
      · exact Or.inr h₂.symm

theorem card_tChildren_le_two (w : ↥TSet) : (tChildren w).card ≤ 2 := by
  classical
  rcases TSet_eq_dConst_or_bPair w.2 with ⟨n, m, hw⟩ | ⟨g₀, g₁, hw⟩
  · have hw' : w = ⟨dConst n m, dConst_mem_TSet n m⟩ := Subtype.ext hw
    rw [hw', tChildren_dConst]
    exact Nat.zero_le 2
  · have hw' : w = ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ := Subtype.ext hw
    rw [hw', tChildren, tPairOpt_bPair]
    exact Finset.card_le_two

/-- Recursive pairing-descendant sets $\mathcal{V}_k(X)$ (`cantor_robinson.tex`,
lines 1870–1881). -/
def vSet : ℕ → Set ↥TSet → Set ↥TSet
  | 0, X => X
  | k + 1, X =>
    vSet k X ∪
      {u : ↥TSet | ∃ w ∈ vSet k X, ∃ v : ↥TSet,
        w.1 = bPair u.1 v.1 ∨ w.1 = bPair v.1 u.1}

@[simp]
theorem vSet_zero (X : Set ↥TSet) : vSet 0 X = X := by rfl

theorem vSet_succ (k : ℕ) (X : Set ↥TSet) :
    vSet (k + 1) X =
      vSet k X ∪ {u : ↥TSet | ∃ w ∈ vSet k X, ∃ v : ↥TSet,
        w.1 = bPair u.1 v.1 ∨ w.1 = bPair v.1 u.1} := by rfl

theorem mem_vSet_succ_iff {k : ℕ} {X : Set ↥TSet} {u : ↥TSet} :
    u ∈ vSet (k + 1) X ↔ u ∈ vSet k X ∨ ∃ w ∈ vSet k X, u ∈ tChildren w := by
  rw [vSet_succ, Set.mem_union, Set.mem_ofPred_eq]
  refine or_congr_right (exists_congr fun w ↦ ?_)
  exact and_congr_right fun _ ↦ mem_tChildren_iff.symm

private theorem mem_vSet_succ_iff_pair {k : ℕ} {X : Set ↥TSet} {u : ↥TSet} :
    u ∈ vSet (k + 1) X ↔
      u ∈ vSet k X ∨ ∃ w ∈ vSet k X, ∃ v : ↥TSet, w.1 = bPair u.1 v.1 ∨ w.1 = bPair v.1 u.1 := by
  rfl

theorem vSet_mono_left {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (X : Set ↥TSet) :
    vSet k₁ X ⊆ vSet k₂ X := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (fun u hu ↦ mem_vSet_succ_iff_pair.mpr (Or.inl hu))

theorem subset_vSet (k : ℕ) (X : Set ↥TSet) : X ⊆ vSet k X := by
  simpa using vSet_mono_left (Nat.zero_le k) X

theorem vSet_mono_right (k : ℕ) {X Y : Set ↥TSet} (hsub : X ⊆ Y) :
    vSet k X ⊆ vSet k Y := by
  induction k with
  | zero => exact hsub
  | succ k ih =>
    intro u hu
    rcases mem_vSet_succ_iff_pair.mp hu with hk | ⟨w, hw, v, huw⟩
    · exact mem_vSet_succ_iff_pair.mpr (Or.inl (ih hk))
    · exact mem_vSet_succ_iff_pair.mpr (Or.inr ⟨w, ih hw, v, huw⟩)

@[simp]
theorem vSet_empty (k : ℕ) : vSet k ∅ = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih => ext u; simp [mem_vSet_succ_iff_pair, ih]

theorem vSet_union (k : ℕ) (X Y : Set ↥TSet) :
    vSet k (X ∪ Y) = vSet k X ∪ vSet k Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext u
    simp only [mem_vSet_succ_iff_pair, ih, Set.mem_union]
    constructor
    · rintro ((hX | hY) | ⟨w, hX | hY, v, hw⟩)
      · exact Or.inl (Or.inl hX)
      · exact Or.inr (Or.inl hY)
      · exact Or.inl (Or.inr ⟨w, hX, v, hw⟩)
      · exact Or.inr (Or.inr ⟨w, hY, v, hw⟩)
    · rintro ((hX | ⟨w, hX, v, hw⟩) | (hY | ⟨w, hY, v, hw⟩))
      · exact Or.inl (Or.inl hX)
      · exact Or.inr ⟨w, Or.inl hX, v, hw⟩
      · exact Or.inl (Or.inr hY)
      · exact Or.inr ⟨w, Or.inr hY, v, hw⟩

theorem vSet_add (k₁ k₂ : ℕ) (X : Set ↥TSet) :
    vSet (k₁ + k₂) X = vSet k₁ (vSet k₂ X) := by
  induction k₁ with
  | zero => simp
  | succ k₁ ih =>
    rw [Nat.succ_add]
    ext u
    simp only [mem_vSet_succ_iff_pair, ih]

theorem vSet_children_of_bPair {k : ℕ} {X : Set ↥TSet} {w g₀ g₁ : ↥TSet}
    (hw : w ∈ vSet k X) (heq : w.1 = bPair g₀.1 g₁.1) :
    g₀ ∈ vSet (k + 1) X ∧ g₁ ∈ vSet (k + 1) X :=
  ⟨mem_vSet_succ_iff_pair.mpr (Or.inr ⟨w, hw, g₁, Or.inl heq⟩),
   mem_vSet_succ_iff_pair.mpr (Or.inr ⟨w, hw, g₀, Or.inr heq⟩)⟩

@[simp]
theorem vSet_dConst_singleton (k n : ℕ) (m : ℤ) :
    vSet k ({⟨dConst n m, dConst_mem_TSet n m⟩} : Set ↥TSet) =
      {⟨dConst n m, dConst_mem_TSet n m⟩} := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext u
    rw [mem_vSet_succ_iff_pair, ih]
    simp [dConst_ne_bPair]

/-- Finset version of `vSet k S` for finite `S`. -/
noncomputable def vSetFinset : ℕ → Finset ↥TSet → Finset ↥TSet
  | 0, S => S
  | k + 1, S => by
      classical
      exact vSetFinset k S ∪ (vSetFinset k S).biUnion tChildren

/-- Exact `k`-th pairing layer used to bound `(vSetFinset k S).card` by `(2^(k+1) - 1) * S.card`.
-/
private noncomputable def vLayer : ℕ → Finset ↥TSet → Finset ↥TSet
  | 0, S => S
  | k + 1, S => by
      classical
      exact (vLayer k S).biUnion tChildren

private theorem mem_vSetFinset_succ_iff_mem_union_vLayer (k : ℕ) (S : Finset ↥TSet) (u : ↥TSet) :
    u ∈ vSetFinset (k + 1) S ↔ u ∈ vSetFinset k S ∨ u ∈ vLayer (k + 1) S := by
  classical
  induction k generalizing u with
  | zero =>
    simp [vSetFinset, vLayer]
  | succ k ih =>
    rw [vSetFinset, vLayer]
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (hu | ⟨w, hw, huw⟩)
      · exact Or.inl hu
      · rcases (ih w).mp hw with hw0 | hw1
        · refine Or.inl ?_
          rw [vSetFinset]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw0, huw⟩)
        · exact Or.inr ⟨w, hw1, huw⟩
    · rintro (hu | ⟨w, hw, huw⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨w, (ih w).mpr (Or.inr hw), huw⟩

private theorem card_vLayer_le (k : ℕ) (S : Finset ↥TSet) :
    (vLayer k S).card ≤ 2 ^ k * S.card := by
  classical
  induction k with
  | zero => simp [vLayer]
  | succ k ih =>
    rw [vLayer]
    calc
      ((vLayer k S).biUnion tChildren).card
          ≤ ∑ w ∈ vLayer k S, (tChildren w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ vLayer k S, 2 := Finset.sum_le_sum fun w _ ↦ card_tChildren_le_two w
      _ = (vLayer k S).card * 2 := by simp
      _ ≤ (2 ^ k * S.card) * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 ^ (k + 1) * S.card := by rw [pow_succ]; exact Nat.mul_right_comm _ _ 2

theorem coe_vSetFinset (k : ℕ) (S : Finset ↥TSet) :
    (vSetFinset k S : Set ↥TSet) = vSet k (S : Set ↥TSet) := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    ext u
    rw [vSetFinset, Finset.coe_union, Finset.coe_biUnion, ih, Set.mem_union, mem_vSet_succ_iff]
    simp

theorem vSet_finite (k : ℕ) {X : Set ↥TSet} (hX : X.Finite) : (vSet k X).Finite := by
  classical
  rw [← hX.coe_toFinset, ← coe_vSetFinset]
  exact Finset.finite_toSet _

theorem card_vSetFinset_le (k : ℕ) (S : Finset ↥TSet) :
    (vSetFinset k S).card ≤ (2 ^ (k + 1) - 1) * S.card := by
  classical
  induction k with
  | zero => simp [vSetFinset]
  | succ k ih =>
    have heq : vSetFinset (k + 1) S = vSetFinset k S ∪ vLayer (k + 1) S := by
      ext u
      rw [Finset.mem_union, mem_vSetFinset_succ_iff_mem_union_vLayer]
    rw [heq]
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; omega
    calc
      (vSetFinset k S ∪ vLayer (k + 1) S).card
          ≤ (vSetFinset k S).card + (vLayer (k + 1) S).card := Finset.card_union_le _ _
      _ ≤ (2 ^ (k + 1) - 1) * S.card + 2 ^ (k + 1) * S.card :=
          Nat.add_le_add ih (card_vLayer_le (k + 1) S)
      _ = ((2 ^ (k + 1) - 1) + 2 ^ (k + 1)) * S.card := by rw [Nat.add_mul]
      _ = (2 ^ (k + 2) - 1) * S.card := by congr 1; omega

theorem ncard_vSet_le (k : ℕ) {X : Set ↥TSet} (hX : X.Finite) :
    (vSet k X).ncard ≤ (2 ^ (k + 1) - 1) * X.ncard := by
  classical
  let S := hX.toFinset
  have hS : (S : Set ↥TSet) = X := hX.coe_toFinset
  rw [← hS, ← coe_vSetFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact card_vSetFinset_le k S

/-! ### Total pairing closure $\mathcal{V}(X)$ and acyclicity on `BModel` -/

/-- Total pairing closure $\mathcal{V}(X) = \bigcup_{k \in \omega} \mathcal{V}_k(X)$. -/
def vUnion (X : Set ↥TSet) : Set ↥TSet :=
  ⋃ k : ℕ, vSet k X

theorem mem_vUnion_iff {X : Set ↥TSet} {u : ↥TSet} :
    u ∈ vUnion X ↔ ∃ k : ℕ, u ∈ vSet k X := by
  simp [vUnion]

theorem vSet_subset_vUnion (k : ℕ) (X : Set ↥TSet) : vSet k X ⊆ vUnion X :=
  Set.subset_iUnion (fun k ↦ vSet k X) k

theorem subset_vUnion (X : Set ↥TSet) : X ⊆ vUnion X :=
  vSet_subset_vUnion 0 X

theorem vUnion_mono {X Y : Set ↥TSet} (hsub : X ⊆ Y) : vUnion X ⊆ vUnion Y :=
  Set.iUnion_mono fun k ↦ vSet_mono_right k hsub

@[simp]
theorem vUnion_empty : vUnion ∅ = ∅ := by
  simp only [vUnion, vSet_empty, Set.iUnion_empty]

theorem vUnion_union (X Y : Set ↥TSet) : vUnion (X ∪ Y) = vUnion X ∪ vUnion Y := by
  ext u
  simp only [mem_vUnion_iff, vSet_union, Set.mem_union]
  exact ⟨fun ⟨k, h⟩ ↦ h.imp (fun hX ↦ ⟨k, hX⟩) (fun hY ↦ ⟨k, hY⟩),
    by rintro (⟨k, hX⟩ | ⟨k, hY⟩) <;> exact ⟨k, by tauto⟩⟩

theorem vUnion_children_of_bPair {X : Set ↥TSet} {w g₀ g₁ : ↥TSet}
    (hw : w ∈ vUnion X) (heq : w.1 = bPair g₀.1 g₁.1) :
    g₀ ∈ vUnion X ∧ g₁ ∈ vUnion X := by
  rcases mem_vUnion_iff.mp hw with ⟨k, hk⟩
  have h := vSet_children_of_bPair hk heq
  exact ⟨vSet_subset_vUnion (k + 1) X h.1, vSet_subset_vUnion (k + 1) X h.2⟩

theorem vUnion_trans {u v w : ↥TSet} (huv : u ∈ vUnion {v}) (hvw : v ∈ vUnion {w}) :
    u ∈ vUnion {w} := by
  rcases mem_vUnion_iff.mp huv with ⟨k₁, hk₁⟩
  rcases mem_vUnion_iff.mp hvw with ⟨k₂, hk₂⟩
  have hsub : ({v} : Set ↥TSet) ⊆ vSet k₂ {w} := Set.singleton_subset_iff.mpr hk₂
  exact vSet_subset_vUnion (k₁ + k₂) {w} (by rw [vSet_add]; exact vSet_mono_right k₁ hsub hk₁)

@[simp]
theorem vUnion_dConst (n : ℕ) (m : ℤ) :
    vUnion ({⟨dConst n m, dConst_mem_TSet n m⟩} : Set ↥TSet) =
      {⟨dConst n m, dConst_mem_TSet n m⟩} := by
  ext u
  rw [mem_vUnion_iff]
  simp only [vSet_dConst_singleton, Set.mem_singleton_iff, exists_const]

/-- Proper binary-pairing subterm relation on `BModel`. -/
inductive BProperSub : BModel → BModel → Prop
  | step {x y : BModel} (h : ∃ z : BModel, y = bPair x z ∨ y = bPair z x) : BProperSub x y
  | trans {x y z : BModel} : BProperSub x y → BProperSub y z → BProperSub x z

private theorem exists_binMagmaTerm_of_bProperSub [DecidableEq (Unit ⊕ BModel)]
    {x y : BModel} (h : BProperSub x y) :
    ∃ t : binMagmaLang.Term (Unit ⊕ BModel),
      (∀ a : Unit ⊕ BModel, t ≠ Term.var a) ∧
      Sum.inl () ∈ t.varFinset ∧
      @Term.realize binMagmaLang BModel (mkBinMagmaStructure bPair) _
        (Sum.elim (fun _ ↦ x) id) t = y := by
  induction h with
  | step hxy =>
    rcases hxy with ⟨z, rfl | rfl⟩
    · refine ⟨binOpTerm (.var (Sum.inl ())) (.var (Sum.inr z)), ?_, ?_, ?_⟩
      · intro a ha; rw [binOpTerm_def] at ha; cases ha
      · rw [varFinset_binOpTerm, Term.varFinset, Finset.mem_union]
        exact Or.inl (Finset.mem_singleton_self _)
      · simp
    · refine ⟨binOpTerm (.var (Sum.inr z)) (.var (Sum.inl ())), ?_, ?_, ?_⟩
      · intro a ha; rw [binOpTerm_def] at ha; cases ha
      · rw [varFinset_binOpTerm, Term.varFinset, Finset.mem_union]
        exact Or.inr (Finset.mem_singleton_self _)
      · simp
  | @trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨t₁, hnv₁, hvar₁, hreal₁⟩
    rcases ih₂ with ⟨t₂, hnv₂, hvar₂, hreal₂⟩
    let f : Unit ⊕ BModel → binMagmaLang.Term (Unit ⊕ BModel) :=
      Sum.elim (fun _ ↦ t₁) (fun z ↦ .var (Sum.inr z))
    refine ⟨t₂.subst f, ?_, ?_, ?_⟩
    · intro u hu
      cases t₂ with
      | var v => exact absurd rfl (hnv₂ v)
      | func F ts => simp [Term.subst] at hu
    · have aux : ∀ (t : binMagmaLang.Term (Unit ⊕ BModel)),
          Sum.inl () ∈ t.varFinset → Sum.inl () ∈ (t.subst f).varFinset := by
        intro t ht
        induction t with
        | var v =>
          simp only [Term.varFinset, Finset.mem_singleton] at ht
          subst ht
          simpa [Term.subst, f] using hvar₁
        | func F ts ih =>
          simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
          rcases ht with ⟨i, hi⟩
          simp only [Term.subst, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨i, ih i hi⟩
      exact aux t₂ hvar₂
    · let _ : binMagmaLang.Structure BModel := mkBinMagmaStructure bPair
      rw [Term.realize_subst]
      have hsub : (fun v ↦ Term.realize (Sum.elim (fun _ ↦ a) id) (f v)) =
          Sum.elim (fun _ ↦ b) id := by
        funext v
        cases v with
        | inl u => simpa [f] using hreal₁
        | inr z => rfl
      rw [hsub]
      exact hreal₂

theorem not_bProperSub_self (x : BModel) : ¬ BProperSub x x := by
  let _ : DecidableEq (Unit ⊕ BModel) := Classical.decEq _
  intro h
  rcases exists_binMagmaTerm_of_bProperSub h with ⟨t, hnv, hvar, hreal⟩
  have hne := isAcyclicBinOp_bPair.realize_ne_of_mem_varFinset t hnv
    (Sum.elim (fun _ ↦ x) id) hvar
  exact hne hreal

theorem bProperSub_of_mem_vUnion_diff {u w : ↥TSet} (hu : u ∈ vUnion {w}) (hne : u ≠ w) :
    BProperSub u.1 w.1 := by
  rcases mem_vUnion_iff.mp hu with ⟨k, hk⟩
  suffices aux : ∀ {m : ℕ} {x : ↥TSet}, x ∈ vSet m {w} → x = w ∨ BProperSub x.1 w.1 by
    exact (aux hk).resolve_left hne
  intro m
  induction m with
  | zero =>
    intro x hx; rw [vSet_zero, Set.mem_singleton_iff] at hx; exact Or.inl hx
  | succ m ih =>
    intro x hx
    rcases mem_vSet_succ_iff_pair.mp hx with hm | ⟨z, hz, v, hv⟩
    · exact ih hm
    · have hstep : BProperSub x.1 z.1 := BProperSub.step ⟨v.1, hv⟩
      rcases ih hz with rfl | hzw
      · exact Or.inr hstep
      · exact Or.inr (BProperSub.trans hstep hzw)

theorem not_mem_vUnion_left_bPair (g₀ g₁ : ↥TSet) :
    (⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ : ↥TSet) ∉ vUnion {g₀} := by
  intro h
  let p : ↥TSet := ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩
  by_cases hp : p = g₀
  · exact bPair_ne_left g₀.1 g₁.1 (congrArg Subtype.val hp)
  · have hsub₁ : BProperSub p.1 g₀.1 := bProperSub_of_mem_vUnion_diff h hp
    have hsub₂ : BProperSub g₀.1 p.1 := BProperSub.step ⟨g₁.1, Or.inl rfl⟩
    exact not_bProperSub_self p.1 (BProperSub.trans hsub₁ hsub₂)

theorem not_mem_vUnion_right_bPair (g₀ g₁ : ↥TSet) :
    (⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ : ↥TSet) ∉ vUnion {g₁} := by
  intro h
  let p : ↥TSet := ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩
  by_cases hp : p = g₁
  · exact bPair_ne_right g₀.1 g₁.1 (congrArg Subtype.val hp)
  · have hsub₁ : BProperSub p.1 g₁.1 := bProperSub_of_mem_vUnion_diff h hp
    have hsub₂ : BProperSub g₁.1 p.1 := BProperSub.step ⟨g₀.1, Or.inr rfl⟩
    exact not_bProperSub_self p.1 (BProperSub.trans hsub₁ hsub₂)

theorem vUnion_bPair_sdiff (g₀ g₁ : ↥TSet) :
    vUnion ({⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩} : Set ↥TSet) \
        {⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩} =
      vUnion {g₀} ∪ vUnion {g₁} := by
  let p : ↥TSet := ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩
  ext u
  refine ⟨fun ⟨hu, hne⟩ ↦ ?_, fun hu ↦ ⟨?_, ?_⟩⟩
  · rcases mem_vUnion_iff.mp hu with ⟨k, hk⟩
    have hsub : ∀ {m : ℕ} {x : ↥TSet}, x ∈ vSet m {p} →
        x = p ∨ x ∈ vUnion {g₀} ∪ vUnion {g₁} := by
      intro m
      induction m with
      | zero => intro x hx; rw [vSet_zero, Set.mem_singleton_iff] at hx; exact Or.inl hx
      | succ m ih =>
        intro x hx
        rcases mem_vSet_succ_iff_pair.mp hx with hm | ⟨z, hz, v, hzv⟩
        · exact ih hm
        · rcases ih hz with rfl | hz'
          · rcases hzv with h | h <;> rw [bPair_inj] at h
            · rw [Subtype.ext h.1.symm]; exact Or.inr (Or.inl (subset_vUnion {g₀} rfl))
            · rw [Subtype.ext h.2.symm]; exact Or.inr (Or.inr (subset_vUnion {g₁} rfl))
          · rcases hz' with hz₀ | hz₁
            · exact Or.inr (Or.inl (hzv.elim
                (fun h ↦ (vUnion_children_of_bPair hz₀ h).1)
                (fun h ↦ (vUnion_children_of_bPair hz₀ h).2)))
            · exact Or.inr (Or.inr (hzv.elim
                (fun h ↦ (vUnion_children_of_bPair hz₁ h).1)
                (fun h ↦ (vUnion_children_of_bPair hz₁ h).2)))
    exact (hsub hk).resolve_left hne
  · have hg := vUnion_children_of_bPair (subset_vUnion {p} rfl) (rfl : p.1 = bPair g₀.1 g₁.1)
    rcases hu with hu₀ | hu₁
    · exact vUnion_trans hu₀ hg.1
    · exact vUnion_trans hu₁ hg.2
  · intro heq
    rw [heq] at hu
    rcases hu with h | h
    · exact not_mem_vUnion_left_bPair g₀ g₁ h
    · exact not_mem_vUnion_right_bPair g₀ g₁ h

theorem vUnion_rMap_sdiff (m : ℤ) (v : ↥TSet) :
    vUnion ({⟨rMap m v.1, rMap_mem_TSet m v.2⟩} : Set ↥TSet) \
        {⟨rMap m v.1, rMap_mem_TSet m v.2⟩} =
      vUnion {⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩} ∪ vUnion {v} := by
  have heq : (⟨rMap m v.1, rMap_mem_TSet m v.2⟩ : ↥TSet) =
      ⟨bPair (rMap (m - 1) v.1) v.1,
        bPair_mem_TSet (rMap_mem_TSet (m - 1) v.2) v.2⟩ :=
    Subtype.ext (rMap_eq_bPair m v.1)
  rw [heq]
  exact vUnion_bPair_sdiff ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩ v

private theorem vUnion_tSuccZ_exists_shift_aux (s : ℤ) (y : ↥TSet) :
    ∀ {z : ↥TSet}, z ∈ vUnion {y} \ {y} →
      ∃ s' : ℤ, tSuccZ s' z ∈ vUnion {tSuccZ s y} \ {tSuccZ s y} := by
  have hstrong : ∀ k : ℕ, ∀ w : ↥TSet, tRank w ≤ k →
      ∀ z : ↥TSet, z ∈ vUnion {w} \ {w} →
        ∃ s' : ℤ, tSuccZ s' z ∈ vUnion {tSuccZ s w} \ {tSuccZ s w} := by
    intro k
    induction k with
    | zero =>
      intro w hw z hz
      rcases mem_TStage_zero.mp (TStage_mono hw (mem_TStage_tRank w)) with ⟨n, m, heq⟩
      have hw' : w = ⟨dConst n m, dConst_mem_TSet n m⟩ := Subtype.ext heq
      rw [hw', vUnion_dConst, Set.sdiff_self] at hz
      exact hz.elim
    | succ k ih =>
      intro w hw z hz
      rcases TSet_eq_dConst_or_bPair w.2 with ⟨n, m, heq⟩ | ⟨g₀, g₁, heq⟩
      · have hw' : w = ⟨dConst n m, dConst_mem_TSet n m⟩ := Subtype.ext heq
        rw [hw', vUnion_dConst, Set.sdiff_self] at hz
        exact hz.elim
      · have hw' : w = ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ := Subtype.ext heq
        have hlt := tRank_right_lt_of_bPair (g := w) (g₀ := g₀) (g₁ := g₁) heq
        rw [hw', vUnion_bPair_sdiff] at hz
        rw [hw', tSuccZ_bPair, vUnion_bPair_sdiff]
        rcases hz with hz₀ | hz₁
        · exact ⟨0, by simpa using Or.inl hz₀⟩
        · by_cases hg₁ : z = g₁
          · rw [hg₁]
            exact ⟨s, Or.inr (subset_vUnion {tSuccZ s g₁} rfl)⟩
          · obtain ⟨s', hs'⟩ := ih g₁ (by omega) z ⟨hz₁, hg₁⟩
            exact ⟨s', Or.inr hs'.1⟩
  intro z hz
  exact hstrong (tRank y) y le_rfl z hz

theorem vUnion_tSuccZ_exists_shift {y z : ↥TSet} (s : ℤ) (hz : z ∈ vUnion {y} \ {y}) :
    ∃ s' : ℤ, tSuccZ s' z ∈ vUnion {tSuccZ s y} \ {tSuccZ s y} :=
  vUnion_tSuccZ_exists_shift_aux s y hz

theorem vUnion_tSuccZ_exists_shift_inv {y z : ↥TSet} (s : ℤ)
    (hz : z ∈ vUnion {tSuccZ s y} \ {tSuccZ s y}) :
    ∃ s' : ℤ, tSuccZ s' z ∈ vUnion {y} \ {y} := by
  have h := vUnion_tSuccZ_exists_shift (-s) hz
  rw [← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at h
  exact h

private theorem vUnion_rMap_subset (m : ℤ) (v : ↥TSet) :
    vUnion ({⟨rMap m v.1, rMap_mem_TSet m v.2⟩} : Set ↥TSet) ⊆
      {w : ↥TSet | ∃ k : ℤ, k ≤ m ∧ w.1 = rMap k v.1} ∪ vUnion {v} := by
  let S : Set ↥TSet :=
    {w : ↥TSet | ∃ k : ℤ, k ≤ m ∧ w.1 = rMap k v.1} ∪ vUnion {v}
  have aux : ∀ j : ℕ, vSet j ({⟨rMap m v.1, rMap_mem_TSet m v.2⟩} : Set ↥TSet) ⊆ S := by
    intro j
    induction j with
    | zero =>
      intro w hw
      rw [vSet_zero, Set.mem_singleton_iff] at hw
      subst hw
      exact Or.inl ⟨m, le_rfl, rfl⟩
    | succ j ih =>
      intro w hw
      rcases mem_vSet_succ_iff_pair.mp hw with hj | ⟨z, hz, u, hzu⟩
      · exact ih hj
      · rcases ih hz with ⟨k, hk, hzk⟩ | hzv
        · rw [rMap_eq_bPair] at hzk
          rcases hzu with hzu | hzu
          · rw [hzk, bPair_inj] at hzu
            exact Or.inl ⟨k - 1, by omega, hzu.1.symm⟩
          · rw [hzk, bPair_inj] at hzu
            have hwv : w = v := Subtype.ext hzu.2.symm
            rw [hwv]
            exact Or.inr (subset_vUnion {v} rfl)
        · rcases hzu with hzu | hzu
          · exact Or.inr (vUnion_children_of_bPair hzv hzu).1
          · exact Or.inr (vUnion_children_of_bPair hzv hzu).2
  intro w hw
  rcases mem_vUnion_iff.mp hw with ⟨j, hj⟩
  exact aux j hj

theorem exists_fresh_dConst_row_notMem_vUnion {A : Set ↥TSet} (hA : A.Finite) :
    ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, q ≤ n → ∀ m : ℤ,
      ⟨dConst n m, dConst_mem_TSet n m⟩ ∉ vUnion A := by
  classical
  have hsingle : ∀ w : ↥TSet, ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, q ≤ n → ∀ m : ℤ,
      ⟨dConst n m, dConst_mem_TSet n m⟩ ∉ vUnion {w} := by
    intro w
    induction w using TSet_induction with
    | hconst n₀ m₀ =>
      refine ⟨n₀ + 1, Nat.succ_pos n₀, fun n hn m hmem ↦ ?_⟩
      rw [vUnion_dConst, Set.mem_singleton_iff, Subtype.ext_iff, dConst_inj] at hmem
      omega
    | hpair w₀ w₁ ih₀ ih₁ =>
      rcases ih₀ with ⟨q₀, _, hq₀⟩
      rcases ih₁ with ⟨q₁, _, hq₁⟩
      refine ⟨max (max q₀ q₁) 1, by omega, fun n hn m hmem ↦ ?_⟩
      by_cases hp : (⟨dConst n m, dConst_mem_TSet n m⟩ : ↥TSet) =
          ⟨bPair w₀.1 w₁.1, bPair_mem_TSet w₀.2 w₁.2⟩
      · rw [Subtype.ext_iff] at hp
        exact dConst_ne_bPair n m w₀.1 w₁.1 hp
      · have hdiff : (⟨dConst n m, dConst_mem_TSet n m⟩ : ↥TSet) ∈
            vUnion ({⟨bPair w₀.1 w₁.1, bPair_mem_TSet w₀.2 w₁.2⟩} : Set ↥TSet) \
              {⟨bPair w₀.1 w₁.1, bPair_mem_TSet w₀.2 w₁.2⟩} := ⟨hmem, hp⟩
        rw [vUnion_bPair_sdiff] at hdiff
        rcases hdiff with h₀ | h₁
        · exact hq₀ n (by omega) m h₀
        · exact hq₁ n (by omega) m h₁
    | hrmap m₀ v ih =>
      rcases ih with ⟨q, hq_pos, hq⟩
      refine ⟨q, hq_pos, fun n hn m hmem ↦ ?_⟩
      rcases vUnion_rMap_subset m₀ v hmem with ⟨k, _, heq⟩ | hv
      · exact dConst_ne_rMap n m k v.1 heq
      · exact hq n hn m hv
  have hfinite_union : ∀ S : Finset ↥TSet, ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, q ≤ n → ∀ m : ℤ,
      ⟨dConst n m, dConst_mem_TSet n m⟩ ∉ vUnion (S : Set ↥TSet) := by
    intro S
    induction S using Finset.induction with
    | empty => refine ⟨1, Nat.one_pos, fun n _ m hmem ↦ by simp at hmem⟩
    | insert a S _ ih =>
      rcases hsingle a with ⟨q₁, hq₁_pos, hq₁⟩
      rcases ih with ⟨q₂, _, hq₂⟩
      refine ⟨max q₁ q₂, lt_of_lt_of_le hq₁_pos (le_max_left _ _), fun n hn m hmem ↦ ?_⟩
      rw [Finset.coe_insert, Set.insert_eq, vUnion_union, Set.mem_union] at hmem
      rcases hmem with ha | hS
      · exact hq₁ n (le_trans (le_max_left _ _) hn) m ha
      · exact hq₂ n (le_trans (le_max_right _ _) hn) m hS
  rcases hfinite_union hA.toFinset with ⟨q, hq_pos, hq⟩
  refine ⟨q, hq_pos, fun n hn m ↦ ?_⟩
  simpa only [Set.Finite.coe_toFinset] using hq n hn m

theorem exists_fresh_dConst_row_notMem_finite {S : Set ↥TSet} (hS : S.Finite) :
    ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, q ≤ n → ∀ m : ℤ,
      ⟨dConst n m, dConst_mem_TSet n m⟩ ∉ S := by
  obtain ⟨q, hq_pos, hq⟩ := exists_fresh_dConst_row_notMem_vUnion hS
  exact ⟨q, hq_pos, fun n hn m hm ↦ hq n hn m (subset_vUnion S hm)⟩

/-! ### Successor-closed sets $\mathcal{W}_k(X)$ -/

/-- The $\mathrm{S}^{\mathcal{M}}$/$\mathrm{P}^{\mathcal{M}}$-closure
$\mathcal{W}_k(X) = \{ (\mathrm{S}^{\mathcal{M}})^m w :
m \in \mathbb{Z},\ w \in \mathcal{V}_k(X) \}$ (`cantor_robinson.tex`, lines 1896–1902). -/
def wSet (k : ℕ) (X : Set ↥TSet) : Set ↥TSet :=
  {y : ↥TSet | ∃ (m : ℤ) (w : ↥TSet), w ∈ vSet k X ∧ y = tSuccZ m w}

theorem mem_wSet_iff {k : ℕ} {X : Set ↥TSet} {y : ↥TSet} :
    y ∈ wSet k X ↔ ∃ (m : ℤ) (w : ↥TSet), w ∈ vSet k X ∧ y = tSuccZ m w := by rfl

theorem vSet_subset_wSet (k : ℕ) (X : Set ↥TSet) : vSet k X ⊆ wSet k X := fun w hw ↦
  ⟨0, w, hw, (tSuccZ_zero w).symm⟩

theorem subset_wSet (k : ℕ) (X : Set ↥TSet) : X ⊆ wSet k X :=
  (subset_vSet k X).trans (vSet_subset_wSet k X)

theorem wSet_mono_left {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (X : Set ↥TSet) :
    wSet k₁ X ⊆ wSet k₂ X := by
  rintro y ⟨m, w, hw, rfl⟩
  exact ⟨m, w, vSet_mono_left h X hw, rfl⟩

theorem wSet_mono_right (k : ℕ) {X Y : Set ↥TSet} (hsub : X ⊆ Y) :
    wSet k X ⊆ wSet k Y := by
  rintro y ⟨m, w, hw, rfl⟩
  exact ⟨m, w, vSet_mono_right k hsub hw, rfl⟩

@[simp]
theorem wSet_empty (k : ℕ) : wSet k ∅ = ∅ := by
  ext y; simp [mem_wSet_iff]

theorem wSet_union (k : ℕ) (X Y : Set ↥TSet) :
    wSet k (X ∪ Y) = wSet k X ∪ wSet k Y := by
  ext y
  simp only [mem_wSet_iff, vSet_union, Set.mem_union]
  constructor
  · rintro ⟨m, w, hX | hY, rfl⟩
    · exact Or.inl ⟨m, w, hX, rfl⟩
    · exact Or.inr ⟨m, w, hY, rfl⟩
  · rintro (⟨m, w, hX, rfl⟩ | ⟨m, w, hY, rfl⟩)
    · exact ⟨m, w, Or.inl hX, rfl⟩
    · exact ⟨m, w, Or.inr hY, rfl⟩

@[simp]
theorem wSet_dConst_singleton (k n : ℕ) (m : ℤ) :
    wSet k ({⟨dConst n m, dConst_mem_TSet n m⟩} : Set ↥TSet) =
      {y : ↥TSet | ∃ r : ℤ, y = ⟨dConst n r, dConst_mem_TSet n r⟩} := by
  ext y
  simp only [mem_wSet_iff, vSet_dConst_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, w, rfl, rfl⟩
    rw [tSuccZ_dConst]
    exact ⟨m + s, rfl⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r - m, ⟨dConst n m, dConst_mem_TSet n m⟩, rfl, ?_⟩
    rw [tSuccZ_dConst]
    exact Subtype.ext (congrArg (dConst n) (by omega))

theorem tSuccZ_mem_wSet {k : ℕ} {X : Set ↥TSet} (r : ℤ) {y : ↥TSet} (hy : y ∈ wSet k X) :
    tSuccZ r y ∈ wSet k X := by
  rcases mem_wSet_iff.mp hy with ⟨m, w, hw, rfl⟩
  exact ⟨r + m, w, hw, (tSuccZ_add r m w).symm⟩

theorem tSucc_mem_wSet {k : ℕ} {X : Set ↥TSet} {y : ↥TSet} (hy : y ∈ wSet k X) :
    tSucc y ∈ wSet k X := by
  simpa using tSuccZ_mem_wSet 1 hy

theorem tPred_mem_wSet {k : ℕ} {X : Set ↥TSet} {y : ↥TSet} (hy : y ∈ wSet k X) :
    tPred y ∈ wSet k X := by
  simpa using tSuccZ_mem_wSet (-1) hy

theorem wSet_closed_tSucc (k : ℕ) (X : Set ↥TSet) : ∀ w ∈ wSet k X, tSucc w ∈ wSet k X :=
  fun _ hw ↦ tSucc_mem_wSet hw

theorem wSet_closed_tPred (k : ℕ) (X : Set ↥TSet) : ∀ w ∈ wSet k X, tPred w ∈ wSet k X :=
  fun _ hw ↦ tPred_mem_wSet hw

theorem bPair_mem_wSet_elim {k : ℕ} {X : Set ↥TSet} {w g₀ g₁ : ↥TSet}
    (hw : w ∈ wSet k X) (heq : w.1 = bPair g₀.1 g₁.1) :
    g₀ ∈ wSet (k + 1) X ∧ g₁ ∈ wSet (k + 1) X := by
  rcases mem_wSet_iff.mp hw with ⟨m, v, hv, rfl⟩
  rcases TSet_eq_dConst_or_bPair v.2 with ⟨n, r, hv_eq⟩ | ⟨v₀, v₁, hv_eq⟩
  · have hv' : v = ⟨dConst n r, dConst_mem_TSet n r⟩ := Subtype.ext hv_eq
    rw [hv', tSuccZ_dConst] at heq
    exact absurd heq (dConst_ne_bPair n (r + m) g₀.1 g₁.1)
  · have hv' : v = ⟨bPair v₀.1 v₁.1, bPair_mem_TSet v₀.2 v₁.2⟩ := Subtype.ext hv_eq
    rw [hv', tSuccZ_bPair] at heq
    dsimp only at heq
    rw [bPair_inj] at heq
    have hg₀ : g₀ = v₀ := Subtype.ext heq.1.symm
    have hg₁ : g₁ = tSuccZ m v₁ := Subtype.ext heq.2.symm
    have hchildren := vSet_children_of_bPair hv hv_eq
    exact ⟨hg₀ ▸ vSet_subset_wSet (k + 1) X hchildren.1,
      hg₁ ▸ tSuccZ_mem_wSet m (vSet_subset_wSet (k + 1) X hchildren.2)⟩

theorem rMap_mem_wSet_elim {k : ℕ} {X : Set ↥TSet} {w u : ↥TSet}
    (hw : w ∈ wSet k X) (m : ℤ) (heq : w.1 = rMap m u.1) :
    u ∈ wSet (k + 1) X := by
  rw [rMap_eq_bPair] at heq
  exact (bPair_mem_wSet_elim hw heq (g₀ := ⟨rMap (m - 1) u.1, rMap_mem_TSet (m - 1) u.2⟩)).2

theorem aMap_mem_wSet_elim {k : ℕ} {X : Set ↥TSet} {w u : ↥TSet}
    (hw : w ∈ wSet k X) {n : ℕ} (hn : 2 ≤ n) (heq : w.1 = aMap n u.1) :
    u ∈ wSet (k + 1) X := by
  rw [aMap_eq_bPair hn] at heq
  exact (bPair_mem_wSet_elim hw heq (g₀ := ⟨aMap (n - 1) u.1, aMap_mem_TSet (n - 1) u.2⟩)).2

/-! ### The partial order $\prec$ and well-foundedness -/

/-- Strict subterm-up-to-successor relation `v ≺ w` (`cantor_robinson.tex`, lines 1906–1912):
there exists $r \in \mathbb{Z}$ with $(\mathrm{S}^{\mathcal{M}})^r v \in \mathcal{V}(w) \setminus
\{w\}$. -/
def tPrec (v w : ↥TSet) : Prop :=
  ∃ r : ℤ, tSuccZ r v ∈ vUnion {w} \ {w}

/-- Reflexive closure `v ⪯ w` of `tPrec`. -/
def tPrecEq (v w : ↥TSet) : Prop :=
  v = w ∨ tPrec v w

theorem tPrec_def (v w : ↥TSet) :
    tPrec v w = (∃ r : ℤ, tSuccZ r v ∈ vUnion {w} \ {w}) := by rfl

theorem tPrecEq_def (v w : ↥TSet) : tPrecEq v w = (v = w ∨ tPrec v w) := by rfl

theorem tPrec.tPrecEq {v w : ↥TSet} (h : tPrec v w) : tPrecEq v w := Or.inr h

theorem tPrecEq_refl (w : ↥TSet) : tPrecEq w w := Or.inl rfl

theorem tPrec_tSuccZ_left {v w : ↥TSet} (s : ℤ) (h : tPrec v w) : tPrec (tSuccZ s v) w := by
  rcases h with ⟨r, hr⟩
  refine ⟨r - s, ?_⟩
  rwa [← tSuccZ_add, sub_add_cancel]

theorem tPrec_tSuccZ_right {v w : ↥TSet} (s : ℤ) (h : tPrec v w) : tPrec v (tSuccZ s w) := by
  rcases h with ⟨r, hr⟩
  rcases vUnion_tSuccZ_exists_shift s hr with ⟨s', hs'⟩
  refine ⟨s' + r, ?_⟩
  rwa [tSuccZ_add]

theorem tPrec_tSuccZ_iff (s₁ s₂ : ℤ) (v w : ↥TSet) :
    tPrec (tSuccZ s₁ v) (tSuccZ s₂ w) ↔ tPrec v w := by
  refine ⟨fun h ↦ ?_, fun h ↦ tPrec_tSuccZ_right s₂ (tPrec_tSuccZ_left s₁ h)⟩
  have h' := tPrec_tSuccZ_right (-s₂) (tPrec_tSuccZ_left (-s₁) h)
  rwa [← tSuccZ_add, ← tSuccZ_add, neg_add_cancel, neg_add_cancel, tSuccZ_zero, tSuccZ_zero] at h'

theorem tPrec_trans {u v w : ↥TSet} (huv : tPrec u v) (hvw : tPrec v w) : tPrec u w := by
  rcases huv with ⟨r₁, hr₁⟩
  rcases hvw with ⟨r₂, hr₂⟩
  rcases vUnion_tSuccZ_exists_shift r₂ hr₁ with ⟨s', hs'⟩
  refine ⟨s' + r₁, ?_, ?_⟩
  · rw [tSuccZ_add]
    exact vUnion_trans hs'.1 hr₂.1
  · intro heq
    rw [Set.mem_singleton_iff, tSuccZ_add] at heq
    rw [heq] at hs'
    have h₁ : BProperSub w.1 (tSuccZ r₂ v).1 := bProperSub_of_mem_vUnion_diff hs'.1 hs'.2
    have h₂ : BProperSub (tSuccZ r₂ v).1 w.1 := bProperSub_of_mem_vUnion_diff hr₂.1 hr₂.2
    exact not_bProperSub_self w.1 (BProperSub.trans h₁ h₂)

theorem tPrec_left_of_bPair (g₀ g₁ : ↥TSet) :
    tPrec g₀ ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ := by
  refine ⟨0, ?_⟩
  rw [tSuccZ_zero, vUnion_bPair_sdiff]
  exact Or.inl (subset_vUnion {g₀} rfl)

theorem tPrec_right_of_bPair (g₀ g₁ : ↥TSet) :
    tPrec g₁ ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ := by
  refine ⟨0, ?_⟩
  rw [tSuccZ_zero, vUnion_bPair_sdiff]
  exact Or.inr (subset_vUnion {g₁} rfl)

theorem tPrec_of_rMap (m : ℤ) (v : ↥TSet) :
    tPrec v ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ := by
  have heq : (⟨rMap m v.1, rMap_mem_TSet m v.2⟩ : ↥TSet) =
      ⟨bPair (rMap (m - 1) v.1) v.1, bPair_mem_TSet (rMap_mem_TSet (m - 1) v.2) v.2⟩ :=
    Subtype.ext (rMap_eq_bPair m v.1)
  rw [heq]
  exact tPrec_right_of_bPair ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩ v

theorem tPrec_of_aMap {n : ℕ} (hn : 2 ≤ n) (v : ↥TSet) :
    tPrec v ⟨aMap n v.1, aMap_mem_TSet n v.2⟩ := by
  have heq : (⟨aMap n v.1, aMap_mem_TSet n v.2⟩ : ↥TSet) =
      ⟨bPair (aMap (n - 1) v.1) v.1, bPair_mem_TSet (aMap_mem_TSet (n - 1) v.2) v.2⟩ :=
    Subtype.ext (aMap_eq_bPair hn v.1)
  rw [heq]
  exact tPrec_right_of_bPair ⟨aMap (n - 1) v.1, aMap_mem_TSet (n - 1) v.2⟩ v

/-- Core claim (`cantor_robinson.tex`, lines 1933–2040): no $w \in \mathbb{T}$ satisfies
$w \prec (\mathrm{S}^{\mathcal{M}})^m w$ for any $m \in \mathbb{Z}$. -/
theorem not_tPrec_tSuccZ (w : ↥TSet) (m : ℤ) : ¬ tPrec w (tSuccZ m w) := by
  have hstrong : ∀ k : ℕ, ∀ x : ↥TSet, tRank x ≤ k → ∀ s : ℤ, ¬ tPrec x (tSuccZ s x) := by
    intro k
    induction k with
    | zero =>
      intro x hx s ⟨r, hr⟩
      rcases mem_TStage_zero.mp (TStage_mono hx (mem_TStage_tRank x)) with ⟨n, m₀, heq⟩
      have hx' : x = ⟨dConst n m₀, dConst_mem_TSet n m₀⟩ := Subtype.ext heq
      rw [hx', tSuccZ_dConst, vUnion_dConst, Set.sdiff_self] at hr
      exact hr.elim
    | succ k ih =>
      intro x hx s hprec
      rcases TSet_eq_dConst_or_bPair x.2 with ⟨n, m₀, heq⟩ | ⟨w₀, w₁, heq⟩
      · have hx' : x = ⟨dConst n m₀, dConst_mem_TSet n m₀⟩ := Subtype.ext heq
        rcases hprec with ⟨r, hr⟩
        rw [hx', tSuccZ_dConst, vUnion_dConst, Set.sdiff_self] at hr
        exact hr.elim
      · have hlt := tRank_right_lt_of_bPair (g := x) (g₀ := w₀) (g₁ := w₁) heq
        have hx' : x = ⟨bPair w₀.1 w₁.1, bPair_mem_TSet w₀.2 w₁.2⟩ := Subtype.ext heq
        rcases hprec with ⟨r, hr⟩
        rw [hx', tSuccZ_bPair, vUnion_bPair_sdiff, tSuccZ_bPair] at hr
        rcases hr with hr₀ | hr₁
        · let p : ↥TSet := ⟨bPair w₀.1 (tSuccZ r w₁).1, bPair_mem_TSet w₀.2 (tSuccZ r w₁).2⟩
          by_cases hp : p = w₀
          · exact bPair_ne_left w₀.1 (tSuccZ r w₁).1 (congrArg Subtype.val hp)
          · have hsub₁ : BProperSub p.1 w₀.1 := bProperSub_of_mem_vUnion_diff hr₀ hp
            have hsub₂ : BProperSub w₀.1 p.1 := BProperSub.step ⟨(tSuccZ r w₁).1, Or.inl rfl⟩
            exact not_bProperSub_self p.1 (BProperSub.trans hsub₁ hsub₂)
        · let p : ↥TSet := ⟨bPair w₀.1 (tSuccZ r w₁).1, bPair_mem_TSet w₀.2 (tSuccZ r w₁).2⟩
          by_cases hp : p = tSuccZ s w₁
          · have hmem : tSuccZ r w₁ ∈ vUnion {tSuccZ s w₁} \ {tSuccZ s w₁} := by
              refine ⟨?_, ?_⟩
              · rw [← hp]
                exact (vUnion_children_of_bPair (subset_vUnion {p} rfl) rfl).2
              · intro heq'
                rw [Set.mem_singleton_iff] at heq'
                have hcontra : tSuccZ s w₁ = p := hp.symm
                dsimp only [p] at hcontra
                rw [heq'] at hcontra
                exact bPair_ne_right w₀.1 (tSuccZ s w₁).1 (congrArg Subtype.val hcontra).symm
            exact ih w₁ (by omega) s ⟨r, hmem⟩
          · have hp_mem := vUnion_children_of_bPair hr₁ (rfl : p.1 = bPair w₀.1 (tSuccZ r w₁).1)
            have hne : tSuccZ r w₁ ≠ tSuccZ s w₁ := by
              intro heq'
              have hsub₁ : BProperSub p.1 (tSuccZ s w₁).1 := bProperSub_of_mem_vUnion_diff hr₁ hp
              have hsub₂ : BProperSub (tSuccZ s w₁).1 p.1 :=
                BProperSub.step ⟨w₀.1, Or.inr (congrArg (bPair w₀.1 ·) (congrArg Subtype.val heq'))⟩
              exact not_bProperSub_self (tSuccZ s w₁).1 (BProperSub.trans hsub₂ hsub₁)
            exact ih w₁ (by omega) s ⟨r, hp_mem.2, hne⟩
  exact hstrong (tRank w) w le_rfl m

theorem tPrec_irrefl (w : ↥TSet) : ¬ tPrec w w := by
  simpa using not_tPrec_tSuccZ w 0

theorem tPrec_asymm {v w : ↥TSet} (h : tPrec v w) : ¬ tPrec w v :=
  fun h' ↦ tPrec_irrefl v (tPrec_trans h h')

theorem tPrecEq.trans {u v w : ↥TSet} (huv : tPrecEq u v) (hvw : tPrecEq v w) : tPrecEq u w := by
  rcases huv with rfl | huv
  · exact hvw
  · rcases hvw with rfl | hvw
    · exact Or.inr huv
    · exact Or.inr (tPrec_trans huv hvw)

/-- Lemma 12 (`cantor_robinson.tex`, lines 1922–1927):
if $X \subseteq \mathbb{T}$ is finite, $k \in \omega$, and $w_0 \prec w_1 \prec \dots \prec w_\ell$
is an increasing chain in $\mathcal{W}_k(X)$, then $\ell < |\mathcal{V}_k(X)|$. -/
theorem wellFoundedness_wSet_chain {X : Set ↥TSet} (hX : X.Finite) (k ℓ : ℕ)
    (w : Fin (ℓ + 1) → ↥TSet) (hw_mem : ∀ i : Fin (ℓ + 1), w i ∈ wSet k X)
    (hw_inc : ∀ i : Fin ℓ, tPrec (w i.castSucc) (w i.succ)) :
    ℓ < (vSet k X).ncard := by
  classical
  have hstep : ∀ (d a : ℕ) (ha : a + d + 1 < ℓ + 1),
      tPrec (w ⟨a, by omega⟩) (w ⟨a + d + 1, ha⟩) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      have hinc := hw_inc ⟨a, by omega⟩
      have hc1 : (⟨a, by omega⟩ : Fin ℓ).castSucc = ⟨a, by omega⟩ := rfl
      have hc2 : (⟨a, by omega⟩ : Fin ℓ).succ = ⟨a + 1, ha⟩ := by ext; simp
      rwa [hc1, hc2] at hinc
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 : tPrec (w ⟨a + d + 1, by omega⟩) (w ⟨a + (d + 1) + 1, ha⟩) := by
        have hinc := hw_inc ⟨a + d + 1, by omega⟩
        have hc1 : (⟨a + d + 1, by omega⟩ : Fin ℓ).castSucc = ⟨a + d + 1, by omega⟩ := rfl
        have hc2 : (⟨a + d + 1, by omega⟩ : Fin ℓ).succ = ⟨a + (d + 1) + 1, ha⟩ := by
          ext; simp; omega
        rwa [hc1, hc2] at hinc
      exact tPrec_trans h1 h2
  have hchain : ∀ {a b : ℕ} (ha : a < ℓ + 1) (hb : b < ℓ + 1), a < b →
      tPrec (w ⟨a, ha⟩) (w ⟨b, hb⟩) := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d + 1 := ⟨b - a - 1, by omega⟩
    exact hstep d a hb
  let Vfin := (vSet_finite k hX).toFinset
  have hVfin : (Vfin : Set ↥TSet) = vSet k X := (vSet_finite k hX).coe_toFinset
  have hchoose : ∀ i : Fin (ℓ + 1),
      ∃ vp : ↥Vfin, ∃ m : ℤ, w i = tSuccZ m vp.1 := fun i ↦ by
    rcases mem_wSet_iff.mp (hw_mem i) with ⟨m, v, hv, hwv⟩
    exact ⟨⟨v, (vSet_finite k hX).mem_toFinset.mpr hv⟩, m, hwv⟩
  let vmap : Fin (ℓ + 1) → ↥Vfin := fun i ↦ (hchoose i).choose
  let mmap : Fin (ℓ + 1) → ℤ := fun i ↦ (hchoose i).choose_spec.choose
  have hw_eq : ∀ i : Fin (ℓ + 1), w i = tSuccZ (mmap i) (vmap i).1 :=
    fun i ↦ (hchoose i).choose_spec.choose_spec
  by_contra hnot
  have hlt_card : Fintype.card ↥Vfin < Fintype.card (Fin (ℓ + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    have hncard : Vfin.card = (vSet k X).ncard := by
      rw [← hVfin, Set.ncard_coe_finset]
    omega
  obtain ⟨p, q, hpq, hv_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt vmap hlt_card
  have hprec : ∀ {i j : Fin (ℓ + 1)}, i < j → (vmap i).1 = (vmap j).1 → False := by
    intro i j hij hij_eq
    have hwpq := hchain i.2 j.2 hij
    rw [hw_eq i, hw_eq j, hij_eq, tPrec_tSuccZ_iff] at hwpq
    exact tPrec_irrefl (vmap j).1 hwpq
  rcases lt_or_gt_of_ne hpq with hp_lt | hq_lt
  · exact hprec hp_lt (congrArg Subtype.val hv_eq)
  · exact hprec hq_lt (congrArg Subtype.val hv_eq.symm)

/-- Well-foundedness of `tPrec` restricted to `wSet k X` for finite `X`. -/
theorem wellFounded_tPrec_wSet {X : Set ↥TSet} (hX : X.Finite) (k : ℕ) :
    WellFounded (fun a b : ↥(wSet k X) ↦ tPrec a.1 b.1) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  let N := (vSet k X).ncard
  let w : Fin (N + 1) → ↥TSet := fun i ↦ (f (N - i.1)).1
  have hw_mem : ∀ i : Fin (N + 1), w i ∈ wSet k X := fun i ↦ (f (N - i.1)).2
  have hw_inc : ∀ i : Fin N, tPrec (w i.castSucc) (w i.succ) := fun i ↦ by
    have hsub : N - i.succ.1 + 1 = N - i.castSucc.1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    simpa only [w, hsub] using hf (N - i.succ.1)
  have hlt := wellFoundedness_wSet_chain hX k N w hw_mem hw_inc
  omega

/-- Every nonempty subset of `wSet k X` (with `X.Finite`) has a `tPrec`-minimal element. -/
theorem exists_minimal_tPrec_of_finite {X : Set ↥TSet} (hX : X.Finite) (k : ℕ)
    {S : Set ↥TSet} (hsub : S ⊆ wSet k X) (hne : S.Nonempty) :
    ∃ g ∈ S, ∀ u ∈ S, ¬ tPrec u g := by
  let S' : Set ↥(wSet k X) := {y | y.1 ∈ S}
  have hS' : S'.Nonempty := by rcases hne with ⟨g, hg⟩; exact ⟨⟨g, hsub hg⟩, hg⟩
  obtain ⟨⟨g, _⟩, hgS, hmin⟩ := (wellFounded_tPrec_wSet hX k).has_min S' hS'
  exact ⟨g, hgS, fun u hu htu ↦ hmin ⟨u, hsub hu⟩ hu htu⟩

end Papers.arxiv_2509_15191
