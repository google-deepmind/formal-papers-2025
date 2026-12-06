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

public import PaperLib.Combinatorics.DualEquivalence.Quasisymmetric
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Ribbon

/-!
# Integer Compositions and Refinement Splittings

This module formalizes the composition-combinatorial preliminaries of Grinberg and Vassilieva
(`arXiv:2504.09709`, Section 1.1), built directly on canonical strong compositions
`List ℕ+`, `NSym.compWeight`, `NSym.Coarsens`, and `DualEquivalence.descentSetCompEquiv`.

## Main declarations

- **Composition refinement and splitting**: `coarsens_iff_exists_flatten`, `compSplit`,
  `compSplit_flatten`, `compSplit_map_compWeight`, `compSplit_unique`, `compSplitRight`,
  `compSplitRight_def`, `length_compSplitRight`, `compSplitRight_ne_nil_of_nonempty`,
  `compSplitRight_getElem`.
- **Subset-refinement correspondence**: `subset_iff_coarsens_descentSetToComp`, `subsetSplit`,
  `subsetSplitRight`, `length_subsetSplitRight`, `subsetSplitRight_ne_nil`,
  `length_descentSetToComp`, `mem_iff_exists_compWeight_take`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709`):
- Section 1.1 (`defn` composition refinement, lines 179–187): `coarsens_iff_exists_flatten`,
  `compSplit`, `compSplit_unique`, `compSplitRight`, `subset_iff_coarsens_descentSetToComp`,
  `subsetSplit`, `subsetSplitRight`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset

/-! ### 1. Composition Refinement and Splitting -/

section CompositionRefinement

private theorem shiftSet_eq (S : Finset ℕ) :
    NSym.shiftSet S = (S.filter (0 < ·)).image (· - 1) := rfl

private theorem coarsenStep_nil {α : Type*} [Add α] (a : α) (S : Finset ℕ) :
    NSym.coarsenStep a [] S = [a] := rfl

private theorem coarsenStep_cons {α : Type*} [Add α] (a b : α) (rest : List α) (S : Finset ℕ) :
    NSym.coarsenStep a (b :: rest) S =
      if 0 ∈ S then NSym.coarsenStep (a + b) rest (NSym.shiftSet S)
      else a :: NSym.coarsenStep b rest (NSym.shiftSet S) := rfl

private theorem coarsenGen_nil {α : Type*} [Add α] (S : Finset ℕ) :
    NSym.coarsenGen ([] : List α) S = [] := rfl

private theorem coarsenGen_cons {α : Type*} [Add α] (a : α) (rest : List α) (S : Finset ℕ) :
    NSym.coarsenGen (a :: rest) S = NSym.coarsenStep a rest S := rfl

private theorem coarsenComp_eq (α : List ℕ+) (S : Finset (Fin (α.length - 1))) :
    NSym.coarsenComp α S = NSym.coarsenGen α (S.image Fin.val) := rfl

private theorem mem_shiftSet {S : Finset ℕ} {k : ℕ} : k ∈ NSym.shiftSet S ↔ k + 1 ∈ S := by
  rw [shiftSet_eq]
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨m, ⟨hm, _⟩, hk⟩ ↦ by rwa [show k + 1 = m by omega],
    fun h ↦ ⟨k + 1, ⟨h, by omega⟩, by omega⟩⟩

private def splitStep : List ℕ+ → List ℕ+ → Finset ℕ → List (List ℕ+)
  | p, [], _ => [p]
  | p, b :: rest, S =>
      if 0 ∈ S then splitStep (p ++ [b]) rest (NSym.shiftSet S)
      else p :: splitStep [b] rest (NSym.shiftSet S)

private theorem splitStep_flatten (p rest : List ℕ+) (S : Finset ℕ) :
    (splitStep p rest S).flatten = p ++ rest := by
  induction rest generalizing p S with
  | nil => simp [splitStep]
  | cons b t ih =>
      rw [splitStep]
      split_ifs
      · rw [ih, List.append_assoc, List.singleton_append]
      · simp [ih]

private theorem splitStep_map_compWeight (a : ℕ+) (p rest : List ℕ+) (S : Finset ℕ)
    (hp : NSym.compWeight p = (a : ℕ)) :
    (splitStep p rest S).map NSym.compWeight =
      (NSym.coarsenStep a rest S).map PNat.val := by
  induction rest generalizing a p S with
  | nil => simp [splitStep, coarsenStep_nil, hp]
  | cons b t ih =>
      rw [splitStep, coarsenStep_cons]
      split_ifs
      · exact ih (a + b) (p ++ [b]) (NSym.shiftSet S) (by
          rw [NSym.compWeight_append, NSym.compWeight_singleton, hp, PNat.add_coe])
      · simp only [List.map_cons, hp]
        exact congrArg ((a : ℕ) :: ·) (ih b [b] (NSym.shiftSet S) (NSym.compWeight_singleton b))

private def coarsenMask : List (List ℕ+) → Finset ℕ
  | [] => ∅
  | p :: t => Finset.range (p.length - 1) ∪ (coarsenMask t).image (· + p.length)

private theorem shiftSet_range_union_image (m : ℕ) (T : Finset ℕ) :
    NSym.shiftSet (Finset.range (m + 1) ∪ T.image (· + (m + 2))) =
      Finset.range m ∪ T.image (· + (m + 1)) := by
  ext k
  simp only [mem_shiftSet, mem_union, mem_range, mem_image]
  constructor
  · rintro (hk | ⟨u, hu, heq⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨u, hu, by omega⟩
  · rintro (hk | ⟨u, hu, heq⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨u, hu, by omega⟩

private theorem shiftSet_image_succ (T : Finset ℕ) :
    NSym.shiftSet (T.image (· + 1)) = T := by
  ext k
  simp only [mem_shiftSet, mem_image]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ by rwa [show k = u by omega], fun hk ↦ ⟨k, hk, rfl⟩⟩

private theorem coarsenStep_range_union_image (a : ℕ+) (q rest : List ℕ+) (T : Finset ℕ) :
    NSym.coarsenStep a (q ++ rest)
        (Finset.range q.length ∪ T.image (· + (q.length + 1))) =
      ⟨(a : ℕ) + NSym.compWeight q, Nat.add_pos_left a.pos _⟩ ::
        NSym.coarsenGen rest T := by
  induction q generalizing a with
  | nil =>
      simp only [List.nil_append, List.length_nil, Finset.range_zero, Finset.empty_union,
        NSym.compWeight_nil, Nat.add_zero]
      have h0 : 0 ∉ T.image (· + 1) := by simp
      have hhead : (⟨(a : ℕ), Nat.add_pos_left a.pos 0⟩ : ℕ+) = a := PNat.eq rfl
      rw [hhead]
      cases rest with
      | nil => simp [coarsenStep_nil, coarsenGen_nil]
      | cons x rest' =>
          rw [coarsenStep_cons, ite_eq_right h0, shiftSet_image_succ, coarsenGen_cons]
  | cons c q' ih =>
      simp only [List.cons_append, List.length_cons]
      have h0 : 0 ∈ Finset.range (q'.length + 1) ∪ T.image (· + (q'.length + 1 + 1)) :=
        Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      rw [coarsenStep_cons, ite_eq_left h0, shiftSet_range_union_image]
      have hih := ih (a + c)
      rw [show (⟨((a + c : ℕ+) : ℕ) + NSym.compWeight q',
            Nat.add_pos_left (a + c).pos _⟩ : ℕ+) =
          ⟨(a : ℕ) + NSym.compWeight (c :: q'),
            Nat.add_pos_left a.pos _⟩ from
          PNat.eq (by simp [NSym.compWeight_cons, Nat.add_assoc])] at hih
      exact hih

private theorem coarsenGen_flatten_coarsenMask :
    ∀ (L : List (List ℕ+)), (∀ p ∈ L, p ≠ []) →
      (NSym.coarsenGen L.flatten (coarsenMask L)).map PNat.val = L.map NSym.compWeight
  | [], _ => rfl
  | p :: t, hne => by
      have hp : p ≠ [] := hne p (List.mem_cons_self ..)
      have ht : ∀ q ∈ t, q ≠ [] := fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)
      cases p with
      | nil => exact absurd rfl hp
      | cons a q =>
          simp only [List.flatten_cons, List.cons_append, coarsenMask, List.length_cons,
            Nat.add_sub_cancel, coarsenGen_cons, coarsenStep_range_union_image, List.map_cons]
          exact congrArg₂ (· :: ·) (by simp [NSym.compWeight_cons])
            (coarsenGen_flatten_coarsenMask t ht)

private theorem mem_coarsenMask_lt :
    ∀ (L : List (List ℕ+)), (∀ p ∈ L, p ≠ []) →
      ∀ j ∈ coarsenMask L, j < L.flatten.length - 1
  | [], _ => fun _ hj ↦ absurd hj (Finset.notMem_empty _)
  | p :: t, hne => by
      intro j hj
      have hp : p ≠ [] := hne p (List.mem_cons_self ..)
      have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
      have ht : ∀ q ∈ t, q ≠ [] := fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)
      simp only [coarsenMask, mem_union, mem_range, mem_image] at hj
      simp only [List.flatten_cons, List.length_append]
      rcases hj with hj | ⟨k, hk, rfl⟩
      · omega
      · cases t with
        | nil => simp [coarsenMask] at hk
        | cons q u =>
            have hq : q ≠ [] := ht q (List.mem_cons_self ..)
            have htflat : 0 < (q :: u).flatten.length := by
              simp only [List.flatten_cons, List.length_append]
              exact Nat.add_pos_left (List.length_pos_of_ne_nil hq) _
            have hlt := mem_coarsenMask_lt (q :: u) ht k hk
            omega

/-- Direct splitting characterization of `NSym.Coarsens α β`: `α` coarsens to `β` if and only
if `α` splits into a sequence `L` of sub-compositions whose weights are `β.map PNat.val`. -/
theorem coarsens_iff_exists_flatten {α β : List ℕ+} :
    NSym.Coarsens α β ↔
      ∃ L : List (List ℕ+), L.flatten = α ∧ L.map NSym.compWeight = β.map PNat.val := by
  constructor
  · rintro ⟨S, rfl⟩
    cases α with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons a rest =>
        refine ⟨splitStep [a] rest (S.image Fin.val),
          splitStep_flatten [a] rest (S.image Fin.val),
          splitStep_map_compWeight a [a] rest (S.image Fin.val) (NSym.compWeight_singleton a)⟩
  · rintro ⟨L, rfl, hLw⟩
    have hne : ∀ p ∈ L, p ≠ [] := fun p hp hemp ↦ by
      have hmem : (0 : ℕ) ∈ β.map PNat.val := by
        rw [← hLw, ← NSym.compWeight_nil, ← hemp]
        exact List.mem_map_of_mem hp
      rcases List.mem_map.mp hmem with ⟨b, _, hb0⟩
      exact Nat.ne_of_gt b.pos hb0
    let S : Finset (Fin (L.flatten.length - 1)) :=
      Finset.univ.filter fun i ↦ i.1 ∈ coarsenMask L
    have himg : S.image Fin.val = coarsenMask L := by
      ext j
      simp only [S, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hj ↦
        ⟨⟨j, mem_coarsenMask_lt L hne j hj⟩, hj, rfl⟩⟩
    refine ⟨S, (List.map_injective_iff.mpr PNat.coe_injective) ?_⟩
    rw [coarsenComp_eq, himg, coarsenGen_flatten_coarsenMask L hne, hLw]

private theorem prefix_eq_of_compWeight_eq :
    ∀ {p₁ p₂ s₁ s₂ : List ℕ+},
      p₁ ++ s₁ = p₂ ++ s₂ → NSym.compWeight p₁ = NSym.compWeight p₂ → p₁ = p₂ ∧ s₁ = s₂
  | [], [], _, _, hcat, _ => ⟨rfl, hcat⟩
  | [], b :: _, _, _, _, hw => by
      simp only [NSym.compWeight_nil, NSym.compWeight_cons] at hw
      have := b.pos; omega
  | a :: _, [], _, _, _, hw => by
      simp only [NSym.compWeight_nil, NSym.compWeight_cons] at hw
      have := a.pos; omega
  | a :: p₁, b :: p₂, s₁, s₂, hcat, hw => by
      simp only [List.cons_append, List.cons.injEq] at hcat
      obtain ⟨rfl, htail⟩ := hcat
      simp only [NSym.compWeight_cons, Nat.add_left_cancel_iff] at hw
      obtain ⟨hp, hs⟩ := prefix_eq_of_compWeight_eq htail hw
      exact ⟨congrArg (a :: ·) hp, hs⟩

/-- Uniqueness of the splitting sequence `L` realizing `NSym.Coarsens α β`. -/
theorem compSplit_unique :
    ∀ {L₁ L₂ : List (List ℕ+)},
      L₁.flatten = L₂.flatten → L₁.map NSym.compWeight = L₂.map NSym.compWeight → L₁ = L₂
  | [], [], _, _ => rfl
  | [], _ :: _, _, hw => by simp at hw
  | _ :: _, [], _, hw => by simp at hw
  | p₁ :: t₁, p₂ :: t₂, hflat, hw => by
      simp only [List.map_cons, List.cons.injEq] at hw
      simp only [List.flatten_cons] at hflat
      obtain ⟨hp, hs⟩ := prefix_eq_of_compWeight_eq hflat hw.1
      exact congrArg₂ (· :: ·) hp (compSplit_unique hs hw.2)

/- Split off a prefix of `α` of target weight `w`. -/
private def takeByWeight : ℕ → List ℕ+ → List ℕ+ × List ℕ+
  | 0, α => ([], α)
  | _ + 1, [] => ([], [])
  | w + 1, a :: α =>
      let res := takeByWeight (w + 1 - a) α
      (a :: res.1, res.2)

private theorem takeByWeight_append :
    ∀ {p s : List ℕ+}, takeByWeight (NSym.compWeight p) (p ++ s) = (p, s)
  | [], s => by simp [takeByWeight]
  | a :: p, s => by
      have ha : 1 ≤ (a : ℕ) := a.pos
      have hsub : (a : ℕ) + NSym.compWeight p - 1 + 1 - a = NSym.compWeight p := by omega
      simp only [NSym.compWeight_cons, List.cons_append]
      rw [show (a : ℕ) + NSym.compWeight p = ((a : ℕ) + NSym.compWeight p - 1) + 1 by omega]
      simp only [takeByWeight, hsub, takeByWeight_append]

/-- The unique splitting sequence `α | β` when `α` refines `β` (`NSym.Coarsens α β`). -/
@[nolint defsWithUnderscore]
def compSplit (α : List ℕ+) : List ℕ+ → List (List ℕ+)
  | [] => []
  | b :: β =>
      let res := takeByWeight b α
      res.1 :: compSplit res.2 β

/-- When `L : List (List ℕ+)` has positive block weights `β.map PNat.val`, `compSplit` recovers
`L` from `L.flatten` and `β`. -/
theorem compSplit_eq_of_witness :
    ∀ {L : List (List ℕ+)} {β : List ℕ+},
      L.map NSym.compWeight = β.map PNat.val →
      compSplit L.flatten β = L
  | [], [], _ => rfl
  | [], _ :: _, hw => by simp at hw
  | _ :: _, [], hw => by simp at hw
  | p :: t, b :: β, hw => by
      simp only [List.map_cons, List.cons.injEq] at hw
      obtain ⟨hpb, htw⟩ := hw
      simp only [List.flatten_cons, compSplit, ← hpb, takeByWeight_append]
      exact congrArg (p :: ·) (compSplit_eq_of_witness htw)

/-- Concatenating the blocks of `compSplit α β` recovers `α` whenever `NSym.Coarsens α β`. -/
theorem compSplit_flatten {α β : List ℕ+} (h : NSym.Coarsens α β) :
    (compSplit α β).flatten = α := by
  rcases coarsens_iff_exists_flatten.mp h with ⟨L, rfl, hLw⟩
  rw [compSplit_eq_of_witness hLw]

/-- Taking weights of the blocks of `compSplit α β` recovers `β.map PNat.val` whenever
`NSym.Coarsens α β`. -/
theorem compSplit_map_compWeight {α β : List ℕ+} (h : NSym.Coarsens α β) :
    (compSplit α β).map NSym.compWeight = β.map PNat.val := by
  rcases coarsens_iff_exists_flatten.mp h with ⟨L, rfl, hLw⟩
  rw [compSplit_eq_of_witness hLw, hLw]

/-- Every block of `compSplit α β` is nonempty when `NSym.Coarsens α β`. -/
theorem mem_compSplit_ne_nil {α β : List ℕ+} (h : NSym.Coarsens α β) {p : List ℕ+}
    (hp : p ∈ compSplit α β) : p ≠ [] := by
  intro hemp
  have hw := compSplit_map_compWeight h
  have hmem : NSym.compWeight p ∈ β.map PNat.val := hw ▸ List.mem_map_of_mem hp
  rw [hemp, NSym.compWeight_nil] at hmem
  rcases List.mem_map.mp hmem with ⟨b, _, hb0⟩
  exact Nat.ne_of_gt b.pos hb0

/-- The rightmost elements `\overline{α | β}` of the blocks in `compSplit α β`. -/
@[nolint defsWithUnderscore]
def compSplitRight (α β : List ℕ+) : List ℕ+ :=
  (compSplit α β).filterMap List.getLast?

/-- Definitional expansion of `compSplitRight`. -/
theorem compSplitRight_def (α β : List ℕ+) :
    compSplitRight α β = (compSplit α β).filterMap List.getLast? := by
  rw [compSplitRight]

private theorem length_filterMap_getLast?_of_ne_nil :
    ∀ {L : List (List ℕ+)}, (∀ p ∈ L, p ≠ []) → (L.filterMap List.getLast?).length = L.length
  | [], _ => rfl
  | p :: t, h => by
      have hp : p ≠ [] := h p (List.mem_cons_self ..)
      cases p with
      | nil => exact absurd rfl hp
      | cons a u =>
          cases hlast : (a :: u).getLast? with
          | none => simp at hlast
          | some x =>
              simp only [List.filterMap_cons, hlast, List.length_cons]
              exact congrArg Nat.succ
                (length_filterMap_getLast?_of_ne_nil fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

/-- When `NSym.Coarsens α β`, `\overline{α | β}` has the same length as `β`. -/
theorem length_compSplitRight {α β : List ℕ+} (h : NSym.Coarsens α β) :
    (compSplitRight α β).length = β.length := by
  rw [compSplitRight_def,
    length_filterMap_getLast?_of_ne_nil (fun p hp ↦ mem_compSplit_ne_nil h hp),
    ← List.length_map (f := NSym.compWeight), compSplit_map_compWeight h, List.length_map]

/-- When `NSym.Coarsens α β` and `β ≠ []`, `\overline{α | β}` is nonempty. -/
theorem compSplitRight_ne_nil_of_nonempty {α β : List ℕ+} (h : NSym.Coarsens α β) (hβ : β ≠ []) :
    compSplitRight α β ≠ [] := by
  intro hemp
  have hlen := length_compSplitRight h
  rw [hemp, List.length_nil] at hlen
  exact hβ (List.length_eq_zero_iff.mp hlen.symm)

private theorem filterMap_getLast?_getElem :
    ∀ {L : List (List ℕ+)} (hL : ∀ p ∈ L, p ≠ []) (i : ℕ)
      (hi : i < (L.filterMap List.getLast?).length)
      (hiL : i < L.length),
      (L.filterMap List.getLast?)[i] =
        L[i].getLast (hL L[i] (List.getElem_mem hiL))
  | [], _, i, hi, _ => by simp at hi
  | p :: t, hL, i, hi, hiL => by
      have hp : p ≠ [] := hL p (List.mem_cons_self ..)
      have ht : ∀ q ∈ t, q ≠ [] := fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
      have hlast : p.getLast? = some (p.getLast hp) := List.getLast?_eq_some_getLast hp
      simp only [List.filterMap_cons, hlast] at hi ⊢
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.getElem_cons_succ]
          exact filterMap_getLast?_getElem ht i (by simpa using hi) (by simpa using hiL)

/-- Each entry of `compSplitRight α β` is the last entry of the corresponding block of
`compSplit α β`. -/
theorem compSplitRight_getElem {α β : List ℕ+} (h : NSym.Coarsens α β) (i : ℕ)
    (hi : i < (compSplitRight α β).length)
    (hi' : i < (compSplit α β).length) :
    (compSplitRight α β)[i] =
      (compSplit α β)[i].getLast (mem_compSplit_ne_nil h (List.getElem_mem hi')) := by
  simpa only [compSplitRight_def] using
    filterMap_getLast?_getElem (fun p hp ↦ mem_compSplit_ne_nil h hp) i
      (by simpa only [compSplitRight_def] using hi) hi'

/-! ### 2. Subsets of `[n - 1]` and Composition Refinement -/

private theorem compWeight_take_le (l : List ℕ+) (k : ℕ) :
    NSym.compWeight (l.take k) ≤ NSym.compWeight l := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
      cases k with
      | zero => simp
      | succ k =>
          simp only [List.take_succ_cons, NSym.compWeight_cons]
          exact Nat.add_le_add_left (ih k) (a : ℕ)

private theorem card_compToDescentSet (α : List ℕ+) (hα : 1 ≤ α.length) :
    (DualEquivalence.compToDescentSet α).card = α.length - 1 := by
  have hlt_w : ∀ a b, a < b → b ≤ α.length →
      NSym.compWeight (α.take a) < NSym.compWeight (α.take b) := by
    intro a b hab hb
    have hsplit : α.take b = α.take a ++ (α.drop a).take (b - a) := by
      rw [← List.take_append_drop a (α.take b), List.take_take, min_eq_left hab.le,
        List.drop_take]
    rw [hsplit, NSym.compWeight_append]
    have hne : (α.drop a).take (b - a) ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_take, List.length_drop, List.length_nil] at this
      omega
    cases ht : (α.drop a).take (b - a) with
    | nil => exact absurd ht hne
    | cons c _ => simp only [NSym.compWeight_cons]; have := c.pos; omega
  symm
  rw [← Finset.card_range (α.length - 1)]
  refine Finset.card_bij (s := Finset.range (α.length - 1))
    (t := DualEquivalence.compToDescentSet α)
    (fun r hr ↦ ⟨NSym.compWeight (α.take (r + 1)) - 1, by
      have hrlt : r < α.length - 1 := Finset.mem_range.mp hr
      have hpos1 : 0 < NSym.compWeight (α.take (r + 1)) := by
        simpa using hlt_w 0 (r + 1) (Nat.zero_lt_succ r) (by omega)
      have hlt_n : NSym.compWeight (α.take (r + 1)) < NSym.compWeight α := by
        have h := hlt_w (r + 1) α.length (by omega) le_rfl
        rwa [List.take_length] at h
      omega⟩) ?_ ?_ ?_
  · intro r hr
    have hrlt : r < α.length - 1 := Finset.mem_range.mp hr
    have hpos1 : 0 < NSym.compWeight (α.take (r + 1)) := by
      have h := hlt_w 0 (r + 1) (Nat.zero_lt_succ r) (by omega)
      simpa using h
    have hlt_n : NSym.compWeight (α.take (r + 1)) < NSym.compWeight α := by
      have h := hlt_w (r + 1) α.length (by omega) le_rfl
      rwa [List.take_length] at h
    exact DualEquivalence.mem_compToDescentSet_iff.mpr ⟨r + 1, by omega, by omega, by dsimp; omega⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < α.length - 1 := Finset.mem_range.mp hr₁
    have h2 : r₂ < α.length - 1 := Finset.mem_range.mp hr₂
    have hp1 : 0 < NSym.compWeight (α.take (r₁ + 1)) := by
      simpa using hlt_w 0 (r₁ + 1) (Nat.zero_lt_succ r₁) (by omega)
    have hp2 : 0 < NSym.compWeight (α.take (r₂ + 1)) := by
      simpa using hlt_w 0 (r₂ + 1) (Nat.zero_lt_succ r₂) (by omega)
    have hval : NSym.compWeight (α.take (r₁ + 1)) = NSym.compWeight (α.take (r₂ + 1)) := by
      have := congrArg Fin.val heq
      dsimp at this; omega
    rcases lt_trichotomy r₁ r₂ with hlt | heqr | hgt
    · exact absurd hval (hlt_w (r₁ + 1) (r₂ + 1) (by omega) (by omega)).ne
    · exact heqr
    · exact absurd hval.symm (hlt_w (r₂ + 1) (r₁ + 1) (by omega) (by omega)).ne
  · intro j hj
    obtain ⟨k, hk1, hklt, hsum⟩ := DualEquivalence.mem_compToDescentSet_iff.mp hj
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    dsimp
    have hk : k - 1 + 1 = k := by omega
    rw [hk, hsum]
    omega

/-- Length of `DualEquivalence.descentSetToComp n I` in terms of `I.card`. -/
theorem length_descentSetToComp {n : ℕ} (hn : 0 < n) (I : Finset (Fin (n - 1))) :
    (DualEquivalence.descentSetToComp n I).length = I.card + 1 := by
  have hw : NSym.compWeight (DualEquivalence.descentSetToComp n I) = n :=
    DualEquivalence.compWeight_descentSetToComp n I
  have hmap : (DualEquivalence.compToDescentSet (DualEquivalence.descentSetToComp n I)).map
      (finCongr (by rw [hw])).toEmbedding = I :=
    DualEquivalence.compToDescentSet_descentSetToComp n I
  have hcard :
      I.card = (DualEquivalence.compToDescentSet (DualEquivalence.descentSetToComp n I)).card := by
    conv_lhs => rw [← hmap]
    rw [Finset.card_map]
  have hlen_pos : 1 ≤ (DualEquivalence.descentSetToComp n I).length := by
    cases hα : DualEquivalence.descentSetToComp n I with
    | nil => rw [hα, NSym.compWeight_nil] at hw; omega
    | cons _ _ => simp
  rw [hcard, card_compToDescentSet _ hlen_pos]
  omega

/-- `j ∈ I` if and only if some prefix of `DualEquivalence.descentSetToComp n I` has weight
`j.1 + 1`. -/
theorem mem_iff_exists_compWeight_take {n : ℕ} (I : Finset (Fin (n - 1)))
    (j : Fin (n - 1)) :
    j ∈ I ↔
      ∃ k : ℕ, NSym.compWeight ((DualEquivalence.descentSetToComp n I).take k) = j.1 + 1 := by
  have hw : NSym.compWeight (DualEquivalence.descentSetToComp n I) = n :=
    DualEquivalence.compWeight_descentSetToComp n I
  have hmap : (DualEquivalence.compToDescentSet (DualEquivalence.descentSetToComp n I)).map
      (finCongr (by rw [hw])).toEmbedding = I :=
    DualEquivalence.compToDescentSet_descentSetToComp n I
  conv_lhs => rw [← hmap, Finset.mem_map]
  constructor
  · rintro ⟨j', hj', hjj⟩
    obtain ⟨k, _, _, hsum⟩ := DualEquivalence.mem_compToDescentSet_iff.mp hj'
    have hv : j'.1 = j.1 := congrArg Fin.val hjj
    exact ⟨k, by omega⟩
  · rintro ⟨k, hsum⟩
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => simp at hsum
      | succ _ => omega
    have hklt : k < (DualEquivalence.descentSetToComp n I).length := by
      by_contra hge
      rw [List.take_of_length_le (not_lt.mp hge), hw] at hsum
      have := j.2; omega
    refine ⟨⟨j.1, by rw [hw]; exact j.2⟩,
      DualEquivalence.mem_compToDescentSet_iff.mpr ⟨k, hk1, hklt, hsum⟩, Fin.ext rfl⟩

private theorem takeByWeight_spec :
    ∀ (w : ℕ) (α : List ℕ+),
      (∃ k, NSym.compWeight (α.take k) = w) →
      (takeByWeight w α).1 ++ (takeByWeight w α).2 = α ∧
        NSym.compWeight (takeByWeight w α).1 = w
  | 0, α, _ => ⟨by simp [takeByWeight], by simp [takeByWeight]⟩
  | w + 1, [], ⟨k, hk⟩ => by simp at hk
  | w + 1, a :: α, ⟨k, hk⟩ => by
      cases k with
      | zero => simp at hk
      | succ k =>
          simp only [List.take_succ_cons, NSym.compWeight_cons] at hk
          have ha : (a : ℕ) ≤ w + 1 := by omega
          have ih := takeByWeight_spec (w + 1 - a) α ⟨k, by omega⟩
          simp only [takeByWeight, List.cons_append, NSym.compWeight_cons]
          exact ⟨congrArg (a :: ·) ih.1, by omega⟩

private theorem coarsens_of_prefix_weights :
    ∀ (β α : List ℕ+),
      NSym.compWeight α = NSym.compWeight β →
      (∀ r : ℕ, ∃ k : ℕ, NSym.compWeight (α.take k) = NSym.compWeight (β.take r)) →
      NSym.Coarsens α β
  | [], α, hw, _ => by
      simp only [NSym.compWeight_nil, NSym.compWeight_eq_zero_iff] at hw
      subst hw
      exact coarsens_iff_exists_flatten.mpr ⟨[], rfl, rfl⟩
  | b :: β, α, hw, hpref => by
      obtain ⟨k₀, hk₀⟩ := hpref 1
      simp only [List.take_succ_cons, List.take_zero, NSym.compWeight_cons,
        NSym.compWeight_nil, add_zero] at hk₀
      obtain ⟨hcat, hwb⟩ := takeByWeight_spec b α ⟨k₀, hk₀⟩
      set p := (takeByWeight b α).1
      set s := (takeByWeight b α).2
      have hα_eq : α = p ++ s := hcat.symm
      have hws : NSym.compWeight s = NSym.compWeight β := by
        rw [hα_eq, NSym.compWeight_append, hwb] at hw
        simp only [NSym.compWeight_cons] at hw
        omega
      have hpref_s :
          ∀ r : ℕ, ∃ k : ℕ, NSym.compWeight (s.take k) = NSym.compWeight (β.take r) := by
        intro r
        rcases r with _ | r
        · exact ⟨0, by simp⟩
        · cases hβ : β with
          | nil =>
              rw [hβ, NSym.compWeight_nil, NSym.compWeight_eq_zero_iff] at hws
              rw [hws]
              exact ⟨0, by simp⟩
          | cons c β' =>
              obtain ⟨k, hk⟩ := hpref (r + 2)
              rw [hβ] at hk
              simp only [List.take_succ_cons, NSym.compWeight_cons] at hk
              have hc : 0 < (c : ℕ) := c.pos
              by_cases hkp : k ≤ p.length
              · have hle : NSym.compWeight (α.take k) ≤ NSym.compWeight p := by
                  rw [hα_eq, List.take_append_of_le_length hkp]
                  exact compWeight_take_le p k
                omega
              · have hgt : p.length < k := Nat.lt_of_not_ge hkp
                refine ⟨k - p.length, ?_⟩
                rw [hα_eq, List.take_append, List.take_of_length_le hgt.le,
                  NSym.compWeight_append, hwb] at hk
                simp only [List.take_succ_cons, NSym.compWeight_cons]
                omega
      obtain ⟨L, hLf, hLw⟩ :=
        coarsens_iff_exists_flatten.mp (coarsens_of_prefix_weights β s hws hpref_s)
      exact coarsens_iff_exists_flatten.mpr ⟨p :: L, by simp [hα_eq, hLf], by simp [hwb, hLw]⟩

private theorem exists_take_compWeight_flatten :
    ∀ (M : List (List ℕ+)) (m : ℕ),
      ∃ k : ℕ, NSym.compWeight ((M.flatten).take k) =
        ((M.map NSym.compWeight).take m).sum
  | [], _ => ⟨0, by simp⟩
  | _ :: _, 0 => ⟨0, by simp⟩
  | p :: t, m + 1 => by
      obtain ⟨k, hk⟩ := exists_take_compWeight_flatten t m
      refine ⟨p.length + k, ?_⟩
      simp only [List.flatten_cons, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, NSym.compWeight_append, List.map_cons, List.take_succ_cons,
        List.sum_cons, hk]

private theorem sum_take_map_val (β : List ℕ+) (r : ℕ) :
    ((β.map PNat.val).take r).sum = NSym.compWeight (β.take r) := by
  induction β generalizing r with
  | nil => simp
  | cons b t ih =>
      cases r with
      | zero => simp
      | succ r => simp [NSym.compWeight_cons, ih]

/-- For subsets `I, J ⊆ [n - 1]`, `J ⊆ I` holds if and only if `comp(I)` coarsens to
`comp(J)`. -/
theorem subset_iff_coarsens_descentSetToComp {n : ℕ} (I J : Finset (Fin (n - 1))) :
    J ⊆ I ↔
      NSym.Coarsens (DualEquivalence.descentSetToComp n I)
        (DualEquivalence.descentSetToComp n J) := by
  have hwα : NSym.compWeight (DualEquivalence.descentSetToComp n I) = n :=
    DualEquivalence.compWeight_descentSetToComp n I
  have hwβ : NSym.compWeight (DualEquivalence.descentSetToComp n J) = n :=
    DualEquivalence.compWeight_descentSetToComp n J
  constructor
  · intro hsub
    refine coarsens_of_prefix_weights (DualEquivalence.descentSetToComp n J)
      (DualEquivalence.descentSetToComp n I) (hwα.trans hwβ.symm) fun r ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0; exact ⟨0, by simp⟩
    · by_cases hrlen : (DualEquivalence.descentSetToComp n J).length ≤ r
      · rw [List.take_of_length_le hrlen, hwβ]
        exact ⟨(DualEquivalence.descentSetToComp n I).length, by rw [List.take_length, hwα]⟩
      · have hrlt : r < (DualEquivalence.descentSetToComp n J).length := Nat.lt_of_not_ge hrlen
        have hpos : 0 < NSym.compWeight ((DualEquivalence.descentSetToComp n J).take r) := by
          cases hβ : DualEquivalence.descentSetToComp n J with
          | nil => simp [hβ] at hrlt
          | cons b _ =>
              cases r with
              | zero => exact absurd rfl hr0
              | succ _ =>
                  simp only [List.take_succ_cons, NSym.compWeight_cons]
                  have := b.pos; omega
        have hlt_n : NSym.compWeight ((DualEquivalence.descentSetToComp n J).take r) < n := by
          conv_rhs => rw [← hwβ]
          have hdrop : DualEquivalence.descentSetToComp n J =
              (DualEquivalence.descentSetToComp n J).take r ++
                (DualEquivalence.descentSetToComp n J).drop r := (List.take_append_drop _ _).symm
          conv_rhs => rw [hdrop]
          rw [NSym.compWeight_append]
          have hdrop_ne : (DualEquivalence.descentSetToComp n J).drop r ≠ [] := by
            intro hd
            have := congrArg List.length hdrop
            simp only [List.length_append, List.length_take, hd, List.length_nil, add_zero] at this
            omega
          cases hd : (DualEquivalence.descentSetToComp n J).drop r with
          | nil => exact absurd hd hdrop_ne
          | cons b _ => simp only [NSym.compWeight_cons]; have := b.pos; omega
        let j : Fin (n - 1) :=
          ⟨NSym.compWeight ((DualEquivalence.descentSetToComp n J).take r) - 1, by omega⟩
        have hjJ : j ∈ J := (mem_iff_exists_compWeight_take J j).mpr ⟨r, by dsimp [j]; omega⟩
        obtain ⟨k, hk⟩ := (mem_iff_exists_compWeight_take I j).mp (hsub hjJ)
        exact ⟨k, by dsimp [j] at hk; omega⟩
  · intro h j hjJ
    obtain ⟨L, hLf, hLw⟩ := coarsens_iff_exists_flatten.mp h
    obtain ⟨r, hr⟩ := (mem_iff_exists_compWeight_take J j).mp hjJ
    obtain ⟨k, hk⟩ := exists_take_compWeight_flatten L r
    rw [hLf, hLw, sum_take_map_val] at hk
    exact (mem_iff_exists_compWeight_take I j).mpr ⟨k, hk.trans hr⟩

/-- The composition splitting `I | J := comp(I) | comp(J)` when `J ⊆ I`, and `[]` otherwise. -/
@[nolint defsWithUnderscore]
def subsetSplit (n : ℕ) (I J : Finset (Fin (n - 1))) : List (List ℕ+) :=
  if J ⊆ I then
    compSplit (DualEquivalence.descentSetToComp n I) (DualEquivalence.descentSetToComp n J)
  else []

/-- Definitional expansion of `subsetSplit` when `J ⊆ I`. -/
theorem subsetSplit_of_subset {n : ℕ} {I J : Finset (Fin (n - 1))} (h : J ⊆ I) :
    subsetSplit n I J =
      compSplit (DualEquivalence.descentSetToComp n I) (DualEquivalence.descentSetToComp n J) := by
  rw [subsetSplit, ite_eq_left h]

/-- `subsetSplit` vanishes when `¬ J ⊆ I`. -/
theorem subsetSplit_of_not_subset {n : ℕ} {I J : Finset (Fin (n - 1))} (h : ¬ J ⊆ I) :
    subsetSplit n I J = [] := by
  rw [subsetSplit, ite_eq_right h]

/-- The rightmost sequence `\overline{I | J} := \overline{comp(I) | comp(J)}` when `J ⊆ I`, and
`[]` otherwise. -/
@[nolint defsWithUnderscore]
def subsetSplitRight (n : ℕ) (I J : Finset (Fin (n - 1))) : List ℕ+ :=
  if J ⊆ I then
    compSplitRight (DualEquivalence.descentSetToComp n I) (DualEquivalence.descentSetToComp n J)
  else []

/-- Definitional expansion of `subsetSplitRight` when `J ⊆ I`. -/
theorem subsetSplitRight_of_subset {n : ℕ} {I J : Finset (Fin (n - 1))} (h : J ⊆ I) :
    subsetSplitRight n I J =
      compSplitRight (DualEquivalence.descentSetToComp n I)
        (DualEquivalence.descentSetToComp n J) := by
  rw [subsetSplitRight, ite_eq_left h]

/-- `subsetSplitRight` vanishes when `¬ J ⊆ I`. -/
theorem subsetSplitRight_of_not_subset {n : ℕ} {I J : Finset (Fin (n - 1))} (h : ¬ J ⊆ I) :
    subsetSplitRight n I J = [] := by
  rw [subsetSplitRight, ite_eq_right h]

/-- When `I ⊆ K` and `0 < n`, `\overline{K | I}` has length `I.card + 1`. -/
theorem length_subsetSplitRight {n : ℕ} (hn : 0 < n) {I K : Finset (Fin (n - 1))} (hIK : I ⊆ K) :
    (subsetSplitRight n K I).length = I.card + 1 := by
  rw [subsetSplitRight_of_subset hIK,
    length_compSplitRight ((subset_iff_coarsens_descentSetToComp K I).mp hIK),
    length_descentSetToComp hn I]

/-- When `I ⊆ K` and `0 < n`, `\overline{K | I}` is nonempty. -/
theorem subsetSplitRight_ne_nil {n : ℕ} (hn : 0 < n) {I K : Finset (Fin (n - 1))} (hIK : I ⊆ K) :
    subsetSplitRight n K I ≠ [] := by
  intro h
  have := length_subsetSplitRight hn hIK
  rw [h, List.length_nil] at this
  omega

end CompositionRefinement

end Papers.arxiv_2504_09709
