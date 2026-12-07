module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2505.09353,
   https://arxiv.org/abs/2505.09353. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09353.UselessTransitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimality of DSAs and Derivability from Tracking DFAs

This module formalizes the core structural results of Section 5 of Keerthan, Srivathsan,
Venkatesh, and Verma, *"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`):

- **Lemma `lem:no-canonical`** (`minimal_dsa_not_unique`): minimal DSAs are not unique up to
  isomorphism. Witnessed by `noCanonicalLang = b* a+ b+ a` (Figure `fig:no-canonical`), which
  has minimal DSA size `8` attained by two non-isomorphic 3-state DSAs `noCanonicalDSA₁`
  (`0 --ab--> 1 --a--> 2`) and `noCanonicalDSA₂` (`0 --a--> 1 --ba--> 2`).
- **Proposition `prop:dsa-derivable-from-tracking-dfa`**
  (`wellFormed_noUseless_isDerivedFrom_trackingDFA`): every well-formed DSA with no useless
  transitions (and in particular every minimal DSA, `minimal_isDerivedFrom_trackingDFA`) is
  derived from its tracking DFA `A.trackingDFA` using the set of DSA states
  `S = Set.range TrackingState.dsa`.

The Section 5 canonical-DFA vs. larger-DFA comparison (Figures `fig:dfa-m-star-dsa` and
`fig:m-star-star`) is formalized in `CanonicalDFACounterexample.lean`.
-/

public section

namespace Papers.arxiv_2505_09353

universe u v

/-! ### Lemma `lem:no-canonical`: Non-Uniqueness of Minimal DSAs (Figure `fig:no-canonical`) -/

/-- The language `b* a+ b+ a` over `Bool` (`false = a`, `true = b`) from Figure
`fig:no-canonical`. -/
public def noCanonicalLang : Language Bool :=
  { w | ∃ n₁ n₂ n₃ : ℕ,
      w = List.replicate n₁ true ++ List.replicate (n₂ + 1) false ++
          List.replicate (n₃ + 1) true ++ [false] }

/-- First minimal DSA `A₁` of Figure `fig:no-canonical` (`0 --ab--> 1 --a--> 2`, size `8`). -/
public def noCanonicalDSA₁ : DSA Bool (Fin 3) where
  init := 0
  accept := {2}
  transitions := { ⟨0, [false, true], 1⟩, ⟨1, [false], 2⟩ }
  nonempty_label := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  deterministic := by
    intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> simp at hsrc hlbl ⊢

/-- Second minimal DSA `A₂` of Figure `fig:no-canonical` (`0 --a--> 1 --ba--> 2`, size `8`). -/
public def noCanonicalDSA₂ : DSA Bool (Fin 3) where
  init := 0
  accept := {2}
  transitions := { ⟨0, [false], 1⟩, ⟨1, [true, false], 2⟩ }
  nonempty_label := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  deterministic := by
    intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> simp at hsrc hlbl ⊢

public theorem noCanonicalDSA₁_totalSize : noCanonicalDSA₁.totalSize = 8 := by
  rw [DSA.totalSize_eq]
  dsimp only [noCanonicalDSA₁]
  have hne : (⟨0, [false, true], 1⟩ : Transition Bool (Fin 3)) ≠ ⟨1, [false], 2⟩ := fun h => by
    have := congrArg Transition.src h; cases this
  rw [Finset.card_pair hne, Finset.sum_pair hne]
  decide

public theorem noCanonicalDSA₂_totalSize : noCanonicalDSA₂.totalSize = 8 := by
  rw [DSA.totalSize_eq]
  dsimp only [noCanonicalDSA₂]
  have hne : (⟨0, [false], 1⟩ : Transition Bool (Fin 3)) ≠ ⟨1, [true, false], 2⟩ := fun h => by
    have := congrArg Transition.src h; cases this
  rw [Finset.card_pair hne, Finset.sum_pair hne]
  decide

/-- `w` is a list of `true` followed by `false` iff `w = replicate n true ++ [false]`. -/
private theorem isMove_singleton_false_iff {Q : Type*} {A : DSA Bool Q} {q q' : Q}
    (ht : (⟨q, [false], q'⟩ : Transition Bool Q) ∈ A.transitions)
    (hout : A.out q = {[false]}) (w : List Bool) :
    A.IsMove ⟨q, [false], q'⟩ w ↔ ∃ n : ℕ, w = List.replicate n true ++ [false] := by
  constructor
  · intro hm
    obtain ⟨pre, hpre⟩ := hm.longest.isSuffix
    dsimp only at hpre
    have hpre_true : ∀ x ∈ pre, x = true := by
      intro x hx
      cases x
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
        have hpref : l₁ ++ [false] <+: w := ⟨l₂ ++ [false], by
          rw [← hpre]; simp [List.append_assoc]⟩
        have hne : l₁ ++ [false] ≠ w := by
          intro heq
          have := congrArg List.length (heq.trans hpre.symm)
          simp at this
        exact False.elim (hm.no_proper_prefix (l₁ ++ [false]) hpref hne [false]
          (by rw [hout]; rfl) ⟨l₁, rfl⟩)
      · rfl
    refine ⟨pre.length, ?_⟩
    have hrep : pre = List.replicate pre.length true :=
      List.eq_replicate_iff.2 ⟨rfl, hpre_true⟩
    rw [← hpre, ← hrep]
  · rintro ⟨n, rfl⟩
    refine ⟨ht, ⟨by rw [hout]; rfl, ⟨List.replicate n true, rfl⟩,
      fun l hl _ => by rw [hout] at hl; rw [show l = [false] from hl]⟩, ?_⟩
    intro u hu hne l hl hlu
    rw [hout] at hl
    have hlf : l = [false] := hl
    subst hlf
    have hlt : u.length < (List.replicate n true ++ [false]).length :=
      Nat.lt_of_le_of_ne hu.length_le
        (fun h => hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) h))
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlt
    have hu_eq : u = (List.replicate n true ++ [false]).take u.length := by
      obtain ⟨s, hs⟩ := hu; rw [← hs]; simp
    have hu_rep : u = List.replicate u.length true := by
      rw [hu_eq, List.take_append_of_le_length (by simp; omega), List.take_replicate]
      simp [Nat.min_eq_left (Nat.le_of_lt_succ hlt)]
    have hfmem : false ∈ u := hlu.subset (by simp)
    rw [hu_rep, List.mem_replicate] at hfmem
    cases hfmem.2

/-- `w` matches `(q, [false, true], q')` as sole outgoing transition iff `w = b* a+ b`. -/
private theorem isMove_pair_ab_iff {Q : Type*} {A : DSA Bool Q} {q q' : Q}
    (ht : (⟨q, [false, true], q'⟩ : Transition Bool Q) ∈ A.transitions)
    (hout : A.out q = {[false, true]}) (w : List Bool) :
    A.IsMove ⟨q, [false, true], q'⟩ w ↔
      ∃ n₁ n₂ : ℕ, w = List.replicate n₁ true ++ List.replicate (n₂ + 1) false ++ [true] := by
  constructor
  · intro hm
    obtain ⟨pre, hpre⟩ := hm.longest.isSuffix
    dsimp only at hpre
    have hno_ab : ∀ l₁ l₂, pre ≠ l₁ ++ [false, true] ++ l₂ := by
      intro l₁ l₂ heq
      have hpref : l₁ ++ [false, true] <+: w :=
        ⟨l₂ ++ [false, true], by rw [← hpre, heq]; simp [List.append_assoc]⟩
      have hne : l₁ ++ [false, true] ≠ w := by
        intro h; have := congrArg List.length (h.trans hpre.symm)
        rw [heq] at this; simp at this
      exact hm.no_proper_prefix (l₁ ++ [false, true]) hpref hne [false, true]
        (by rw [hout]; rfl) ⟨l₁, rfl⟩
    have hdecomp : ∀ l : List Bool, (∀ l₁ l₂, l ≠ l₁ ++ [false, true] ++ l₂) →
        ∃ n₁ n₂ : ℕ, l = List.replicate n₁ true ++ List.replicate n₂ false := by
      intro l
      induction l with
      | nil => intro _; exact ⟨0, 0, rfl⟩
      | cons x xs ih =>
        intro hno
        have hxs : ∀ l₁ l₂, xs ≠ l₁ ++ [false, true] ++ l₂ := fun l₁ l₂ heq =>
          hno (x :: l₁) l₂ (by rw [heq]; rfl)
        obtain ⟨n₁, n₂, hxs_eq⟩ := ih hxs
        cases x
        · cases n₁ with
          | zero => exact ⟨0, n₂ + 1, by simp [hxs_eq, List.replicate_succ]⟩
          | succ n₁' =>
            exact False.elim (hno [] (List.replicate n₁' true ++ List.replicate n₂ false)
              (by rw [hxs_eq]; simp [List.replicate_succ]))
        · exact ⟨n₁ + 1, n₂, by simp [hxs_eq, List.replicate_succ]⟩
    obtain ⟨n₁, n₂, hpre_eq⟩ := hdecomp pre hno_ab
    refine ⟨n₁, n₂, ?_⟩
    rw [← hpre, hpre_eq, List.replicate_succ']
    simp [List.append_assoc]
  · rintro ⟨n₁, n₂, rfl⟩
    have hsuf : [false, true] <:+
        List.replicate n₁ true ++ List.replicate (n₂ + 1) false ++ [true] := by
      refine ⟨List.replicate n₁ true ++ List.replicate n₂ false, ?_⟩
      rw [List.replicate_succ']
      simp [List.append_assoc]
    refine ⟨ht, ⟨by rw [hout]; rfl, hsuf,
      fun l hl _ => by rw [hout] at hl; rw [show l = [false, true] from hl]⟩, ?_⟩
    intro u hu hne l hl hlu
    rw [hout] at hl
    have hlab : l = [false, true] := hl
    subst hlab
    have hlt : u.length <
        (List.replicate n₁ true ++ List.replicate (n₂ + 1) false ++ [true]).length :=
      Nat.lt_of_le_of_ne hu.length_le
        (fun h => hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) h))
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlt
    have hu_eq : u =
        (List.replicate n₁ true ++ List.replicate (n₂ + 1) false ++ [true]).take u.length := by
      obtain ⟨s, hs⟩ := hu; rw [← hs]; simp
    have hu_sub : u <+: List.replicate n₁ true ++ List.replicate (n₂ + 1) false := by
      rw [hu_eq, List.take_append_of_le_length (by simp; omega)]
      exact List.take_prefix _ _
    obtain ⟨p, hp⟩ := hlu
    obtain ⟨s, hs⟩ := hu_sub
    rw [← hp] at hs
    have hget1 : (List.replicate n₁ true ++ List.replicate (n₂ + 1) false)[p.length]? =
        some false := by
      rw [← hs]; simp
    have hget2 : (List.replicate n₁ true ++ List.replicate (n₂ + 1) false)[p.length + 1]? =
        some true := by
      rw [← hs]; simp [List.append_assoc]
    by_cases hlt1 : p.length < n₁
    · rw [List.getElem?_append_left (by simp [hlt1]), List.getElem?_replicate] at hget1
      simp only [hlt1, ↓reduceIte, Option.some.injEq] at hget1
      cases hget1
    · rw [List.getElem?_append_right (by simp; omega)] at hget2
      simp only [List.length_replicate, List.getElem?_replicate] at hget2
      split_ifs at hget2 with h
      cases hget2

/-- `w` matches `(q, [true, false], q')` as sole outgoing transition iff `w = a* b+ a`. -/
private theorem isMove_pair_ba_iff {Q : Type*} {A : DSA Bool Q} {q q' : Q}
    (ht : (⟨q, [true, false], q'⟩ : Transition Bool Q) ∈ A.transitions)
    (hout : A.out q = {[true, false]}) (w : List Bool) :
    A.IsMove ⟨q, [true, false], q'⟩ w ↔
      ∃ n₁ n₂ : ℕ, w = List.replicate n₁ false ++ List.replicate (n₂ + 1) true ++ [false] := by
  constructor
  · intro hm
    obtain ⟨pre, hpre⟩ := hm.longest.isSuffix
    dsimp only at hpre
    have hno_ba : ∀ l₁ l₂, pre ≠ l₁ ++ [true, false] ++ l₂ := by
      intro l₁ l₂ heq
      have hpref : l₁ ++ [true, false] <+: w :=
        ⟨l₂ ++ [true, false], by rw [← hpre, heq]; simp [List.append_assoc]⟩
      have hne : l₁ ++ [true, false] ≠ w := by
        intro h; have := congrArg List.length (h.trans hpre.symm)
        rw [heq] at this; simp at this
      exact hm.no_proper_prefix (l₁ ++ [true, false]) hpref hne [true, false]
        (by rw [hout]; rfl) ⟨l₁, rfl⟩
    have hdecomp : ∀ l : List Bool, (∀ l₁ l₂, l ≠ l₁ ++ [true, false] ++ l₂) →
        ∃ n₁ n₂ : ℕ, l = List.replicate n₁ false ++ List.replicate n₂ true := by
      intro l
      induction l with
      | nil => intro _; exact ⟨0, 0, rfl⟩
      | cons x xs ih =>
        intro hno
        have hxs : ∀ l₁ l₂, xs ≠ l₁ ++ [true, false] ++ l₂ := fun l₁ l₂ heq =>
          hno (x :: l₁) l₂ (by rw [heq]; rfl)
        obtain ⟨n₁, n₂, hxs_eq⟩ := ih hxs
        cases x
        · exact ⟨n₁ + 1, n₂, by simp [hxs_eq, List.replicate_succ]⟩
        · cases n₁ with
          | zero => exact ⟨0, n₂ + 1, by simp [hxs_eq, List.replicate_succ]⟩
          | succ n₁' =>
            exact False.elim (hno [] (List.replicate n₁' false ++ List.replicate n₂ true)
              (by rw [hxs_eq]; simp [List.replicate_succ]))
    obtain ⟨n₁, n₂, hpre_eq⟩ := hdecomp pre hno_ba
    refine ⟨n₁, n₂, ?_⟩
    rw [← hpre, hpre_eq, List.replicate_succ']
    simp [List.append_assoc]
  · rintro ⟨n₁, n₂, rfl⟩
    have hsuf : [true, false] <:+
        List.replicate n₁ false ++ List.replicate (n₂ + 1) true ++ [false] := by
      refine ⟨List.replicate n₁ false ++ List.replicate n₂ true, ?_⟩
      rw [List.replicate_succ']
      simp [List.append_assoc]
    refine ⟨ht, ⟨by rw [hout]; rfl, hsuf,
      fun l hl _ => by rw [hout] at hl; rw [show l = [true, false] from hl]⟩, ?_⟩
    intro u hu hne l hl hlu
    rw [hout] at hl
    have hlba : l = [true, false] := hl
    subst hlba
    have hlt : u.length <
        (List.replicate n₁ false ++ List.replicate (n₂ + 1) true ++ [false]).length :=
      Nat.lt_of_le_of_ne hu.length_le
        (fun h => hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) h))
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlt
    have hu_eq : u =
        (List.replicate n₁ false ++ List.replicate (n₂ + 1) true ++ [false]).take u.length := by
      obtain ⟨s, hs⟩ := hu; rw [← hs]; simp
    have hu_sub : u <+: List.replicate n₁ false ++ List.replicate (n₂ + 1) true := by
      rw [hu_eq, List.take_append_of_le_length (by simp; omega)]
      exact List.take_prefix _ _
    obtain ⟨p, hp⟩ := hlu
    obtain ⟨s, hs⟩ := hu_sub
    rw [← hp] at hs
    have hget1 : (List.replicate n₁ false ++ List.replicate (n₂ + 1) true)[p.length]? =
        some true := by
      rw [← hs]; simp
    have hget2 : (List.replicate n₁ false ++ List.replicate (n₂ + 1) true)[p.length + 1]? =
        some false := by
      rw [← hs]; simp [List.append_assoc]
    by_cases hlt1 : p.length < n₁
    · rw [List.getElem?_append_left (by simp [hlt1]), List.getElem?_replicate] at hget1
      simp only [hlt1, ↓reduceIte, Option.some.injEq] at hget1
      cases hget1
    · rw [List.getElem?_append_right (by simp; omega)] at hget2
      simp only [List.length_replicate, List.getElem?_replicate] at hget2
      split_ifs at hget2 with h
      cases hget2

public theorem noCanonicalDSA₁_language : noCanonicalDSA₁.language = noCanonicalLang := by
  have hout0 : noCanonicalDSA₁.out 0 = {[false, true]} := by
    ext l; rw [DSA.mem_out]
    simp only [noCanonicalDSA₁, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨_, rfl, _⟩ | ⟨h, _, _⟩⟩
      · rfl
      · cases h
    · rintro rfl; exact ⟨1, Or.inl ⟨trivial, rfl, rfl⟩⟩
  have hout1 : noCanonicalDSA₁.out 1 = {[false]} := by
    ext l; rw [DSA.mem_out]
    simp only [noCanonicalDSA₁, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨_, rfl, _⟩⟩
      · cases h
      · rfl
    · rintro rfl; exact ⟨2, Or.inr ⟨trivial, rfl, rfl⟩⟩
  have hout2 : noCanonicalDSA₁.out 2 = ∅ := by
    ext l; rw [DSA.mem_out]
    simp only [noCanonicalDSA₁, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩⟩ <;> cases h
  have hacc2 : ∀ w, w ∈ noCanonicalDSA₁.AcceptsFrom 2 ↔ w = [] := by
    intro w
    have hno : noCanonicalDSA₁.HasNoMovePrefix 2 w := by
      rw [DSA.hasNoMovePrefix_iff]; intro _ _ l hl; rw [hout2] at hl; exact False.elim hl
    rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno]
    simp [noCanonicalDSA₁]
  have hacc1 : ∀ w, w ∈ noCanonicalDSA₁.AcceptsFrom 1 ↔
      ∃ n : ℕ, w = List.replicate n true ++ [false] := by
    intro w
    constructor
    · intro hacc
      by_cases hno : noCanonicalDSA₁.HasNoMovePrefix 1 w
      · rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno] at hacc
        have : (1 : Fin 3) = 2 := hacc.2; cases this
      · rw [DSA.hasNoMovePrefix_iff_no_move] at hno
        push Not at hno
        obtain ⟨w₁, hw₁p, t, hsrc, hm⟩ := hno
        obtain ⟨w₂, rfl⟩ := hw₁p
        have ht : t = ⟨1, [false], 2⟩ := by
          have := hm.mem_transitions
          simp only [noCanonicalDSA₁, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · cases hsrc
          · rfl
        subst ht
        rw [DSA.mem_acceptsFrom_of_isMove rfl hm, hacc2] at hacc
        subst hacc
        rw [List.append_nil]
        exact (isMove_singleton_false_iff (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          hout1 w₁).1 hm
    · rintro ⟨n, rfl⟩
      have hm := (isMove_singleton_false_iff
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hout1 _).2 ⟨n, rfl⟩
      rw [← List.append_nil (List.replicate n true ++ [false]),
        DSA.mem_acceptsFrom_of_isMove (t := ⟨1, [false], 2⟩) rfl hm, hacc2]
  ext w
  rw [DSA.language_eq_acceptsFrom_init]
  change w ∈ noCanonicalDSA₁.AcceptsFrom 0 ↔ w ∈ noCanonicalLang
  constructor
  · intro hacc
    by_cases hno : noCanonicalDSA₁.HasNoMovePrefix 0 w
    · rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno] at hacc
      have : (0 : Fin 3) = 2 := hacc.2; cases this
    · rw [DSA.hasNoMovePrefix_iff_no_move] at hno
      push Not at hno
      obtain ⟨w₁, hw₁p, t, hsrc, hm⟩ := hno
      obtain ⟨w₂, rfl⟩ := hw₁p
      have ht : t = ⟨0, [false, true], 1⟩ := by
        have := hm.mem_transitions
        simp only [noCanonicalDSA₁, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rfl
        · cases hsrc
      subst ht
      rw [DSA.mem_acceptsFrom_of_isMove rfl hm, hacc1] at hacc
      obtain ⟨n₁, n₂, rfl⟩ := (isMove_pair_ab_iff (Finset.mem_insert_self _ _) hout0 w₁).1 hm
      obtain ⟨n₃, rfl⟩ := hacc
      refine ⟨n₁, n₂, n₃, ?_⟩
      simp [List.append_assoc, List.replicate_succ]
  · rintro ⟨n₁, n₂, n₃, rfl⟩
    let w₁ := List.replicate n₁ true ++ List.replicate (n₂ + 1) false ++ [true]
    let w₂ := List.replicate n₃ true ++ [false]
    have hsplit : List.replicate n₁ true ++ List.replicate (n₂ + 1) false ++
        List.replicate (n₃ + 1) true ++ [false] = w₁ ++ w₂ := by
      dsimp only [w₁, w₂]; simp [List.append_assoc, List.replicate_succ]
    rw [hsplit, DSA.mem_acceptsFrom_of_isMove (t := ⟨0, [false, true], 1⟩) rfl
      ((isMove_pair_ab_iff (Finset.mem_insert_self _ _) hout0 w₁).2 ⟨n₁, n₂, rfl⟩), hacc1]
    exact ⟨n₃, rfl⟩

public theorem noCanonicalDSA₂_language : noCanonicalDSA₂.language = noCanonicalLang := by
  have hout0 : noCanonicalDSA₂.out 0 = {[false]} := by
    ext l; rw [DSA.mem_out]
    simp only [noCanonicalDSA₂, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨_, rfl, _⟩ | ⟨h, _, _⟩⟩
      · rfl
      · cases h
    · rintro rfl; exact ⟨1, Or.inl ⟨trivial, rfl, rfl⟩⟩
  have hout1 : noCanonicalDSA₂.out 1 = {[true, false]} := by
    ext l; rw [DSA.mem_out]
    simp only [noCanonicalDSA₂, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨_, rfl, _⟩⟩
      · cases h
      · rfl
    · rintro rfl; exact ⟨2, Or.inr ⟨trivial, rfl, rfl⟩⟩
  have hout2 : noCanonicalDSA₂.out 2 = ∅ := by
    ext l; rw [DSA.mem_out]
    simp only [noCanonicalDSA₂, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩⟩ <;> cases h
  have hacc2 : ∀ w, w ∈ noCanonicalDSA₂.AcceptsFrom 2 ↔ w = [] := by
    intro w
    have hno : noCanonicalDSA₂.HasNoMovePrefix 2 w := by
      rw [DSA.hasNoMovePrefix_iff]; intro _ _ l hl; rw [hout2] at hl; exact False.elim hl
    rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno]
    simp [noCanonicalDSA₂]
  have hacc1 : ∀ w, w ∈ noCanonicalDSA₂.AcceptsFrom 1 ↔
      ∃ n₂ n₃ : ℕ, w = List.replicate n₂ false ++ List.replicate (n₃ + 1) true ++ [false] := by
    intro w
    constructor
    · intro hacc
      by_cases hno : noCanonicalDSA₂.HasNoMovePrefix 1 w
      · rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno] at hacc
        have : (1 : Fin 3) = 2 := hacc.2; cases this
      · rw [DSA.hasNoMovePrefix_iff_no_move] at hno
        push Not at hno
        obtain ⟨w₁, hw₁p, t, hsrc, hm⟩ := hno
        obtain ⟨w₂, rfl⟩ := hw₁p
        have ht : t = ⟨1, [true, false], 2⟩ := by
          have := hm.mem_transitions
          simp only [noCanonicalDSA₂, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · cases hsrc
          · rfl
        subst ht
        rw [DSA.mem_acceptsFrom_of_isMove rfl hm, hacc2] at hacc
        subst hacc
        rw [List.append_nil]
        exact (isMove_pair_ba_iff (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          hout1 w₁).1 hm
    · rintro ⟨n₂, n₃, rfl⟩
      have hm := (isMove_pair_ba_iff
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hout1 _).2 ⟨n₂, n₃, rfl⟩
      rw [← List.append_nil (List.replicate n₂ false ++ List.replicate (n₃ + 1) true ++ [false]),
        DSA.mem_acceptsFrom_of_isMove (t := ⟨1, [true, false], 2⟩) rfl hm, hacc2]
  ext w
  rw [DSA.language_eq_acceptsFrom_init]
  change w ∈ noCanonicalDSA₂.AcceptsFrom 0 ↔ w ∈ noCanonicalLang
  constructor
  · intro hacc
    by_cases hno : noCanonicalDSA₂.HasNoMovePrefix 0 w
    · rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno] at hacc
      have : (0 : Fin 3) = 2 := hacc.2; cases this
    · rw [DSA.hasNoMovePrefix_iff_no_move] at hno
      push Not at hno
      obtain ⟨w₁, hw₁p, t, hsrc, hm⟩ := hno
      obtain ⟨w₂, rfl⟩ := hw₁p
      have ht : t = ⟨0, [false], 1⟩ := by
        have := hm.mem_transitions
        simp only [noCanonicalDSA₂, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rfl
        · cases hsrc
      subst ht
      rw [DSA.mem_acceptsFrom_of_isMove rfl hm, hacc1] at hacc
      obtain ⟨n₁, rfl⟩ := (isMove_singleton_false_iff (Finset.mem_insert_self _ _) hout0 w₁).1 hm
      obtain ⟨n₂, n₃, rfl⟩ := hacc
      refine ⟨n₁, n₂, n₃, ?_⟩
      simp [List.append_assoc, List.replicate_succ]
  · rintro ⟨n₁, n₂, n₃, rfl⟩
    let w₁ := List.replicate n₁ true ++ [false]
    let w₂ := List.replicate n₂ false ++ List.replicate (n₃ + 1) true ++ [false]
    have hsplit : List.replicate n₁ true ++ List.replicate (n₂ + 1) false ++
        List.replicate (n₃ + 1) true ++ [false] = w₁ ++ w₂ := by
      dsimp only [w₁, w₂]; simp [List.append_assoc, List.replicate_succ]
    rw [hsplit, DSA.mem_acceptsFrom_of_isMove (t := ⟨0, [false], 1⟩) rfl
      ((isMove_singleton_false_iff (Finset.mem_insert_self _ _) hout0 w₁).2 ⟨n₁, rfl⟩), hacc1]
    exact ⟨n₂, n₃, rfl⟩

/-- Any finite DSA recognizing `noCanonicalLang = b* a+ b+ a` has total size at least `8`. -/
public theorem dsa_totalSize_ge_eight_of_noCanonicalLang {Q : Type*} [Fintype Q]
    (A : DSA Bool Q) (hA : A.language = noCanonicalLang) : 8 ≤ A.totalSize := by
  classical
  have hlen_ge_three : ∀ w ∈ noCanonicalLang, 3 ≤ w.length := by
    rintro w ⟨n₁, n₂, n₃, rfl⟩; simp; omega
  have hnil_not : ([] : List Bool) ∉ noCanonicalLang := fun h => by
    have := hlen_ge_three _ h; simp at this
  have ha_not : ([false] : List Bool) ∉ noCanonicalLang := fun h => by
    have := hlen_ge_three _ h; simp at this
  have hab_not : ([false, true] : List Bool) ∉ noCanonicalLang := fun h => by
    have := hlen_ge_three _ h; simp at this
  have hba_not : ([true, false] : List Bool) ∉ noCanonicalLang := fun h => by
    have := hlen_ge_three _ h; simp at this
  have haa_not : ([false, false] : List Bool) ∉ noCanonicalLang := fun h => by
    have := hlen_ge_three _ h; simp at this
  have haba_mem : ([false, true, false] : List Bool) ∈ noCanonicalLang := ⟨0, 0, 0, rfl⟩
  have habba_mem : ([false, true, true, false] : List Bool) ∈ noCanonicalLang := ⟨0, 0, 1, rfl⟩
  have hinit_na : A.init ∉ A.accept := by
    intro hacc
    have : ([] : List Bool) ∈ A.language := by
      rw [DSA.language_eq_acceptsFrom_init, DSA.mem_acceptsFrom_nil]; exact hacc
    rw [hA] at this; exact hnil_not this
  have hex_move : ∀ {q : Q} {w : List Bool}, q ∉ A.accept → w ∈ A.AcceptsFrom q →
      ∃ t w₁ w₂, t.src = q ∧ w = w₁ ++ w₂ ∧ A.IsMove t w₁ ∧ w₂ ∈ A.AcceptsFrom t.dst := by
    intro q w hqna hwacc
    by_cases hno : A.HasNoMovePrefix q w
    · rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno] at hwacc
      exact False.elim (hqna hwacc.2)
    · rw [DSA.hasNoMovePrefix_iff_no_move] at hno
      push Not at hno
      obtain ⟨w₁, hw₁p, t, hsrc, hm⟩ := hno
      obtain ⟨w₂, rfl⟩ := hw₁p
      rw [DSA.mem_acceptsFrom_of_isMove hsrc hm] at hwacc
      exact ⟨t, w₁, w₂, hsrc, rfl, hm, hwacc⟩
  have move_of_singleton : ∀ {q q' : Q} {c : Bool},
      (⟨q, [c], q'⟩ : Transition Bool Q) ∈ A.transitions → A.IsMove ⟨q, [c], q'⟩ [c] := by
    intro q q' c ht
    refine ⟨ht, ⟨DSA.mem_out.2 ⟨q', ht⟩, List.suffix_refl _, fun _ _ hl => hl.length_le⟩, ?_⟩
    intro u hu hne l hl hlu
    rcases u with _ | ⟨x, xs⟩
    · exact A.ne_nil_of_mem_out hl (List.suffix_nil.1 hlu)
    · have hlen := hu.length_le
      rcases xs with _ | ⟨y, ys⟩
      · exact hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) rfl)
      · simp at hlen
  have haba_acc : ([false, true, false] : List Bool) ∈ A.AcceptsFrom A.init := by
    rw [← DSA.language_eq_acceptsFrom_init, hA]; exact haba_mem
  obtain ⟨t₁, w₁, w₂, hsrc₁, hw₁₂, hm₁, hw₂acc⟩ := hex_move hinit_na haba_acc
  rcases w₁ with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, cs⟩⟩⟩
  · exact False.elim (hm₁.ne_nil rfl)
  · -- Case 3: `w₁ = [false]`, `w₂ = [true, false]`.
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw₁₂
    obtain ⟨rfl, rfl⟩ := hw₁₂
    have ht₁lbl : t₁.label = [false] := by
      have hlen := hm₁.longest.isSuffix.length_le
      rcases hl : t₁.label with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact False.elim (A.nonempty_label t₁ hm₁.mem_transitions hl)
      · exact eq_of_isSuffix_of_length_eq (hl ▸ hm₁.longest.isSuffix) (List.suffix_refl _) rfl
      · rw [hl] at hlen; simp at hlen
    have hq₁_ne : t₁.dst ≠ A.init := by
      intro heq
      rw [heq, ← DSA.language_eq_acceptsFrom_init, hA] at hw₂acc
      exact hba_not hw₂acc
    have hq₁_na : t₁.dst ∉ A.accept := by
      intro hacc
      have : ([false] : List Bool) ∈ A.language := by
        rw [DSA.language_eq_acceptsFrom_init, show ([false] : List Bool) = [false] ++ [] from rfl,
          DSA.mem_acceptsFrom_of_isMove hsrc₁ hm₁, DSA.mem_acceptsFrom_nil]
        exact hacc
      rw [hA] at this; exact ha_not this
    obtain ⟨t₂, u₁, u₂, hsrc₂, hu₁₂, hm₂, hu₂acc⟩ := hex_move hq₁_na hw₂acc
    rcases u₁ with _ | ⟨d₁, _ | ⟨d₂, ds⟩⟩
    · exact False.elim (hm₂.ne_nil rfl)
    · -- Subcase 3a: `u₁ = [true]`, `u₂ = [false]`.
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu₁₂
      obtain ⟨rfl, rfl⟩ := hu₁₂
      have hq₂_na : t₂.dst ∉ A.accept := by
        intro hacc
        have : ([false, true] : List Bool) ∈ A.language := by
          rw [DSA.language_eq_acceptsFrom_init,
            show ([false, true] : List Bool) = [false] ++ ([true] ++ []) from rfl,
            DSA.mem_acceptsFrom_of_isMove hsrc₁ hm₁, DSA.mem_acceptsFrom_of_isMove hsrc₂ hm₂,
            DSA.mem_acceptsFrom_nil]
          exact hacc
        rw [hA] at this; exact hab_not this
      obtain ⟨t₃, v₁, v₂, hsrc₃, hv₁₂, hm₃, hv₂acc⟩ := hex_move hq₂_na hu₂acc
      rcases v₁ with _ | ⟨e₁, es⟩
      · exact False.elim (hm₃.ne_nil rfl)
      · rcases es with _ | ⟨e₂, es'⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hv₁₂
          obtain ⟨rfl, rfl⟩ := hv₁₂
          rw [DSA.mem_acceptsFrom_nil] at hv₂acc
          have hcardQ : 3 ≤ Fintype.card Q := by
            let S : Finset Q := {A.init, t₁.dst, t₃.dst}
            have h12 : A.init ≠ t₁.dst := hq₁_ne.symm
            have h13 : A.init ≠ t₃.dst := fun h => hinit_na (h ▸ hv₂acc)
            have h23 : t₁.dst ≠ t₃.dst := fun h => hq₁_na (h ▸ hv₂acc)
            have hcardS : S.card = 3 := by simp [S, h12, h13, h23]
            have := Finset.card_le_univ S; rw [hcardS] at this; exact this
          have ht₁₂ : t₁ ≠ t₂ := fun h =>
            hq₁_ne (hsrc₂.symm.trans ((congrArg Transition.src h).symm.trans hsrc₁))
          have ht₁₃ : t₁ ≠ t₃ := fun h => hq₁_na ((congrArg Transition.dst h).symm ▸ hv₂acc)
          have ht₂₃ : t₂ ≠ t₃ := fun h => hq₂_na ((congrArg Transition.dst h).symm ▸ hv₂acc)
          let T : Finset (Transition Bool Q) := {t₁, t₂, t₃}
          have hTsub : T ⊆ A.transitions := by
            intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact hm₁.mem_transitions
            · exact hm₂.mem_transitions
            · exact hm₃.mem_transitions
          have hTcard : T.card = 3 := by simp [T, ht₁₂, ht₁₃, ht₂₃]
          have hTsum : 3 ≤ ∑ t ∈ T, t.label.length := by
            calc 3 = ∑ _t ∈ T, 1 := by simp [hTcard]
              _ ≤ ∑ t ∈ T, t.label.length := Finset.sum_le_sum fun t ht =>
                  List.length_pos_iff.2 (A.nonempty_label t (hTsub ht))
          have hcardT := Finset.card_le_card hTsub
          have hsumT := Finset.sum_le_sum_of_subset
            (f := fun t : Transition Bool Q => t.label.length) hTsub
          rw [DSA.totalSize_eq]; omega
        · have := congrArg List.length hv₁₂; simp at this
    · -- Subcase 3b: `u₁ = [true, false]`, `u₂ = []`.
      rcases ds with _ | ⟨d₃, ds'⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu₁₂
        obtain ⟨rfl, rfl, rfl⟩ := hu₁₂
        rw [DSA.mem_acceptsFrom_nil] at hu₂acc
        have ht₂lbl : t₂.label = [true, false] := by
          have hlen := hm₂.longest.isSuffix.length_le
          rcases hl : t₂.label with _ | ⟨x, _ | ⟨y, ys⟩⟩
          · exact False.elim (A.nonempty_label t₂ hm₂.mem_transitions hl)
          · have hx : [x] = [false] :=
              eq_of_isSuffix_of_length_eq (hl ▸ hm₂.longest.isSuffix) ⟨[true], rfl⟩ rfl
            have ht₂' : (⟨t₁.dst, [false], t₂.dst⟩ : Transition Bool Q) ∈ A.transitions := by
              convert hm₂.mem_transitions using 1
              exact Transition.ext hsrc₂.symm (hl.trans hx).symm rfl
            have haa : ([false, false] : List Bool) ∈ A.language := by
              rw [DSA.language_eq_acceptsFrom_init,
                show ([false, false] : List Bool) = [false] ++ ([false] ++ []) from rfl,
                DSA.mem_acceptsFrom_of_isMove hsrc₁ hm₁,
                DSA.mem_acceptsFrom_of_isMove (t := ⟨t₁.dst, [false], t₂.dst⟩) rfl
                  (move_of_singleton ht₂'), DSA.mem_acceptsFrom_nil]
              exact hu₂acc
            rw [hA] at haa; exact False.elim (haa_not haa)
          · rcases ys with _ | ⟨z, zs⟩
            · exact eq_of_isSuffix_of_length_eq (hl ▸ hm₂.longest.isSuffix) (List.suffix_refl _) rfl
            · rw [hl] at hlen; simp at hlen
        have hcardQ : 3 ≤ Fintype.card Q := by
          let S : Finset Q := {A.init, t₁.dst, t₂.dst}
          have h12 : A.init ≠ t₁.dst := hq₁_ne.symm
          have h13 : A.init ≠ t₂.dst := fun h => hinit_na (h ▸ hu₂acc)
          have h23 : t₁.dst ≠ t₂.dst := fun h => hq₁_na (h ▸ hu₂acc)
          have hcardS : S.card = 3 := by simp [S, h12, h13, h23]
          have := Finset.card_le_univ S; rw [hcardS] at this; exact this
        have ht₁₂ : t₁ ≠ t₂ := fun h =>
          hq₁_ne (hsrc₂.symm.trans ((congrArg Transition.src h).symm.trans hsrc₁))
        let T : Finset (Transition Bool Q) := {t₁, t₂}
        have hTsub : T ⊆ A.transitions := by
          intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hm₁.mem_transitions
          · exact hm₂.mem_transitions
        have hTcard : T.card = 2 := Finset.card_pair ht₁₂
        have hTsum : ∑ t ∈ T, t.label.length = 3 := by
          rw [Finset.sum_pair ht₁₂, ht₁lbl, ht₂lbl]; rfl
        have hcardT := Finset.card_le_card hTsub
        have hsumT := Finset.sum_le_sum_of_subset
          (f := fun t : Transition Bool Q => t.label.length) hTsub
        rw [DSA.totalSize_eq]; omega
      · have := congrArg List.length hu₁₂; simp at this
  · -- Case 2: `w₁ = [false, true]`, `w₂ = [false]`.
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw₁₂
    obtain ⟨rfl, rfl, rfl⟩ := hw₁₂
    have hq₁_ne : t₁.dst ≠ A.init := by
      intro heq
      rw [heq, ← DSA.language_eq_acceptsFrom_init, hA] at hw₂acc
      exact ha_not hw₂acc
    have hq₁_na : t₁.dst ∉ A.accept := by
      intro hacc
      have : ([false, true] : List Bool) ∈ A.language := by
        rw [DSA.language_eq_acceptsFrom_init,
          show ([false, true] : List Bool) = [false, true] ++ [] from rfl,
          DSA.mem_acceptsFrom_of_isMove hsrc₁ hm₁, DSA.mem_acceptsFrom_nil]
        exact hacc
      rw [hA] at this; exact hab_not this
    have ht₁lbl : t₁.label = [false, true] := by
      have hlen := hm₁.longest.isSuffix.length_le
      rcases hl : t₁.label with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact False.elim (A.nonempty_label t₁ hm₁.mem_transitions hl)
      · have hx : [x] = [true] :=
          eq_of_isSuffix_of_length_eq (hl ▸ hm₁.longest.isSuffix) ⟨[false], rfl⟩ rfl
        have ht₁' : (⟨A.init, [true], t₁.dst⟩ : Transition Bool Q) ∈ A.transitions := by
          convert hm₁.mem_transitions using 1
          exact Transition.ext hsrc₁.symm (hl.trans hx).symm rfl
        have hba : ([true, false] : List Bool) ∈ A.language := by
          rw [DSA.language_eq_acceptsFrom_init,
            show ([true, false] : List Bool) = [true] ++ [false] from rfl,
            DSA.mem_acceptsFrom_of_isMove (t := ⟨A.init, [true], t₁.dst⟩) rfl
              (move_of_singleton ht₁')]
          exact hw₂acc
        rw [hA] at hba; exact False.elim (hba_not hba)
      · rcases ys with _ | ⟨z, zs⟩
        · exact eq_of_isSuffix_of_length_eq (hl ▸ hm₁.longest.isSuffix) (List.suffix_refl _) rfl
        · rw [hl] at hlen; simp at hlen
    obtain ⟨t₂, u₁, u₂, hsrc₂, hu₁₂, hm₂, hu₂acc⟩ := hex_move hq₁_na hw₂acc
    rcases u₁ with _ | ⟨d₁, ds⟩
    · exact False.elim (hm₂.ne_nil rfl)
    · rcases ds with _ | ⟨d₂, ds'⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu₁₂
        obtain ⟨rfl, rfl⟩ := hu₁₂
        rw [DSA.mem_acceptsFrom_nil] at hu₂acc
        have ht₂lbl : t₂.label = [false] := by
          have hlen := hm₂.longest.isSuffix.length_le
          rcases hl : t₂.label with _ | ⟨x, _ | ⟨y, ys⟩⟩
          · exact False.elim (A.nonempty_label t₂ hm₂.mem_transitions hl)
          · exact eq_of_isSuffix_of_length_eq (hl ▸ hm₂.longest.isSuffix) (List.suffix_refl _) rfl
          · rw [hl] at hlen; simp at hlen
        have hcardQ : 3 ≤ Fintype.card Q := by
          let S : Finset Q := {A.init, t₁.dst, t₂.dst}
          have h12 : A.init ≠ t₁.dst := hq₁_ne.symm
          have h13 : A.init ≠ t₂.dst := fun h => hinit_na (h ▸ hu₂acc)
          have h23 : t₁.dst ≠ t₂.dst := fun h => hq₁_na (h ▸ hu₂acc)
          have hcardS : S.card = 3 := by simp [S, h12, h13, h23]
          have := Finset.card_le_univ S; rw [hcardS] at this; exact this
        have ht₁₂ : t₁ ≠ t₂ := fun h =>
          hq₁_ne (hsrc₂.symm.trans ((congrArg Transition.src h).symm.trans hsrc₁))
        let T : Finset (Transition Bool Q) := {t₁, t₂}
        have hTsub : T ⊆ A.transitions := by
          intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hm₁.mem_transitions
          · exact hm₂.mem_transitions
        have hTcard : T.card = 2 := Finset.card_pair ht₁₂
        have hTsum : ∑ t ∈ T, t.label.length = 3 := by
          rw [Finset.sum_pair ht₁₂, ht₁lbl, ht₂lbl]; rfl
        have hcardT := Finset.card_le_card hTsub
        have hsumT := Finset.sum_le_sum_of_subset
          (f := fun t : Transition Bool Q => t.label.length) hTsub
        rw [DSA.totalSize_eq]; omega
      · have := congrArg List.length hu₁₂; simp at this
  · -- Case 1: `w₁ = [false, true, false]`, `w₂ = []`.
    rcases cs with _ | ⟨c₄, cs'⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw₁₂
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₁₂
      rw [DSA.mem_acceptsFrom_nil] at hw₂acc
      have hq₁_ne : t₁.dst ≠ A.init := fun h => hinit_na (h ▸ hw₂acc)
      have hcardQ : 2 ≤ Fintype.card Q := by
        let S : Finset Q := {A.init, t₁.dst}
        have := Finset.card_le_univ S
        rw [Finset.card_pair hq₁_ne.symm] at this
        exact this
      have ht₁lbl : t₁.label = [false, true, false] := by
        have hlen := hm₁.longest.isSuffix.length_le
        rcases hl : t₁.label with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, xs⟩⟩⟩
        · exact False.elim (A.nonempty_label t₁ hm₁.mem_transitions hl)
        · have hx : [x₁] = [false] :=
            eq_of_isSuffix_of_length_eq (hl ▸ hm₁.longest.isSuffix) ⟨[false, true], rfl⟩ rfl
          have ht₁' : (⟨A.init, [false], t₁.dst⟩ : Transition Bool Q) ∈ A.transitions := by
            convert hm₁.mem_transitions using 1
            exact Transition.ext hsrc₁.symm (hl.trans hx).symm rfl
          have ha : ([false] : List Bool) ∈ A.language := by
            rw [DSA.language_eq_acceptsFrom_init,
              show ([false] : List Bool) = [false] ++ [] from rfl,
              DSA.mem_acceptsFrom_of_isMove (t := ⟨A.init, [false], t₁.dst⟩) rfl
                (move_of_singleton ht₁'), DSA.mem_acceptsFrom_nil]
            exact hw₂acc
          rw [hA] at ha; exact False.elim (ha_not ha)
        · have hx : [x₁, x₂] = [true, false] :=
            eq_of_isSuffix_of_length_eq (hl ▸ hm₁.longest.isSuffix) ⟨[false], rfl⟩ rfl
          have ht₁' : (⟨A.init, [true, false], t₁.dst⟩ : Transition Bool Q) ∈ A.transitions := by
            convert hm₁.mem_transitions using 1
            exact Transition.ext hsrc₁.symm (hl.trans hx).symm rfl
          have hntrue : ([true] : List Bool) ∉ A.out A.init := fun h =>
            hm₁.no_proper_prefix [false, true] ⟨[false], rfl⟩ (by decide) [true]
              (hsrc₁ ▸ h) ⟨[false], rfl⟩
          have hmv_ba : A.IsMove ⟨A.init, [true, false], t₁.dst⟩ [true, false] := by
            refine ⟨ht₁', ⟨DSA.mem_out.2 ⟨t₁.dst, ht₁'⟩, List.suffix_refl _,
              fun _ _ h => h.length_le⟩, ?_⟩
            intro u hu hne l hl hlu
            rcases u with _ | ⟨y₁, _ | ⟨y₂, ys⟩⟩
            · exact A.ne_nil_of_mem_out hl (List.suffix_nil.1 hlu)
            · obtain ⟨s, hs⟩ := hu; simp only [List.cons_append, List.cons.injEq] at hs
              obtain ⟨rfl, _⟩ := hs
              have hl1 := hlu.length_le
              rcases l with _ | ⟨z, zs⟩
              · exact A.ne_nil_of_mem_out hl rfl
              · rcases zs with _ | ⟨w, ws⟩
                · exact hntrue (eq_of_isSuffix_of_length_eq hlu (List.suffix_refl _) rfl ▸ hl)
                · simp at hl1
            · have := hu.length_le
              have hlen2 : (y₁ :: y₂ :: ys).length = 2 := by simp at this ⊢; omega
              exact hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) hlen2)
          have hba : ([true, false] : List Bool) ∈ A.language := by
            rw [DSA.language_eq_acceptsFrom_init,
              show ([true, false] : List Bool) = [true, false] ++ [] from rfl,
              DSA.mem_acceptsFrom_of_isMove (t := ⟨A.init, [true, false], t₁.dst⟩) rfl hmv_ba,
              DSA.mem_acceptsFrom_nil]
            exact hw₂acc
          rw [hA] at hba; exact False.elim (hba_not hba)
        · rcases xs with _ | ⟨x₄, xs'⟩
          · exact eq_of_isSuffix_of_length_eq (hl ▸ hm₁.longest.isSuffix) (List.suffix_refl _) rfl
          · rw [hl] at hlen; simp at hlen
      have habba_acc : ([false, true, true, false] : List Bool) ∈ A.AcceptsFrom A.init := by
        rw [← DSA.language_eq_acceptsFrom_init, hA]; exact habba_mem
      obtain ⟨t₂, u₁, u₂, _, hu₁₂, hm₂, _⟩ := hex_move hinit_na habba_acc
      have ht₁₂ : t₁ ≠ t₂ := by
        intro heq
        have hsuf : [false, true, false] <:+ u₁ := (heq ▸ ht₁lbl) ▸ hm₂.longest.isSuffix
        obtain ⟨p, hp⟩ := hsuf
        have : [false, true, false] <:+: [false, true, true, false] :=
          ⟨p, u₂, by rw [hp, ← hu₁₂]⟩
        revert this; decide
      let T : Finset (Transition Bool Q) := {t₁, t₂}
      have hTsub : T ⊆ A.transitions := by
        intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hm₁.mem_transitions
        · exact hm₂.mem_transitions
      have hTcard : T.card = 2 := Finset.card_pair ht₁₂
      have hTsum : 4 ≤ ∑ t ∈ T, t.label.length := by
        rw [Finset.sum_pair ht₁₂, ht₁lbl]
        have hpos : 1 ≤ t₂.label.length :=
          List.length_pos_iff.2 (A.nonempty_label t₂ hm₂.mem_transitions)
        simp; omega
      have hcardT := Finset.card_le_card hTsub
      have hsumT := Finset.sum_le_sum_of_subset
        (f := fun t : Transition Bool Q => t.label.length) hTsub
      rw [DSA.totalSize_eq]; omega
    · have := congrArg List.length hw₁₂; simp at this

public theorem noCanonicalDSA₁_isMinimal : noCanonicalDSA₁.IsMinimal := by
  rw [DSA.isMinimal_iff]
  intro Q' _ B hB
  rw [noCanonicalDSA₁_totalSize]
  exact dsa_totalSize_ge_eight_of_noCanonicalLang B (hB.trans noCanonicalDSA₁_language)

public theorem noCanonicalDSA₂_isMinimal : noCanonicalDSA₂.IsMinimal := by
  rw [DSA.isMinimal_iff]
  intro Q' _ B hB
  rw [noCanonicalDSA₂_totalSize]
  exact dsa_totalSize_ge_eight_of_noCanonicalLang B (hB.trans noCanonicalDSA₂_language)

/-- **Lemma `lem:no-canonical`**: Minimal DSAs for a regular language need not be unique up to
isomorphism. -/
public theorem minimal_dsa_not_unique :
    noCanonicalDSA₁.IsMinimal ∧ noCanonicalDSA₂.IsMinimal ∧
    noCanonicalDSA₁.language = noCanonicalDSA₂.language ∧
    ¬ Nonempty (noCanonicalDSA₁.Isomorphic noCanonicalDSA₂) := by
  refine ⟨noCanonicalDSA₁_isMinimal, noCanonicalDSA₂_isMinimal,
    noCanonicalDSA₁_language.trans noCanonicalDSA₂_language.symm, ?_⟩
  rintro ⟨iso⟩
  obtain ⟨e, hinit, _, htr⟩ := iso.exists_equiv
  have h1 : (⟨0, [false, true], 1⟩ : Transition Bool (Fin 3)) ∈ noCanonicalDSA₁.transitions :=
    Finset.mem_insert_self _ _
  have h2 := (htr 0 [false, true] 1).1 h1
  change (⟨e 0, [false, true], e 1⟩ : Transition Bool (Fin 3)) ∈ noCanonicalDSA₂.transitions at h2
  have he0 : e 0 = 0 := hinit
  rw [he0] at h2
  simp only [noCanonicalDSA₂, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq] at h2
  rcases h2 with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> cases h

/-! ### Proposition `prop:dsa-derivable-from-tracking-dfa`: Derivability from Tracking DFA -/

/-- The set of DSA states `{ dsa q | q ∈ Q }` inside `TrackingState A`. -/
public def dsaStatesSet {α : Type u} {Q : Type v} (A : DSA α Q) : Set (DSA.TrackingState A) :=
  Set.range DSA.TrackingState.dsa

/-- Helper: in a well-formed DSA `A`, reading ANY nonempty proper prefix `u ∈ outProperPrefixes q`
from `dsa q` in `A.trackingDFA` ends at `pref q u`. -/
private theorem trackingDFA_evalFrom_eq_pref {α : Type u} {Q : Type v}
    {A : DSA α Q} (hwf : A.IsWellFormed) {q : Q} :
    ∀ (u : List α) (hu : u ∈ A.outProperPrefixes q) (hune : u ≠ []),
      A.trackingDFA.evalFrom (.dsa q) u = .pref q u hu hune := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    intro hu hune
    obtain ⟨u', a, hua⟩ : ∃ u' a, u = u' ++ [a] :=
      ⟨u.dropLast, u.getLast hune, (List.dropLast_append_getLast hune).symm⟩
    subst hua
    have hno_out : ∀ l ∈ A.out q, ¬ (l <:+ u' ++ [a]) := fun l hl =>
      hwf.not_isSuffix_of_mem_outProperPrefixes hl hu
    have hlong : IsLongestSuffixIn (A.outProperPrefixes q) (u' ++ [a]) (u' ++ [a]) :=
      ⟨hu, List.suffix_refl _, fun _ _ hl => hl.length_le⟩
    rw [DFA.evalFrom_append_singleton]
    by_cases hu' : u' = []
    · subst hu'
      rw [DFA.evalFrom_nil]
      have hstep := DSA.trackingDFA_step_of_no_out_ne_nil (A := A) (s := .dsa q) (a := a)
        (by simpa only [DSA.TrackingState.state_dsa, DSA.TrackingState.word_dsa] using hno_out)
        (by simpa only [DSA.TrackingState.state_dsa, DSA.TrackingState.word_dsa] using hlong)
        hune
      simpa only [DSA.TrackingState.state_dsa] using hstep
    · have hu'mem : u' ∈ A.outProperPrefixes q := by
        rcases DSA.mem_outProperPrefixes_iff.1 hu with hnil | ⟨v, hv, hpref, hnev⟩
        · exact False.elim (hune hnil)
        · have hu'p : u' <+: u' ++ [a] := ⟨[a], rfl⟩
          refine DSA.mem_outProperPrefixes_iff.2 (Or.inr ⟨v, hv, hu'p.trans hpref, fun heq => ?_⟩)
          have h1 := hpref.length_le
          rw [← heq] at h1; simp at h1
      have hu'lt : u'.length < n := by rw [← hlen]; simp
      rw [ih u'.length hu'lt u' rfl hu'mem hu']
      have hstep := DSA.trackingDFA_step_of_no_out_ne_nil (A := A)
        (s := .pref q u' hu'mem hu') (a := a)
        (by simpa only [DSA.TrackingState.state_pref, DSA.TrackingState.word_pref] using hno_out)
        (by simpa only [DSA.TrackingState.state_pref, DSA.TrackingState.word_pref] using hlong)
        hune
      simpa only [DSA.TrackingState.state_pref] using hstep

/-- Helper: in a well-formed DSA `A`, every nonempty proper prefix `β ∈ outProperPrefixes q` is a
simple word from `dsa q` to `pref q β` modulo `dsaStatesSet A`. -/
private theorem trackingDFA_evalFrom_properPrefix {α : Type u} {Q : Type v}
    {A : DSA α Q} (hwf : A.IsWellFormed) {q : Q} {β : List α}
    (hβ : β ∈ A.outProperPrefixes q) (hβne : β ≠ []) :
    IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q) (.pref q β hβ hβne) β := by
  have htake_mem : ∀ k, k ≤ β.length → β.take k ∈ A.outProperPrefixes q := by
    intro k hk
    rcases DSA.mem_outProperPrefixes_iff.1 hβ with rfl | ⟨v, hv, hpref, hne⟩
    · exact False.elim (hβne rfl)
    · refine DSA.mem_outProperPrefixes_iff.2
        (Or.inr ⟨v, hv, (List.take_prefix k β).trans hpref, fun heq => ?_⟩)
      have h1 := (List.take_prefix k β).length_le
      have h2 : β.length < v.length :=
        Nat.lt_of_le_of_ne hpref.length_le
          (fun h => hne (eq_of_isPrefix_of_length_eq hpref (List.prefix_refl v) h))
      rw [heq] at h1; omega
  have htake_ne : ∀ k, 0 < k → k ≤ β.length → β.take k ≠ [] := by
    intro k hk0 hkle hnil
    have := congrArg List.length hnil
    rw [List.length_take_of_le hkle, List.length_nil] at this; omega
  refine ⟨hβne, trackingDFA_evalFrom_eq_pref hwf β hβ hβne, ?_, ?_⟩
  · intro i hi hlt hmem
    rw [trackingDFA_evalFrom_eq_pref hwf (β.take i) (htake_mem i hlt.le)
      (htake_ne i hi hlt.le)] at hmem
    obtain ⟨r, hr⟩ := hmem
    cases hr
  · intro i j hij hj heq
    by_cases hi0 : i = 0
    · subst hi0
      rw [List.take_zero, DFA.evalFrom_nil,
        trackingDFA_evalFrom_eq_pref hwf (β.take j) (htake_mem j hj) (htake_ne j hij hj)] at heq
      cases heq
    · rw [trackingDFA_evalFrom_eq_pref hwf (β.take i) (htake_mem i (le_trans hij.le hj))
          (htake_ne i (by omega) (le_trans hij.le hj)),
        trackingDFA_evalFrom_eq_pref hwf (β.take j) (htake_mem j hj)
          (htake_ne j (by omega) hj)] at heq
      have hweq := congrArg DSA.TrackingState.word heq
      rw [DSA.TrackingState.word_pref, DSA.TrackingState.word_pref] at hweq
      have := congrArg List.length hweq
      rw [List.length_take_of_le (le_trans hij.le hj), List.length_take_of_le hj] at this
      omega

/-- Helper: in a well-formed DSA `A`, every transition `(q, u, q') ∈ A.transitions` yields a simple
word `u ∈ SP(dsa q ⇝ dsa q', dsaStatesSet A)` in `A.trackingDFA`. -/
private theorem trackingDFA_transition_isSimpleWord {α : Type u} {Q : Type v}
    {A : DSA α Q} (hwf : A.IsWellFormed) {t : Transition α Q} (ht : t ∈ A.transitions) :
    IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa t.src) (.dsa t.dst) t.label := by
  have hne : t.label ≠ [] := A.nonempty_label t ht
  obtain ⟨u', a, hua⟩ : ∃ u' a, t.label = u' ++ [a] :=
    ⟨t.label.dropLast, t.label.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  by_cases hu' : u' = []
  · subst hu'
    rw [List.nil_append] at hua
    rw [hua]
    have ht' : (⟨t.src, [a], t.dst⟩ : Transition α Q) ∈ A.transitions := by
      convert ht using 1; exact Transition.ext rfl hua.symm rfl
    have hlong : IsLongestSuffixIn (A.out t.src) [a] [a] :=
      ⟨DSA.mem_out.2 ⟨t.dst, ht'⟩, List.suffix_refl _, fun _ _ hl => hl.length_le⟩
    have hstep : A.trackingDFA.step (.dsa t.src) a = .dsa t.dst :=
      DSA.trackingDFA_step_of_mem_out (s := .dsa t.src) (a := a)
        (by simpa only [DSA.TrackingState.state_dsa, DSA.TrackingState.word_dsa,
          List.nil_append] using hlong)
        (by simpa only [DSA.TrackingState.state_dsa] using ht')
    simpa [hstep] using isSimpleWord_singleton A.trackingDFA (dsaStatesSet A) (.dsa t.src) a
  · have hu'mem : u' ∈ A.outProperPrefixes t.src := by
      refine DSA.mem_outProperPrefixes_iff.2 (Or.inr ⟨t.label, DSA.mem_out.2 ⟨t.dst, ht⟩,
        ⟨[a], hua.symm⟩, ?_⟩)
      intro heq; rw [heq] at hua
      have := congrArg List.length hua; simp at this
    have hsimp := trackingDFA_evalFrom_properPrefix hwf hu'mem hu'
    have hlong : IsLongestSuffixIn (A.out t.src) t.label (u' ++ [a]) :=
      ⟨DSA.mem_out.2 ⟨t.dst, ht⟩, hua ▸ List.suffix_refl _,
        fun _ _ hl => by rw [hua]; exact hl.length_le⟩
    have hstep : A.trackingDFA.step (.pref t.src u' hu'mem hu') a = .dsa t.dst :=
      DSA.trackingDFA_step_of_mem_out (s := .pref t.src u' hu'mem hu') (a := a)
        (by simpa only [DSA.TrackingState.state_pref, DSA.TrackingState.word_pref] using hlong)
        (by simpa only [DSA.TrackingState.state_pref] using ht)
    refine ⟨hne, by rw [hua, DFA.evalFrom_append_singleton, hsimp.eval_eq, hstep], ?_, ?_⟩
    · intro i hi hlt
      rw [hua, List.length_append, List.length_singleton] at hlt
      rw [hua, List.take_append_of_le_length (by omega)]
      by_cases heq : i = u'.length
      · subst heq; rw [List.take_length, hsimp.eval_eq]
        rintro ⟨r, hr⟩; cases hr
      · exact hsimp.inter_not_mem i hi (by omega)
    · intro i j hij hj heq
      rw [hua, List.length_append, List.length_singleton] at hj ⊢
      by_cases hj' : j ≤ u'.length
      · rw [hua, List.take_append_of_le_length (le_trans hij.le hj'),
          List.take_append_of_le_length hj'] at heq
        have ⟨hi0, hjlen⟩ := hsimp.no_cycle i j hij hj' heq
        subst hi0; subst hjlen
        rw [List.take_zero, DFA.evalFrom_nil, List.take_length, hsimp.eval_eq] at heq
        cases heq
      · have hjeq : j = u'.length + 1 := by omega
        subst hjeq
        have htakej : t.label.take (u'.length + 1) = t.label :=
          List.take_of_length_le (by rw [hua]; simp)
        rw [htakej, hua, DFA.evalFrom_append_singleton, hsimp.eval_eq, hstep,
          List.take_append_of_le_length (by omega)] at heq
        by_cases hi0 : i = 0
        · exact ⟨hi0, rfl⟩
        · exfalso
          by_cases hiu : i = u'.length
          · subst hiu; rw [List.take_length, hsimp.eval_eq] at heq; cases heq
          · exact hsimp.inter_not_mem i (by omega) (by omega) ⟨t.dst, heq.symm⟩

private theorem isDSA_eq_false_of_not_mem_dsaStatesSet {α : Type u} {Q : Type v}
    {A : DSA α Q} {s : DSA.TrackingState A} (hs : s ∉ dsaStatesSet A) : s.isDSA = false := by
  cases s with
  | dsa r => exact False.elim (hs ⟨r, rfl⟩)
  | pref q β hβ hne => exact DSA.TrackingState.isDSA_pref q β hβ hne
  | copy q => exact DSA.TrackingState.isDSA_copy q

/-- Helper: every simple word `w` in `A.trackingDFA` from `dsa q` ending at a non-DSA state `s`
stays strictly outside `dsaStatesSet A` on all nonempty prefixes, so
`trackingDFA_hasNoMovePrefix_of_stays_nonDSA` applies directly. -/
private theorem trackingDFA_simpleWord_nonDSA_spec {α : Type u} {Q : Type v}
    {A : DSA α Q} {q : Q} {s : DSA.TrackingState A} (hs : s ∉ dsaStatesSet A)
    {w : List α} (hw : IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q) s w) :
    A.HasNoMovePrefix q w ∧ s.state = q ∧
      IsLongestSuffixIn (A.outProperPrefixes q) s.word w := by
  have hstay : ∀ p, p <+: w → p ≠ [] → (A.trackingDFA.evalFrom (.dsa q) p).isDSA = false := by
    intro p hp hpne
    refine isDSA_eq_false_of_not_mem_dsaStatesSet fun ⟨q', hpeq⟩ => ?_
    have hpe : w.take p.length = p := by obtain ⟨r, rfl⟩ := hp; simp
    by_cases hplen : p.length = w.length
    · have hpw : p = w := eq_of_isPrefix_of_length_eq hp (List.prefix_refl w) hplen
      subst hpw
      exact hs ⟨q', hpeq.trans hw.eval_eq⟩
    · have hlt : p.length < w.length := Nat.lt_of_le_of_ne hp.length_le hplen
      exact hw.inter_not_mem p.length (List.length_pos_iff.2 hpne) hlt ⟨q', hpe.symm ▸ hpeq⟩
  have := DSA.trackingDFA_hasNoMovePrefix_of_stays_nonDSA hstay
  rwa [hw.eval_eq] at this

/-- Helper: every simple word `w` in `A.trackingDFA` from `dsa q` ending at `dsa q'` yields a move
`A.IsMove ⟨q, u, q'⟩ w` for some `u ∈ A.out q`. -/
private theorem trackingDFA_simpleWord_dsa_exists_move {α : Type u} {Q : Type v}
    {A : DSA α Q} {q q' : Q} {w : List α}
    (hw : IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q) (.dsa q') w) :
    ∃ u, A.IsMove ⟨q, u, q'⟩ w := by
  refine DSA.trackingDFA_exists_move_of_first_dsa hw.ne_nil hw.eval_eq ?_
  intro p hp hpne hpneW
  refine isDSA_eq_false_of_not_mem_dsaStatesSet fun ⟨r, hpeq⟩ => ?_
  have hpe : w.take p.length = p := by obtain ⟨s, rfl⟩ := hp; simp
  have hlt : p.length < w.length :=
    Nat.lt_of_le_of_ne hp.length_le
      (fun h => hpneW (eq_of_isPrefix_of_length_eq hp (List.prefix_refl w) h))
  exact hw.inter_not_mem p.length (List.length_pos_iff.2 hpne) hlt ⟨r, hpe.symm ▸ hpeq⟩

/-- **Step 1 of Proposition `prop:dsa-derivable-from-tracking-dfa`**: For any well-formed DSA `A`,
the set `S = { dsa q | q ∈ Q }` is a suffix-tracking set of `A.trackingDFA`. -/
public theorem trackingDFA_dsaStates_isSuffixTrackingSet {α : Type u} {Q : Type v}
    {A : DSA α Q} (hwf : A.IsWellFormed) :
    IsSuffixTrackingSet A.trackingDFA (dsaStatesSet A) where
  start_mem := ⟨A.init, (DSA.trackingDFA_start A).symm⟩
  accept_sub := by
    intro s hs
    obtain ⟨q, _, rfl⟩ := DSA.mem_trackingDFA_accept.1 hs
    exact ⟨q, rfl⟩
  suffix_compatible := by
    classical
    rw [allTransitionsSuffixCompatible_iff]
    intro s a
    rw [isSuffixCompatibleTrans_iff]
    by_cases hs : s ∈ dsaStatesSet A
    · exact Or.inl hs
    · by_cases ht : A.trackingDFA.step s a ∈ dsaStatesSet A
      · exact Or.inr (Or.inl ht)
      · right; right
        intro p hp σ hσ
        obtain ⟨q, rfl⟩ := hp
        have hσ' : IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q) s σ :=
          mem_simpleWords.1 hσ
        set t := A.trackingDFA.step s a
        have hstay_ext : ∀ pre, pre <+: σ ++ [a] → pre ≠ [] →
            (A.trackingDFA.evalFrom (.dsa q) pre).isDSA = false := by
          intro pre hpre hpne
          refine isDSA_eq_false_of_not_mem_dsaStatesSet fun ⟨r, hreq⟩ => ?_
          by_cases hlen : pre.length = (σ ++ [a]).length
          · have hpeq : pre = σ ++ [a] :=
              eq_of_isPrefix_of_length_eq hpre (List.prefix_refl _) hlen
            subst hpeq
            rw [DFA.evalFrom_append_singleton, hσ'.eval_eq] at hreq
            exact ht ⟨r, hreq⟩
          · have hlt : pre.length < σ.length + 1 := by
              have := Nat.lt_of_le_of_ne hpre.length_le hlen
              simpa using this
            have hle : pre.length ≤ σ.length := by omega
            have hpreσ : pre <+: σ := isPrefix_of_isPrefix_of_length_le hpre ⟨[a], rfl⟩ hle
            by_cases hpeq : pre.length = σ.length
            · have heq := eq_of_isPrefix_of_length_eq hpreσ (List.prefix_refl σ) hpeq
              subst heq
              exact hs ⟨r, hreq.trans hσ'.eval_eq⟩
            · have htake : σ.take pre.length = pre := by obtain ⟨u, rfl⟩ := hpreσ; simp
              exact hσ'.inter_not_mem pre.length (List.length_pos_iff.2 hpne)
                (Nat.lt_of_le_of_ne hle hpeq) ⟨r, htake.symm ▸ hreq⟩
        have hspec_ext := DSA.trackingDFA_hasNoMovePrefix_of_stays_nonDSA hstay_ext
        rw [DFA.evalFrom_append_singleton, hσ'.eval_eq] at hspec_ext
        obtain ⟨hnomove_ext, htstate, htlong⟩ := hspec_ext
        have ht_def : A.trackingDFA.step s a = t := rfl
        rw [ht_def] at htstate htlong
        let cand : Finset (List α) :=
          ((List.range ((σ ++ [a]).length + 1)).map fun k => (σ ++ [a]).drop k).toFinset.filter
            fun γ => γ ∈ simpleWordsFrom A.trackingDFA (dsaStatesSet A) (.dsa q)
        have ha_mem : [a] ∈ cand := by
          refine Finset.mem_filter.2 ⟨?_, mem_simpleWordsFrom.2
            ⟨_, isSimpleWord_singleton A.trackingDFA (dsaStatesSet A) (.dsa q) a⟩⟩
          rw [List.mem_toFinset, List.mem_map]
          refine ⟨σ.length, List.mem_range.2 (by simp; omega), ?_⟩
          simp
        obtain ⟨γ, hγcand, hγmax⟩ := cand.exists_max_image List.length ⟨[a], ha_mem⟩
        obtain ⟨hγdrop, hγsimp⟩ := Finset.mem_filter.1 hγcand
        have hγsuf : γ <:+ σ ++ [a] := by
          rw [List.mem_toFinset, List.mem_map] at hγdrop
          obtain ⟨k, _, rfl⟩ := hγdrop
          exact List.drop_suffix k (σ ++ [a])
        have hγ_longest :
            IsLongestSuffixIn (simpleWordsFrom A.trackingDFA (dsaStatesSet A) (.dsa q))
              γ (σ ++ [a]) := by
          refine ⟨hγsimp, hγsuf, fun δ hδ hδs => ?_⟩
          obtain ⟨pre, hpre⟩ := hδs
          have hδcand : δ ∈ cand := by
            refine Finset.mem_filter.2 ⟨?_, hδ⟩
            rw [List.mem_toFinset, List.mem_map]
            refine ⟨pre.length, List.mem_range.2 ?_, ?_⟩
            · have := congrArg List.length hpre; rw [List.length_append] at this; omega
            · rw [← hpre]; simp
          exact hγmax δ hδcand
        obtain ⟨s', hs'⟩ := mem_simpleWordsFrom.1 hγsimp
        have hs'_not_S : s' ∉ dsaStatesSet A := by
          rintro ⟨r, rfl⟩
          obtain ⟨u, hmv⟩ := trackingDFA_simpleWord_dsa_exists_move hs'
          exact (DSA.hasNoMovePrefix_iff.1 hnomove_ext) (σ ++ [a]) (List.prefix_refl _) u
            hmv.longest.mem (hmv.longest.isSuffix.trans hγsuf)
        obtain ⟨_, hs'state, hs'long⟩ := trackingDFA_simpleWord_nonDSA_spec hs'_not_S hs'
        have hs'_eq_t : s' = t := by
          cases ht_case : t with
          | dsa r => exact False.elim (ht ⟨r, ht_case.symm⟩)
          | copy q' =>
            have hq' : q' = q := by
              rw [ht_case, DSA.TrackingState.state_copy] at htstate; exact htstate
            rw [hq'] at ht_case ⊢
            have hs'word : s'.word = [] := by
              rw [ht_case, DSA.TrackingState.word_copy] at htlong
              have hle := htlong.le_length s'.word hs'long.mem (hs'long.isSuffix.trans hγsuf)
              exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
            cases hs'_case : s' with
            | dsa r => exact False.elim (hs'_not_S ⟨r, hs'_case.symm⟩)
            | copy r =>
              have hr : r = q := by
                rw [hs'_case, DSA.TrackingState.state_copy] at hs'state; exact hs'state
              rw [hr]
            | pref r β hβ hβne =>
              rw [hs'_case, DSA.TrackingState.word_pref] at hs'word
              exact False.elim (hβne hs'word)
          | pref q' β hβ hβne =>
            have hq' : q' = q := by
              rw [ht_case, DSA.TrackingState.state_pref] at htstate; exact htstate
            subst hq'
            rw [ht_case, DSA.TrackingState.word_pref] at htlong
            have hβsimp : IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q')
                (.pref q' β hβ hβne) β :=
              trackingDFA_evalFrom_properPrefix hwf hβ hβne
            have hβleγ : β.length ≤ γ.length :=
              hγ_longest.le_length β (mem_simpleWordsFrom.2 ⟨_, hβsimp⟩) htlong.isSuffix
            have hβγ : β <:+ γ := isSuffix_of_isSuffix_of_length_le htlong.isSuffix hγsuf hβleγ
            have hle1 : β.length ≤ s'.word.length := hs'long.le_length β hβ hβγ
            have hle2 : s'.word.length ≤ β.length :=
              htlong.le_length s'.word hs'long.mem (hs'long.isSuffix.trans hγsuf)
            have hweq : s'.word = β :=
              eq_of_isSuffix_of_length_eq (hs'long.isSuffix.trans hγsuf) htlong.isSuffix
                (Nat.le_antisymm hle2 hle1)
            cases hs'_case : s' with
            | dsa r => exact False.elim (hs'_not_S ⟨r, hs'_case.symm⟩)
            | copy r =>
              rw [hs'_case, DSA.TrackingState.word_copy] at hweq
              exact False.elim (hβne hweq.symm)
            | pref r β' hβ' hβ'ne =>
              have hr : r = q' := by
                rw [hs'_case, DSA.TrackingState.state_pref] at hs'state; exact hs'state
              have hβeq : β' = β := by
                rw [hs'_case, DSA.TrackingState.word_pref] at hweq; exact hweq
              subst hr; subst hβeq; rfl
        exact ⟨γ, mem_simpleWords.2 (hs'_eq_t ▸ hs'), hγ_longest⟩
  well_formed := by
    rw [isWellFormedSet_iff]
    intro p hp r hr s hs u hu v hv huv
    obtain ⟨q, rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hr
    obtain ⟨u', hmv⟩ := trackingDFA_simpleWord_dsa_exists_move (mem_simpleWords.1 hu)
    obtain ⟨hnomove, _, _⟩ := trackingDFA_simpleWord_nonDSA_spec hs (mem_simpleWords.1 hv)
    exact (DSA.hasNoMovePrefix_iff.1 hnomove) v (List.prefix_refl v) u' hmv.longest.mem
      (hmv.longest.isSuffix.trans huv)

/-- **Proposition `prop:dsa-derivable-from-tracking-dfa`**: Every well-formed DSA with no useless
transitions is derived from its tracking DFA `A.trackingDFA` using the set of DSA states
`dsaStatesSet A`. -/
public theorem wellFormed_noUseless_isDerivedFrom_trackingDFA {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] {A : DSA α Q}
    (hwf : A.IsWellFormed) (hno : A.HasNoUselessTransitions) :
    IsDerivedFrom A.trackingDFA (dsaStatesSet A) A := by
  have hst := trackingDFA_dsaStates_isSuffixTrackingSet hwf
  rw [isDerivedFrom_iff]
  refine ⟨hst, ⟨?_⟩⟩
  let e : Q ≃ dsaStatesSet A :=
    { toFun := fun q => ⟨.dsa q, q, rfl⟩
      invFun := fun s => s.2.choose
      left_inv := fun q => by
        have h : DSA.TrackingState.dsa (⟨.dsa q, q, rfl⟩ : dsaStatesSet A).2.choose = .dsa q :=
          (⟨.dsa q, q, rfl⟩ : dsaStatesSet A).2.choose_spec
        exact DSA.TrackingState.dsa.inj h
      right_inv := fun s => Subtype.ext s.2.choose_spec }
  let A_ind := inducedDSA A.trackingDFA (dsaStatesSet A) hst.start_mem hst.accept_sub
  have hbig_mem : ∀ t : Transition α (dsaStatesSet A),
      t ∈ A_ind.removeAllUselessBiggerSuffix.transitions ↔
        (⟨e.symm t.src, t.label, e.symm t.dst⟩ : Transition α Q) ∈ A.transitions := by
    intro ⟨p, w, r⟩
    obtain ⟨q, hq⟩ : ∃ q, p = e q := ⟨e.symm p, (e.apply_symm_apply p).symm⟩
    obtain ⟨q', hq'⟩ : ∃ q', r = e q' := ⟨e.symm r, (e.apply_symm_apply r).symm⟩
    subst hq; subst hq'
    simp only [Equiv.symm_apply_apply, DSA.mem_removeAllUselessBiggerSuffix_transitions]
    constructor
    · rintro ⟨hsimp_mem, hnotu⟩
      have hsimp : IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q) (.dsa q') w :=
        (mem_inducedDSA_transitions _ _ _ _).1 hsimp_mem
      obtain ⟨u, hmv⟩ := trackingDFA_simpleWord_dsa_exists_move hsimp
      by_cases huw : u = w
      · rw [← huw]; exact hmv.mem_transitions
      · exfalso
        refine hnotu (DSA.isUselessBiggerSuffixTrans_iff.2
          ⟨(mem_inducedDSA_transitions _ _ _ _).2 hsimp,
          ⟨e q, u, e q'⟩,
          (mem_inducedDSA_transitions _ _ _ _).2
            (trackingDFA_transition_isSimpleWord hwf hmv.mem_transitions),
          rfl, rfl, huw, hmv.longest.isSuffix, ?_⟩)
        intro t'' ht'' hsrc'' h1 h2
        have ht''simp := (mem_inducedDSA_transitions _ _ _ _).1 ht''
        obtain ⟨q'', hq''⟩ : ∃ q'', t''.dst = e q'' :=
          ⟨e.symm t''.dst, (e.apply_symm_apply _).symm⟩
        rw [hsrc'', hq''] at ht''simp
        change IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q) (.dsa q'') t''.label at ht''simp
        obtain ⟨v, hmv''⟩ := trackingDFA_simpleWord_dsa_exists_move ht''simp
        have hle1 : u.length ≤ v.length := hmv''.longest.le_length u hmv.longest.mem h1
        have hle2 : v.length ≤ u.length :=
          hmv.longest.le_length v hmv''.longest.mem (hmv''.longest.isSuffix.trans h2)
        have hvu : v = u :=
          eq_of_isSuffix_of_length_eq hmv''.longest.isSuffix h1 (Nat.le_antisymm hle2 hle1)
        have hqeq : q'' = q' :=
          A.deterministic ⟨q, v, q''⟩ hmv''.mem_transitions ⟨q, u, q'⟩ hmv.mem_transitions rfl hvu
        rw [hq'', hqeq]
    · intro htA
      have hsimp : IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q) (.dsa q') w :=
        trackingDFA_transition_isSimpleWord hwf htA
      refine ⟨(mem_inducedDSA_transitions _ _ _ _).2 hsimp, ?_⟩
      intro hu_ind
      obtain ⟨t_max, htmax, htsrc, htdst, htne, htsuf, htmax_len⟩ :=
        (DSA.isUselessBiggerSuffixTrans_iff_longest_proper_suffix
          ((mem_inducedDSA_transitions _ _ _ _).2 hsimp)).1 hu_ind
      have htmax_simp := (mem_inducedDSA_transitions _ _ _ _).1 htmax
      rw [htsrc, htdst] at htmax_simp
      change IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q) (.dsa q') t_max.label
        at htmax_simp
      obtain ⟨v, hmv_v⟩ := trackingDFA_simpleWord_dsa_exists_move htmax_simp
      have hv_ne_w : v ≠ w := fun heq => by
        have h1 := hmv_v.longest.isSuffix.length_le
        have h2 : t_max.label.length < w.length :=
          Nat.lt_of_le_of_ne htsuf.length_le
            (fun h => htne (eq_of_isSuffix_of_length_eq htsuf (List.suffix_refl w) h))
        dsimp only at h1; rw [heq] at h1; omega
      refine (DSA.hasNoUselessTransitions_iff.1 hno).1 ⟨q, w, q'⟩
        (DSA.isUselessBiggerSuffixTrans_iff.2 ⟨htA, ⟨q, v, q'⟩, hmv_v.mem_transitions, rfl, rfl,
          hv_ne_w, hmv_v.longest.isSuffix.trans htsuf, ?_⟩)
      intro s hs hssrc h1 h2
      by_cases hsw : s.label = w
      · exact A.deterministic s hs ⟨q, w, q'⟩ htA hssrc hsw
      · have hs_ind :
            (⟨e q, s.label, e s.dst⟩ : Transition α (dsaStatesSet A)) ∈ A_ind.transitions :=
          (mem_inducedDSA_transitions _ _ _ _).2 (by
            dsimp only at hssrc ⊢
            change IsSimpleWord A.trackingDFA (dsaStatesSet A) (.dsa q) (.dsa s.dst) s.label
            rw [← hssrc]
            exact trackingDFA_transition_isSimpleWord hwf hs)
        have hle_max : s.label.length ≤ t_max.label.length :=
          htmax_len ⟨e q, s.label, e s.dst⟩ hs_ind rfl hsw h2
        have hs_suf_max : s.label <:+ t_max.label :=
          isSuffix_of_isSuffix_of_length_le h2 htsuf hle_max
        have hle_v : s.label.length ≤ v.length :=
          hmv_v.longest.le_length s.label (DSA.mem_out.2 ⟨s.dst, hssrc ▸ hs⟩) hs_suf_max
        have hsv : s.label = v :=
          eq_of_isSuffix_of_length_eq hs_suf_max hmv_v.longest.isSuffix
            (Nat.le_antisymm hle_v h1.length_le)
        exact A.deterministic s hs ⟨q, v, q'⟩ hmv_v.mem_transitions hssrc hsv
  let B := A_ind.removeAllUselessBiggerSuffix
  have hB_init : e A.init = B.init := by
    dsimp only [B]
    rw [DSA.removeAllUselessBiggerSuffix_init, inducedDSA_init]
    exact Subtype.ext (DSA.trackingDFA_start A).symm
  have hB_acc : ∀ q : Q, q ∈ A.accept ↔ e q ∈ B.accept := by
    intro q
    dsimp only [B]
    rw [DSA.removeAllUselessBiggerSuffix_accept, mem_inducedDSA_accept, DSA.mem_trackingDFA_accept]
    constructor
    · intro hq; exact ⟨q, hq, rfl⟩
    · rintro ⟨q', hq', heq⟩
      exact DSA.TrackingState.dsa.inj heq ▸ hq'
  have hB_no : B.HasNoUselessTransitions := by
    rw [DSA.hasNoUselessTransitions_iff]
    refine ⟨DSA.removeAllUselessBiggerSuffix_no_useless A_ind, ?_⟩
    intro t ht
    obtain ⟨ht_mem, hself, hna, hnosuf⟩ := DSA.isUselessSelfLoop_iff.1 ht
    have htA : (⟨e.symm t.src, t.label, e.symm t.dst⟩ : Transition α Q) ∈ A.transitions :=
      (hbig_mem t).1 ht_mem
    refine (DSA.hasNoUselessTransitions_iff.1 hno).2 ⟨e.symm t.src, t.label, e.symm t.dst⟩
      (DSA.isUselessSelfLoop_iff.2 ⟨htA, congrArg e.symm hself, ?_, ?_⟩)
    · intro hacc
      exact hna (by simpa [e.apply_symm_apply] using (hB_acc (e.symm t.src)).1 hacc)
    · intro v hv hvne s hsne hst
      have hv' : v ∈ B.out t.src := by
        obtain ⟨d, hd⟩ := DSA.mem_out.1 hv
        refine DSA.mem_out.2 ⟨e d, (hbig_mem ⟨t.src, v, e d⟩).2 ?_⟩
        simpa using hd
      exact hnosuf v hv' hvne s hsne hst
  have hderived_eq : derivedDSA A.trackingDFA (dsaStatesSet A) hst = B := by
    rw [derivedDSA_eq]
    exact DSA.removeAllUselessTransitions_eq_of_eq_after_biggerSuffix rfl hB_no
  rw [hderived_eq]
  refine ⟨⟨e, hB_init, hB_acc, fun q u q' => ?_⟩⟩
  rw [hbig_mem ⟨e q, u, e q'⟩]
  simp only [Equiv.symm_apply_apply]

/-- Corollary of Proposition `prop:dsa-derivable-from-tracking-dfa`: every minimal DSA is derived
from its tracking DFA. -/
public theorem minimal_isDerivedFrom_trackingDFA {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] {A : DSA α Q} (hmin : A.IsMinimal) :
    IsDerivedFrom A.trackingDFA (dsaStatesSet A) A :=
  wellFormed_noUseless_isDerivedFrom_trackingDFA hmin.isWellFormed hmin.hasNoUselessTransitions

end Papers.arxiv_2505_09353
