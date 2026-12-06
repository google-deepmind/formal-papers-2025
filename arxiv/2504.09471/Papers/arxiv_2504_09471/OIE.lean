module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyuan. Li, Yanlei. Gong, Lei. Yu, Yue.
   Cao, Bo. Yin, "Optional Intervals Event and Two n-ary Finitary Operations: An Algebraic
   Framework for Unifying Parallel-Serial Execution and Axiomatizing Simultaneity from an
   Epistemological Perspective", arXiv:2504.09471 (v8), https://arxiv.org/abs/2504.09471.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Image
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.NormNum

/-!
# Optional Intervals Events, Bound 2-Tuples, and Finite OIE Sets

This module formalizes the Optional Intervals Event (`OIE`) 4-tuple `(C, F, I, A)`, the bound
2-tuple helper function and its permutation invariance, the consistency relationship between the
detailed schedule `F` and overall interval set `I`, atomic and composite `OIE` classifications,
the void `OIE` instance `oieVoid`, and the interval-set extraction for finite `OIE` collections.

## Main declarations

- `OIE`: 4-tuple `(components, details, intervals, atoms)` with extensional equality `OIE.ext`.
- `bound2tuple`, `bound2tuple_perm`, `bound2tuple_permMatrix`: minimum-start and maximum-end
  summary 2-tuple of a nonempty tuple of 2-tuples and its permutation invariance.
- `HasIntervalConsistency`, `IsWellFormedOIE`: consistency of `intervals` with `bound2tuple`
  applied to `details` (vacuously `∅` when `details = ∅`).
- `IsAtomOIE`, `IsCombOIE`, `oieVoid`: atomic, composite, and void `OIE` characterizations.
- `intervalSets`, `intervalSetsImage`: extraction of third components from a finite `OIE` family.

## Source correspondence

- `sections/3oie/3_1_1def.tex` (arXiv:2504.09471v8): `def:oie`, three-doctors submission example.
- `sections/3oie/3_1_2prop.tex` (arXiv:2504.09471v8): `def:Ops.boundarytwoT`, `prop:oie.2and3`,
  `defi:OPs.oie.Equal`.
- `sections/3oie/3_1_3atomAndComb.tex` (arXiv:2504.09471v8): `def:OIE.AtomOIE`,
  `def:OIE.CombOIE`, `prop:oie.atomOie`, `prop:oie.combOie`.
- `sections/3oie/3_2oieSet.tex` (arXiv:2504.09471v8): `def:oie.oieS.int2tupleSS`.
- `sections/3oie/3_3oieVoid.tex` (arXiv:2504.09471v8): `def:pdie.void`.
-/

public section

namespace Papers.arxiv_2504_09471

universe u v

/-- An Optional Intervals Event (`OIE`) with timestamp domain `T` and atomic-event label type
`A`, represented as the 4-tuple `(components, details, intervals, atoms)`. -/
inductive OIE (T : Type u) (A : Type v) : Type (max u v)
  | mk (components : List (OIE T A))
      (details : Set (List (T × T)))
      (intervals : Set (T × T))
      (atoms : Set A)

namespace OIE

variable {T : Type u} {A : Type v}

/-- First element `C`: tuple of component `OIE` instances. -/
@[expose] def components : OIE T A → List (OIE T A)
  | mk c _ _ _ => c

/-- Second element `F`: set of feasible interval-tuple combinations of the components. -/
@[expose] def details : OIE T A → Set (List (T × T))
  | mk _ f _ _ => f

/-- Third element `I`: set of overall execution interval 2-tuples. -/
@[expose] def intervals : OIE T A → Set (T × T)
  | mk _ _ i _ => i

/-- Fourth element `A`: set of underlying atomic `Event*` labels. -/
@[expose] def atoms : OIE T A → Set A
  | mk _ _ _ a => a

@[simp] lemma components_mk (c : List (OIE T A)) (f : Set (List (T × T)))
    (i : Set (T × T)) (a : Set A) : (mk c f i a).components = c := by rfl

@[simp] lemma details_mk (c : List (OIE T A)) (f : Set (List (T × T)))
    (i : Set (T × T)) (a : Set A) : (mk c f i a).details = f := by rfl

@[simp] lemma intervals_mk (c : List (OIE T A)) (f : Set (List (T × T)))
    (i : Set (T × T)) (a : Set A) : (mk c f i a).intervals = i := by rfl

@[simp] lemma atoms_mk (c : List (OIE T A)) (f : Set (List (T × T)))
    (i : Set (T × T)) (a : Set A) : (mk c f i a).atoms = a := by rfl

/-- Componentwise equality characterization for `OIE` instances. -/
@[ext]
theorem ext {o₁ o₂ : OIE T A}
    (hc : o₁.components = o₂.components)
    (hf : o₁.details = o₂.details)
    (hi : o₁.intervals = o₂.intervals)
    (ha : o₁.atoms = o₂.atoms) : o₁ = o₂ := by
  cases o₁
  cases o₂
  simp only [components_mk, details_mk, intervals_mk, atoms_mk] at hc hf hi ha
  subst hc hf hi ha
  rfl

/-- The unique void `OIE` instance `([], ∅, ∅, ∅)`. -/
@[expose] def oieVoid : OIE T A := mk [] ∅ ∅ ∅

/-- Definitional unfolding of `OIE.oieVoid`. -/
lemma oieVoid_def : (oieVoid : OIE T A) = mk [] ∅ ∅ ∅ := by rfl

@[simp] lemma oieVoid_components : (oieVoid : OIE T A).components = [] := by rfl
@[simp] lemma oieVoid_details : (oieVoid : OIE T A).details = ∅ := by rfl
@[simp] lemma oieVoid_intervals : (oieVoid : OIE T A).intervals = ∅ := by rfl
@[simp] lemma oieVoid_atoms : (oieVoid : OIE T A).atoms = ∅ := by rfl

/-- Predicate identifying the void `OIE` instance. -/
def IsVoid (o : OIE T A) : Prop :=
  o.components = [] ∧ o.details = ∅ ∧ o.intervals = ∅ ∧ o.atoms = ∅

/-- An `OIE` satisfies `IsVoid` if and only if it equals `oieVoid`. -/
@[simp]
theorem isVoid_iff (o : OIE T A) : o.IsVoid ↔ o = oieVoid := by
  constructor
  · rintro ⟨hc, hf, hi, ha⟩
    exact ext hc hf hi ha
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩

end OIE

section BoundTwoTuple

variable {T : Type u} [LinearOrder T]

/-- Minimum of the first coordinates of a nonempty list of 2-tuples. -/
def listMinFirst : (l : List (T × T)) → l ≠ [] → T
  | [p], _ => p.1
  | p :: q :: rest, _ => min p.1 (listMinFirst (q :: rest) (List.cons_ne_nil _ _))

/-- Maximum of the second coordinates of a nonempty list of 2-tuples. -/
def listMaxSecond : (l : List (T × T)) → l ≠ [] → T
  | [p], _ => p.2
  | p :: q :: rest, _ => max p.2 (listMaxSecond (q :: rest) (List.cons_ne_nil _ _))

@[simp] lemma listMinFirst_singleton (p : T × T) :
    listMinFirst [p] (List.cons_ne_nil p []) = p.1 := by rfl

@[simp] lemma listMaxSecond_singleton (p : T × T) :
    listMaxSecond [p] (List.cons_ne_nil p []) = p.2 := by rfl

/-- `listMinFirst l hl` is at most the first coordinate of every element of `l`. -/
theorem listMinFirst_le_of_mem :
    ∀ (l : List (T × T)) (hl : l ≠ []) {p : T × T}, p ∈ l → listMinFirst l hl ≤ p.1
  | [a], _, p, hp => by
    simp only [List.mem_singleton] at hp
    subst hp
    exact le_rfl
  | a :: b :: rest, _, p, hp => by
    simp only [listMinFirst]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans
        (listMinFirst_le_of_mem (b :: rest) (List.cons_ne_nil _ _) hp')

/-- There exists an element in `l` whose first coordinate attains `listMinFirst l hl`. -/
theorem exists_mem_fst_eq_listMinFirst :
    ∀ (l : List (T × T)) (hl : l ≠ []), ∃ p ∈ l, p.1 = listMinFirst l hl
  | [a], _ => ⟨a, List.mem_singleton_self a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_fst_eq_listMinFirst (b :: rest) (List.cons_ne_nil _ _)
    rcases le_total a.1 (listMinFirst (b :: rest) (List.cons_ne_nil _ _)) with hle | hle
    · exact ⟨a, List.mem_cons_self, by simp [listMinFirst, hle]⟩
    · exact ⟨q, List.mem_cons_of_mem a hq_mem, by simp [listMinFirst, hle, hq_eq]⟩

/-- `listMaxSecond l hl` is at least the second coordinate of every element of `l`. -/
theorem le_listMaxSecond_of_mem :
    ∀ (l : List (T × T)) (hl : l ≠ []) {p : T × T}, p ∈ l → p.2 ≤ listMaxSecond l hl
  | [a], _, p, hp => by
    simp only [List.mem_singleton] at hp
    subst hp
    exact le_rfl
  | a :: b :: rest, _, p, hp => by
    simp only [listMaxSecond]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact le_max_left _ _
    · exact (le_listMaxSecond_of_mem (b :: rest) (List.cons_ne_nil _ _) hp').trans
        (le_max_right _ _)

/-- There exists an element in `l` whose second coordinate attains `listMaxSecond l hl`. -/
theorem exists_mem_snd_eq_listMaxSecond :
    ∀ (l : List (T × T)) (hl : l ≠ []), ∃ p ∈ l, p.2 = listMaxSecond l hl
  | [a], _ => ⟨a, List.mem_singleton_self a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_snd_eq_listMaxSecond (b :: rest) (List.cons_ne_nil _ _)
    rcases le_total a.2 (listMaxSecond (b :: rest) (List.cons_ne_nil _ _)) with hle | hle
    · exact ⟨q, List.mem_cons_of_mem a hq_mem, by simp [listMaxSecond, hle, hq_eq]⟩
    · exact ⟨a, List.mem_cons_self, by simp [listMaxSecond, hle]⟩

/-- Any two nonempty lists of 2-tuples having the same element membership share the same
`listMinFirst`. -/
theorem listMinFirst_eq_of_mem_iff {l₁ l₂ : List (T × T)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂) : listMinFirst l₁ h₁ = listMinFirst l₂ h₂ := by
  obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := exists_mem_fst_eq_listMinFirst l₁ h₁
  obtain ⟨p₂, hp₂_mem, hp₂_eq⟩ := exists_mem_fst_eq_listMinFirst l₂ h₂
  have hle₁ : listMinFirst l₂ h₂ ≤ listMinFirst l₁ h₁ :=
    hp₁_eq ▸ listMinFirst_le_of_mem l₂ h₂ ((hmem p₁).mp hp₁_mem)
  have hle₂ : listMinFirst l₁ h₁ ≤ listMinFirst l₂ h₂ :=
    hp₂_eq ▸ listMinFirst_le_of_mem l₁ h₁ ((hmem p₂).mpr hp₂_mem)
  exact le_antisymm hle₂ hle₁

/-- Any two nonempty lists of 2-tuples having the same element membership share the same
`listMaxSecond`. -/
theorem listMaxSecond_eq_of_mem_iff {l₁ l₂ : List (T × T)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂) : listMaxSecond l₁ h₁ = listMaxSecond l₂ h₂ := by
  obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := exists_mem_snd_eq_listMaxSecond l₁ h₁
  obtain ⟨p₂, hp₂_mem, hp₂_eq⟩ := exists_mem_snd_eq_listMaxSecond l₂ h₂
  have hle₁ : listMaxSecond l₁ h₁ ≤ listMaxSecond l₂ h₂ :=
    hp₁_eq ▸ le_listMaxSecond_of_mem l₂ h₂ ((hmem p₁).mp hp₁_mem)
  have hle₂ : listMaxSecond l₂ h₂ ≤ listMaxSecond l₁ h₁ :=
    hp₂_eq ▸ le_listMaxSecond_of_mem l₁ h₁ ((hmem p₂).mpr hp₂_mem)
  exact le_antisymm hle₁ hle₂

/-- The bound 2-tuple `(L, R)` of a finite nonempty tuple of 2-tuples. -/
@[expose] def bound2tuple (l : List (T × T)) (hl : l ≠ []) : T × T :=
  (listMinFirst l hl, listMaxSecond l hl)

/-- Definitional unfolding of `bound2tuple`. -/
lemma bound2tuple_def (l : List (T × T)) (hl : l ≠ []) :
    bound2tuple l hl = (listMinFirst l hl, listMaxSecond l hl) := by rfl

@[simp] lemma bound2tuple_singleton (p : T × T) :
    bound2tuple [p] (List.cons_ne_nil p []) = p := by
  ext <;> simp [bound2tuple_def]

/-- If every 2-tuple `(x, y)` in `l` satisfies `x < y`, then `bound2tuple l hl` satisfies
`(bound2tuple l hl).1 < (bound2tuple l hl).2`. -/
theorem bound2tuple_fst_lt_snd {l : List (T × T)} (hl : l ≠ [])
    (hvalid : ∀ p ∈ l, p.1 < p.2) : (bound2tuple l hl).1 < (bound2tuple l hl).2 := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hl
  have h1 : listMinFirst l hl ≤ p.1 := listMinFirst_le_of_mem l hl hp
  have h2 : p.1 < p.2 := hvalid p hp
  have h3 : p.2 ≤ listMaxSecond l hl := le_listMaxSecond_of_mem l hl hp
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

/-- Permutation invariance of `bound2tuple` under `List.Perm`. -/
theorem bound2tuple_perm {l₁ l₂ : List (T × T)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hperm : l₁.Perm l₂) : bound2tuple l₁ h₁ = bound2tuple l₂ h₂ := by
  ext
  · exact listMinFirst_eq_of_mem_iff h₁ h₂ (fun p ↦ hperm.mem_iff)
  · exact listMaxSecond_eq_of_mem_iff h₁ h₂ (fun p ↦ hperm.mem_iff)

/-- Permutation invariance of `bound2tuple` under coordinate permutations `Equiv.Perm (Fin n)`. -/
theorem bound2tuple_equivPerm {n : ℕ} (hn : 0 < n) (l₁ l₂ : List (T × T))
    (hl₁ : l₁.length = n) (hl₂ : l₂.length = n) (σ : Equiv.Perm (Fin n))
    (heq : ∀ i : Fin n, l₂[i.1]'(hl₂ ▸ i.2) = l₁[(σ i).1]'(hl₁ ▸ (σ i).2)) :
    bound2tuple l₁ (List.ne_nil_of_length_pos (hl₁ ▸ hn)) =
      bound2tuple l₂ (List.ne_nil_of_length_pos (hl₂ ▸ hn)) := by
  have h₁ := List.ne_nil_of_length_pos (hl₁ ▸ hn)
  have h₂ := List.ne_nil_of_length_pos (hl₂ ▸ hn)
  have hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂ := fun p ↦ by
    constructor
    · intro hp
      rw [List.mem_iff_getElem] at hp ⊢
      obtain ⟨k, hk, rfl⟩ := hp
      let i : Fin n := σ.symm ⟨k, hl₁ ▸ hk⟩
      refine ⟨i.1, hl₂ ▸ i.2, ?_⟩
      rw [heq i]
      simp [i]
    · intro hp
      rw [List.mem_iff_getElem] at hp ⊢
      obtain ⟨k, hk, rfl⟩ := hp
      let i : Fin n := ⟨k, hl₂ ▸ hk⟩
      refine ⟨(σ i).1, hl₁ ▸ (σ i).2, ?_⟩
      exact (heq i).symm
  ext
  · exact listMinFirst_eq_of_mem_iff h₁ h₂ hmem
  · exact listMaxSecond_eq_of_mem_iff h₁ h₂ hmem

/-- Matrix-action permutation invariance of `bound2tuple` via `Equiv.Perm.permMatrix` acting on
the first and second coordinate vectors over `ℝ`. -/
theorem bound2tuple_permMatrix {n : ℕ} (hn : 0 < n) (l₁ l₂ : List (ℝ × ℝ))
    (hl₁ : l₁.length = n) (hl₂ : l₂.length = n) (σ : Equiv.Perm (Fin n))
    (h1 : Matrix.vecMul (fun i : Fin n ↦ (l₁[i.1]'(hl₁ ▸ i.2)).1) (σ.permMatrix ℝ) =
      fun i : Fin n ↦ (l₂[i.1]'(hl₂ ▸ i.2)).1)
    (h2 : Matrix.vecMul (fun i : Fin n ↦ (l₁[i.1]'(hl₁ ▸ i.2)).2) (σ.permMatrix ℝ) =
      fun i : Fin n ↦ (l₂[i.1]'(hl₂ ▸ i.2)).2) :
    bound2tuple l₁ (List.ne_nil_of_length_pos (hl₁ ▸ hn)) =
      bound2tuple l₂ (List.ne_nil_of_length_pos (hl₂ ▸ hn)) := by
  apply bound2tuple_equivPerm hn l₁ l₂ hl₁ hl₂ σ.symm
  intro i
  have hf := congrFun h1 i
  have hs := congrFun h2 i
  rw [Matrix.vecMul_permMatrix] at hf hs
  exact Prod.ext hf.symm hs.symm

end BoundTwoTuple

section IntervalConsistency

variable {T : Type u} {A : Type v} [LinearOrder T]

/-- Consistency condition linking an `OIE`'s second component `details` (`F`) and third component
`intervals` (`I`): `I` is the set of `bound2tuple` values of elements in `F`. -/
@[expose] def HasIntervalConsistency (o : OIE T A) : Prop :=
  o.intervals = { p | ∃ l ∈ o.details, ∃ hl : l ≠ [], bound2tuple l hl = p }

/-- Definitional unfolding of `HasIntervalConsistency`. -/
lemma hasIntervalConsistency_def (o : OIE T A) :
    HasIntervalConsistency o ↔
      o.intervals = { p | ∃ l ∈ o.details, ∃ hl : l ≠ [], bound2tuple l hl = p } := by rfl

/-- If `o` has consistent intervals and `o.details = ∅`, then `o.intervals = ∅`. -/
theorem intervals_eq_empty_of_details_eq_empty {o : OIE T A}
    (hc : HasIntervalConsistency o) (hf : o.details = ∅) : o.intervals = ∅ := by
  rw [hc, hf]
  ext p
  simp

/-- If `o` has consistent intervals and `o.details ≠ ∅`, then `o.intervals` equals the image of
`bound2tuple` over `o.details`. -/
theorem intervals_eq_image_bound2tuple {o : OIE T A}
    (hc : HasIntervalConsistency o) (_hf : o.details.Nonempty) :
    o.intervals = { p | ∃ l ∈ o.details, ∃ hl : l ≠ [], bound2tuple l hl = p } :=
  hc

/-- Well-formedness of an `OIE`: interval consistency, strictness `ts < te`, and matching tuple
lengths across `details` and `components`. -/
@[expose] def IsWellFormedOIE (o : OIE T A) : Prop :=
  HasIntervalConsistency o ∧
    (∀ l ∈ o.details, l ≠ [] ∧ ∀ p ∈ l, p.1 < p.2) ∧
    (o.components = [] → ∀ l ∈ o.details, l.length = 1) ∧
    (o.components ≠ [] → ∀ l ∈ o.details, l.length = o.components.length)

/-- Every well-formed `OIE` has strictly ordered intervals `(x, y)` (`x < y`). -/
theorem isWellFormedOIE_valid_intervals {o : OIE T A} (hw : IsWellFormedOIE o) :
    ∀ p ∈ o.intervals, p.1 < p.2 := by
  intro p hp
  rw [hw.1] at hp
  obtain ⟨l, hl_mem, hl_ne, rfl⟩ := hp
  exact bound2tuple_fst_lt_snd hl_ne (hw.2.1 l hl_mem).2

/-- `oieVoid` has consistent intervals. -/
theorem oieVoid_consistent : HasIntervalConsistency (OIE.oieVoid : OIE T A) := by
  ext p
  simp

/-- `oieVoid` is well-formed. -/
theorem oieVoid_wellFormed : IsWellFormedOIE (OIE.oieVoid : OIE T A) := by
  refine ⟨oieVoid_consistent, ?_, ?_, ?_⟩ <;> simp

end IntervalConsistency

section ClassificationAndSets

variable {T : Type u} {A : Type v}

/-- Predicate for an atomic `OIE` instance (`AtomOIE`), matching `prop:oie.atomOie`:
`dim(C) = 0`, every tuple in `F` has length `1`, and `|A| = 1`. -/
@[expose] def IsAtomOIE (o : OIE T A) : Prop :=
  o.components = [] ∧ (∀ l ∈ o.details, l.length = 1) ∧ o.atoms.encard = 1

/-- Definitional unfolding of `IsAtomOIE`. -/
lemma isAtomOIE_iff (o : OIE T A) :
    IsAtomOIE o ↔ o.components = [] ∧ (∀ l ∈ o.details, l.length = 1) ∧ o.atoms.encard = 1 :=
  by rfl

/-- Property of `AtomOIE`: `C` has length `0` and every element of `F` has length `1`. -/
theorem isAtomOIE_lengths {o : OIE T A} (ha : IsAtomOIE o) :
    o.components.length = 0 ∧ ∀ l ∈ o.details, l.length = 1 :=
  ⟨List.length_eq_zero_iff.mpr ha.1, ha.2.1⟩

/-- `OIE.oieVoid` is not an atomic `OIE` since its atom set is empty (`encard = 0 ≠ 1`). -/
theorem not_isAtomOIE_oieVoid : ¬ IsAtomOIE (OIE.oieVoid : OIE T A) := by
  intro h
  have h1 : (∅ : Set A).encard = 1 := h.2.2
  simp at h1

/-- Predicate for a composite `OIE` instance (`CombOIE`), matching `prop:oie.combOie`:
`0 < dim(C)`, every tuple in `F` has length `> 1` equal to `dim(C)`, and `|A| ≥ dim(C)`. -/
@[expose] def IsCombOIE (o : OIE T A) : Prop :=
  0 < o.components.length ∧
    (∀ l ∈ o.details, 1 < l.length ∧ l.length = o.components.length) ∧
    (o.components.length : ℕ∞) ≤ o.atoms.encard

/-- Definitional unfolding of `IsCombOIE`. -/
lemma isCombOIE_iff (o : OIE T A) :
    IsCombOIE o ↔
      0 < o.components.length ∧
        (∀ l ∈ o.details, 1 < l.length ∧ l.length = o.components.length) ∧
        (o.components.length : ℕ∞) ≤ o.atoms.encard :=
  by rfl

/-- Extract the indexed family of interval sets `I` from an `n`-tuple of `OIE` instances. -/
@[expose] def intervalSets {n : ℕ} (oies : Fin n → OIE T A) : Fin n → Set (T × T) :=
  fun i ↦ (oies i).intervals

/-- Definitional unfolding of `intervalSets`. -/
lemma intervalSets_def {n : ℕ} (oies : Fin n → OIE T A) :
    intervalSets oies = fun i ↦ (oies i).intervals := by rfl

@[simp] lemma intervalSets_apply {n : ℕ} (oies : Fin n → OIE T A) (i : Fin n) :
    intervalSets oies i = (oies i).intervals := by rfl

/-- Set of `I`-components of an arbitrary set of `OIE` instances (`∅` when the set is `∅`). -/
def intervalSetsImage (S : Set (OIE T A)) : Set (Set (T × T)) :=
  OIE.intervals '' S

@[simp] lemma intervalSetsImage_empty :
    intervalSetsImage (∅ : Set (OIE T A)) = ∅ :=
  Set.image_empty _

end ClassificationAndSets

section ThreeDoctorsExample

/-- Atomic `OIE` for doctor A (`{ (0, 1), (21, 22) }`). -/
@[expose] def oieDrA : OIE ℝ String :=
  OIE.mk [] {[(0, 1)], [(21, 22)]} {(0, 1), (21, 22)} {"Dr_A"}

/-- Atomic `OIE` for doctor B (`{ (0, 1), (13, 14), (20, 22) }`). -/
@[expose] def oieDrB : OIE ℝ String :=
  OIE.mk [] {[(0, 1)], [(13, 14)], [(20, 22)]} {(0, 1), (13, 14), (20, 22)} {"Dr_B"}

/-- Atomic `OIE` for doctor C (`{ (0, 1), (19, 22) }`). -/
@[expose] def oieDrC : OIE ℝ String :=
  OIE.mk [] {[(0, 1)], [(19, 22)]} {(0, 1), (19, 22)} {"Dr_C"}

/-- Restricted atomic `OIE` for doctor A (`{ (21, 22) }`). -/
@[expose] def oieDrATheta : OIE ℝ String :=
  OIE.mk [] {[(21, 22)]} {(21, 22)} {"Dr_A"}

/-- Composite `OIE` combining doctor B and doctor A. -/
@[expose] def oieDrBAndDrA : OIE ℝ String :=
  OIE.mk [oieDrB, oieDrA]
    {[(0, 1), (0, 1)], [(0, 1), (21, 22)], [(13, 14), (0, 1)],
     [(13, 14), (21, 22)], [(20, 22), (0, 1)], [(20, 22), (21, 22)]}
    {(0, 1), (0, 22), (0, 14), (13, 22), (20, 22)}
    {"Dr_B", "Dr_A"}

/-- Composite `OIE` combining doctor A and doctor B. -/
@[expose] def oieDrAAndDrB : OIE ℝ String :=
  OIE.mk [oieDrA, oieDrB]
    {[(0, 1), (0, 1)], [(0, 1), (13, 14)], [(0, 1), (20, 22)],
     [(21, 22), (0, 1)], [(21, 22), (13, 14)], [(21, 22), (20, 22)]}
    {(0, 1), (0, 22), (0, 14), (13, 22), (20, 22)}
    {"Dr_A", "Dr_B"}

private lemma bound2tuple_pair (a b : ℝ × ℝ) :
    bound2tuple [a, b] (List.cons_ne_nil a [b]) = (min a.1 b.1, max a.2 b.2) := rfl

lemma oieDrA_isAtom : IsAtomOIE oieDrA := by
  refine ⟨rfl, ?_, Set.encard_singleton _⟩
  rintro l (rfl | rfl) <;> rfl

lemma oieDrB_isAtom : IsAtomOIE oieDrB := by
  refine ⟨rfl, ?_, Set.encard_singleton _⟩
  rintro l (rfl | rfl | rfl) <;> rfl

lemma oieDrC_isAtom : IsAtomOIE oieDrC := by
  refine ⟨rfl, ?_, Set.encard_singleton _⟩
  rintro l (rfl | rfl) <;> rfl

lemma oieDrA_consistent : HasIntervalConsistency oieDrA := by
  ext p
  simp only [oieDrA, OIE.intervals_mk, OIE.details_mk, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨[(0, 1)], Or.inl rfl, List.cons_ne_nil _ _, bound2tuple_singleton _⟩
    · exact ⟨[(21, 22)], Or.inr rfl, List.cons_ne_nil _ _, bound2tuple_singleton _⟩
  · rintro ⟨l, (rfl | rfl), hl, rfl⟩
    · left; exact bound2tuple_singleton _
    · right; exact bound2tuple_singleton _

lemma oieDrBAndDrA_isComb : IsCombOIE oieDrBAndDrA := by
  simp only [IsCombOIE, oieDrBAndDrA, OIE.components_mk, List.length_cons, List.length_nil,
    OIE.details_mk, OIE.atoms_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by norm_num, ?_, ?_⟩
  · rintro l (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · rw [Set.encard_pair (by decide : ("Dr_B" : String) ≠ "Dr_A")]; norm_num

lemma oieDrBAndDrA_consistent : HasIntervalConsistency oieDrBAndDrA := by
  ext p
  simp only [oieDrBAndDrA, OIE.intervals_mk, OIE.details_mk, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨[(0, 1), (0, 1)], Or.inl rfl, List.cons_ne_nil _ _,
        by norm_num [bound2tuple_pair]⟩
    · exact ⟨[(0, 1), (21, 22)], Or.inr (Or.inl rfl), List.cons_ne_nil _ _,
        by norm_num [bound2tuple_pair]⟩
    · exact ⟨[(13, 14), (0, 1)], Or.inr (Or.inr (Or.inl rfl)), List.cons_ne_nil _ _,
        by norm_num [bound2tuple_pair]⟩
    · exact ⟨[(13, 14), (21, 22)], Or.inr (Or.inr (Or.inr (Or.inl rfl))), List.cons_ne_nil _ _,
        by norm_num [bound2tuple_pair]⟩
    · exact ⟨[(20, 22), (21, 22)], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        List.cons_ne_nil _ _, by norm_num [bound2tuple_pair]⟩
  · rintro ⟨l, hl_mem, hl, rfl⟩
    rcases hl_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · left; norm_num [bound2tuple_pair]
    · right; left; norm_num [bound2tuple_pair]
    · right; right; left; norm_num [bound2tuple_pair]
    · right; right; right; left; norm_num [bound2tuple_pair]
    · right; left; norm_num [bound2tuple_pair]
    · right; right; right; right; norm_num [bound2tuple_pair]

lemma oieDrAAndDrB_consistent : HasIntervalConsistency oieDrAAndDrB := by
  ext p
  simp only [oieDrAAndDrB, OIE.intervals_mk, OIE.details_mk, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨[(0, 1), (0, 1)], Or.inl rfl, List.cons_ne_nil _ _,
        by norm_num [bound2tuple_pair]⟩
    · exact ⟨[(0, 1), (20, 22)], Or.inr (Or.inr (Or.inl rfl)), List.cons_ne_nil _ _,
        by norm_num [bound2tuple_pair]⟩
    · exact ⟨[(0, 1), (13, 14)], Or.inr (Or.inl rfl), List.cons_ne_nil _ _,
        by norm_num [bound2tuple_pair]⟩
    · exact ⟨[(21, 22), (13, 14)], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        List.cons_ne_nil _ _, by norm_num [bound2tuple_pair]⟩
    · exact ⟨[(21, 22), (20, 22)], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        List.cons_ne_nil _ _, by norm_num [bound2tuple_pair]⟩
  · rintro ⟨l, hl_mem, hl, rfl⟩
    rcases hl_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · left; norm_num [bound2tuple_pair]
    · right; right; left; norm_num [bound2tuple_pair]
    · right; left; norm_num [bound2tuple_pair]
    · right; left; norm_num [bound2tuple_pair]
    · right; right; right; left; norm_num [bound2tuple_pair]
    · right; right; right; right; norm_num [bound2tuple_pair]

end ThreeDoctorsExample

end Papers.arxiv_2504_09471
