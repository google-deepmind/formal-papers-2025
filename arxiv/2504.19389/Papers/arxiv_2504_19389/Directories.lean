module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Lynch, Markus Lohmayer, "Directories:
   A Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems
   Theory", arXiv:2504.19389, https://arxiv.org/abs/2504.19389v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19389.FreePolyMonad
public import PaperLib.CategoryTheory.HigherToposAlgebra.IdempotentMonad

import Mathlib.Data.Fintype.Sigma

/-!
# Directories as Tries, Non-Empty Records, and the Directory Polynomial Monad

Formalization of Section 2.2 (`Dtry₁`), Section 2.3 (`NonEmptyRecord`, `Dtry`, Proposition 933),
and Appendix A Theorem 2125 of Owen Lynch and
Markus Lohmayer, *"Directories: A Convenient and Well-Behaved Formalism for Hierarchical
Organization in Categorical Systems Theory"* (`arXiv:2504.19389v2`, `directories.tex` lines
573–714, 810–1037, and 2123–2158).

## Main declarations

* Section 2.2 (`Dtry₁` and empty-subdirectory ambiguity): `Dtry1`, `Dtry1.leaf`, `Dtry1.node`,
  `Dtry1.lookupPath`, `Dtry1.leafValue`, `Dtry1.lookupLeafValue`, `dtry1Monad`, `dtry1PolyMon`,
  `dtry1_not_characterized_by_leaf_paths`.
* Section 2.3 (`NERecord`): `neRecordPFunctor`, `NonEmptyRecord`, `isShapelyType_neRecordPFunctor`,
  `NonEmptyRecord.toRecord`, `NonEmptyRecord.coerce`, `NonEmptyRecord.singleton`,
  `NonEmptyRecord.insert`, `NonEmptyRecord.lookup`, `Record.filterSome`, `filterNothings`.
* Appendix A Theorem 2125: `maybeMonad`,
  `neRecordMaybeHalfDistributiveLaw`, `neRecordMaybeDistributiveLaw`,
  `neRecordPointedOptionDistributiveLaw`, `neRecordMaybeDistrib_pure`,
  `neRecordMaybeDistrib_join`.
* Section 2.3 Definition 910 & Proposition 933 (`Dtry` is a polynomial monad): `DtryNE`, `Dtry`,
  `dtryFunctor`, `dtryMonad`, `dtryMonad_η_app_apply`, `dtryMonad_μ_app_apply`, `dtryContainer`,
  `isShapelyType_dtryContainer`, `dtryFunctorIsoContainer`, `isPolynomialFunctor_dtry`,
  `isPolynomialMonad_dtry`, `dtryPolyMon`, `dtryMonad_nonvacuity_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Limits

universe u v

/-! ### Section 2.2: `Dtry₁` as the Free Monad on `Record` -/

/-- First trie model `Dtry₁ Sym α := FreeTree (recordPFunctor Sym) α`, matching Haskell
`data Dtry₁ a = Leaf a | Node (Record (Dtry₁ a))` and
$\mathrm{Dtry}_1 \cong \mathfrak{m}_{\mathrm{Record}}$. -/
abbrev Dtry1 (Sym : Type u) (α : Type u) : Type u :=
  FreeTree (recordPFunctor Sym) α

/-- Leaf constructor `Leaf : α → Dtry₁ Sym α`. -/
@[expose] def Dtry1.leaf {Sym : Type u} {α : Type u} (x : α) : Dtry1 Sym α :=
  FreeTree.pure x

/-- Internal node constructor `Node : Record Sym (Dtry₁ Sym α) → Dtry₁ Sym α`. -/
@[expose]
def Dtry1.node {Sym : Type u} {α : Type u} (r : Record Sym (Dtry1 Sym α)) : Dtry1 Sym α :=
  FreeTree.join r

/-- Free monad structure on `Dtry₁ Sym`, isomorphic to $\mathfrak{m}_{\mathrm{Record}}$. -/
abbrev dtry1Monad (Sym : Type u) : Monad (Type u) :=
  freeEndofunctorMonad (freeTreeAdjunction (recordPFunctor Sym))

/-- `Dtry₁ Sym` packaged as a polynomial monad in `PolyMon.{u}`. -/
abbrev dtry1PolyMon (Sym : Type u) : PolyMon.{u} :=
  freePFunctorMonad (recordPFunctor Sym)

/-- Sub-directory lookup `lookupPath : Path Sym → Dtry₁ Sym α → Option (Dtry₁ Sym α)`
(`directories.tex` lines 604–630). -/
@[expose] def Dtry1.lookupPath {Sym : Type u} {α : Type u} [DecidableEq Sym] :
    Path Sym → Dtry1 Sym α → Option (Dtry1 Sym α)
  | [], d => some d
  | _ :: _, FreeTree.pure _ => none
  | n :: ns, FreeTree.node U f =>
    if hn : n ∈ U then Dtry1.lookupPath ns (f ⟨n, hn⟩) else none

@[simp] theorem Dtry1.lookupPath_nil {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (d : Dtry1 Sym α) : Dtry1.lookupPath [] d = some d := rfl

@[simp] theorem Dtry1.lookupPath_cons_leaf {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (n : Sym) (ns : Path Sym) (x : α) :
    Dtry1.lookupPath (n :: ns) (.leaf x) = none := rfl

@[simp] theorem Dtry1.lookupPath_cons_node {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (n : Sym) (ns : Path Sym) (r : Record Sym (Dtry1 Sym α)) :
    Dtry1.lookupPath (n :: ns) (.node r) =
      (r.lookup n).bind (Dtry1.lookupPath ns) := by
  rcases r with ⟨U, f⟩
  change (if hn : n ∈ U then Dtry1.lookupPath ns (f ⟨n, hn⟩) else none) =
    (if hn : n ∈ U then some (f ⟨n, hn⟩) else none).bind (Dtry1.lookupPath ns)
  split_ifs <;> rfl

/-- Value stored directly at the root if the `Dtry₁` is a `Leaf`, or `none` for a `Node`. -/
@[expose] def Dtry1.leafValue {Sym : Type u} {α : Type u} : Dtry1 Sym α → Option α
  | FreeTree.pure x => some x
  | FreeTree.node _ _ => none

/-- Complete-path leaf lookup `Path Sym → Dtry₁ Sym α → Option α`. -/
@[expose] def Dtry1.lookupLeafValue {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (p : Path Sym) (d : Dtry1 Sym α) : Option α :=
  (Dtry1.lookupPath p d).bind Dtry1.leafValue

/-- Empty-subdirectory ambiguity (`directories.tex` lines 810–828): when `Sym` has at least two
distinct symbols and `α` is nonempty, `Dtry₁ Sym α` is not characterized by its complete-path leaf
values because empty subdirectories (`Node Record.empty`) are invisible at leaves. -/
theorem dtry1_not_characterized_by_leaf_paths {Sym : Type u} {α : Type u}
    [DecidableEq Sym] [Nontrivial Sym] [Nonempty α] :
    ∃ d₁ d₂ : Dtry1 Sym α, d₁ ≠ d₂ ∧
      ∀ p : Path Sym, Dtry1.lookupLeafValue p d₁ = Dtry1.lookupLeafValue p d₂ := by
  obtain ⟨z, xSym, hzx⟩ := exists_pair_ne Sym
  obtain ⟨v⟩ := ‹Nonempty α›
  let leafV : Dtry1 Sym α := Dtry1.leaf v
  let emptySub : Dtry1 Sym α := Dtry1.node (Record.empty : Record Sym (Dtry1 Sym α))
  let d₁ : Dtry1 Sym α := Dtry1.node (Record.singleton z leafV)
  let d₂ : Dtry1 Sym α :=
    Dtry1.node ((Record.singleton z leafV).insert xSym emptySub)
  refine ⟨d₁, d₂, ?_, ?_⟩
  · intro h
    have hkeys : ({z} : Finset Sym) = Insert.insert xSym ({z} : Finset Sym) := by
      change FreeTree.node _ _ = FreeTree.node _ _ at h
      injection h
    have hx_mem : xSym ∈ ({z} : Finset Sym) := by
      rw [hkeys]
      exact Finset.mem_insert_self xSym _
    exact hzx.symm (Finset.mem_singleton.mp hx_mem)
  · intro p
    cases p with
    | nil => rfl
    | cons s ps =>
      dsimp [Dtry1.lookupLeafValue, d₁, d₂]
      rw [Dtry1.lookupPath_cons_node, Dtry1.lookupPath_cons_node]
      by_cases hsx : s = xSym
      · subst hsx
        rw [Record.lookup_singleton_ne hzx.symm, Record.lookup_insert_eq]
        cases ps with
        | nil => rfl
        | cons t ts => simp [emptySub, Dtry1.lookupPath_cons_node]
      · rw [Record.lookup_insert_ne hsx]

/-! ### Section 2.3: Non-Empty Records (`NERecord`) -/

/-- Polynomial container $\mathrm{NERecord} := \sum_{\emptyset \neq U \Subset \mathrm{Sym}} y^U$
(`directories.tex` line 906). -/
@[expose, reducible] def neRecordPFunctor (Sym : Type u) : PFunctor.{u, u} :=
  ⟨{ U : Finset Sym // U.Nonempty }, fun U ↦ { s : Sym // s ∈ U.1 }⟩

/-- Non-empty record over `Sym` with values in `α`, defined as `(neRecordPFunctor Sym).Obj α`. -/
abbrev NonEmptyRecord (Sym : Type u) (α : Type v) : Type (max u v) :=
  (neRecordPFunctor Sym).Obj α

/-- `neRecordPFunctor Sym` is a shapely type (every direction set `{ s : Sym // s ∈ U.1 }` is
finite). -/
theorem isShapelyType_neRecordPFunctor (Sym : Type u) : IsShapelyType (neRecordPFunctor Sym) :=
  fun _ ↦ inferInstance

/-- Underlying finite non-empty key set of `r : NonEmptyRecord Sym α`. -/
@[expose]
def NonEmptyRecord.keys {Sym : Type u} {α : Type v} (r : NonEmptyRecord Sym α) : Finset Sym :=
  r.fst.1

theorem NonEmptyRecord.keys_nonempty {Sym : Type u} {α : Type v} (r : NonEmptyRecord Sym α) :
    r.keys.Nonempty :=
  r.fst.2

/-- Forgetful inclusion `toRecord : NonEmptyRecord Sym α → Record Sym α` (`directories.tex`
lines 880–882). -/
@[expose, reducible]
def NonEmptyRecord.toRecord {Sym : Type u} {α : Type v} (r : NonEmptyRecord Sym α) :
    Record Sym α :=
  PFunctor.Obj.mk r.fst.1 r.snd

theorem NonEmptyRecord.toRecord_injective {Sym : Type u} {α : Type v} :
    Function.Injective (@NonEmptyRecord.toRecord Sym α) := by
  rintro ⟨⟨U₁, h₁⟩, f₁⟩ ⟨⟨U₂, h₂⟩, f₂⟩ h
  change PFunctor.Obj.mk (P := recordPFunctor Sym) U₁ f₁ =
    PFunctor.Obj.mk (P := recordPFunctor Sym) U₂ f₂ at h
  injection h with hU hf
  subst hU
  have hf' : f₁ = f₂ := eq_of_heq hf
  subst hf'
  rfl

/-- Checked smart constructor `coerce : Record Sym α → Option (NonEmptyRecord Sym α)` returning
`none` if the record is empty and `some` otherwise (`directories.tex` lines 876–878). -/
@[expose] def NonEmptyRecord.coerce {Sym : Type u} {α : Type v} (r : Record Sym α) :
    Option (NonEmptyRecord Sym α) :=
  if h : r.fst.Nonempty then
    some (PFunctor.Obj.mk ⟨r.fst, h⟩ r.snd)
  else
    none

@[simp] theorem NonEmptyRecord.coerce_empty {Sym : Type u} {α : Type v} :
    NonEmptyRecord.coerce (Record.empty : Record Sym α) = none := rfl

@[simp] theorem NonEmptyRecord.coerce_toRecord {Sym : Type u} {α : Type v}
    (r : NonEmptyRecord Sym α) :
    NonEmptyRecord.coerce r.toRecord = some r := by
  rcases r with ⟨⟨U, hU⟩, f⟩
  dsimp [NonEmptyRecord.coerce, NonEmptyRecord.toRecord]
  exact dite_eq_left_of_eq_true (eq_true hU)

theorem NonEmptyRecord.toRecord_of_coerce_eq_some {Sym : Type u} {α : Type v}
    {r : Record Sym α} {nr : NonEmptyRecord Sym α}
    (h : NonEmptyRecord.coerce r = some nr) : nr.toRecord = r := by
  rcases r with ⟨U, f⟩
  dsimp [NonEmptyRecord.coerce] at h
  split_ifs at h with hU
  · cases h; rfl

/-- Singleton `NonEmptyRecord` associating `s` to `x` (`directories.tex` lines 890–892). -/
@[expose] def NonEmptyRecord.singleton {Sym : Type u} {α : Type v} (s : Sym) (x : α) :
    NonEmptyRecord Sym α :=
  PFunctor.Obj.mk ⟨{s}, Finset.singleton_nonempty s⟩ fun _ ↦ x

/-- Insert or overwrite key `s` with value `x` in a `NonEmptyRecord` (`directories.tex`
lines 894–897). -/
@[expose] def NonEmptyRecord.insert {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (s : Sym) (x : α) (r : NonEmptyRecord Sym α) : NonEmptyRecord Sym α :=
  PFunctor.Obj.mk ⟨Insert.insert s r.fst.1, Finset.insert_nonempty s r.fst.1⟩ fun t ↦
    if ht : t.1 = s then x else r.snd ⟨t.1, (Finset.mem_insert.mp t.2).resolve_left ht⟩

/-- Look up key `s` in `r : NonEmptyRecord Sym α`. -/
@[expose] def NonEmptyRecord.lookup {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (r : NonEmptyRecord Sym α) (s : Sym) : Option α :=
  r.toRecord.lookup s

@[simp] theorem NonEmptyRecord.toRecord_singleton {Sym : Type u} {α : Type v} (s : Sym) (x : α) :
    (NonEmptyRecord.singleton s x).toRecord = Record.singleton s x := rfl

@[simp] theorem NonEmptyRecord.toRecord_insert {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (s : Sym) (x : α) (r : NonEmptyRecord Sym α) :
    (r.insert s x).toRecord = r.toRecord.insert s x := rfl

theorem NonEmptyRecord.ext_lookup {Sym : Type u} {α : Type v} [DecidableEq Sym]
    {r₁ r₂ : NonEmptyRecord Sym α} (h : ∀ s, r₁.lookup s = r₂.lookup s) : r₁ = r₂ :=
  NonEmptyRecord.toRecord_injective (Record.ext_lookup h)

/-- Extensionality for `NonEmptyRecord` without `DecidableEq Sym`: equality of key sets and
pointwise equality on keys. -/
theorem NonEmptyRecord.ext_keys {Sym : Type u} {α : Type v}
    {r₁ r₂ : NonEmptyRecord Sym α} (hU : r₁.fst.1 = r₂.fst.1)
    (hf : ∀ (s : Sym) (hs : s ∈ r₁.fst.1), r₁.snd ⟨s, hs⟩ = r₂.snd ⟨s, hU ▸ hs⟩) :
    r₁ = r₂ := by
  rcases r₁ with ⟨⟨U₁, h₁⟩, f₁⟩
  rcases r₂ with ⟨⟨U₂, h₂⟩, f₂⟩
  revert hf
  change U₁ = U₂ at hU
  cases hU
  intro hf
  congr
  funext ⟨s, hs⟩
  exact hf s hs

/-! ### `filterSome`, `filterNothings`, and Appendix A Theorem 2125 -/

lemma mem_filterSomeKeys {Sym : Type u} {α : Type v} (r : Record Sym (Option α))
    {s : Sym}
    (h : s ∈ (r.fst.attach.filter (fun x ↦ (r.snd x).isSome)).map
      (Function.Embedding.subtype (· ∈ r.fst))) :
    ∃ hs : s ∈ r.fst, (r.snd ⟨s, hs⟩).isSome = true := by
  obtain ⟨⟨x, hx⟩, hmem, hval⟩ := Finset.mem_map.mp h
  change x = s at hval
  subst hval
  exact ⟨hx, (Finset.mem_filter.mp hmem).2⟩

/-- Filters `some` entries in `r : Record Sym (Option α)` without requiring `DecidableEq Sym`,
matching Haskell `Map.mapMaybe id`. -/
@[expose]
def Record.filterSome {Sym : Type u} {α : Type v} (r : Record Sym (Option α)) : Record Sym α :=
  let kept := r.fst.attach.filter (fun s ↦ (r.snd s).isSome)
  let U' : Finset Sym := kept.map (Function.Embedding.subtype (· ∈ r.fst))
  PFunctor.Obj.mk U' fun t ↦
    Option.get (r.snd ⟨t.1, (mem_filterSomeKeys r t.2).choose⟩)
      (mem_filterSomeKeys r t.2).choose_spec

theorem Record.mem_filterSome_fst {Sym : Type u} {α : Type v} (r : Record Sym (Option α))
    (s : Sym) :
    s ∈ (Record.filterSome r).fst ↔ ∃ hs : s ∈ r.fst, (r.snd ⟨s, hs⟩).isSome = true := by
  constructor
  · exact mem_filterSomeKeys r
  · rintro ⟨hs, hsome⟩
    exact Finset.mem_map.mpr
      ⟨⟨s, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hsome⟩, rfl⟩

theorem Record.filterSome_snd_eq {Sym : Type u} {α : Type v} (r : Record Sym (Option α))
    (s : Sym) (hs' : s ∈ (Record.filterSome r).fst) (hs : s ∈ r.fst) {val : α}
    (hval : r.snd ⟨s, hs⟩ = some val) :
    (Record.filterSome r).snd ⟨s, hs'⟩ = val :=
  Option.some.inj ((Option.some_get (mem_filterSomeKeys r hs').choose_spec).trans hval)

/-- `filterNothings : NonEmptyRecord Sym (Option α) → Option (NonEmptyRecord Sym α)`
(`directories.tex` lines 950–952): filters out `none` entries and returns `none` if no entries
remain. -/
@[expose] def filterNothings {Sym : Type u} {α : Type v}
    (ds : NonEmptyRecord Sym (Option α)) : Option (NonEmptyRecord Sym α) :=
  NonEmptyRecord.coerce (Record.filterSome ds.toRecord)

theorem filterNothings_eq_none_iff {Sym : Type u} {α : Type v}
    (ds : NonEmptyRecord Sym (Option α)) :
    filterNothings ds = none ↔ ∀ s : { x : Sym // x ∈ ds.fst.1 }, ds.snd s = none := by
  dsimp [filterNothings, NonEmptyRecord.coerce]
  split_ifs with hne
  · simp only [false_iff, not_forall]
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hx_mem, hsome⟩ := (Record.mem_filterSome_fst ds.toRecord x).mp hx
    exact ⟨⟨x, hx_mem⟩, Option.ne_none_iff_isSome.mpr hsome⟩
  · simp only [true_iff]
    intro ⟨x, hx⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    by_contra hnot
    have hsome : (ds.snd ⟨x, hx⟩).isSome = true := Option.ne_none_iff_isSome.mp hnot
    have hmem : x ∈ (Record.filterSome ds.toRecord).fst :=
      (Record.mem_filterSome_fst ds.toRecord x).mpr ⟨hx, hsome⟩
    rw [hne] at hmem
    exact Finset.notMem_empty x hmem

private lemma filterNothings_naturality {Sym : Type u} {X Y : Type u} (f : X → Y)
    (ds : NonEmptyRecord Sym (Option X)) :
    filterNothings ((neRecordPFunctor Sym).map (Option.map f) ds) =
      Option.map ((neRecordPFunctor Sym).map f) (filterNothings ds) := by
  by_cases hall : ∀ s : { x : Sym // x ∈ ds.fst.1 }, ds.snd s = none
  · have h1 : filterNothings ds = none := (filterNothings_eq_none_iff ds).mpr hall
    have h2 : filterNothings ((neRecordPFunctor Sym).map (Option.map f) ds) = none := by
      rw [filterNothings_eq_none_iff]
      intro s
      change Option.map f (ds.snd s) = none
      rw [hall s]; rfl
    rw [h1, h2]; rfl
  · push Not at hall
    obtain ⟨⟨x₀, hx₀⟩, hx₀_ne⟩ := hall
    have hsome₀ : (ds.snd ⟨x₀, hx₀⟩).isSome = true := Option.ne_none_iff_isSome.mp hx₀_ne
    have hne₁ : (Record.filterSome ds.toRecord).fst.Nonempty :=
      ⟨x₀, (Record.mem_filterSome_fst ds.toRecord x₀).mpr ⟨hx₀, hsome₀⟩⟩
    let dsMap : NonEmptyRecord Sym (Option Y) := (neRecordPFunctor Sym).map (Option.map f) ds
    have hne₂ : (Record.filterSome dsMap.toRecord).fst.Nonempty :=
      ⟨x₀, (Record.mem_filterSome_fst dsMap.toRecord x₀).mpr ⟨hx₀, by
        change (Option.map f (ds.snd ⟨x₀, hx₀⟩)).isSome = true
        simp [hsome₀]⟩⟩
    dsimp [filterNothings, NonEmptyRecord.coerce]
    rw [dite_eq_left_of_eq_true (eq_true hne₁), dite_eq_left_of_eq_true (eq_true hne₂)]
    dsimp [Option.map]
    congr 1
    refine NonEmptyRecord.ext_keys ?_ ?_
    · apply Finset.ext
      intro s
      change s ∈ (Record.filterSome dsMap.toRecord).fst ↔
        s ∈ (Record.filterSome ds.toRecord).fst
      rw [Record.mem_filterSome_fst, Record.mem_filterSome_fst]
      constructor
      · rintro ⟨hs, h⟩
        refine ⟨hs, ?_⟩
        change (Option.map f (ds.snd ⟨s, hs⟩)).isSome = true at h
        simpa using h
      · rintro ⟨hs, h⟩
        refine ⟨hs, ?_⟩
        change (Option.map f (ds.snd ⟨s, hs⟩)).isSome = true
        simpa using h
    · intro s hs
      obtain ⟨hs_ds, hsome_s⟩ := (Record.mem_filterSome_fst dsMap.toRecord s).mp hs
      have hsome_orig : (ds.snd ⟨s, hs_ds⟩).isSome = true := by
        change (Option.map f (ds.snd ⟨s, hs_ds⟩)).isSome = true at hsome_s
        simpa using hsome_s
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome_orig
      have hv_map : dsMap.snd ⟨s, hs_ds⟩ = some (f v) := by
        change Option.map f (ds.snd ⟨s, hs_ds⟩) = some (f v)
        rw [hv]; rfl
      have hL := Record.filterSome_snd_eq dsMap.toRecord s hs hs_ds hv_map
      have hs_orig : s ∈ (Record.filterSome ds.toRecord).fst :=
        (Record.mem_filterSome_fst ds.toRecord s).mpr ⟨hs_ds, hsome_orig⟩
      have hR := Record.filterSome_snd_eq ds.toRecord s hs_orig hs_ds hv
      exact hL.trans (congrArg f hR.symm)

private lemma filterNothings_map_some {Sym : Type u} {X : Type u} (r : NonEmptyRecord Sym X) :
    filterNothings ((neRecordPFunctor Sym).map some r) = some r := by
  let rSome : NonEmptyRecord Sym (Option X) := (neRecordPFunctor Sym).map some r
  obtain ⟨x₀, hx₀⟩ := r.fst.2
  have hne : (Record.filterSome rSome.toRecord).fst.Nonempty :=
    ⟨x₀, (Record.mem_filterSome_fst rSome.toRecord x₀).mpr ⟨hx₀, rfl⟩⟩
  dsimp [filterNothings, NonEmptyRecord.coerce]
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  congr 1
  refine NonEmptyRecord.ext_keys ?_ ?_
  · apply Finset.ext
    intro s
    change s ∈ (Record.filterSome rSome.toRecord).fst ↔ s ∈ r.fst.1
    rw [Record.mem_filterSome_fst]
    exact ⟨fun ⟨hs, _⟩ ↦ hs, fun hs ↦ ⟨hs, rfl⟩⟩
  · intro s hs
    obtain ⟨hs_r, _⟩ := (Record.mem_filterSome_fst rSome.toRecord s).mp hs
    exact Record.filterSome_snd_eq rSome.toRecord s hs hs_r rfl

private lemma filterNothings_mul {Sym : Type u} {X : Type u}
    (r : NonEmptyRecord Sym (Option (Option X))) :
    Option.join (Option.map filterNothings (filterNothings r)) =
      filterNothings ((neRecordPFunctor Sym).map Option.join r) := by
  let rJoin : NonEmptyRecord Sym (Option X) := (neRecordPFunctor Sym).map Option.join r
  by_cases hgood : ∃ (s : { x : Sym // x ∈ r.fst.1 }) (v : X), r.snd s = some (some v)
  · obtain ⟨⟨x₀, hx₀⟩, v₀, hv₀⟩ := hgood
    have hne₁ : (Record.filterSome r.toRecord).fst.Nonempty :=
      ⟨x₀, (Record.mem_filterSome_fst r.toRecord x₀).mpr ⟨hx₀, by
        change (r.snd ⟨x₀, hx₀⟩).isSome = true; rw [hv₀]; rfl⟩⟩
    let r₁ : NonEmptyRecord Sym (Option X) :=
      PFunctor.Obj.mk ⟨(Record.filterSome r.toRecord).fst, hne₁⟩
        (Record.filterSome r.toRecord).snd
    have hr₁_eq : filterNothings r = some r₁ := by
      dsimp [filterNothings, NonEmptyRecord.coerce]
      rw [dite_eq_left_of_eq_true (eq_true hne₁)]
    have hx₀_r₁ : x₀ ∈ r₁.fst.1 :=
      (Record.mem_filterSome_fst r.toRecord x₀).mpr ⟨hx₀, by
        change (r.snd ⟨x₀, hx₀⟩).isSome = true; rw [hv₀]; rfl⟩
    have hv₀_r₁ : r₁.snd ⟨x₀, hx₀_r₁⟩ = some v₀ :=
      Record.filterSome_snd_eq r.toRecord x₀ hx₀_r₁ hx₀ hv₀
    have hne₂ : (Record.filterSome r₁.toRecord).fst.Nonempty :=
      ⟨x₀, (Record.mem_filterSome_fst r₁.toRecord x₀).mpr ⟨hx₀_r₁, by
        change (r₁.snd ⟨x₀, hx₀_r₁⟩).isSome = true; rw [hv₀_r₁]; rfl⟩⟩
    have hneJ : (Record.filterSome rJoin.toRecord).fst.Nonempty :=
      ⟨x₀, (Record.mem_filterSome_fst rJoin.toRecord x₀).mpr ⟨hx₀, by
        change (Option.join (r.snd ⟨x₀, hx₀⟩)).isSome = true
        rw [hv₀]; rfl⟩⟩
    rw [hr₁_eq]
    dsimp [Option.map, Option.join, filterNothings, NonEmptyRecord.coerce]
    rw [dite_eq_left_of_eq_true (eq_true hne₂), dite_eq_left_of_eq_true (eq_true hneJ)]
    congr 1
    refine NonEmptyRecord.ext_keys ?_ ?_
    · apply Finset.ext
      intro s
      change s ∈ (Record.filterSome r₁.toRecord).fst ↔
        s ∈ (Record.filterSome rJoin.toRecord).fst
      rw [Record.mem_filterSome_fst, Record.mem_filterSome_fst]
      constructor
      · rintro ⟨hs₁, hsome₁⟩
        obtain ⟨hs_r, hsome_r⟩ := (Record.mem_filterSome_fst r.toRecord s).mp hs₁
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome_r
        have ho_eq : r₁.toRecord.snd ⟨s, hs₁⟩ = o :=
          Record.filterSome_snd_eq r.toRecord s hs₁ hs_r ho
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ho_eq ▸ hsome₁)
        refine ⟨hs_r, ?_⟩
        change (Option.join (r.toRecord.snd ⟨s, hs_r⟩)).isSome = true
        rw [ho, hv]; rfl
      · rintro ⟨hs_r, hsomeJ⟩
        change (Option.join (r.snd ⟨s, hs_r⟩)).isSome = true at hsomeJ
        rcases hval : r.snd ⟨s, hs_r⟩ with _ | (_ | v)
        · rw [hval] at hsomeJ; cases hsomeJ
        · rw [hval] at hsomeJ; cases hsomeJ
        · have hs₁ : s ∈ r₁.fst.1 :=
            (Record.mem_filterSome_fst r.toRecord s).mpr ⟨hs_r, by
              change (r.snd ⟨s, hs_r⟩).isSome = true; rw [hval]; rfl⟩
          have hr₁_s : r₁.toRecord.snd ⟨s, hs₁⟩ = some v :=
            Record.filterSome_snd_eq r.toRecord s hs₁ hs_r hval
          exact ⟨hs₁, by rw [hr₁_s]; rfl⟩
    · intro s hs₂
      obtain ⟨hs₁, hsome₁⟩ := (Record.mem_filterSome_fst r₁.toRecord s).mp hs₂
      obtain ⟨v, hv₁⟩ := Option.isSome_iff_exists.mp hsome₁
      obtain ⟨hs_r, hsome_r⟩ := (Record.mem_filterSome_fst r.toRecord s).mp hs₁
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome_r
      have ho_eq : o = some v :=
        (Record.filterSome_snd_eq r.toRecord s hs₁ hs_r ho).symm.trans hv₁
      have hr_s : r.snd ⟨s, hs_r⟩ = some (some v) := ho.trans (congrArg some ho_eq)
      have hrJ_s : rJoin.snd ⟨s, hs_r⟩ = some v := by
        change Option.join (r.snd ⟨s, hs_r⟩) = some v
        rw [hr_s]; rfl
      have hsJ : s ∈ (Record.filterSome rJoin.toRecord).fst :=
        (Record.mem_filterSome_fst rJoin.toRecord s).mpr ⟨hs_r, by
          change (rJoin.snd ⟨s, hs_r⟩).isSome = true; rw [hrJ_s]; rfl⟩
      exact (Record.filterSome_snd_eq r₁.toRecord s hs₂ hs₁ hv₁).trans
        (Record.filterSome_snd_eq rJoin.toRecord s hsJ hs_r hrJ_s).symm
  · push Not at hgood
    have hR : filterNothings rJoin = none := by
      rw [filterNothings_eq_none_iff]
      intro s
      change Option.join (r.snd s) = none
      rcases h : r.snd s with _ | (_ | v)
      · rfl
      · rfl
      · exact False.elim (hgood s v h)
    rw [hR]
    rcases h1 : filterNothings r with _ | r₁
    · rfl
    · dsimp [Option.map, Option.join]
      rw [filterNothings_eq_none_iff]
      dsimp [filterNothings, NonEmptyRecord.coerce] at h1
      by_cases hne : (Record.filterSome r.toRecord).fst.Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true hne)] at h1
        cases h1
        intro ⟨s, hs₁⟩
        obtain ⟨hs_r, hsome_r⟩ := (Record.mem_filterSome_fst r.toRecord s).mp hs₁
        rcases hr_s : r.snd ⟨s, hs_r⟩ with _ | (_ | v)
        · change (r.snd ⟨s, hs_r⟩).isSome = true at hsome_r
          simp [hr_s] at hsome_r
        · exact Record.filterSome_snd_eq r.toRecord s hs₁ hs_r hr_s
        · exact False.elim (hgood ⟨s, hs_r⟩ v hr_s)
      · rw [dite_eq_right_of_eq_false (eq_false hne)] at h1
        cases h1

/-- The `Maybe` (`Option`) monad `ofTypeMonad Option.{u}` on `Type u` (`= pointedOptionMonad`). -/
abbrev maybeMonad : Monad (Type u) :=
  ofTypeMonad Option.{u}

/-- Identification of `maybeMonad` with `Monad.pointedOptionMonad`. -/
theorem maybeMonad_eq_pointedOptionMonad :
    maybeMonad.{u} = Monad.pointedOptionMonad.{u} :=
  Monad.pointedOptionMonad_def.symm

private lemma joinM_option_eq {α : Type u} :
    ∀ o : Option (Option α), (joinM o : Option α) = Option.join o
  | none => rfl
  | some none => rfl
  | some (some _) => rfl

/-- Half-distributive law `NERecord ∘ Maybe ⟶ Maybe ∘ NERecord` induced by `filterNothings`
(`directories.tex` lines 2123–2157). -/
@[expose] def neRecordMaybeHalfDistributiveLaw (Sym : Type u) :
    HalfDistributiveLaw (toFunctor (neRecordPFunctor Sym)) maybeMonad.{u} where
  app _ := TypeCat.ofHom filterNothings
  naturality _ _ f := by
    ext ds
    dsimp [maybeMonad, ofTypeMonad, ofTypeFunctor]
    exact filterNothings_naturality f ds
  unit _ := by
    ext r
    dsimp [maybeMonad, ofTypeMonad, ofTypeFunctor]
    exact filterNothings_map_some r
  mul X := by
    ext r
    dsimp [maybeMonad, ofTypeMonad, ofTypeFunctor]
    have hfun : (joinM : Option (Option X) → Option X) = Option.join := funext joinM_option_eq
    calc
      filterNothings ((neRecordPFunctor Sym).map joinM r)
        = filterNothings ((neRecordPFunctor Sym).map Option.join r) := by rw [hfun]
      _ = Option.join (Option.map filterNothings (filterNothings r)) :=
          (filterNothings_mul r).symm
      _ = joinM (Option.map filterNothings (filterNothings r)) :=
          (joinM_option_eq (α := NonEmptyRecord Sym X) _).symm

/-- Free monad $\mathfrak{m}_{\mathrm{NERecord}}$ on non-empty records. -/
abbrev DtryNE (Sym : Type u) (α : Type u) : Type u :=
  FreeTree (neRecordPFunctor Sym) α

/-- Appendix A Theorem 2125: distributive law
$\mathfrak{m}_{\mathrm{NERecord}} \circ \mathrm{Maybe} \to
  \mathrm{Maybe} \circ \mathfrak{m}_{\mathrm{NERecord}}$
obtained by applying `halfDistributiveLaw` (`thm:half-distributive`) to
`neRecordMaybeHalfDistributiveLaw`. -/
@[expose] def neRecordMaybeDistributiveLaw (Sym : Type u) :
    Monad.DistributiveLaw
      (freeEndofunctorMonad (freeTreeAdjunction (neRecordPFunctor Sym)))
      maybeMonad.{u} :=
  halfDistributiveLaw (freeTreeAdjunction (neRecordPFunctor Sym))
    (neRecordMaybeHalfDistributiveLaw Sym)

/-- Transport of `neRecordMaybeDistributiveLaw` directly onto `Monad.pointedOptionMonad`. -/
def neRecordPointedOptionDistributiveLaw (Sym : Type u) :
    Monad.DistributiveLaw
      (freeEndofunctorMonad (freeTreeAdjunction (neRecordPFunctor Sym)))
      Monad.pointedOptionMonad.{u} :=
  maybeMonad_eq_pointedOptionMonad ▸ neRecordMaybeDistributiveLaw Sym

/-- Haskell `distrib (Pure mx) = fmap Pure mx` (`directories.tex` lines 956–958). -/
theorem neRecordMaybeDistrib_pure (Sym : Type u) (X : Type u) (mx : Option X) :
    (neRecordMaybeDistributiveLaw Sym).app X (.pure mx) = Option.map FreeTree.pure mx :=
  congrArg (fun k : Option X ⟶ Option (DtryNE Sym X) ↦ k mx)
    (halfDistributiveLaw_app_unit (freeTreeAdjunction (neRecordPFunctor Sym))
      (neRecordMaybeHalfDistributiveLaw Sym) X)

/-- Haskell `distrib (Join ds) = fmap Join (filterNothings (fmap distrib ds))`
(`directories.tex` lines 960–962). -/
theorem neRecordMaybeDistrib_join (Sym : Type u) (X : Type u)
    (ds : NonEmptyRecord Sym (DtryNE Sym (Option X))) :
    (neRecordMaybeDistributiveLaw Sym).app X (.join ds) =
      Option.map FreeTree.join
        (filterNothings ((neRecordPFunctor Sym).map
          ((neRecordMaybeDistributiveLaw Sym).app X) ds)) :=
  congrArg (fun k : NonEmptyRecord Sym (DtryNE Sym (Option X)) ⟶ Option (DtryNE Sym X) ↦ k ds)
    (halfDistributiveLaw_app_str (freeTreeAdjunction (neRecordPFunctor Sym))
      (neRecordMaybeHalfDistributiveLaw Sym) X)

/-! ### Section 2.3: `Dtry` and Proposition 933 (`Dtry` is a Polynomial Monad) -/

/-- Directory type `Dtry Sym α := Option (DtryNE Sym α)` (`directories.tex` Definition 910 &
lines 924–926: $\mathrm{Dtry} := \mathrm{Maybe} \circ \mathfrak{m}_{\mathrm{NERecord}}$). -/
abbrev Dtry (Sym : Type u) (α : Type u) : Type u :=
  Option (DtryNE Sym α)

/-- Empty directory `MkDtry Nothing`. -/
@[expose] def Dtry.empty {Sym : Type u} {α : Type u} : Dtry Sym α := none

/-- Directory monad `dtryMonad Sym` on `Type u`, constructed as the composite monad of
`neRecordMaybeDistributiveLaw Sym` (`directories.tex` Proposition 933, lines 999–1037). -/
abbrev dtryMonad (Sym : Type u) : Monad (Type u) :=
  (neRecordMaybeDistributiveLaw Sym).compMonad

/-- Underlying endofunctor `dtryFunctor Sym : Type u ⥤ Type u` of `dtryMonad Sym`. -/
abbrev dtryFunctor (Sym : Type u) : Type u ⥤ Type u :=
  (dtryMonad Sym : Type u ⥤ Type u)

theorem dtryMonad_obj (Sym : Type u) (X : Type u) :
    (dtryMonad Sym).obj X = Dtry Sym X := rfl

/-- Unit equation `η(x) = some (.pure x)` (`directories.tex` line 1002). -/
theorem dtryMonad_η_app_apply (Sym : Type u) (X : Type u) (x : X) :
    (dtryMonad Sym).η.app X x = some (FreeTree.pure x) := rfl

/-- Multiplication equation `μ(d) = Option.map μ_DtryNE (Option.join (Option.map distrib d))`
(`directories.tex` lines 1005–1015). -/
theorem dtryMonad_μ_app_apply (Sym : Type u) (X : Type u) (d : Dtry Sym (Dtry Sym X)) :
    (dtryMonad Sym).μ.app X d =
      Option.map
        ((freeEndofunctorMonad (freeTreeAdjunction (neRecordPFunctor Sym))).μ.app X)
        (Option.join (Option.map ((neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym X)) d)) := by
  cases d with
  | none => rfl
  | some t =>
    change Option.map
        ((freeEndofunctorMonad (freeTreeAdjunction (neRecordPFunctor Sym))).μ.app X)
        (joinM (some ((neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym X) t))) =
      Option.map
        ((freeEndofunctorMonad (freeTreeAdjunction (neRecordPFunctor Sym))).μ.app X)
        (Option.join (some ((neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym X) t)))
    rw [joinM_option_eq]

/-- Direction family on `Dtry Sym PUnit.{u + 1}`: `none` has `PEmpty` directions, and `some s`
has `FreeLeafPos (neRecordPFunctor Sym) s` directions. -/
@[expose] def DtryLeafPos (Sym : Type u) : Dtry Sym PUnit.{u + 1} → Type u
  | none => PEmpty.{u + 1}
  | some s => FreeLeafPos (neRecordPFunctor Sym) s

/-- Polynomial container representing `dtryFunctor Sym`. -/
@[expose] def dtryContainer (Sym : Type u) : PFunctor.{u, u} :=
  ⟨Dtry Sym PUnit.{u + 1}, DtryLeafPos Sym⟩

private lemma finite_freeLeafPos_of_shapely {P : PFunctor.{u, u}} (hP : IsShapelyType P) :
    ∀ s : FreeTree P PUnit.{u + 1}, Finite (FreeLeafPos P s)
  | .pure _ => inferInstanceAs (Finite PUnit.{u + 1})
  | .node a f => by
    have := hP a
    let _ := Fintype.ofFinite (P.B a)
    have hf : ∀ b : P.B a, Finite (FreeLeafPos P (f b)) :=
      fun b ↦ finite_freeLeafPos_of_shapely hP (f b)
    let _ := fun b : P.B a ↦ Fintype.ofFinite (FreeLeafPos P (f b))
    exact Finite.of_fintype (Σ b : P.B a, FreeLeafPos P (f b))

/-- Every direction set of `dtryContainer Sym` is finite (`IsShapelyType`). -/
theorem isShapelyType_dtryContainer (Sym : Type u) : IsShapelyType (dtryContainer Sym) := by
  rintro (_ | s)
  · exact inferInstanceAs (Finite PEmpty.{u + 1})
  · exact finite_freeLeafPos_of_shapely (isShapelyType_neRecordPFunctor Sym) s

private lemma dtryContainer_mk_some_eq {Sym X : Type u}
    {s₁ s₂ : DtryNE Sym PUnit.{u + 1}}
    {g₁ : FreeLeafPos (neRecordPFunctor Sym) s₁ → X}
    {g₂ : FreeLeafPos (neRecordPFunctor Sym) s₂ → X}
    (hs : s₁ = s₂) (hg : g₁ ≍ g₂) :
    PFunctor.Obj.mk (P := dtryContainer Sym) (some s₁) g₁ =
      PFunctor.Obj.mk (P := dtryContainer Sym) (some s₂) g₂ := by
  cases hs; cases hg; rfl

/-- Equivalence `Dtry Sym X ≃ (dtryContainer Sym).Obj X`. -/
@[expose] def dtryObjEquivContainer (Sym : Type u) (X : Type u) :
    Dtry Sym X ≃ (dtryContainer Sym).Obj X where
  toFun
    | none => PFunctor.Obj.mk none PEmpty.elim
    | some t => PFunctor.Obj.mk (some (freeTreeShape t)) (freeTreeLeaves t)
  invFun p :=
    match p with
    | ⟨none, _⟩ => none
    | ⟨some s, g⟩ => some (freeTreeOfContainerVal s g)
  left_inv
    | none => rfl
    | some t => congrArg some (freeTreeOfContainerVal_toContainerObj t)
  right_inv
    | ⟨none, g⟩ => by
      have hg : PEmpty.elim = g := funext fun e ↦ PEmpty.elim e
      exact congrArg (PFunctor.Obj.mk (P := dtryContainer Sym) none) hg
    | ⟨some s, g⟩ => by
      have h := freeTreeToContainerObj_ofContainerVal (P := neRecordPFunctor Sym) s g
      injection h with hs hg
      exact dtryContainer_mk_some_eq hs hg

/-- Natural isomorphism `dtryFunctor Sym ≅ toFunctor (dtryContainer Sym)`. -/
def dtryFunctorIsoContainer (Sym : Type u) :
    dtryFunctor Sym ≅ toFunctor (dtryContainer Sym) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := TypeCat.ofHom (dtryObjEquivContainer Sym X)
        inv := TypeCat.ofHom (dtryObjEquivContainer Sym X).symm
        hom_inv_id := by ext d; exact (dtryObjEquivContainer Sym X).left_inv d
        inv_hom_id := by ext p; exact (dtryObjEquivContainer Sym X).right_inv p })
    (fun {X Y} f ↦ by
      ext d
      cases d with
      | none =>
        have hg : (PEmpty.elim : PEmpty.{u + 1} → Y) = f ∘ PEmpty.elim :=
          funext fun e ↦ PEmpty.elim e
        exact congrArg (PFunctor.Obj.mk (P := dtryContainer Sym) none) hg
      | some t =>
        have h := freeTreeToContainerObj_map (P := neRecordPFunctor Sym) f t
        injection h with hs hg
        exact dtryContainer_mk_some_eq hs hg)

/-- `dtryFunctor Sym` is a polynomial functor. -/
theorem isPolynomialFunctor_dtry (Sym : Type u) : IsPolynomialFunctor (dtryFunctor Sym) :=
  isPolynomialFunctor_of_iso (dtryFunctorIsoContainer Sym).symm
    (isPolynomialFunctor_toFunctor (dtryContainer Sym))

/-- Proposition 933 (`directories.tex` lines 933–1037): `dtryMonad Sym` is a polynomial monad. -/
theorem isPolynomialMonad_dtry (Sym : Type u) : isPolynomialMonad (dtryMonad Sym) :=
  isPolynomialFunctor_dtry Sym

/-- `Dtry` packaged as an object of `PolyMon.{u}`. -/
def dtryPolyMon (Sym : Type u) : PolyMon.{u} :=
  ⟨dtryMonad Sym, isPolynomialMonad_dtry Sym⟩

/-! ### Non-Vacuity Witnesses for `dtryMonad` -/

/-- Concrete evaluation of `dtryMonad` on `ULift.{0} Bool`:
1. Flattening a directory whose sole subdirectory is `Dtry.empty` yields `Dtry.empty` (eliminating
   empty subdirectories cleanly).
2. Flattening a directory with one `Dtry.empty` branch (`false`) and one populated branch (`true`)
   filters out the empty branch and retains only the `true` branch. -/
theorem dtryMonad_nonvacuity_witness :
    let Sym := ULift.{0} Bool
    let dAllEmpty : Dtry Sym (Dtry Sym ℕ) :=
      some (.join (NonEmptyRecord.singleton (ULift.up false) (.pure Dtry.empty)))
    let dMixed : Dtry Sym (Dtry Sym ℕ) :=
      some (.join ((NonEmptyRecord.singleton (ULift.up false) (.pure Dtry.empty)).insert
        (ULift.up true) (.pure (some (.pure 42)))))
    (dtryMonad Sym).μ.app ℕ dAllEmpty = Dtry.empty ∧
      (dtryMonad Sym).μ.app ℕ dMixed =
        some (.join (NonEmptyRecord.singleton (ULift.up true) (.pure 42))) := by
  intro Sym dAllEmpty dMixed
  let dsEmpty : NonEmptyRecord Sym (DtryNE Sym (Option (DtryNE Sym ℕ))) :=
    NonEmptyRecord.singleton (ULift.up false) (.pure none)
  let innerRec : NonEmptyRecord Sym (DtryNE Sym (Option (DtryNE Sym ℕ))) :=
    dsEmpty.insert (ULift.up true) (.pure (some (.pure 42)))
  refine ⟨?_, ?_⟩
  · have hfilt : filterNothings ((neRecordPFunctor Sym).map
        ((neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym ℕ)) dsEmpty) = none := by
      rw [filterNothings_eq_none_iff]
      intro _
      exact neRecordMaybeDistrib_pure Sym (DtryNE Sym ℕ) none
    have hd : (neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym ℕ) (.join dsEmpty) = none :=
      (neRecordMaybeDistrib_join Sym (DtryNE Sym ℕ) dsEmpty).trans
        (congrArg (Option.map FreeTree.join) hfilt)
    exact (dtryMonad_μ_app_apply Sym ℕ dAllEmpty).trans
      (congrArg (fun o ↦ Option.map
          ((freeEndofunctorMonad (freeTreeAdjunction (neRecordPFunctor Sym))).μ.app ℕ)
          (Option.join (some o))) hd)
  · let mappedRec : NonEmptyRecord Sym (Option (DtryNE Sym (DtryNE Sym ℕ))) :=
      (neRecordPFunctor Sym).map
        ((neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym ℕ)) innerRec
    have htrue_mem : (ULift.up true : Sym) ∈ mappedRec.fst.1 :=
      Finset.mem_insert_self _ _
    have htrue_val : mappedRec.snd ⟨ULift.up true, htrue_mem⟩ = some (.pure (.pure 42)) := by
      have hite : innerRec.snd ⟨ULift.up true, htrue_mem⟩ = .pure (some (.pure 42)) := by
        simp [innerRec, NonEmptyRecord.insert]
      exact (congrArg ((neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym ℕ)) hite).trans
        (neRecordMaybeDistrib_pure Sym (DtryNE Sym ℕ) (some (.pure 42)))
    have hfalse_val : ∀ h : (ULift.up false : Sym) ∈ mappedRec.fst.1,
        mappedRec.snd ⟨ULift.up false, h⟩ = none := by
      intro h
      have hne_tf : (ULift.up false : Sym) ≠ ULift.up true := by decide
      have hite : innerRec.snd ⟨ULift.up false, h⟩ = .pure none := by
        simp [innerRec, dsEmpty, NonEmptyRecord.insert, NonEmptyRecord.singleton, hne_tf]
      exact (congrArg ((neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym ℕ)) hite).trans
        (neRecordMaybeDistrib_pure Sym (DtryNE Sym ℕ) none)
    have hne : (Record.filterSome mappedRec.toRecord).fst.Nonempty :=
      ⟨ULift.up true, (Record.mem_filterSome_fst mappedRec.toRecord _).mpr
        ⟨htrue_mem, by
          change (mappedRec.snd ⟨ULift.up true, htrue_mem⟩).isSome = true
          rw [htrue_val]; rfl⟩⟩
    have hfilt : filterNothings mappedRec =
        some (NonEmptyRecord.singleton (ULift.up true) (.pure (.pure 42))) := by
      have h1 : filterNothings mappedRec =
          some (PFunctor.Obj.mk (P := neRecordPFunctor Sym)
            ⟨(Record.filterSome mappedRec.toRecord).fst, hne⟩
            (Record.filterSome mappedRec.toRecord).snd) := by
        dsimp [filterNothings, NonEmptyRecord.coerce]
        rw [dite_eq_left_of_eq_true (eq_true hne)]
      rw [h1]
      congr 1
      refine NonEmptyRecord.ext_keys ?_ ?_
      · apply Finset.ext
        intro ⟨b⟩
        change ULift.up b ∈ (Record.filterSome mappedRec.toRecord).fst ↔
          ULift.up b ∈ ({ULift.up true} : Finset Sym)
        rw [Record.mem_filterSome_fst, Finset.mem_singleton]
        cases b with
        | true =>
          refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨htrue_mem, ?_⟩⟩
          change (mappedRec.snd ⟨ULift.up true, htrue_mem⟩).isSome = true
          rw [htrue_val]; rfl
        | false =>
          refine ⟨fun ⟨hf, hsome⟩ ↦ ?_, fun h ↦ by cases h⟩
          change (mappedRec.snd ⟨ULift.up false, hf⟩).isSome = true at hsome
          rw [hfalse_val hf] at hsome
          simp at hsome
      · intro s hs
        have hst : s = ULift.up true := by
          rcases s with ⟨b⟩
          cases b with
          | true => rfl
          | false =>
            obtain ⟨hf, hsome⟩ := (Record.mem_filterSome_fst mappedRec.toRecord _).mp hs
            change (mappedRec.snd ⟨ULift.up false, hf⟩).isSome = true at hsome
            rw [hfalse_val hf] at hsome
            simp at hsome
        subst hst
        exact Record.filterSome_snd_eq mappedRec.toRecord (ULift.up true) hs htrue_mem htrue_val
    have hd : (neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym ℕ) (.join innerRec) =
        some (.join (NonEmptyRecord.singleton (ULift.up true) (.pure (.pure 42)))) :=
      (neRecordMaybeDistrib_join Sym (DtryNE Sym ℕ) innerRec).trans
        (congrArg (Option.map FreeTree.join) hfilt)
    exact (dtryMonad_μ_app_apply Sym ℕ dMixed).trans
      (congrArg (fun o ↦ Option.map
          ((freeEndofunctorMonad (freeTreeAdjunction (neRecordPFunctor Sym))).μ.app ℕ)
          (Option.join (some o))) hd)

end Papers.arxiv_2504_19389
