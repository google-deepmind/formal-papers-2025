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

public import Papers.arxiv_2504_19389.Directories
public import Mathlib.Order.Sigma

/-!
# Prefix-Free Path Sets, `pathMap`, `fromPathMap`, and the Prefix-Free Monad

Section 2.4 ("Using `Dtry`") and Appendix C Theorem 2527 (line 2536) of Owen Lynch and Markus
Lohmayer, *"Directories: A Convenient and Well-Behaved Formalism for Hierarchical Organization in
Categorical Systems Theory"* (`arXiv:2504.19389v2`, `directories.tex` lines 1039–1310, 2536).

## Main declarations

* Definition 1115: `isPrefix_iff_getElem`, `IsPrefixFreeSet`, `IsPrefixFreeFinset`,
  `prefixFreePFunctor`, `isShapelyType_prefixFreePFunctor`.
* Leaf paths & `pathMap`: `freeLeafPath`, `dtryLeafPath`, `freeLeafPos_nonempty`,
  `not_isPrefix_dtryLeafPath`, `dtryLeafPath_injective`, `pathMap`, `pathMapNatTrans`,
  `pathMap_injective`.
* Propositions 1119 & 1128: `isPrefixFreeSet_support_pathMap`, `range_pathMap`, `DtryNE.prefix'`,
  `Dtry.prefix`, `DtryNE.singleton'`, `Dtry.singleton`, `DtryNE.insert'`, `Dtry.insert`,
  `insertPaths`, `fromPathMap`, `Dtry.insert_isSome_iff`, `pathMap_Dtry_insert`,
  `fromPathMap_of_isPrefixFree`, `fromPathMap_pathMap`, `dtryEquivPrefixFree`,
  `dtryFunctorIsoPrefixFree`.
* Prefix-free monad & lexicographic order: `prefixFreeConcat`, `prefixFreeConcatEquivSigma`,
  `prefixFreeMonad`, `dtryMonadIsoPrefixFree`, `prefixFreeConcat_lt_of_fst_lt`,
  `prefixFreeConcat_lt_of_snd_lt`, `strictMono_prefixFreeConcatEquivSigma`,
  `prefixFreeConcatOrderIsoSigma`, `dtry_parsing_nonvacuity_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory

universe u v

/-! ### Definition 1115: Prefix and Prefix-Free Subsets -/

/-- Elementwise characterization of list prefix `p <+: p'` (`directories.tex` line 1116). -/
theorem isPrefix_iff_getElem {Sym : Type u} (p p' : Path Sym) :
    p <+: p' ↔ ∃ h : p.length ≤ p'.length,
      ∀ (i : ℕ) (hi : i < p.length), p[i] = p'[i]'(Nat.lt_of_lt_of_le hi h) :=
  ⟨fun ⟨_, ht⟩ ↦ ⟨by subst ht; rw [List.length_append]; exact Nat.le_add_right _ _,
    fun _ hi ↦ by subst ht; exact (List.getElem_append_left hi).symm⟩,
   fun ⟨hlen, hget⟩ ↦ List.prefix_iff_eq_take.mpr <| List.ext_getElem
    (by rw [List.length_take, Nat.min_eq_left hlen]) fun i hi _ ↦
      (hget i hi).trans List.getElem_take.symm⟩

/-- A set `U : Set (Path Sym)` is prefix-free (`directories.tex` Definition 1115). -/
@[expose] def IsPrefixFreeSet {Sym : Type u} (U : Set (Path Sym)) : Prop :=
  ∀ ⦃p p' : Path Sym⦄, p ∈ U → p' ∈ U → p ≠ p' → ¬ (p <+: p')
theorem isPrefixFreeSet_def {Sym : Type u} (U : Set (Path Sym)) :
    IsPrefixFreeSet U = ∀ ⦃p p' : Path Sym⦄, p ∈ U → p' ∈ U → p ≠ p' → ¬ (p <+: p') := rfl
@[simp] theorem isPrefixFreeSet_iff {Sym : Type u} (U : Set (Path Sym)) :
    IsPrefixFreeSet U ↔ ∀ ⦃p p' : Path Sym⦄, p ∈ U → p' ∈ U → p ≠ p' → ¬ (p <+: p') := Iff.rfl
theorem isPrefixFreeSet_iff_eq_of_isPrefix {Sym : Type u} (U : Set (Path Sym)) :
    IsPrefixFreeSet U ↔ ∀ ⦃p p' : Path Sym⦄, p ∈ U → p' ∈ U → p <+: p' → p = p' :=
  ⟨fun h _ _ hp hp' hr ↦ by_contra (h hp hp' · hr), fun h _ _ hp hp' hn hr ↦ hn (h hp hp' hr)⟩
lemma IsPrefixFreeSet.eq_of_isPrefix {Sym : Type u} {U : Set (Path Sym)} (hU : IsPrefixFreeSet U)
    {p p' : Path Sym} (hp : p ∈ U) (hp' : p' ∈ U) (hr : p <+: p') : p = p' :=
  (isPrefixFreeSet_iff_eq_of_isPrefix U).mp hU hp hp' hr

/-- A finite set `U : Finset (Path Sym)` is prefix-free (`directories.tex` Definition 1115). -/
@[expose] def IsPrefixFreeFinset {Sym : Type u} (U : Finset (Path Sym)) : Prop :=
  ∀ ⦃p p' : Path Sym⦄, p ∈ U → p' ∈ U → p ≠ p' → ¬ (p <+: p')
theorem isPrefixFreeFinset_def {Sym : Type u} (U : Finset (Path Sym)) :
    IsPrefixFreeFinset U = ∀ ⦃p p' : Path Sym⦄, p ∈ U → p' ∈ U → p ≠ p' → ¬ (p <+: p') := rfl
@[simp] theorem isPrefixFreeFinset_iff {Sym : Type u} (U : Finset (Path Sym)) :
    IsPrefixFreeFinset U ↔ ∀ ⦃p p' : Path Sym⦄, p ∈ U → p' ∈ U → p ≠ p' → ¬ (p <+: p') := Iff.rfl
theorem isPrefixFreeFinset_iff_coe {Sym : Type u} (U : Finset (Path Sym)) :
    IsPrefixFreeFinset U ↔ IsPrefixFreeSet (U : Set (Path Sym)) := Iff.rfl
theorem isPrefixFreeFinset_iff_eq_of_isPrefix {Sym : Type u} (U : Finset (Path Sym)) :
    IsPrefixFreeFinset U ↔ ∀ ⦃p p' : Path Sym⦄, p ∈ U → p' ∈ U → p <+: p' → p = p' :=
  isPrefixFreeSet_iff_eq_of_isPrefix (U : Set (Path Sym))
lemma IsPrefixFreeFinset.eq_of_isPrefix {Sym : Type u} {U : Finset (Path Sym)}
    (hU : IsPrefixFreeFinset U) {p p' : Path Sym} (hp : p ∈ U) (hp' : p' ∈ U) (hr : p <+: p') :
    p = p' := (isPrefixFreeFinset_iff_eq_of_isPrefix U).mp hU hp hp' hr
theorem isPrefixFreeFinset_empty {Sym : Type u} : IsPrefixFreeFinset (∅ : Finset (Path Sym)) :=
  fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
theorem isPrefixFreeFinset_singleton {Sym : Type u} (p : Path Sym) :
    IsPrefixFreeFinset ({p} : Finset (Path Sym)) := fun _ _ h₁ h₂ hn ↦
  False.elim (hn ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm))

/-- Polynomial container indexed by finite prefix-free path sets (`directories.tex` line 1299). -/
@[expose, reducible] def prefixFreePFunctor (Sym : Type u) : PFunctor.{u, u} :=
  ⟨{ U : Finset (Path Sym) // IsPrefixFreeFinset U }, fun U ↦ { p : Path Sym // p ∈ U.1 }⟩
/-- Every fiber of `prefixFreePFunctor Sym` is finite (`IsShapelyType`). -/
theorem isShapelyType_prefixFreePFunctor (Sym : Type u) :
    IsShapelyType (prefixFreePFunctor Sym) := fun _ ↦ inferInstance

private lemma option_ext {α : Type*} {a b : Option α} (h : ∀ x, a = some x ↔ b = some x) :
    a = b := match a, b with
  | none, none => rfl | none, some y => nomatch (h y).mpr rfl
  | some x, none => nomatch (h x).mp rfl
  | some x, some _ => congrArg some (Option.some.inj ((h x).mp rfl).symm)

lemma prop_dite_some_eq_some {α : Type*} {P : Prop} (f : P → α) (x : α) :
    @dite (Option α) P (Classical.propDecidable _) (fun h ↦ some (f h)) (fun _ ↦ none) = some x ↔
      ∃ h : P, f h = x := by
  by_cases h : P
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact ⟨fun hx ↦ ⟨h, Option.some.inj hx⟩, fun ⟨_, hx⟩ ↦ congrArg some hx⟩
  · rw [dite_eq_right_of_eq_false (eq_false h)]; exact ⟨(nomatch ·), (absurd ·.1 h)⟩

lemma prop_dite_some_isSome {α : Type*} {P : Prop} (f : P → α) :
    (@dite (Option α) P (Classical.propDecidable _) (fun h ↦ some (f h)) (fun _ ↦ none)).isSome ↔
      P := by
  by_cases h : P
  · rw [dite_eq_left_of_eq_true (eq_true h)]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [dite_eq_right_of_eq_false (eq_false h)]; exact ⟨Bool.noConfusion, (absurd · h)⟩

/-! ### Leaf Paths, `pathMap`, and Injectivity (`directories.tex` lines 1051–1112) -/

/-- Path from the root to a leaf position `FreeLeafPos (neRecordPFunctor Sym) s`. -/
@[expose] def freeLeafPath {Sym : Type u} :
    ∀ {s : DtryNE Sym PUnit.{u + 1}}, FreeLeafPos (neRecordPFunctor Sym) s → Path Sym
  | .pure _, _ => [] | .node _ _, ⟨k, rest⟩ => k.1 :: freeLeafPath rest
@[simp] theorem freeLeafPath_pure {Sym : Type u} (u₀ : PUnit.{u + 1})
    (p : FreeLeafPos (neRecordPFunctor Sym) (.pure u₀)) : freeLeafPath p = [] := rfl
@[simp] theorem freeLeafPath_node {Sym : Type u} (r : { U : Finset Sym // U.Nonempty })
    (f : { s : Sym // s ∈ r.1 } → DtryNE Sym PUnit.{u + 1}) (k : { s : Sym // s ∈ r.1 })
    (rest : FreeLeafPos (neRecordPFunctor Sym) (f k)) :
    freeLeafPath (s := .node r f) ⟨k, rest⟩ = k.1 :: freeLeafPath rest := rfl

/-- Path from the root to a directory leaf position `DtryLeafPos Sym d`. -/
@[expose] def dtryLeafPath {Sym : Type u} :
    ∀ {d : Dtry Sym PUnit.{u + 1}}, DtryLeafPos Sym d → Path Sym
  | none => PEmpty.elim | some _ => freeLeafPath
@[simp] theorem dtryLeafPath_some {Sym : Type u} (s : DtryNE Sym PUnit.{u + 1})
    (p : FreeLeafPos (neRecordPFunctor Sym) s) :
    dtryLeafPath (d := some s) p = freeLeafPath p := rfl

/-- Every non-empty directory tree `s : DtryNE Sym PUnit.{u + 1}` has at least one leaf. -/
theorem freeLeafPos_nonempty {Sym : Type u} (s : DtryNE Sym PUnit.{u + 1}) :
    Nonempty (FreeLeafPos (neRecordPFunctor Sym) s) := by
  induction s with
  | pure _ => exact ⟨PUnit.unit⟩
  | node r _ ih => obtain ⟨k, hk⟩ := r.2; exact let ⟨p⟩ := ih ⟨k, hk⟩; ⟨⟨⟨k, hk⟩, p⟩⟩

/-- Distinct leaves in `DtryNE` never have prefix-comparable paths (`directories.tex` Prop 1119). -/
theorem not_isPrefix_freeLeafPath {Sym : Type u} :
    ∀ {s : DtryNE Sym PUnit.{u + 1}} {i j : FreeLeafPos (neRecordPFunctor Sym) s},
      i ≠ j → ¬ (freeLeafPath i <+: freeLeafPath j)
  | .pure _, ⟨⟩, ⟨⟩, hij => False.elim (hij rfl)
  | .node _ _, ⟨⟨k₁, _⟩, i'⟩, ⟨⟨k₂, _⟩, j'⟩, hij => fun hp ↦ by
    obtain ⟨rfl, hr⟩ := List.cons_prefix_cons.mp
      (hp : k₁ :: freeLeafPath i' <+: k₂ :: freeLeafPath j')
    exact not_isPrefix_freeLeafPath (fun h ↦ hij (by cases h; rfl)) hr

/-- Distinct leaf positions in `Dtry` never have prefix-comparable paths. -/
theorem not_isPrefix_dtryLeafPath {Sym : Type u} :
    ∀ {d : Dtry Sym PUnit.{u + 1}} {i j : DtryLeafPos Sym d},
      i ≠ j → ¬ (dtryLeafPath i <+: dtryLeafPath j)
  | none, i => PEmpty.elim i | some _, _ => not_isPrefix_freeLeafPath

/-- Leaf paths uniquely determine leaf positions in any `Dtry` shape. -/
theorem dtryLeafPath_injective {Sym : Type u} (d : Dtry Sym PUnit.{u + 1}) :
    Function.Injective (@dtryLeafPath Sym d) :=
  fun _ _ hij ↦ by_contra fun hne ↦ not_isPrefix_dtryLeafPath hne (hij ▸ List.prefix_rfl)

/-- Map `pathMap : Dtry Sym α → Dtry₀ Sym α` (`directories.tex` lines 1065–1112), without
`[DecidableEq Sym]`. -/
noncomputable def pathMap {Sym : Type u} {α : Type u} (d : Dtry Sym α) : Dtry0 Sym α :=
  let c := dtryObjEquivContainer Sym α d
  ⟨fun p ↦ @dite (Option α) (∃ i : DtryLeafPos Sym c.fst, dtryLeafPath i = p)
      (Classical.propDecidable _) (fun h ↦ some (c.snd h.choose)) (fun _ ↦ none), by
    have : Finite (DtryLeafPos Sym c.fst) := isShapelyType_dtryContainer Sym c.fst
    exact ((Set.finite_univ (α := DtryLeafPos Sym c.fst)).image
      (@dtryLeafPath Sym c.fst)).subset fun p hp ↦
        let ⟨i, hi⟩ := (prop_dite_some_isSome _).mp hp; ⟨i, Set.mem_univ i, hi⟩⟩

theorem pathMap_apply_eq_some_iff {Sym : Type u} {α : Type u}
    (d : Dtry Sym α) (p : Path Sym) (x : α) :
    (pathMap d).1 p = some x ↔ ∃ i : DtryLeafPos Sym (dtryObjEquivContainer Sym α d).fst,
      dtryLeafPath i = p ∧ (dtryObjEquivContainer Sym α d).snd i = x := by
  let c := dtryObjEquivContainer Sym α d
  refine (prop_dite_some_eq_some _ x).trans ⟨fun ⟨h, hx⟩ ↦ ⟨h.choose, h.choose_spec, hx⟩, ?_⟩
  rintro ⟨i, hi, hval⟩; exact ⟨⟨i, hi⟩, (congrArg c.snd (dtryLeafPath_injective c.fst
    ((⟨i, hi⟩ : ∃ j, dtryLeafPath j = p).choose_spec.trans hi.symm))).trans hval⟩

theorem pathMap_apply_isSome_iff {Sym : Type u} {α : Type u} (d : Dtry Sym α) (p : Path Sym) :
    ((pathMap d).1 p).isSome ↔
      ∃ i : DtryLeafPos Sym (dtryObjEquivContainer Sym α d).fst, dtryLeafPath i = p :=
  prop_dite_some_isSome _
theorem pathMap_apply_dtryLeafPath {Sym : Type u} {α : Type u} (d : Dtry Sym α)
    (i : DtryLeafPos Sym (dtryObjEquivContainer Sym α d).fst) :
    (pathMap d).1 (dtryLeafPath i) = some ((dtryObjEquivContainer Sym α d).snd i) :=
  (pathMap_apply_eq_some_iff d (dtryLeafPath i) _).mpr ⟨i, rfl, rfl⟩

/-- `pathMap Dtry.empty = FinitePartialMap.empty` (`directories.tex` lines 1076–1078). -/
@[simp] theorem pathMap_empty {Sym : Type u} {α : Type u} :
    pathMap (Dtry.empty : Dtry Sym α) = FinitePartialMap.empty :=
  FinitePartialMap.ext fun p ↦ Option.eq_none_iff_forall_ne_some.mpr fun x hx ↦
    ((pathMap_apply_eq_some_iff none p x).mp hx).elim fun i _ ↦ PEmpty.elim i

private lemma pathMap_none_apply {Sym α : Type u} (q : Path Sym) :
    (pathMap (none : Dtry Sym α)).1 q = none := congrArg (fun m : Dtry0 Sym α ↦ m.1 q) pathMap_empty
private lemma pathMap_congr_apply {Sym X : Type u} {a b : Dtry Sym X} (h : a = b) (l : Path Sym) :
    (pathMap a).1 l = (pathMap b).1 l := congrArg (fun z : Dtry Sym X ↦ (pathMap z).1 l) h
private lemma pathMap_eq_none {Sym X : Type u} {a : Dtry Sym X} (h : a = none) (l : Path Sym) :
    (pathMap a).1 l = none := (pathMap_congr_apply h l).trans (pathMap_none_apply l)

private lemma pathMap_map_apply {Sym X Y : Type u} (f : X → Y) (d : Dtry Sym X) (p : Path Sym) :
    (pathMap (Option.map (FreeTree.map f) d)).1 p = Option.map f ((pathMap d).1 p) := by
  refine option_ext fun y ↦ ?_; rw [pathMap_apply_eq_some_iff, Option.map_eq_some_iff]
  cases d with
  | none => exact ⟨(·.elim fun i _ ↦ PEmpty.elim i),
      fun ⟨_, h, _⟩ ↦ by rw [pathMap_none_apply] at h; cases h⟩
  | some t =>
    injection freeTreeToContainerObj_map (P := neRecordPFunctor Sym) f t with hs hg
    have hp : ∀ {s₁ s₂ : DtryNE Sym PUnit.{u + 1}} {g₁ : FreeLeafPos (neRecordPFunctor Sym) s₁ → Y}
        {g₂ : FreeLeafPos (neRecordPFunctor Sym) s₂ → X}, s₁ = s₂ → g₁ ≍ f ∘ g₂ →
        ((∃ i, freeLeafPath i = p ∧ g₁ i = y) ↔
          ∃ x, (∃ i, freeLeafPath i = p ∧ g₂ i = x) ∧ f x = y) := by
      rintro s₁ _ g₁ g₂ rfl hg'; cases eq_of_heq hg'
      exact ⟨fun ⟨i, hi, hy⟩ ↦ ⟨g₂ i, ⟨i, hi, rfl⟩, hy⟩, fun ⟨_, ⟨i, hi, rfl⟩, hy⟩ ↦ ⟨i, hi, hy⟩⟩
    exact (hp hs hg).trans ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, (pathMap_apply_eq_some_iff _ _ _).mpr hx, hfx⟩,
      fun ⟨x, hx, hfx⟩ ↦ ⟨x, (pathMap_apply_eq_some_iff _ _ _).mp hx, hfx⟩⟩

/-- Natural transformation `pathMap : Dtry ⟶ Dtry₀` (`directories.tex` line 1110). -/
noncomputable def pathMapNatTrans (Sym : Type u) : dtryFunctor Sym ⟶ dtry0Functor Sym where
  app _ := TypeCat.ofHom pathMap
  naturality _ _ f := by ext (d : Dtry Sym _); exact FinitePartialMap.ext (pathMap_map_apply f d)

@[simp] theorem pathMap_pure_nil {Sym : Type u} {α : Type u} (x : α) :
    (pathMap (some (.pure x) : Dtry Sym α)).1 [] = some x :=
  (pathMap_apply_eq_some_iff (some (.pure x)) [] x).mpr ⟨PUnit.unit, rfl, rfl⟩
@[simp] theorem pathMap_pure_cons {Sym : Type u} {α : Type u} (x : α) (k : Sym) (p : Path Sym) :
    (pathMap (some (.pure x) : Dtry Sym α)).1 (k :: p) = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun y hy ↦ by
    obtain ⟨_, hi, _⟩ := (pathMap_apply_eq_some_iff (some (.pure x)) (k :: p) y).mp hy; cases hi

/-- `pathMap (some (.pure x)) = FinitePartialMap.singleton [] x` (`directories.tex` line 1091). -/
@[simp] theorem pathMap_pure {Sym : Type u} {α : Type u} [DecidableEq Sym] (x : α) :
    pathMap (some (.pure x) : Dtry Sym α) = FinitePartialMap.singleton [] x :=
  FinitePartialMap.ext fun
    | [] => by rw [pathMap_pure_nil, FinitePartialMap.singleton_apply_eq]
    | _ :: _ => by
      rw [pathMap_pure_cons, FinitePartialMap.singleton_apply_ne (List.cons_ne_nil _ _)]

@[simp] theorem pathMap_join_nil {Sym : Type u} {α : Type u}
    (ds : NonEmptyRecord Sym (DtryNE Sym α)) : (pathMap (some (.join ds))).1 [] = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun y hy ↦ by
    rcases ds with ⟨r, f⟩
    obtain ⟨⟨_, _⟩, hi, _⟩ := (pathMap_apply_eq_some_iff (some (.node r f)) [] y).mp hy; cases hi

theorem pathMap_join_cons_eq_some_iff {Sym : Type u} {α : Type u}
    (ds : NonEmptyRecord Sym (DtryNE Sym α)) (k : Sym) (p : Path Sym) (x : α) :
    (pathMap (some (.join ds))).1 (k :: p) = some x ↔
      ∃ hk : k ∈ ds.fst.1, (pathMap (some (ds.snd ⟨k, hk⟩))).1 p = some x := by
  rcases ds with ⟨r, f⟩; change (pathMap (some (.node r f))).1 (k :: p) = some x ↔ _
  rw [pathMap_apply_eq_some_iff]
  exact ⟨fun ⟨⟨⟨k', hk'⟩, rest⟩, hi, hx⟩ ↦ by
    obtain ⟨rfl, hp⟩ := List.cons.inj (hi : k' :: freeLeafPath rest = k :: p)
    exact ⟨hk', (pathMap_apply_eq_some_iff (some (f ⟨k', hk'⟩)) p x).mpr ⟨rest, hp, hx⟩⟩,
   fun ⟨hk, hx⟩ ↦ let ⟨rest, hp, hval⟩ := (pathMap_apply_eq_some_iff (some (f ⟨k, hk⟩)) p x).mp hx
    ⟨⟨⟨k, hk⟩, rest⟩, congrArg (k :: ·) hp, hval⟩⟩

/-- `pathMap` on `Join ds` dispatches on the first symbol (`directories.tex` lines 1094–1106). -/
@[simp] theorem pathMap_join_cons {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (ds : NonEmptyRecord Sym (DtryNE Sym α)) (k : Sym) (p : Path Sym) :
    (pathMap (some (.join ds))).1 (k :: p) =
      (ds.lookup k).bind fun d ↦ (pathMap (some d)).1 p :=
  option_ext fun x ↦ (pathMap_join_cons_eq_some_iff ds k p x).trans <| by
    rw [Option.bind_eq_some_iff]
    change _ ↔ ∃ d, (if hk : k ∈ ds.fst.1 then some (ds.snd ⟨k, hk⟩) else none) = some d ∧ _
    split_ifs with hk
    · exact ⟨fun ⟨_, h⟩ ↦ ⟨_, rfl, h⟩, fun ⟨_, hd, h⟩ ↦ ⟨hk, Option.some.inj hd ▸ h⟩⟩
    · exact ⟨(absurd ·.1 hk), fun ⟨_, h, _⟩ ↦ nomatch h⟩

private lemma freeLeafPath_node_sub {Sym : Type u} {r₁ r₂ : { U : Finset Sym // U.Nonempty }}
    {f₁ : { s : Sym // s ∈ r₁.1 } → DtryNE Sym PUnit.{u + 1}}
    {f₂ : { s : Sym // s ∈ r₂.1 } → DtryNE Sym PUnit.{u + 1}}
    (h : Set.range (@freeLeafPath Sym (.node r₁ f₁)) ⊆
      Set.range (@freeLeafPath Sym (.node r₂ f₂))) :
    ∃ hr : r₁.1 ⊆ r₂.1, ∀ (k : Sym) (hk : k ∈ r₁.1),
      Set.range (@freeLeafPath Sym (f₁ ⟨k, hk⟩)) ⊆ Set.range (@freeLeafPath Sym (f₂ ⟨k, hr hk⟩)) :=
  let hr : r₁.1 ⊆ r₂.1 := fun k hk ↦ by
    obtain ⟨rest⟩ := freeLeafPos_nonempty (f₁ ⟨k, hk⟩)
    obtain ⟨⟨⟨k', hk'⟩, _⟩, heq⟩ := h ⟨⟨⟨k, hk⟩, rest⟩, rfl⟩
    obtain ⟨rfl, _⟩ := List.cons.inj (heq : k' :: _ = k :: _); exact hk'
  ⟨hr, fun k hk p ⟨rest, hrest⟩ ↦ by
    obtain ⟨⟨⟨k', hk'⟩, rest'⟩, heq⟩ := h ⟨⟨⟨k, hk⟩, rest⟩, rfl⟩
    obtain ⟨hk_eq, hr'⟩ := List.cons.inj (heq : k' :: freeLeafPath rest' = k :: freeLeafPath rest)
    cases (Subtype.ext hk_eq : (⟨k', hk'⟩ : { s : Sym // s ∈ r₂.1 }) = ⟨k, hr hk⟩)
    exact ⟨rest', hr'.trans hrest⟩⟩

private lemma freeLeafPath_range_inj {Sym : Type u} :
    ∀ {u₁ u₂ : DtryNE Sym PUnit.{u + 1}},
      Set.range (@freeLeafPath Sym u₁) = Set.range (@freeLeafPath Sym u₂) → u₁ = u₂
  | .pure v₁, .pure v₂, _ => congrArg FreeTree.pure (Subsingleton.elim v₁ v₂)
  | .pure _, .node r₂ _, h => False.elim <| by
    obtain ⟨k, hk⟩ := r₂.2; obtain ⟨rest⟩ := freeLeafPos_nonempty _
    cases (h ▸ Set.mem_range_self (⟨⟨k, hk⟩, rest⟩ : FreeLeafPos _ (.node r₂ _))).choose_spec
  | .node r₁ _, .pure _, h => False.elim <| by
    obtain ⟨k, hk⟩ := r₁.2; obtain ⟨rest⟩ := freeLeafPos_nonempty _
    cases (h.symm ▸ Set.mem_range_self (⟨⟨k, hk⟩, rest⟩ : FreeLeafPos _ (.node r₁ _))).choose_spec
  | .node r₁ _, .node r₂ _, h => by
    obtain ⟨h12, hf12⟩ := freeLeafPath_node_sub h.subset
    obtain ⟨h21, hf21⟩ := freeLeafPath_node_sub h.symm.subset
    cases Subtype.ext (Finset.Subset.antisymm h12 h21)
    exact congrArg (FreeTree.node r₁) (funext fun ⟨k, hk⟩ ↦
      freeLeafPath_range_inj (Set.Subset.antisymm (hf12 k hk) (hf21 k hk)))

/-- `pathMap` is injective (`directories.tex` line 1111), unconditionally without `[DecidableEq]`
or `[Nonempty α]`. -/
theorem pathMap_injective (Sym : Type u) (α : Type u) : Function.Injective (@pathMap Sym α) := by
  intro d₁ d₂ h; apply (dtryObjEquivContainer Sym α).injective
  have hrng : Set.range (@dtryLeafPath Sym (dtryObjEquivContainer Sym α d₁).fst) =
      Set.range (@dtryLeafPath Sym (dtryObjEquivContainer Sym α d₂).fst) := Set.ext fun p ↦ by
    rw [Set.mem_range, Set.mem_range, ← pathMap_apply_isSome_iff d₁,
      ← pathMap_apply_isSome_iff d₂, h]
  have h1 := pathMap_apply_dtryLeafPath d₁; have h2 := pathMap_apply_dtryLeafPath d₂
  rcases hc₁ : dtryObjEquivContainer Sym α d₁ with ⟨s₁, g₁⟩
  rcases hc₂ : dtryObjEquivContainer Sym α d₂ with ⟨s₂, g₂⟩
  rw [hc₁] at hrng h1; rw [hc₂] at hrng h2
  have hs : s₁ = s₂ := by
    rcases s₁ with _ | t₁ <;> rcases s₂ with _ | t₂
    · rfl
    · exact let ⟨i⟩ := freeLeafPos_nonempty t₂
        PEmpty.elim (hrng ▸ Set.mem_range_self (i : DtryLeafPos Sym (some t₂))).choose
    · exact let ⟨i⟩ := freeLeafPos_nonempty t₁
        PEmpty.elim (hrng.symm ▸ Set.mem_range_self (i : DtryLeafPos Sym (some t₁))).choose
    · exact congrArg some (freeLeafPath_range_inj hrng)
  subst hs; exact congrArg (PFunctor.Obj.mk (P := dtryContainer Sym) s₁) (funext fun i ↦
    Option.some.inj ((h1 i).symm.trans
      ((congrArg (fun m : Dtry0 Sym α ↦ m.1 (dtryLeafPath i)) h).trans (h2 i))))

/-- Proposition 1119 (`directories.tex` lines 1119–1126): `pathMap d` has prefix-free support. -/
theorem isPrefixFreeSet_support_pathMap {Sym : Type u} {α : Type u} (d : Dtry Sym α) :
    IsPrefixFreeSet { p : Path Sym | ((pathMap d).1 p).isSome } := fun p p' hp hp' hne ↦ by
  obtain ⟨i, rfl⟩ := (pathMap_apply_isSome_iff d p).mp hp
  obtain ⟨j, rfl⟩ := (pathMap_apply_isSome_iff d p').mp hp'
  exact not_isPrefix_dtryLeafPath fun hij ↦ hne (congrArg dtryLeafPath hij)

/-! ### Proposition 1128: Haskell API, `fromPathMap`, and Polynomial Equivalence -/

/-- Prefix all paths in a non-empty directory `d` by key `k` (`directories.tex` lines 1145–1147). -/
@[expose] def DtryNE.prefix' {Sym : Type u} {α : Type u} (k : Sym) (d : DtryNE Sym α) :
    DtryNE Sym α :=
  .join (NonEmptyRecord.singleton k d)
/-- Prefix all paths in a directory `d` by key `k` (`directories.tex` lines 1149–1155). -/
@[expose] def Dtry.prefix {Sym : Type u} {α : Type u} (k : Sym) (d : Dtry Sym α) : Dtry Sym α :=
  Option.map (DtryNE.prefix' k) d
/-- Non-empty singleton directory containing `(p, x)` (`directories.tex` line 1166). -/
@[expose] def DtryNE.singleton' {Sym : Type u} {α : Type u} : Path Sym → α → DtryNE Sym α
  | [], x => .pure x | k :: ks, x => DtryNE.prefix' k (DtryNE.singleton' ks x)
/-- Singleton directory containing `(p, x)` (`directories.tex` line 1179). -/
@[expose] def Dtry.singleton {Sym : Type u} {α : Type u} (p : Path Sym) (x : α) : Dtry Sym α :=
  some (DtryNE.singleton' p x)

/-- Attempt to insert `(p, x)` into `d : DtryNE Sym α` (`directories.tex` lines 1200–1232). -/
def DtryNE.insert' {Sym : Type u} {α : Type u} [DecidableEq Sym] :
    Path Sym → α → DtryNE Sym α → Option (DtryNE Sym α)
  | _, _, .pure _ => none | [], _, .node _ _ => none
  | k :: ks, x, .node r f =>
    let ds : NonEmptyRecord Sym (DtryNE Sym α) := PFunctor.Obj.mk r f
    if hk : k ∈ r.1 then (DtryNE.insert' ks x (f ⟨k, hk⟩)).map fun d' ↦ .join (ds.insert k d')
    else some (.join (ds.insert k (DtryNE.singleton' ks x)))

/-- Attempt to insert `(p, x)` into `d : Dtry Sym α` (`directories.tex` lines 1234–1250). -/
def Dtry.insert {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (p : Path Sym) (x : α) (d : Dtry Sym α) : Option (Dtry Sym α) :=
  match d with | none => some (Dtry.singleton p x) | some dne => (DtryNE.insert' p x dne).map some

/-- Sequentially insert `(path, value)` pairs into `d` (`directories.tex` lines 1264–1282). -/
def insertPaths {Sym : Type u} {α : Type u} [DecidableEq Sym] :
    List (Path Sym × α) → Dtry Sym α → Option (Dtry Sym α)
  | [], d => some d | (p, x) :: pairs, d => (Dtry.insert p x d).bind (insertPaths pairs)

/-- Partial inverse `fromPathMap : Dtry₀ Sym α → Option (Dtry Sym α)`
(`directories.tex` line 1286). -/
noncomputable def fromPathMap {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (d₀ : Dtry0 Sym α) : Option (Dtry Sym α) :=
  insertPaths (d₀.2.toFinset.toList.attach.map fun ⟨p, hp⟩ ↦
    (p, Option.get (d₀.1 p)
      (Set.mem_ofPred_eq.mp (d₀.2.mem_toFinset.mp (Finset.mem_toList.mp hp))))) Dtry.empty

@[simp] theorem pathMap_prefix_nil {Sym : Type u} {α : Type u} (k : Sym) (d : Dtry Sym α) :
    (pathMap (Dtry.prefix k d)).1 [] = none :=
  match d with | none => pathMap_none_apply [] | some _ => pathMap_join_nil _

@[simp] theorem pathMap_prefix_cons {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (k : Sym) (d : Dtry Sym α) (k' : Sym) (qs : Path Sym) :
    (pathMap (Dtry.prefix k d)).1 (k' :: qs) = if k' = k then (pathMap d).1 qs else none := by
  cases d with
  | none =>
    change (pathMap (none : Dtry Sym α)).1 _ = _; rw [pathMap_none_apply, pathMap_none_apply]
    split_ifs <;> rfl
  | some _ =>
    refine option_ext fun x ↦ (pathMap_join_cons_eq_some_iff _ k' qs x).trans ?_
    split_ifs with h
    · subst h; exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Finset.mem_singleton_self k', hx⟩⟩
    · exact ⟨fun ⟨hk', _⟩ ↦ absurd (Finset.mem_singleton.mp hk') h, (nomatch ·)⟩

@[simp] theorem pathMap_singleton {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (p : Path Sym) (x : α) : pathMap (Dtry.singleton p x) = FinitePartialMap.singleton p x := by
  induction p with
  | nil => exact pathMap_pure x
  | cons k ks ih =>
    refine FinitePartialMap.ext fun
      | [] => by
        change (pathMap (Dtry.prefix k (Dtry.singleton ks x))).1 [] =
          if [] = k :: ks then some x else none
        rw [pathMap_prefix_nil, ite_eq_right (List.cons_ne_nil _ _).symm]
      | k' :: qs => by
        change (pathMap (Dtry.prefix k (Dtry.singleton ks x))).1 (k' :: qs) =
          if k' :: qs = k :: ks then some x else none
        rw [pathMap_prefix_cons, ih]
        change (if k' = k then if qs = ks then some x else none else none) = _
        by_cases hk : k' = k <;> by_cases hq : qs = ks <;> simp [hk, hq]

private lemma pathMap_join_insert_apply {Sym α : Type u} [DecidableEq Sym]
    (r : (neRecordPFunctor Sym).A) (f : (neRecordPFunctor Sym).B r → DtryNE Sym α)
    (k : Sym) (ks : Path Sym) (x : α) (d' : DtryNE Sym α)
    (hd' : pathMap (some d') = if hk : k ∈ r.1 then (pathMap (some (f ⟨k, hk⟩))).insert ks x
      else FinitePartialMap.singleton ks x) :
    let ds : NonEmptyRecord Sym (DtryNE Sym α) := PFunctor.Obj.mk r f
    pathMap (some (.join (ds.insert k d'))) = (pathMap (some (.join ds))).insert (k :: ks) x := by
  intro ds; refine FinitePartialMap.ext fun
    | [] => by
      change (pathMap _).1 [] = if [] = k :: ks then some x else (pathMap (some (.join ds))).1 []
      rw [pathMap_join_nil, pathMap_join_nil, ite_eq_right (List.cons_ne_nil k ks).symm]
    | k' :: qs => option_ext fun y ↦ (pathMap_join_cons_eq_some_iff _ k' qs y).trans <| by
      change _ ↔ (if k' :: qs = k :: ks then some x else (pathMap (some (.join ds))).1 _) = some y
      by_cases hkk' : k' = k
      · subst hkk'
        have hsnd : (ds.insert k' d').snd ⟨k', Finset.mem_insert_self k' r.1⟩ = d' :=
          dite_eq_left_of_eq_true (eq_true rfl)
        have hy : (pathMap (some d')).1 qs = some y ↔ (if k' :: qs = k' :: ks then some x
            else (pathMap (some (.join ds))).1 (k' :: qs)) = some y := by
          rw [hd']; by_cases hqs : qs = ks
          · subst hqs; rw [ite_eq_left rfl]; split_ifs with hk
            · change (if qs = qs then some x else _) = some y ↔ _; rw [ite_eq_left rfl]
            · change (if qs = qs then some x else none) = some y ↔ _; rw [ite_eq_left rfl]
          · rw [ite_eq_right fun h ↦ hqs (List.cons.inj h).2, pathMap_join_cons_eq_some_iff]
            by_cases hk : k' ∈ r.1
            · rw [dite_eq_left_of_eq_true (eq_true hk)]
              change (if qs = ks then some x else (pathMap (some (f ⟨k', hk⟩))).1 qs) = some y ↔ _
              rw [ite_eq_right hqs]; exact ⟨fun h ↦ ⟨hk, h⟩, fun ⟨_, h⟩ ↦ h⟩
            · rw [dite_eq_right_of_eq_false (eq_false hk)]
              change (if qs = ks then some x else none) = some y ↔ _
              rw [ite_eq_right hqs]; exact ⟨(nomatch ·), fun ⟨h', _⟩ ↦ absurd h' hk⟩
        exact ⟨fun ⟨_, h⟩ ↦ hy.mp (hsnd ▸ h),
          fun h ↦ ⟨Finset.mem_insert_self k' r.1, hsnd.symm ▸ hy.mpr h⟩⟩
      · rw [ite_eq_right fun h ↦ hkk' (List.cons.inj h).1, pathMap_join_cons_eq_some_iff]
        refine ⟨fun ⟨hk', h⟩ ↦ ⟨(Finset.mem_insert.mp hk').resolve_left hkk', ?_⟩,
          fun ⟨hk, h⟩ ↦ ⟨Finset.mem_insert_of_mem hk, ?_⟩⟩
        · exact (dite_eq_right_of_eq_false (eq_false hkk') : (ds.insert k d').snd ⟨k', hk'⟩ = _) ▸ h
        · change (pathMap (some (if ht : k' = k then d'
              else f ⟨k', hk⟩))).1 qs = some y
          rw [dite_eq_right_of_eq_false (eq_false hkk')]; exact h

private lemma pathMap_join_cons_isSome_iff {Sym α : Type u}
    (ds : NonEmptyRecord Sym (DtryNE Sym α)) (k : Sym) (p : Path Sym) :
    ((pathMap (some (.join ds))).1 (k :: p)).isSome ↔
      ∃ hk : k ∈ ds.fst.1, ((pathMap (some (ds.snd ⟨k, hk⟩))).1 p).isSome := by
  simp only [Option.isSome_iff_exists, pathMap_join_cons_eq_some_iff]
  exact ⟨fun ⟨x, hk, hx⟩ ↦ ⟨hk, x, hx⟩, fun ⟨hk, x, hx⟩ ↦ ⟨x, hk, hx⟩⟩

private lemma dtryNE_insert'_spec {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (p : Path Sym) (x : α) (dne : DtryNE Sym α) :
    ((DtryNE.insert' p x dne).isSome ↔
      ∀ q, ((pathMap (some dne)).1 q).isSome → ¬ (p <+: q) ∧ ¬ (q <+: p)) ∧
    (∀ dne', DtryNE.insert' p x dne = some dne' →
      pathMap (some dne') = (pathMap (some dne)).insert p x) := by
  induction dne generalizing p with
  | pure y =>
    rw [show DtryNE.insert' p x (.pure y) = none by cases p <;> rfl]
    exact ⟨⟨Bool.noConfusion, fun h ↦ False.elim
      ((h [] (by rw [pathMap_pure_nil]; rfl)).2 List.nil_prefix)⟩, fun _ h ↦ nomatch h⟩
  | node r f ih =>
    cases p with
    | nil =>
      rw [show DtryNE.insert' [] x (.node r f) = none from rfl]
      refine ⟨⟨Bool.noConfusion, fun h ↦ False.elim ?_⟩, fun _ h ↦ nomatch h⟩
      obtain ⟨k, hk⟩ := r.2; obtain ⟨rest⟩ := freeLeafPos_nonempty (freeTreeShape (f ⟨k, hk⟩))
      exact (h (k :: freeLeafPath rest)
        ((pathMap_apply_isSome_iff _ _).mpr ⟨⟨⟨k, hk⟩, rest⟩, rfl⟩)).1 List.nil_prefix
    | cons k ks =>
      let ds : NonEmptyRecord Sym (DtryNE Sym α) := PFunctor.Obj.mk r f
      by_cases hk : k ∈ r.1
      · have hdef : DtryNE.insert' (k :: ks) x (.node r f) =
            (DtryNE.insert' ks x (f ⟨k, hk⟩)).map fun d' ↦ .join (ds.insert k d') :=
          dite_eq_left_of_eq_true (eq_true hk)
        have hih := ih ⟨k, hk⟩ ks; refine ⟨?_, fun dne' hdne' ↦ ?_⟩
        · rw [hdef, Option.isSome_map, hih.1]; refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
          · cases q with
            | nil =>
              change ((pathMap (some (.join ds))).1 []).isSome = true at hq
              rw [pathMap_join_nil] at hq; cases hq
            | cons k' qs =>
              obtain ⟨_, hq'⟩ := (pathMap_join_cons_isSome_iff ds k' qs).mp hq
              by_cases hkk' : k' = k
              · subst hkk'; simpa [List.cons_prefix_cons] using h qs hq'
              · simp [List.cons_prefix_cons, hkk', Ne.symm hkk']
          · simpa [List.cons_prefix_cons] using
              h (k :: q) ((pathMap_join_cons_isSome_iff ds k q).mpr ⟨hk, hq⟩)
        · rw [hdef] at hdne'; obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp hdne'
          exact pathMap_join_insert_apply r f k ks x d'
            (by rw [dite_eq_left_of_eq_true (eq_true hk)]; exact hih.2 d' hd')
      · have hdef : DtryNE.insert' (k :: ks) x (.node r f) =
            some (.join (ds.insert k (DtryNE.singleton' ks x))) :=
          dite_eq_right_of_eq_false (eq_false hk)
        refine ⟨?_, fun dne' hdne' ↦ ?_⟩
        · rw [hdef]; refine ⟨fun _ q hq ↦ ?_, fun _ ↦ rfl⟩; cases q with
          | nil =>
            change ((pathMap (some (.join ds))).1 []).isSome = true at hq
            rw [pathMap_join_nil] at hq; cases hq
          | cons k' qs =>
            obtain ⟨hk', _⟩ := (pathMap_join_cons_isSome_iff ds k' qs).mp hq
            have hne : k ≠ k' := fun heq ↦ hk (heq ▸ hk')
            simp [List.cons_prefix_cons, hne, hne.symm]
        · rw [hdef] at hdne'; cases hdne'; exact pathMap_join_insert_apply r f k ks x _
            (by rw [dite_eq_right_of_eq_false (eq_false hk)]; exact pathMap_singleton ks x)

/-- `Dtry.insert p x d` succeeds iff `p` is prefix-incomparable with every path in `pathMap d`
(`directories.tex` lines 1185 and 1292). -/
theorem Dtry.insert_isSome_iff {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (p : Path Sym) (x : α) (d : Dtry Sym α) :
    (Dtry.insert p x d).isSome ↔
      ∀ q, ((pathMap d).1 q).isSome → ¬ (p <+: q) ∧ ¬ (q <+: p) := by
  cases d with
  | none => refine ⟨fun _ q hq ↦ ?_, fun _ ↦ rfl⟩; rw [pathMap_none_apply] at hq; cases hq
  | some dne =>
    change ((DtryNE.insert' p x dne).map some).isSome ↔ _
    rw [Option.isSome_map]; exact (dtryNE_insert'_spec p x dne).1

/-- When `Dtry.insert p x d = some d'`, `pathMap d' = (pathMap d).insert p x`
(`directories.tex` line 1292). -/
theorem pathMap_Dtry_insert {Sym : Type u} {α : Type u} [DecidableEq Sym]
    {p : Path Sym} {x : α} {d d' : Dtry Sym α} (h : Dtry.insert p x d = some d') :
    pathMap d' = (pathMap d).insert p x := by
  cases d with
  | none =>
    cases (h : some (Dtry.singleton p x) = some d'); rw [pathMap_singleton]
    refine FinitePartialMap.ext fun q ↦ ?_
    change (if q = p then some x else none) =
      if q = p then some x else (pathMap (none : Dtry Sym α)).1 q
    rw [pathMap_none_apply]
  | some dne =>
    obtain ⟨dne', hdne', rfl⟩ :=
      Option.map_eq_some_iff.mp (h : (DtryNE.insert' p x dne).map some = _)
    exact (dtryNE_insert'_spec p x dne).2 dne' hdne'

private lemma insertPaths_of_prefixFree {Sym : Type u} {α : Type u} [DecidableEq Sym] :
    ∀ (pairs : List (Path Sym × α)) (d : Dtry Sym α), (pairs.map Prod.fst).Nodup →
      IsPrefixFreeSet ({ p | ((pathMap d).1 p).isSome } ∪ { p | ∃ x, (p, x) ∈ pairs }) →
      (∀ p x, (p, x) ∈ pairs → ¬ ((pathMap d).1 p).isSome) →
      ∃ d' : Dtry Sym α, insertPaths pairs d = some d' ∧
        ∀ q, ((∀ x, (q, x) ∉ pairs) → (pathMap d').1 q = (pathMap d).1 q) ∧
          (∀ x, (q, x) ∈ pairs → (pathMap d').1 q = some x)
  | [], d, _, _, _ => ⟨d, rfl, fun _ ↦ ⟨fun _ ↦ rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩⟩
  | (p, x) :: rest, d, hnodup, hpf, hdisj => by
    obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp <| (Dtry.insert_isSome_iff p x d).mpr fun q hq ↦
      have hne : p ≠ q := fun heq ↦ hdisj p x List.mem_cons_self (heq ▸ hq)
      ⟨hpf (Or.inr ⟨x, List.mem_cons_self⟩) (Or.inl hq) hne,
       hpf (Or.inl hq) (Or.inr ⟨x, List.mem_cons_self⟩) hne.symm⟩
    have hpm1 : ∀ q, (pathMap d₁).1 q = if q = p then some x else (pathMap d).1 q := fun q ↦
      congrArg (fun m : Dtry0 Sym α ↦ m.1 q) (pathMap_Dtry_insert hd₁)
    obtain ⟨hp_notin, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hmem1 : ∀ q, ((pathMap d₁).1 q).isSome → q = p ∨ ((pathMap d).1 q).isSome := fun q hq ↦ by
      rw [hpm1] at hq
      by_cases hqp : q = p <;> [exact Or.inl hqp; exact Or.inr (by rwa [ite_eq_right hqp] at hq)]
    obtain ⟨d', hd', hspec⟩ := insertPaths_of_prefixFree rest d₁ hnodup'
      (fun q₁ q₂ h₁ h₂ ↦ hpf
        (h₁.elim (fun h ↦ (hmem1 _ h).elim (· ▸ Or.inr ⟨x, List.mem_cons_self⟩) Or.inl)
          fun ⟨y, hy⟩ ↦ Or.inr ⟨y, List.mem_cons_of_mem _ hy⟩)
        (h₂.elim (fun h ↦ (hmem1 _ h).elim (· ▸ Or.inr ⟨x, List.mem_cons_self⟩) Or.inl)
          fun ⟨y, hy⟩ ↦ Or.inr ⟨y, List.mem_cons_of_mem _ hy⟩))
      fun q y hqy hs ↦ (hmem1 q hs).elim
        (fun hqp ↦ hp_notin (List.mem_map.mpr ⟨(q, y), hqy, hqp⟩))
        (hdisj q y (List.mem_cons_of_mem _ hqy))
    refine ⟨d', ?_, fun q ↦ ⟨fun hnot ↦ ?_, fun y hy ↦ ?_⟩⟩
    · change (Dtry.insert p x d).bind (insertPaths rest) = some d'; rw [hd₁, Option.bind_some, hd']
    · rw [(hspec q).1 fun z hz ↦ hnot z (List.mem_cons_of_mem _ hz), hpm1,
        ite_eq_right fun hqp : q = p ↦ hnot x (hqp ▸ List.mem_cons_self)]
    · rcases List.mem_cons.mp hy with heq | hrest
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [(hspec q).1 fun z hz ↦ hp_notin (List.mem_map.mpr ⟨(q, z), hz, rfl⟩), hpm1,
          ite_eq_left rfl]
      · exact (hspec q).2 y hrest

private lemma insertPaths_empty_of_prefixFree {Sym α : Type u} [DecidableEq Sym]
    (pairs : List (Path Sym × α)) (hnodup : (pairs.map Prod.fst).Nodup)
    (hpf : IsPrefixFreeSet { p | ∃ y, (p, y) ∈ pairs }) :
    ∃ d : Dtry Sym α, insertPaths pairs Dtry.empty = some d ∧
      ∀ q, ((∀ x, (q, x) ∉ pairs) → (pathMap d).1 q = none) ∧
        (∀ x, (q, x) ∈ pairs → (pathMap d).1 q = some x) :=
  let ⟨d, hd, hspec⟩ := insertPaths_of_prefixFree pairs Dtry.empty hnodup
    (fun _ _ h₁ h₂ ↦ hpf (h₁.elim (fun hq ↦ by rw [pathMap_empty] at hq; cases hq) id)
      (h₂.elim (fun hq ↦ by rw [pathMap_empty] at hq; cases hq) id))
    fun _ _ _ hs ↦ by rw [pathMap_empty] at hs; cases hs
  ⟨d, hd, fun q ↦ ⟨fun hn ↦ ((hspec q).1 hn).trans (pathMap_none_apply q), (hspec q).2⟩⟩

/-- Proposition 1128 (`directories.tex` lines 1294–1296): `fromPathMap` succeeds on any
prefix-free `d₀ : Dtry₀ Sym α` and yields `d` with `pathMap d = d₀`. -/
theorem fromPathMap_of_isPrefixFree {Sym : Type u} {α : Type u} [DecidableEq Sym]
    {d₀ : Dtry0 Sym α} (h : IsPrefixFreeSet { p | (d₀.1 p).isSome }) :
    ∃ d : Dtry Sym α, fromPathMap d₀ = some d ∧ pathMap d = d₀ := by
  let pairs : List (Path Sym × α) := d₀.2.toFinset.toList.attach.map fun ⟨p, hp⟩ ↦
    (p, Option.get (d₀.1 p) (Set.mem_ofPred_eq.mp (d₀.2.mem_toFinset.mp (Finset.mem_toList.mp hp))))
  have hmem : ∀ q y, (q, y) ∈ pairs ↔ d₀.1 q = some y := fun q y ↦ by
    simp only [pairs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, hpeq⟩ ↦
        (Prod.mk.inj hpeq).1 ▸ (Prod.mk.inj hpeq).2 ▸ (Option.some_get _).symm,
      fun hq ↦ ⟨q, Finset.mem_toList.mpr (d₀.2.mem_toFinset.mpr (by simp [hq])),
        Prod.ext rfl (Option.some.inj ((Option.some_get _).trans hq))⟩⟩
  have hnodup : (pairs.map Prod.fst).Nodup := by
    rw [show pairs.map Prod.fst = d₀.2.toFinset.toList by simp [pairs, List.map_map, Function.comp]]
    exact Finset.nodup_toList _
  obtain ⟨d, hd, hspec⟩ := insertPaths_empty_of_prefixFree pairs hnodup fun q₁ q₂ ⟨y₁, h₁⟩
    ⟨y₂, h₂⟩ ↦ h (Option.isSome_iff_exists.mpr ⟨y₁, (hmem q₁ y₁).mp h₁⟩)
      (Option.isSome_iff_exists.mpr ⟨y₂, (hmem q₂ y₂).mp h₂⟩)
  refine ⟨d, hd, FinitePartialMap.ext fun q ↦ ?_⟩
  rcases hq : d₀.1 q with _ | y
  · exact (hspec q).1 fun z hz ↦ by rw [(hmem q z).mp hz] at hq; cases hq
  · exact (hspec q).2 y ((hmem q y).mpr hq)

/-- Proposition 1128 (`directories.tex` lines 1294–1296): `fromPathMap (pathMap d) = some d`. -/
@[simp] theorem fromPathMap_pathMap {Sym : Type u} {α : Type u} [DecidableEq Sym]
    (d : Dtry Sym α) : fromPathMap (pathMap d) = some d :=
  let ⟨_, hd', hpm⟩ := fromPathMap_of_isPrefixFree (isPrefixFreeSet_support_pathMap d)
  pathMap_injective Sym α hpm ▸ hd'

/-- Proposition 1119 (`directories.tex` lines 1119–1126): `Set.range pathMap` consists precisely of
all `d₀ : Dtry₀ Sym α` with prefix-free support (without `[DecidableEq Sym]`). -/
theorem range_pathMap (Sym : Type u) (α : Type u) :
    Set.range (@pathMap Sym α) =
      { d₀ : Dtry0 Sym α | IsPrefixFreeSet { p : Path Sym | (d₀.1 p).isSome } } := by
  classical
  ext d₀
  exact ⟨fun ⟨d, hd⟩ ↦ hd ▸ isPrefixFreeSet_support_pathMap d,
    fun h ↦ let ⟨d, _, hpm⟩ := fromPathMap_of_isPrefixFree h; ⟨d, hpm⟩⟩

private lemma prefixFreeObj_ext {Sym X : Type u} {U₁ U₂ : (prefixFreePFunctor Sym).A}
    {f₁ : (prefixFreePFunctor Sym).B U₁ → X} {f₂ : (prefixFreePFunctor Sym).B U₂ → X}
    (hU : U₁.1 = U₂.1)
    (hf : ∀ (p : Path Sym) (hp₁ : p ∈ U₁.1) (hp₂ : p ∈ U₂.1), f₁ ⟨p, hp₁⟩ = f₂ ⟨p, hp₂⟩) :
    PFunctor.Obj.mk (P := prefixFreePFunctor Sym) U₁ f₁ =
      PFunctor.Obj.mk (P := prefixFreePFunctor Sym) U₂ f₂ := by
  cases Subtype.ext hU; exact congrArg (PFunctor.Obj.mk (P := prefixFreePFunctor Sym) U₁)
    (funext fun ⟨p, hp⟩ ↦ hf p hp hp)

lemma mem_pathMap_support {Sym α : Type u} {d : Dtry Sym α} {p : Path Sym} :
    p ∈ (pathMap d).2.toFinset ↔ ((pathMap d).1 p).isSome = true :=
  (pathMap d).2.mem_toFinset.trans (by rw [Set.mem_ofPred_eq])

private noncomputable def prefixFreeToDtry0 {Sym α : Type u}
    (o : (prefixFreePFunctor Sym).Obj α) : Dtry0 Sym α :=
  ⟨fun p ↦ @dite (Option α) (p ∈ o.fst.1) (Classical.propDecidable _)
      (fun hp ↦ some (o.snd ⟨p, hp⟩)) (fun _ ↦ none),
    (o.fst.1 : Set (Path Sym)).toFinite.subset fun _ hp ↦ (prop_dite_some_isSome _).mp hp⟩

/-- Equivalence `Dtry Sym α ≃ (prefixFreePFunctor Sym).Obj α` (`directories.tex` Proposition 1128
and line 1299), constructed without `[DecidableEq Sym]`. -/
@[expose] noncomputable def dtryEquivPrefixFree (Sym : Type u) (α : Type u) :
    Dtry Sym α ≃ (prefixFreePFunctor Sym).Obj α :=
  Equiv.ofBijective
    (fun d ↦ PFunctor.Obj.mk ⟨(pathMap d).2.toFinset, fun _ _ hp hp' ↦
        isPrefixFreeSet_support_pathMap d (mem_pathMap_support.mp hp) (mem_pathMap_support.mp hp')⟩
      fun ⟨p, hp⟩ ↦ Option.get ((pathMap d).1 p) (mem_pathMap_support.mp hp))
    ⟨fun d₁ d₂ h ↦ pathMap_injective Sym α <| FinitePartialMap.ext fun p ↦ by
      have hU : (pathMap d₁).2.toFinset = (pathMap d₂).2.toFinset :=
        congrArg (fun o : (prefixFreePFunctor Sym).Obj α ↦ o.fst.1) h
      by_cases hp₁ : p ∈ (pathMap d₁).2.toFinset
      · have hsnd : ∀ {a b : (prefixFreePFunctor Sym).Obj α} (_ : a = b) (ha : p ∈ a.fst.1)
            (hb : p ∈ b.fst.1), a.snd ⟨p, ha⟩ = b.snd ⟨p, hb⟩ := by rintro a _ rfl _ _; rfl
        have hp₂ : p ∈ (pathMap d₂).2.toFinset := hU ▸ hp₁
        exact (Option.some_get _).symm.trans
          ((congrArg some (hsnd h hp₁ hp₂)).trans (Option.some_get _))
      · have hp₂ : p ∉ (pathMap d₂).2.toFinset := hU ▸ hp₁
        rw [mem_pathMap_support, Option.not_isSome_iff_eq_none] at hp₁ hp₂
        exact hp₁.trans hp₂.symm,
     fun o ↦ by
      obtain ⟨d, hd⟩ : prefixFreeToDtry0 o ∈ Set.range (@pathMap Sym α) :=
        (range_pathMap Sym α).symm ▸ fun _ _ h₁ h₂ ↦
          o.fst.2 ((prop_dite_some_isSome _).mp h₁) ((prop_dite_some_isSome _).mp h₂)
      refine ⟨d, prefixFreeObj_ext (Finset.ext fun p ↦ ?_) fun p _ hp₂ ↦ ?_⟩
      · rw [mem_pathMap_support, hd]; exact prop_dite_some_isSome _
      · exact Option.some.inj ((Option.some_get _).trans
          ((congrArg (fun m : Dtry0 Sym α ↦ m.1 p) hd).trans
            (dite_eq_left_of_eq_true (eq_true hp₂))))⟩

/-- Pointwise naturality of `dtryEquivPrefixFree` on `Option.map ∘ FreeTree.map`. -/
theorem dtryEquivPrefixFree_map {Sym X Y : Type u} (f : X → Y) (d : Dtry Sym X) :
    dtryEquivPrefixFree Sym Y (Option.map (FreeTree.map f) d) =
      (prefixFreePFunctor Sym).map f (dtryEquivPrefixFree Sym X d) :=
  prefixFreeObj_ext (Finset.ext fun p ↦ by
      change p ∈ (pathMap (Option.map (FreeTree.map f) d)).2.toFinset ↔
        p ∈ (pathMap d).2.toFinset
      rw [mem_pathMap_support, mem_pathMap_support, pathMap_map_apply f d p, Option.isSome_map])
    fun p hp₁ hp₂ ↦ Option.some.inj ((Option.some_get (mem_pathMap_support.mp hp₁)).trans
      ((pathMap_map_apply f d p).trans
        (congrArg (Option.map f) (Option.some_get (mem_pathMap_support.mp hp₂)).symm)))

/-- Natural isomorphism `dtryFunctor Sym ≅ toFunctor (prefixFreePFunctor Sym)`
(`directories.tex` Proposition 1128 and line 1299). -/
noncomputable def dtryFunctorIsoPrefixFree (Sym : Type u) :
    dtryFunctor Sym ≅ toFunctor (prefixFreePFunctor Sym) :=
  NatIso.ofComponents (fun X ↦ ⟨TypeCat.ofHom (dtryEquivPrefixFree Sym X),
      TypeCat.ofHom (dtryEquivPrefixFree Sym X).symm,
      by ext d; exact (dtryEquivPrefixFree Sym X).left_inv d,
      by ext x; exact (dtryEquivPrefixFree Sym X).right_inv x⟩)
    fun f ↦ by ext d; exact dtryEquivPrefixFree_map f d

/-! ### Prefix-Free Concatenation, Monad Multiplication, and Lexicographic Order -/

/-- Underlying finite set `{ n ++ m | n ∈ U, m ∈ V n }` of concatenated paths. -/
@[expose] noncomputable def prefixFreeConcatFinset {Sym : Type u} (U : (prefixFreePFunctor Sym).A)
    (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A) : Finset (Path Sym) :=
  let _ := Classical.decEq Sym; U.1.attach.biUnion fun n ↦ (V n).1.image (n.1 ++ ·)

theorem mem_prefixFreeConcatFinset {Sym : Type u} (U : (prefixFreePFunctor Sym).A)
    (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A) (p : Path Sym) :
    p ∈ prefixFreeConcatFinset U V ↔
      ∃ (n : (prefixFreePFunctor Sym).B U) (m : (prefixFreePFunctor Sym).B (V n)),
        n.1 ++ m.1 = p := by
  classical
  change p ∈ U.1.attach.biUnion (fun n ↦ (V n).1.image (n.1 ++ ·)) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image]
  exact ⟨fun ⟨n, m, hm, h⟩ ↦ ⟨n, ⟨m, hm⟩, h⟩, fun ⟨n, ⟨m, hm⟩, h⟩ ↦ ⟨n, m, hm, h⟩⟩

private lemma prefixFreeConcat_split_eq_of_isPrefix {Sym : Type u}
    {U : (prefixFreePFunctor Sym).A} {V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A}
    {n₁ n₂ : (prefixFreePFunctor Sym).B U} {m₁ : (prefixFreePFunctor Sym).B (V n₁)}
    {m₂ : (prefixFreePFunctor Sym).B (V n₂)} (hpref : n₁.1 ++ m₁.1 <+: n₂.1 ++ m₂.1) :
    n₁ = n₂ ∧ m₁.1 = m₂.1 := by
  have hn : n₁ = n₂ := Subtype.ext <| (le_total n₁.1.length n₂.1.length).elim
    (fun h ↦ U.2.eq_of_isPrefix n₁.2 n₂.2
      ((List.isPrefix_append_of_length h).mp ((List.prefix_append n₁.1 m₁.1).trans hpref)))
    fun h ↦ (U.2.eq_of_isPrefix n₂.2 n₁.2 <| by
      rw [List.prefix_iff_eq_take.mp (List.prefix_append n₂.1 m₂.1),
        List.prefix_iff_eq_take.mp ((List.prefix_append n₁.1 m₁.1).trans hpref)]
      exact List.take_prefix_take_left h).symm
  subst hn
  exact ⟨rfl, (V n₁).2.eq_of_isPrefix m₁.2 m₂.2 ((List.prefix_append_right_inj n₁.1).mp hpref)⟩

/-- Prefix-freeness of `{ n ++ m | n ∈ U, m ∈ V n }` (`directories.tex` line 1305). -/
theorem isPrefixFreeFinset_concat {Sym : Type u} (U : (prefixFreePFunctor Sym).A)
    (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A) :
    IsPrefixFreeFinset (prefixFreeConcatFinset U V) := fun p₁ p₂ h₁ h₂ hne hpref ↦ by
  obtain ⟨n₁, m₁, rfl⟩ := (mem_prefixFreeConcatFinset U V p₁).mp h₁
  obtain ⟨n₂, m₂, rfl⟩ := (mem_prefixFreeConcatFinset U V p₂).mp h₂
  obtain ⟨rfl, hm⟩ := prefixFreeConcat_split_eq_of_isPrefix hpref
  exact hne (congrArg (n₁.1 ++ ·) hm)

/-- Concatenation `U * V = { n ++ m | n ∈ U, m ∈ V n }` (`directories.tex` line 1305). -/
@[expose] noncomputable def prefixFreeConcat {Sym : Type u} (U : (prefixFreePFunctor Sym).A)
    (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A) :
    (prefixFreePFunctor Sym).A := ⟨prefixFreeConcatFinset U V, isPrefixFreeFinset_concat U V⟩

/-- Canonical bijection `(Σ n, (prefixFreePFunctor Sym).B (V n)) ≃ (prefixFreePFunctor Sym).B
(prefixFreeConcat U V)` (`directories.tex` line 1307). -/
@[expose] noncomputable def prefixFreeConcatEquivSigma {Sym : Type u}
    (U : (prefixFreePFunctor Sym).A)
    (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A) :
    (Σ n : (prefixFreePFunctor Sym).B U, (prefixFreePFunctor Sym).B (V n)) ≃
      (prefixFreePFunctor Sym).B (prefixFreeConcat U V) :=
  Equiv.ofBijective
    (fun ⟨n, m⟩ ↦ ⟨n.1 ++ m.1, (mem_prefixFreeConcatFinset U V (n.1 ++ m.1)).mpr ⟨n, m, rfl⟩⟩)
    ⟨fun ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ heq ↦ by
      have hval : n₁.1 ++ m₁.1 = n₂.1 ++ m₂.1 := congrArg Subtype.val heq
      obtain ⟨rfl, hm⟩ := prefixFreeConcat_split_eq_of_isPrefix (V := V) (m₁ := m₁) (m₂ := m₂)
        (hval ▸ List.prefix_rfl)
      exact congrArg (Sigma.mk n₁) (Subtype.ext hm),
     fun ⟨p, hp⟩ ↦ let ⟨n, m, hnm⟩ := (mem_prefixFreeConcatFinset U V p).mp hp
       ⟨⟨n, m⟩, Subtype.ext hnm⟩⟩

@[simp] theorem prefixFreeConcatEquivSigma_apply_val {Sym : Type u}
    (U : (prefixFreePFunctor Sym).A) (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A)
    (n : (prefixFreePFunctor Sym).B U) (m : (prefixFreePFunctor Sym).B (V n)) :
    (prefixFreeConcatEquivSigma U V ⟨n, m⟩).1 = n.1 ++ m.1 := rfl

/-- Singleton prefix-free path set `{[]}` serving as unit shape of `prefixFreeMonad`. -/
@[expose] def prefixFreeNil (Sym : Type u) : (prefixFreePFunctor Sym).A :=
  ⟨{[]}, isPrefixFreeFinset_singleton []⟩
/-- Monad unit `X → (prefixFreePFunctor Sym).Obj X` on `{[]}`. -/
@[expose] def prefixFreePure {Sym X : Type u} (x : X) : (prefixFreePFunctor Sym).Obj X :=
  PFunctor.Obj.mk (prefixFreeNil Sym) fun _ ↦ x
/-- Monad multiplication on `(prefixFreePFunctor Sym).Obj` via `prefixFreeConcat` (line 1305). -/
@[expose] noncomputable def prefixFreeJoin {Sym X : Type u}
    (W : (prefixFreePFunctor Sym).Obj ((prefixFreePFunctor Sym).Obj X)) :
    (prefixFreePFunctor Sym).Obj X :=
  let V := fun n ↦ (W.snd n).fst
  PFunctor.Obj.mk (prefixFreeConcat W.fst V) fun l ↦
    let p := (prefixFreeConcatEquivSigma W.fst V).symm l; (W.snd p.1).snd p.2

/-- Direct monad structure on `toFunctor (prefixFreePFunctor Sym)` using `{[]}` and path
concatenation (`directories.tex` lines 1301–1309). -/
noncomputable def prefixFreeMonad (Sym : Type u) : Monad (Type u) where
  toFunctor := toFunctor (prefixFreePFunctor Sym)
  η := { app _ := TypeCat.ofHom prefixFreePure, naturality _ _ _ := rfl }
  μ := { app _ := TypeCat.ofHom prefixFreeJoin, naturality _ _ _ := rfl }
  left_unit X := by
    ext (W : (prefixFreePFunctor Sym).Obj X); change prefixFreeJoin (prefixFreePure W) = W
    refine prefixFreeObj_ext (Finset.ext fun p ↦ ?_) fun p hp₁ hp₂ ↦ ?_
    · change p ∈ prefixFreeConcatFinset (prefixFreeNil Sym) (fun _ ↦ W.fst) ↔ p ∈ W.fst.1
      rw [mem_prefixFreeConcatFinset]
      exact ⟨fun ⟨⟨_, hn⟩, ⟨_, hm⟩, h⟩ ↦ by cases Finset.mem_singleton.mp hn; exact h ▸ hm,
        fun hp ↦ ⟨⟨[], Finset.mem_singleton_self []⟩, ⟨p, hp⟩, rfl⟩⟩
    · exact congrArg (fun q : Σ _ : (prefixFreePFunctor Sym).B (prefixFreeNil Sym), _ ↦ W.snd q.2)
        ((prefixFreeConcatEquivSigma (prefixFreeNil Sym) fun _ ↦ W.fst).symm_apply_eq.mpr
          (Subtype.ext rfl : (⟨p, hp₁⟩ : (prefixFreePFunctor Sym).B _) =
            prefixFreeConcatEquivSigma _ _ ⟨⟨[], Finset.mem_singleton_self []⟩, ⟨p, hp₂⟩⟩))
  right_unit X := by
    ext (W : (prefixFreePFunctor Sym).Obj X)
    change prefixFreeJoin ((prefixFreePFunctor Sym).map prefixFreePure W) = W
    refine prefixFreeObj_ext (Finset.ext fun p ↦ ?_) fun p hp₁ hp₂ ↦ ?_
    · change p ∈ prefixFreeConcatFinset W.fst (fun _ ↦ prefixFreeNil Sym) ↔ p ∈ W.fst.1
      rw [mem_prefixFreeConcatFinset]
      exact ⟨fun ⟨⟨_, hn⟩, ⟨_, hm⟩, h⟩ ↦ by
          cases Finset.mem_singleton.mp hm; rw [List.append_nil] at h; exact h ▸ hn,
        fun hp ↦ ⟨⟨p, hp⟩, ⟨[], Finset.mem_singleton_self []⟩, List.append_nil p⟩⟩
    · exact congrArg (fun q : Σ _ : (prefixFreePFunctor Sym).B W.fst,
        (prefixFreePFunctor Sym).B (prefixFreeNil Sym) ↦ W.snd q.1)
        ((prefixFreeConcatEquivSigma W.fst fun _ ↦ prefixFreeNil Sym).symm_apply_eq.mpr
          (Subtype.ext (List.append_nil p).symm : (⟨p, hp₁⟩ : (prefixFreePFunctor Sym).B _) =
            prefixFreeConcatEquivSigma _ _ ⟨⟨p, hp₂⟩, ⟨[], Finset.mem_singleton_self []⟩⟩))
  assoc X := by
    ext (Z : (prefixFreePFunctor Sym).Obj
      ((prefixFreePFunctor Sym).Obj ((prefixFreePFunctor Sym).Obj X)))
    change prefixFreeJoin ((prefixFreePFunctor Sym).map prefixFreeJoin Z) =
      prefixFreeJoin (prefixFreeJoin Z)
    let U := Z.fst; let V := fun n ↦ (Z.snd n).fst; let W := fun n m ↦ ((Z.snd n).snd m).fst
    let eUV := prefixFreeConcatEquivSigma U V
    let eVW := fun n ↦ prefixFreeConcatEquivSigma (V n) (W n)
    let eL := prefixFreeConcatEquivSigma U fun n ↦ prefixFreeConcat (V n) (W n)
    let eR := prefixFreeConcatEquivSigma (prefixFreeConcat U V)
      fun nm ↦ W (eUV.symm nm).1 (eUV.symm nm).2
    refine prefixFreeObj_ext (Finset.ext fun p ↦ ?_) fun p hp₁ hp₂ ↦ ?_
    · change p ∈ prefixFreeConcatFinset U (fun n ↦ prefixFreeConcat (V n) (W n)) ↔
        p ∈ prefixFreeConcatFinset (prefixFreeConcat U V)
          fun nm ↦ W (eUV.symm nm).1 (eUV.symm nm).2
      rw [mem_prefixFreeConcatFinset, mem_prefixFreeConcatFinset]; refine ⟨?_, ?_⟩
      · rintro ⟨n, ⟨mk, hmk⟩, rfl⟩
        obtain ⟨m, k, rfl⟩ := (mem_prefixFreeConcatFinset (V n) (W n) mk).mp hmk
        exact ⟨eUV ⟨n, m⟩, ⟨k.1, by rw [eUV.symm_apply_apply]; exact k.2⟩, List.append_assoc _ _ _⟩
      · rintro ⟨nm, k, rfl⟩
        have hnm_val : (eUV.symm nm).1.1 ++ (eUV.symm nm).2.1 = nm.1 :=
          congrArg Subtype.val (eUV.apply_symm_apply nm)
        exact ⟨_, ⟨(eUV.symm nm).2.1 ++ k.1,
          (mem_prefixFreeConcatFinset (V _) (W _) _).mpr ⟨_, k, rfl⟩⟩,
          by change _ ++ (_ ++ k.1) = nm.1 ++ k.1; rw [← List.append_assoc, hnm_val]⟩
    · obtain ⟨nm, k, hnm⟩ := (mem_prefixFreeConcatFinset (prefixFreeConcat U V) _ p).mp hp₂
      have heR : eR.symm ⟨p, hp₂⟩ = ⟨nm, k⟩ := eR.symm_apply_eq.mpr (Subtype.ext hnm.symm)
      have hnm_val : (eUV.symm nm).1.1 ++ (eUV.symm nm).2.1 = nm.1 :=
        congrArg Subtype.val (eUV.apply_symm_apply nm)
      have heL : eL.symm ⟨p, hp₁⟩ = ⟨(eUV.symm nm).1, eVW _ ⟨(eUV.symm nm).2, k⟩⟩ :=
        eL.symm_apply_eq.mpr (Subtype.ext <| by
          change p = _ ++ (_ ++ k.1); rw [← List.append_assoc, hnm_val, hnm])
      change (let q := eL.symm ⟨p, hp₁⟩; ((Z.snd q.1).snd ((eVW q.1).symm q.2).1).snd
          ((eVW q.1).symm q.2).2) =
        (let r := eR.symm ⟨p, hp₂⟩; ((Z.snd (eUV.symm r.1).1).snd (eUV.symm r.1).2).snd r.2)
      rw [heL, heR]; dsimp only; rw [(eVW _).symm_apply_apply]

private lemma record_snd_congr {Sym α : Type u} {r₁ r₂ : Record Sym α} (h : r₁ = r₂) {k : Sym}
    (h₁ : k ∈ r₁.fst) (h₂ : k ∈ r₂.fst) : r₁.snd ⟨k, h₁⟩ = r₂.snd ⟨k, h₂⟩ := by
  cases h; rfl

private lemma filterNothings_mem_and_snd {Sym α : Type u}
    {mapped : NonEmptyRecord Sym (Option α)} {ds' : NonEmptyRecord Sym α}
    (hfn : filterNothings mapped = some ds') :
    (∀ k, k ∈ ds'.fst.1 ↔ ∃ hk : k ∈ mapped.fst.1, (mapped.snd ⟨k, hk⟩).isSome = true) ∧
      ∀ (k : Sym) (hk' : k ∈ ds'.fst.1) (hk : k ∈ mapped.fst.1) (v : α),
        mapped.snd ⟨k, hk⟩ = some v → ds'.snd ⟨k, hk'⟩ = v :=
  let htoRec := NonEmptyRecord.toRecord_of_coerce_eq_some hfn
  have hfst : ds'.fst.1 = (Record.filterSome mapped.toRecord).fst :=
    congrArg PFunctor.Obj.fst htoRec
  ⟨fun k ↦ by rw [hfst]; exact Record.mem_filterSome_fst mapped.toRecord k,
   fun k hk' hk v hv ↦
    (record_snd_congr htoRec hk' (hfst ▸ hk')).trans
      (Record.filterSome_snd_eq mapped.toRecord k (hfst ▸ hk') hk hv)⟩

private lemma pathMap_dtryMonad_μ_some {Sym X : Type u} :
    ∀ (t : FreeTree (neRecordPFunctor Sym) (Dtry Sym X)) (l : Path Sym) (val : X),
      (pathMap ((dtryMonad Sym).μ.app X (some t : Dtry Sym (Dtry Sym X)))).1 l = some val ↔
      ∃ (n m : Path Sym) (inner : Dtry Sym X),
        (pathMap (some t)).1 n = some inner ∧ (pathMap inner).1 m = some val ∧ n ++ m = l
  | .pure inner, l, val => by
    have hlu : ((dtryMonad Sym).μ.app X (some (.pure inner) : Dtry Sym (Dtry Sym X)) :
        Dtry Sym X) = inner := by
      change ((dtryMonad Sym).η.app ((dtryMonad Sym).obj X) ≫ (dtryMonad Sym).μ.app X) inner = _
      rw [(dtryMonad Sym).left_unit X]; rfl
    rw [pathMap_congr_apply hlu l]
    refine ⟨fun h ↦ ⟨[], l, inner, pathMap_pure_nil inner, h, rfl⟩, fun ⟨n, m, _, h1, h2, hnm⟩ ↦ ?_⟩
    cases n with
    | nil => rw [pathMap_pure_nil] at h1; cases h1; exact hnm ▸ h2
    | cons _ _ => rw [pathMap_pure_cons] at h1; cases h1
  | .node r f, l, val => by
    let ds : NonEmptyRecord Sym (DtryNE Sym (Dtry Sym X)) := PFunctor.Obj.mk r f
    let mapped := (neRecordPFunctor Sym).map ((neRecordMaybeDistributiveLaw Sym).app _) ds
    let μNE := (freeEndofunctorMonad (freeTreeAdjunction (neRecordPFunctor Sym))).μ.app X
    have hμ_node : (dtryMonad Sym).μ.app X (some (.node r f) : Dtry Sym (Dtry Sym X)) =
        Option.map μNE (Option.map FreeTree.join (filterNothings mapped)) :=
      (dtryMonad_μ_app_apply Sym X (some (.join ds))).trans
        (congrArg (Option.map _) (neRecordMaybeDistrib_join Sym (DtryNE Sym X) ds))
    rcases hfn : filterNothings mapped with _ | ⟨r', f'⟩
    · rw [pathMap_eq_none (hμ_node.trans
        (congrArg (fun o ↦ Option.map μNE (Option.map FreeTree.join o)) hfn)) l]
      refine ⟨(nomatch ·), fun ⟨n, m, inner, h1, h2, _⟩ ↦ ?_⟩; cases n with
      | nil =>
        change (pathMap (some (.join ds))).1 [] = _ at h1; rw [pathMap_join_nil] at h1; cases h1
      | cons k ns =>
        obtain ⟨hk, h1'⟩ := (pathMap_join_cons_eq_some_iff ds k ns inner).mp h1
        have hih := (pathMap_dtryMonad_μ_some (f ⟨k, hk⟩) (ns ++ m) val).mpr
          ⟨ns, m, inner, h1', h2, rfl⟩
        rw [pathMap_eq_none ((dtryMonad_μ_app_apply Sym X (some (f ⟨k, hk⟩))).trans
          (congrArg (fun o ↦ Option.map μNE (Option.join (some o)))
            ((filterNothings_eq_none_iff mapped).mp hfn ⟨k, hk⟩))) (ns ++ m)] at hih
        cases hih
    · obtain ⟨hds', hsnd_eq⟩ := filterNothings_mem_and_snd hfn
      let outRec : NonEmptyRecord Sym (DtryNE Sym X) := PFunctor.Obj.mk r' fun k ↦ μNE (f' k)
      have hsome : (dtryMonad Sym).μ.app X (some (.node r f) : Dtry Sym (Dtry Sym X)) =
          some (.join outRec) :=
        hμ_node.trans ((congrArg (fun o ↦ Option.map μNE (Option.map FreeTree.join o)) hfn).trans
          (congrArg some (freeEndofunctorMonad_freeTree_μ_join (neRecordPFunctor Sym) X r' f')))
      rw [pathMap_congr_apply hsome l]
      change (pathMap (some (.join outRec))).1 l = some val ↔ ∃ n m inner,
        (pathMap (some (.join ds))).1 n = some inner ∧ (pathMap inner).1 m = some val ∧ n ++ m = l
      have hbranch : ∀ (k : Sym) (hk : k ∈ ds.fst.1) (hk' : k ∈ r'.1)
          (t_k : DtryNE Sym (DtryNE Sym X)),
          (neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym X) (f ⟨k, hk⟩) = some t_k →
          (dtryMonad Sym).μ.app X (some (f ⟨k, hk⟩) : Dtry Sym (Dtry Sym X)) =
            some (outRec.snd ⟨k, hk'⟩) :=
        fun k hk hk' t_k ht_k ↦ (dtryMonad_μ_app_apply Sym X (some (f ⟨k, hk⟩))).trans
          ((congrArg (fun o ↦ Option.map μNE (Option.join (some o))) ht_k).trans
            (congrArg (fun t ↦ some (μNE t)) (hsnd_eq k hk' hk t_k ht_k).symm))
      cases l with
      | nil =>
        rw [pathMap_join_nil]; refine ⟨(nomatch ·), fun ⟨n, _, _, h1, _, hnm⟩ ↦ ?_⟩
        cases n with | nil => rw [pathMap_join_nil] at h1; cases h1 | cons _ _ => cases hnm
      | cons k ls =>
        rw [pathMap_join_cons_eq_some_iff]; refine ⟨?_, ?_⟩
        · rintro ⟨hk', hval⟩; obtain ⟨hk, hsome_k⟩ := (hds' k).mp hk'
          obtain ⟨t_k, ht_k⟩ := Option.isSome_iff_exists.mp hsome_k
          obtain ⟨n', m, inner, h1, h2, hnm⟩ := (pathMap_dtryMonad_μ_some (f ⟨k, hk⟩) ls val).mp
            ((pathMap_congr_apply (hbranch k hk hk' t_k ht_k) ls).trans hval)
          exact ⟨k :: n', m, inner, (pathMap_join_cons_eq_some_iff ds k n' inner).mpr ⟨hk, h1⟩,
            h2, congrArg (k :: ·) hnm⟩
        · rintro ⟨n, m, inner, h1, h2, hnm⟩; cases n with
          | nil => rw [pathMap_join_nil] at h1; cases h1
          | cons k₀ n' =>
            obtain ⟨rfl, hls⟩ := List.cons.inj hnm
            obtain ⟨hk, h1'⟩ := (pathMap_join_cons_eq_some_iff ds k₀ n' inner).mp h1
            have hsub :=
              (pathMap_dtryMonad_μ_some (f ⟨k₀, hk⟩) ls val).mpr ⟨n', m, inner, h1', h2, hls⟩
            rcases ht_k : (neRecordMaybeDistributiveLaw Sym).app (DtryNE Sym X) (f ⟨k₀, hk⟩)
              with _ | t_k
            · rw [pathMap_eq_none ((dtryMonad_μ_app_apply Sym X (some (f ⟨k₀, hk⟩))).trans
                (congrArg (fun o ↦ Option.map μNE (Option.join (some o))) ht_k)) ls] at hsub
              cases hsub
            · have hk' : k₀ ∈ r'.1 := (hds' k₀).mpr ⟨hk, by
                change ((neRecordMaybeDistributiveLaw Sym).app _ (f ⟨k₀, hk⟩)).isSome = true
                rw [ht_k]; rfl⟩
              exact ⟨hk', (pathMap_congr_apply (hbranch k₀ hk hk' t_k ht_k) ls).symm.trans hsub⟩

private lemma pathMap_dtryMonad_μ {Sym X : Type u}
    (d : Dtry Sym (Dtry Sym X)) (l : Path Sym) (val : X) :
    (pathMap ((dtryMonad Sym).μ.app X d)).1 l = some val ↔
      ∃ (n m : Path Sym) (inner : Dtry Sym X),
        (pathMap d).1 n = some inner ∧ (pathMap inner).1 m = some val ∧ n ++ m = l :=
  match d with
  | none => by
    rw [pathMap_eq_none (rfl : (dtryMonad Sym).μ.app X (none : Dtry Sym (Dtry Sym X)) = none) l]
    exact ⟨(nomatch ·), fun ⟨_, _, _, h1, _⟩ ↦ by rw [pathMap_none_apply] at h1; cases h1⟩
  | some t => pathMap_dtryMonad_μ_some t l val

/-- Unit compatibility of `dtryEquivPrefixFree` with `dtryMonad` and `prefixFreeMonad`. -/
theorem dtryEquivPrefixFree_η (Sym X : Type u) (x : X) :
    dtryEquivPrefixFree Sym X ((dtryMonad Sym).η.app X x) = prefixFreePure x := by
  rw [congrArg (dtryEquivPrefixFree Sym X) (dtryMonad_η_app_apply Sym X x)]
  refine prefixFreeObj_ext (Finset.ext fun p ↦ ?_) fun p hp₁ hp₂ ↦ ?_
  · change p ∈ (pathMap (some (.pure x))).2.toFinset ↔ p ∈ ({[]} : Finset (Path Sym))
    rw [mem_pathMap_support, Finset.mem_singleton]
    cases p <;> [rw [pathMap_pure_nil]; rw [pathMap_pure_cons]] <;> simp
  · cases Finset.mem_singleton.mp hp₂
    exact Option.some.inj
      ((Option.some_get (mem_pathMap_support.mp hp₁)).trans (pathMap_pure_nil x))

/-- Multiplication compatibility of `dtryEquivPrefixFree` with `dtryMonad` and `prefixFreeMonad`. -/
theorem dtryEquivPrefixFree_μ (Sym X : Type u) (d : Dtry Sym (Dtry Sym X)) :
    dtryEquivPrefixFree Sym X ((dtryMonad Sym).μ.app X d) =
      prefixFreeJoin ((prefixFreePFunctor Sym).map (dtryEquivPrefixFree Sym X)
        (dtryEquivPrefixFree Sym (Dtry Sym X) d)) := by
  let W := (prefixFreePFunctor Sym).map (dtryEquivPrefixFree Sym X)
    (dtryEquivPrefixFree Sym (Dtry Sym X) d)
  let U := W.fst; let V := fun n ↦ (W.snd n).fst
  have hmem_V : ∀ (n : (prefixFreePFunctor Sym).B U) (m : Path Sym), m ∈ (V n).1 ↔
      ∃ inner, (pathMap d).1 n.1 = some inner ∧ ((pathMap inner).1 m).isSome = true := fun n m ↦ by
    have hn_supp : n.1 ∈ (pathMap d).2.toFinset := n.2
    let inner₀ := Option.get ((pathMap d).1 n.1) (mem_pathMap_support.mp hn_supp)
    have hget : (pathMap d).1 n.1 = some inner₀ := (Option.some_get _).symm
    change m ∈ (pathMap inner₀).2.toFinset ↔ _; rw [mem_pathMap_support]
    exact ⟨fun hm ↦ ⟨inner₀, hget, hm⟩,
      fun ⟨_, hi, hm⟩ ↦ by rw [Option.some.inj (hget.symm.trans hi)]; exact hm⟩
  let dOut : Dtry Sym X := (dtryMonad Sym).μ.app X d
  refine prefixFreeObj_ext (Finset.ext fun l ↦ ?_) fun l hl₁ hl₂ ↦ ?_
  · change l ∈ (pathMap dOut).2.toFinset ↔ l ∈ prefixFreeConcatFinset U V
    rw [mem_prefixFreeConcatFinset, mem_pathMap_support]; refine ⟨fun hl ↦ ?_, ?_⟩
    · obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hl
      obtain ⟨n, m, inner, h1, h2, rfl⟩ := (pathMap_dtryMonad_μ d l val).mp hval
      have hn : n ∈ U.1 := mem_pathMap_support.mpr (by rw [h1]; rfl)
      exact ⟨⟨n, hn⟩, ⟨m, (hmem_V ⟨n, hn⟩ m).mpr ⟨inner, h1, by rw [h2]; rfl⟩⟩, rfl⟩
    · rintro ⟨n, m, rfl⟩; obtain ⟨inner, h1, hm⟩ := (hmem_V n m.1).mp m.2
      obtain ⟨val, h2⟩ := Option.isSome_iff_exists.mp hm
      change ((pathMap ((dtryMonad Sym).μ.app X d)).1 (n.1 ++ m.1)).isSome = true
      rw [(pathMap_dtryMonad_μ d (n.1 ++ m.1) val).mpr ⟨n.1, m.1, inner, h1, h2, rfl⟩]; rfl
  · obtain ⟨n, m, hnm⟩ := (mem_prefixFreeConcatFinset U V l).mp hl₂
    let e := prefixFreeConcatEquivSigma U V
    have he : e.symm ⟨l, hl₂⟩ = ⟨n, m⟩ := e.symm_apply_eq.mpr (Subtype.ext hnm.symm)
    let inner := Option.get ((pathMap d).1 n.1) (mem_pathMap_support.mp (n.2 : n.1 ∈ _))
    have hL : (pathMap dOut).1 l = some ((W.snd n).snd m) := (pathMap_dtryMonad_μ d l _).mpr
      ⟨n.1, m.1, inner, (Option.some_get (mem_pathMap_support.mp n.2)).symm,
        (Option.some_get (mem_pathMap_support.mp (m.2 : m.1 ∈ _))).symm, hnm⟩
    change Option.get ((pathMap dOut).1 l) _ = (W.snd (e.symm ⟨l, hl₂⟩).1).snd (e.symm ⟨l, hl₂⟩).2
    rw [he]; exact Option.some.inj ((Option.some_get (mem_pathMap_support.mp hl₁)).trans hL)

/-- Forward monad morphism `dtryMonad Sym ⟶ prefixFreeMonad Sym`. -/
noncomputable def dtryToPrefixFreeMonadHom (Sym : Type u) :
    dtryMonad Sym ⟶ prefixFreeMonad Sym where
  toNatTrans := (dtryFunctorIsoPrefixFree Sym).hom
  app_η X := by ext (x : X); exact dtryEquivPrefixFree_η Sym X x
  app_μ X := by
    ext (d : Dtry Sym (Dtry Sym X)); exact (dtryEquivPrefixFree_μ Sym X d).trans
      (congrArg prefixFreeJoin (dtryEquivPrefixFree_map (dtryEquivPrefixFree Sym X) d).symm)

/-- Inverse monad morphism `prefixFreeMonad Sym ⟶ dtryMonad Sym`. -/
noncomputable def prefixFreeToDtryMonadHom (Sym : Type u) :
    prefixFreeMonad Sym ⟶ dtryMonad Sym where
  toNatTrans := (dtryFunctorIsoPrefixFree Sym).inv
  app_η X := by
    ext (x : X); exact (dtryEquivPrefixFree Sym X).injective
      ((dtryEquivPrefixFree Sym X).apply_symm_apply _ |>.trans (dtryEquivPrefixFree_η Sym X x).symm)
  app_μ X := by
    ext W; let eX := dtryEquivPrefixFree Sym X; let eDX := dtryEquivPrefixFree Sym (Dtry Sym X)
    apply eX.injective
    change eX (eX.symm (prefixFreeJoin W)) =
      eX ((dtryMonad Sym).μ.app X (eDX.symm ((prefixFreePFunctor Sym).map eX.symm W)))
    rw [eX.apply_symm_apply, dtryEquivPrefixFree_μ Sym X, eDX.apply_symm_apply]
    rcases W with ⟨U, g⟩
    exact congrArg prefixFreeJoin
      (congrArg (PFunctor.Obj.mk U) (funext fun n ↦ eX.apply_symm_apply (g n))).symm

/-- Isomorphism of monads `dtryMonad Sym ≅ prefixFreeMonad Sym` (`directories.tex` l. 1301–1309). -/
noncomputable def dtryMonadIsoPrefixFree (Sym : Type u) :
    dtryMonad Sym ≅ prefixFreeMonad Sym where
  hom := dtryToPrefixFreeMonadHom Sym
  inv := prefixFreeToDtryMonadHom Sym
  hom_inv_id := by ext X (d : Dtry Sym X); exact (dtryEquivPrefixFree Sym X).left_inv d
  inv_hom_id := by
    ext X (x : (prefixFreePFunctor Sym).Obj X); exact (dtryEquivPrefixFree Sym X).right_inv x

private lemma list_append_lt_append_of_not_isPrefix {Sym : Type u} [LinearOrder Sym] :
    ∀ {p₁ p₂ : List Sym}, p₁ < p₂ → ¬ (p₁ <+: p₂) → ∀ m₁ m₂ : List Sym, p₁ ++ m₁ < p₂ ++ m₂
  | [], _ :: _, _, hnpref, _, _ => absurd List.nil_prefix hnpref
  | _ :: _, _ :: _, .rel hab, _, _, _ => List.Lex.rel hab
  | _ :: _, _ :: _, .cons h, hnpref, m₁, m₂ =>
    List.Lex.cons (list_append_lt_append_of_not_isPrefix h
      (fun hp ↦ hnpref (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) m₁ m₂)

/-- Lexicographic monotonicity in the first component of `prefixFreeConcat` (`directories.tex`
Appendix C Theorem 2527, line 2536). -/
theorem prefixFreeConcat_lt_of_fst_lt {Sym : Type u} [LinearOrder Sym]
    {U : (prefixFreePFunctor Sym).A} {n₁ n₂ : (prefixFreePFunctor Sym).B U}
    (hn : n₁ < n₂) (m₁ m₂ : Path Sym) : n₁.1 ++ m₁ < n₂.1 ++ m₂ :=
  list_append_lt_append_of_not_isPrefix hn (U.2 n₁.2 n₂.2 fun h ↦ ne_of_lt hn (Subtype.ext h)) m₁ m₂

/-- Lexicographic monotonicity in the second component of `prefixFreeConcat`. -/
theorem prefixFreeConcat_lt_of_snd_lt {Sym : Type u} [LinearOrder Sym]
    (n : Path Sym) {m₁ m₂ : Path Sym} (hm : m₁ < m₂) : n ++ m₁ < n ++ m₂ :=
  List.Lex.append_left (· < ·) hm n

/-- `prefixFreeConcatEquivSigma U V` is strictly monotone on
`Σₗ n, (prefixFreePFunctor Sym).B (V n)` (`directories.tex` line 2536). -/
theorem strictMono_prefixFreeConcatEquivSigma {Sym : Type u} [LinearOrder Sym]
    (U : (prefixFreePFunctor Sym).A)
    (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A) :
    StrictMono (fun p : Σₗ n : (prefixFreePFunctor Sym).B U, (prefixFreePFunctor Sym).B (V n) ↦
      prefixFreeConcatEquivSigma U V (ofLex p)) := fun a b hab ↦ by
  rw [Subtype.mk_lt_mk, prefixFreeConcatEquivSigma_apply_val, prefixFreeConcatEquivSigma_apply_val]
  rcases Sigma.Lex.lt_def.mp hab with h1 | ⟨h1, h2⟩
  · exact prefixFreeConcat_lt_of_fst_lt h1 (ofLex a).2.1 (ofLex b).2.1
  · rcases a with ⟨n₁, m₁⟩; rcases b with ⟨n₂, m₂⟩
    dsimp only [ofLex] at h1 h2 ⊢; subst h1; exact prefixFreeConcat_lt_of_snd_lt n₁.1 h2

/-- Order isomorphism `(Σₗ n, (prefixFreePFunctor Sym).B (V n)) ≃o
(prefixFreePFunctor Sym).B (prefixFreeConcat U V)` (`directories.tex` line 2536). -/
@[expose] noncomputable def prefixFreeConcatOrderIsoSigma {Sym : Type u} [LinearOrder Sym]
    (U : (prefixFreePFunctor Sym).A)
    (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A) :
    (Σₗ n : (prefixFreePFunctor Sym).B U, (prefixFreePFunctor Sym).B (V n)) ≃o
      (prefixFreePFunctor Sym).B (prefixFreeConcat U V) :=
  StrictMono.orderIsoOfRightInverse _ (strictMono_prefixFreeConcatEquivSigma U V)
    (fun b ↦ toLex ((prefixFreeConcatEquivSigma U V).symm b))
    ((prefixFreeConcatEquivSigma U V).apply_symm_apply)

/-- Concrete parsing witness (`directories.tex` lines 1044–1046): inserting
`[(["a", "x"], 2), (["a", "y"], 1), (["b"], 3)]` succeeds with the expected `pathMap`, and
inserting a colliding prefix `["a"]` fails with `none`. -/
theorem dtry_parsing_nonvacuity_witness :
    let pairs : List (Path String × ℕ) := [(["a", "x"], 2), (["a", "y"], 1), (["b"], 3)]
    ∃ d : Dtry String ℕ, insertPaths pairs Dtry.empty = some d ∧
      (pathMap d).1 ["a", "x"] = some 2 ∧ (pathMap d).1 ["a", "y"] = some 1 ∧
      (pathMap d).1 ["b"] = some 3 ∧ (pathMap d).1 ["a"] = none ∧
      Dtry.insert ["a"] 9 d = none := by
  intro pairs
  have hpf : IsPrefixFreeSet { p | ∃ x, (p, x) ∈ pairs } := fun q₁ q₂ ⟨_, h₁⟩ ⟨_, h₂⟩ hne ↦ by
    have to_m : ∀ {q x}, (q, x) ∈ pairs → q = ["a", "x"] ∨ q = ["a", "y"] ∨ q = ["b"] := by
      rintro q x hx; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    rcases to_m h₁ with rfl | rfl | rfl <;> rcases to_m h₂ with rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | decide
  obtain ⟨d, hd, hspec⟩ := insertPaths_empty_of_prefixFree pairs (by decide) hpf
  refine ⟨d, hd, (hspec _).2 2 (by simp [pairs]), (hspec _).2 1 (by simp [pairs]),
    (hspec _).2 3 (by simp [pairs]), (hspec ["a"]).1 (by simp [pairs]),
    Option.eq_none_iff_forall_ne_some.mpr fun d' hd' ↦ ?_⟩
  have hsome : (Dtry.insert ["a"] 9 d).isSome := by rw [hd']; rfl
  have hax : ((pathMap d).1 ["a", "x"]).isSome := by
    rw [(hspec ["a", "x"]).2 2 (by simp [pairs])]; rfl
  exact ((Dtry.insert_isSome_iff ["a"] 9 d).mp hsome ["a", "x"] hax).1 (by decide)

end Papers.arxiv_2504_19389
