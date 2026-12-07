module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Kim Nhung Dang, Benedikt Peterseim,
   Milan Lopuhaä-Zwakenberg, Mariëlle Stoelinga, "Fuzzy Fault Trees: the Fast and the Formal",
   arXiv:2507.02886 (v2), https://arxiv.org/abs/2507.02886v2, DOI:
   https://doi.org/10.1007/978-3-032-05792-1_14. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2507_02886.FaultTree

import Mathlib.Data.Fintype.Card

/-!
# Horizontal and Vertical Fault Tree Combinations

This module formalizes the two compositional operations used to construct large synthetic fault
trees in Section 7.1 of *Fuzzy Fault Trees: the Fast and the Formal*
(`arXiv:2507.02886v2`) under standard Lean axioms:

1. **Horizontal combination (`FaultTree.horizontalCombine`)**: introduces a fresh top-event root
   `none` labeled with an intermediate gate `g` (`g ≠ .be`) with arcs to `T₁.root` and `T₂.root`,
   preserving `FaultTree.IsTreeStructured`, composing `rootStructureFunc` disjunctively or
   conjunctively, and yielding vertex count `|V₁| + |V₂| + 1`.
2. **Vertical combination (`FaultTree.verticalCombine`)**: replaces a chosen basic event `v₀` of
   `T₁` with subsystem `T₂` by redirecting all incoming arcs into `v₀` to `T₂.root`, preserving
   `FaultTree.IsTreeStructured`, substituting `T₂.rootStructureFunc` into the `v₀` coordinate of
   `T₁.rootStructureFunc`, and yielding vertex count `|V₁| - 1 + |V₂|`.

## Main declarations

- `Papers.arxiv_2507_02886.FaultTree.singleBE`,
  `Papers.arxiv_2507_02886.FaultTree.singleBE_isTreeStructured`
- `Papers.arxiv_2507_02886.FaultTree.horizontalCombine`,
  `Papers.arxiv_2507_02886.FaultTree.horizontalCombine_isTreeStructured`,
  `Papers.arxiv_2507_02886.FaultTree.horizontalCombine_rootStructureFunc`,
  `Papers.arxiv_2507_02886.FaultTree.horizontalCombine_card`
- `Papers.arxiv_2507_02886.FaultTree.verticalCombine`,
  `Papers.arxiv_2507_02886.FaultTree.verticalCombine_isTreeStructured`,
  `Papers.arxiv_2507_02886.FaultTree.verticalCombine_rootStructureFunc`,
  `Papers.arxiv_2507_02886.FaultTree.verticalCombine_card`

## Source correspondence

- `sections/experiment.tex`, lines 45–59, `\label{fig:combineFTs}`: `FaultTree.horizontalCombine`,
  `FaultTree.horizontalCombine_isTreeStructured`, `FaultTree.horizontalCombine_rootStructureFunc`,
  `FaultTree.verticalCombine`, `FaultTree.verticalCombine_isTreeStructured`,
  `FaultTree.verticalCombine_rootStructureFunc`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2507_02886
namespace FaultTree

/-- The canonical single-node basic-event fault tree on `Unit`. -/
def singleBE : FaultTree Unit where
  graph := ⊥
  root := ()
  gateType _ := .be
  isAcyclic := Digraph.isAcyclic_bot
  root_reaches u := by cases u; exact .refl
  gateType_eq_be_iff _ := ⟨fun _ ↦ Digraph.isSink_bot _, fun _ ↦ rfl⟩

/-- `FaultTree.singleBE` is tree-structured. -/
theorem singleBE_isTreeStructured : singleBE.IsTreeStructured := by
  rw [isTreeStructured_iff]; exact fun _ _ h ↦ h.elim

section HorizontalCombine
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Adjacency relation of the horizontal combination of `T₁` and `T₂` under a new root `none`. -/
def horizontalAdj (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) :
    Option (V₁ ⊕ V₂) → Option (V₁ ⊕ V₂) → Prop
  | none, some (.inl v₁) => v₁ = T₁.root
  | none, some (.inr v₂) => v₂ = T₂.root
  | some (.inl u₁), some (.inl v₁) => T₁.graph.Adj u₁ v₁
  | some (.inr u₂), some (.inr v₂) => T₂.graph.Adj u₂ v₂
  | _, _ => False

private lemma horizontal_transGen_inl {T₁ : FaultTree V₁} {T₂ : FaultTree V₂} {u₁ : V₁}
    {y : Option (V₁ ⊕ V₂)} (h : TransGen (horizontalAdj T₁ T₂) (some (.inl u₁)) y) :
    ∃ v₁ : V₁, y = some (.inl v₁) ∧ TransGen T₁.graph.Adj u₁ v₁ := by
  induction h with
  | @single z hadj =>
    rcases z with _ | (v₁ | _); exacts [hadj.elim, ⟨v₁, rfl, .single hadj⟩, hadj.elim]
  | @tail _ z _ hadj ih =>
    obtain ⟨_, rfl, hux⟩ := ih
    rcases z with _ | (v₁ | _); exacts [hadj.elim, ⟨v₁, rfl, hux.tail hadj⟩, hadj.elim]

private lemma horizontal_transGen_inr {T₁ : FaultTree V₁} {T₂ : FaultTree V₂} {u₂ : V₂}
    {y : Option (V₁ ⊕ V₂)} (h : TransGen (horizontalAdj T₁ T₂) (some (.inr u₂)) y) :
    ∃ v₂ : V₂, y = some (.inr v₂) ∧ TransGen T₂.graph.Adj u₂ v₂ := by
  induction h with
  | @single z hadj =>
    rcases z with _ | (_ | v₂); exacts [hadj.elim, hadj.elim, ⟨v₂, rfl, .single hadj⟩]
  | @tail _ z _ hadj ih =>
    obtain ⟨_, rfl, hux⟩ := ih
    rcases z with _ | (_ | v₂); exacts [hadj.elim, hadj.elim, ⟨v₂, rfl, hux.tail hadj⟩]

private lemma horizontal_reflTransGen_inl (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) {u₁ v₁ : V₁}
    (h : ReflTransGen T₁.graph.Adj u₁ v₁) :
    ReflTransGen (horizontalAdj T₁ T₂) (some (.inl u₁)) (some (.inl v₁)) := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail hadj

private lemma horizontal_reflTransGen_inr (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) {u₂ v₂ : V₂}
    (h : ReflTransGen T₂.graph.Adj u₂ v₂) :
    ReflTransGen (horizontalAdj T₁ T₂) (some (.inr u₂)) (some (.inr v₂)) := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail hadj

/-- **Horizontal combination** of two fault trees `T₁` and `T₂` under a new top-event root `none`
labeled with an intermediate gate `g` (`g ≠ .be`) and edges `none → some (.inl T₁.root)` and
`none → some (.inr T₂.root)`. -/
def horizontalCombine (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (g : GateType) (hg : g ≠ .be) :
    FaultTree (Option (V₁ ⊕ V₂)) where
  graph := ⟨horizontalAdj T₁ T₂⟩
  root := none
  gateType
    | none => g
    | some (.inl v₁) => T₁.gateType v₁
    | some (.inr v₂) => T₂.gateType v₂
  isAcyclic := by
    rintro (_ | (u₁ | u₂)) hcyc
    · obtain ⟨w, _, hw⟩ := TransGen.tail'_iff.mp hcyc
      rcases w with _ | (_ | _) <;> exact hw
    · obtain ⟨_, heq, htr⟩ := horizontal_transGen_inl hcyc
      exact T₁.isAcyclic u₁ (Sum.inl.inj (Option.some.inj heq) ▸ htr)
    · obtain ⟨_, heq, htr⟩ := horizontal_transGen_inr hcyc
      exact T₂.isAcyclic u₂ (Sum.inr.inj (Option.some.inj heq) ▸ htr)
  root_reaches := by
    rintro (_ | (v₁ | v₂))
    · exact .refl
    · have h0 : horizontalAdj T₁ T₂ none (some (.inl T₁.root)) := rfl
      exact ReflTransGen.head h0 (horizontal_reflTransGen_inl T₁ T₂ (T₁.root_reaches v₁))
    · have h0 : horizontalAdj T₁ T₂ none (some (.inr T₂.root)) := rfl
      exact ReflTransGen.head h0 (horizontal_reflTransGen_inr T₁ T₂ (T₂.root_reaches v₂))
  gateType_eq_be_iff := by
    rintro (_ | (v₁ | v₂))
    · exact ⟨fun h ↦ (hg h).elim, fun hsink ↦ (hsink (some (.inl T₁.root)) rfl).elim⟩
    · rw [T₁.gateType_eq_be_iff v₁]
      refine ⟨fun hsink y hy ↦ ?_, fun hsink w₁ hw₁ ↦ hsink (some (.inl w₁)) hw₁⟩
      rcases y with _ | (w₁ | _); exacts [hy, hsink w₁ hy, hy]
    · rw [T₂.gateType_eq_be_iff v₂]
      refine ⟨fun hsink y hy ↦ ?_, fun hsink w₂ hw₂ ↦ hsink (some (.inr w₂)) hw₂⟩
      rcases y with _ | (_ | w₂); exacts [hy, hy, hsink w₂ hy]

@[simp]
theorem horizontalCombine_gateType_inl (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (g : GateType)
    (hg : g ≠ .be) (v₁ : V₁) :
    (horizontalCombine T₁ T₂ g hg).gateType (some (.inl v₁)) = T₁.gateType v₁ := by rfl

@[simp]
theorem horizontalCombine_gateType_inr (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (g : GateType)
    (hg : g ≠ .be) (v₂ : V₂) :
    (horizontalCombine T₁ T₂ g hg).gateType (some (.inr v₂)) = T₂.gateType v₂ := by rfl

/-- Canonical embedding of basic events of `T₁` into `horizontalCombine T₁ T₂ g hg`. -/
def horizontalInlBE (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (g : GateType) (hg : g ≠ .be)
    (u : T₁.BasicEvent) : (horizontalCombine T₁ T₂ g hg).BasicEvent :=
  ⟨some (.inl u.1), (horizontalCombine_gateType_inl T₁ T₂ g hg u.1).trans u.2⟩

/-- Canonical embedding of basic events of `T₂` into `horizontalCombine T₁ T₂ g hg`. -/
def horizontalInrBE (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (g : GateType) (hg : g ≠ .be)
    (u : T₂.BasicEvent) : (horizontalCombine T₁ T₂ g hg).BasicEvent :=
  ⟨some (.inr u.1), (horizontalCombine_gateType_inr T₁ T₂ g hg u.1).trans u.2⟩

/-- Vertex cardinality of `horizontalCombine`: `|Option (V₁ ⊕ V₂)| = |V₁| + |V₂| + 1`. -/
theorem horizontalCombine_card :
    Fintype.card (Option (V₁ ⊕ V₂)) = Fintype.card V₁ + Fintype.card V₂ + 1 := by
  rw [Fintype.card_option, Fintype.card_sum]

/-- Horizontal combination preserves `IsTreeStructured`. -/
theorem horizontalCombine_isTreeStructured {T₁ : FaultTree V₁} {T₂ : FaultTree V₂} {g : GateType}
    (hg : g ≠ .be) (h₁ : T₁.IsTreeStructured) (h₂ : T₂.IsTreeStructured) :
    (horizontalCombine T₁ T₂ g hg).IsTreeStructured := by
  rw [isTreeStructured_iff] at h₁ h₂ ⊢
  rintro (_ | (v₁ | v₂)) x hx y hy
  · rcases x with _ | (_ | _) <;> exact hx.elim
  · rcases x with _ | (u₁ | _) <;> rcases y with _ | (w₁ | _)
    exacts [rfl, (T₁.isSource_root w₁ (hx ▸ hy)).elim, hy.elim,
      (T₁.isSource_root u₁ (hy ▸ hx)).elim, congrArg (some ∘ Sum.inl) (h₁ v₁ hx hy),
      hy.elim, hx.elim, hx.elim, hx.elim]
  · rcases x with _ | (_ | u₂) <;> rcases y with _ | (_ | w₂)
    exacts [rfl, hy.elim, (T₂.isSource_root w₂ (hx ▸ hy)).elim, hx.elim, hx.elim, hx.elim,
      (T₂.isSource_root u₂ (hy ▸ hx)).elim, hy.elim, congrArg (some ∘ Sum.inr) (h₂ v₂ hx hy)]

/-- Structure function of `horizontalCombine` on vertices inherited from `T₁`. -/
theorem horizontalCombine_structureFunc_inl (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (g : GateType)
    (hg : g ≠ .be) (v₁ : V₁) (b : (horizontalCombine T₁ T₂ g hg).StatusVec) :
    (horizontalCombine T₁ T₂ g hg).structureFunc (some (.inl v₁)) b =
      T₁.structureFunc v₁ (fun u ↦ b (horizontalInlBE T₁ T₂ g hg u)) := by
  let H := horizontalCombine T₁ T₂ g hg
  refine T₁.adj_induction
    (motive := fun u ↦ H.structureFunc (some (.inl u)) b =
      T₁.structureFunc u (fun x ↦ b (horizontalInlBE T₁ T₂ g hg x))) (fun u ih ↦ ?_) v₁
  have hch : H.children (some (.inl u)) =
      (T₁.children u).map ⟨some ∘ Sum.inl, (Option.some_injective _).comp Sum.inl_injective⟩ := by
    ext y; rcases y with _ | (w₁ | w₂) <;> simp [H, horizontalCombine, horizontalAdj]
  rcases hu : T₁.gateType u with _ | _ | _
  · have hu' : H.gateType (some (.inl u)) = .be := hu
    rw [H.structureFunc_be hu', T₁.structureFunc_be hu]; rfl
  · have hu' : H.gateType (some (.inl u)) = .or := hu
    rw [H.structureFunc_or hu', T₁.structureFunc_or hu, hch, Finset.sup_map]
    exact Finset.sup_congr rfl fun w hw ↦ ih w hw
  · have hu' : H.gateType (some (.inl u)) = .and := hu
    rw [H.structureFunc_and hu', T₁.structureFunc_and hu, hch, Finset.inf_map]
    exact Finset.inf_congr rfl fun w hw ↦ ih w hw

/-- Structure function of `horizontalCombine` on vertices inherited from `T₂`. -/
theorem horizontalCombine_structureFunc_inr (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (g : GateType)
    (hg : g ≠ .be) (v₂ : V₂) (b : (horizontalCombine T₁ T₂ g hg).StatusVec) :
    (horizontalCombine T₁ T₂ g hg).structureFunc (some (.inr v₂)) b =
      T₂.structureFunc v₂ (fun u ↦ b (horizontalInrBE T₁ T₂ g hg u)) := by
  let H := horizontalCombine T₁ T₂ g hg
  refine T₂.adj_induction
    (motive := fun u ↦ H.structureFunc (some (.inr u)) b =
      T₂.structureFunc u (fun x ↦ b (horizontalInrBE T₁ T₂ g hg x))) (fun u ih ↦ ?_) v₂
  have hch : H.children (some (.inr u)) =
      (T₂.children u).map ⟨some ∘ Sum.inr, (Option.some_injective _).comp Sum.inr_injective⟩ := by
    ext y; rcases y with _ | (w₁ | w₂) <;> simp [H, horizontalCombine, horizontalAdj]
  rcases hu : T₂.gateType u with _ | _ | _
  · have hu' : H.gateType (some (.inr u)) = .be := hu
    rw [H.structureFunc_be hu', T₂.structureFunc_be hu]; rfl
  · have hu' : H.gateType (some (.inr u)) = .or := hu
    rw [H.structureFunc_or hu', T₂.structureFunc_or hu, hch, Finset.sup_map]
    exact Finset.sup_congr rfl fun w hw ↦ ih w hw
  · have hu' : H.gateType (some (.inr u)) = .and := hu
    rw [H.structureFunc_and hu', T₂.structureFunc_and hu, hch, Finset.inf_map]
    exact Finset.inf_congr rfl fun w hw ↦ ih w hw

/-- Top-event structure function of `horizontalCombine` for an arbitrary non-leaf gate `g`. -/
theorem horizontalCombine_rootStructureFunc (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (g : GateType)
    (hg : g ≠ .be) (b : (horizontalCombine T₁ T₂ g hg).StatusVec) :
    (horizontalCombine T₁ T₂ g hg).rootStructureFunc b =
      match g, hg with
      | .or, hg => T₁.rootStructureFunc (fun u ↦ b (horizontalInlBE T₁ T₂ .or hg u)) ||
          T₂.rootStructureFunc (fun u ↦ b (horizontalInrBE T₁ T₂ .or hg u))
      | .and, hg => T₁.rootStructureFunc (fun u ↦ b (horizontalInlBE T₁ T₂ .and hg u)) &&
          T₂.rootStructureFunc (fun u ↦ b (horizontalInrBE T₁ T₂ .and hg u))
      | .be, hg => (hg rfl).elim := by
  let H := horizontalCombine T₁ T₂ g hg
  have hch : ∀ y, y ∈ H.children none ↔ y = some (.inl T₁.root) ∨ y = some (.inr T₂.root) := by
    rintro (_ | (w₁ | w₂)) <;> simp [H, horizontalCombine, horizontalAdj]
  rcases GateType.eq_or_or_eq_and_of_ne_be hg with rfl | rfl
  · rw [H.rootStructureFunc_def]
    change H.structureFunc none b = _
    apply Bool.eq_iff_iff.mpr
    rw [H.structureFunc_or_eq_true_iff rfl b, Bool.or_eq_true,
      T₁.rootStructureFunc_def, T₂.rootStructureFunc_def]
    refine ⟨fun ⟨y, hy, ht⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases (hch y).mp hy with rfl | rfl
      · exact .inl ((horizontalCombine_structureFunc_inl T₁ T₂ .or hg T₁.root b).symm.trans ht)
      · exact .inr ((horizontalCombine_structureFunc_inr T₁ T₂ .or hg T₂.root b).symm.trans ht)
    · rcases h with ht | ht
      · exact ⟨_, (hch _).mpr (.inl rfl),
          (horizontalCombine_structureFunc_inl T₁ T₂ .or hg T₁.root b).trans ht⟩
      · exact ⟨_, (hch _).mpr (.inr rfl),
          (horizontalCombine_structureFunc_inr T₁ T₂ .or hg T₂.root b).trans ht⟩
  · rw [H.rootStructureFunc_def]
    change H.structureFunc none b = _
    apply Bool.eq_iff_iff.mpr
    rw [H.structureFunc_and_eq_true_iff rfl b, Bool.and_eq_true,
      T₁.rootStructureFunc_def, T₂.rootStructureFunc_def]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ y hy ↦ ?_⟩
    · exact (horizontalCombine_structureFunc_inl T₁ T₂ .and hg T₁.root b).symm.trans
        (h _ ((hch _).mpr (.inl rfl)))
    · exact (horizontalCombine_structureFunc_inr T₁ T₂ .and hg T₂.root b).symm.trans
        (h _ ((hch _).mpr (.inr rfl)))
    · rcases (hch y).mp hy with rfl | rfl
      · exact (horizontalCombine_structureFunc_inl T₁ T₂ .and hg T₁.root b).trans h₁
      · exact (horizontalCombine_structureFunc_inr T₁ T₂ .and hg T₂.root b).trans h₂

/-- Top-event structure function of `horizontalCombine` under an `.or` gate. -/
theorem horizontalCombine_rootStructureFunc_or (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (b : (horizontalCombine T₁ T₂ .or (by decide)).StatusVec) :
    (horizontalCombine T₁ T₂ .or (by decide)).rootStructureFunc b =
      (T₁.rootStructureFunc (fun u ↦ b (horizontalInlBE T₁ T₂ .or (by decide) u)) ||
        T₂.rootStructureFunc (fun u ↦ b (horizontalInrBE T₁ T₂ .or (by decide) u))) :=
  horizontalCombine_rootStructureFunc T₁ T₂ .or (by decide) b

/-- Top-event structure function of `horizontalCombine` under an `.and` gate. -/
theorem horizontalCombine_rootStructureFunc_and (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (b : (horizontalCombine T₁ T₂ .and (by decide)).StatusVec) :
    (horizontalCombine T₁ T₂ .and (by decide)).rootStructureFunc b =
      (T₁.rootStructureFunc (fun u ↦ b (horizontalInlBE T₁ T₂ .and (by decide) u)) &&
        T₂.rootStructureFunc (fun u ↦ b (horizontalInrBE T₁ T₂ .and (by decide) u))) :=
  horizontalCombine_rootStructureFunc T₁ T₂ .and (by decide) b

end HorizontalCombine

section VerticalCombine
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Adjacency relation of the vertical combination replacing basic event `v₀` of `T₁` with `T₂`. -/
def verticalAdj (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (v₀ : T₁.BasicEvent) :
    ({v : V₁ // v ≠ v₀.1} ⊕ V₂) → ({v : V₁ // v ≠ v₀.1} ⊕ V₂) → Prop
  | .inl u, .inl w => T₁.graph.Adj u.1 w.1
  | .inl u, .inr w => w = T₂.root ∧ T₁.graph.Adj u.1 v₀.1
  | .inr _, .inl _ => False
  | .inr u, .inr w => T₂.graph.Adj u w

private lemma vertical_transGen_inr {T₁ : FaultTree V₁} {T₂ : FaultTree V₂} {v₀ : T₁.BasicEvent}
    {u₂ : V₂} {y : {v : V₁ // v ≠ v₀.1} ⊕ V₂}
    (h : TransGen (verticalAdj T₁ T₂ v₀) (.inr u₂) y) :
    ∃ w₂ : V₂, y = .inr w₂ ∧ TransGen T₂.graph.Adj u₂ w₂ := by
  induction h with
  | @single z hadj => rcases z with _ | w₂; exacts [hadj.elim, ⟨w₂, rfl, .single hadj⟩]
  | @tail _ z _ hadj ih =>
    obtain ⟨_, rfl, hux⟩ := ih
    rcases z with _ | w₂; exacts [hadj.elim, ⟨w₂, rfl, hux.tail hadj⟩]

private lemma vertical_transGen_inl {T₁ : FaultTree V₁} {T₂ : FaultTree V₂} {v₀ : T₁.BasicEvent}
    {u₁ : {v : V₁ // v ≠ v₀.1}} {y : {v : V₁ // v ≠ v₀.1} ⊕ V₂}
    (h : TransGen (verticalAdj T₁ T₂ v₀) (.inl u₁) y) :
    (∃ w₁ : {v : V₁ // v ≠ v₀.1}, y = .inl w₁ ∧ TransGen T₁.graph.Adj u₁.1 w₁.1) ∨
      ∃ w₂ : V₂, y = .inr w₂ := by
  induction h with
  | @single z hadj =>
    rcases z with w₁ | w₂; exacts [.inl ⟨w₁, rfl, .single hadj⟩, .inr ⟨w₂, rfl⟩]
  | @tail _ z _ hadj ih =>
    rcases ih with ⟨_, rfl, hux⟩ | ⟨_, rfl⟩
    · rcases z with w₁ | w₂; exacts [.inl ⟨w₁, rfl, hux.tail hadj⟩, .inr ⟨w₂, rfl⟩]
    · rcases z with _ | w₂; exacts [hadj.elim, .inr ⟨w₂, rfl⟩]

private lemma vertical_reflTransGen_inr (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (v₀ : T₁.BasicEvent) {u₂ w₂ : V₂} (h : ReflTransGen T₂.graph.Adj u₂ w₂) :
    ReflTransGen (verticalAdj T₁ T₂ v₀) (.inr u₂) (.inr w₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail hadj

private lemma vertical_reflTransGen_inl (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (v₀ : T₁.BasicEvent) (hroot : T₁.root ≠ v₀.1) {v : V₁} (hv : v ≠ v₀.1)
    (hr : ReflTransGen T₁.graph.Adj T₁.root v) :
    ReflTransGen (verticalAdj T₁ T₂ v₀) (.inl ⟨T₁.root, hroot⟩) (.inl ⟨v, hv⟩) := by
  have hsink : T₁.graph.IsSink v₀.1 := (T₁.gateType_eq_be_iff v₀.1).mp v₀.2
  induction hr with
  | refl => exact .refl
  | @tail x y _ hxy ih => exact (ih fun heq ↦ hsink y (heq ▸ hxy)).tail hxy

/-- **Vertical combination** of fault trees `T₁` and `T₂` at basic event `v₀ : T₁.BasicEvent`,
replacing leaf `v₀` of `T₁` with subsystem `T₂` by redirecting all incoming arcs `u → v₀.1` to
`.inr T₂.root`. -/
def verticalCombine [DecidableEq V₁] (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (v₀ : T₁.BasicEvent) : FaultTree ({v : V₁ // v ≠ v₀.1} ⊕ V₂) where
  graph := ⟨verticalAdj T₁ T₂ v₀⟩
  root := if h : T₁.root = v₀.1 then .inr T₂.root else .inl ⟨T₁.root, h⟩
  gateType
    | .inl u => T₁.gateType u.1
    | .inr w => T₂.gateType w
  isAcyclic := by
    rintro (u₁ | u₂) hcyc
    · rcases vertical_transGen_inl hcyc with ⟨_, heq, htr⟩ | ⟨_, heq⟩
      · exact T₁.isAcyclic u₁.1 ((congrArg Subtype.val (Sum.inl.inj heq)) ▸ htr)
      · exact Sum.inl_ne_inr heq
    · obtain ⟨_, heq, htr⟩ := vertical_transGen_inr hcyc
      exact T₂.isAcyclic u₂ (Sum.inr.inj heq ▸ htr)
  root_reaches := by
    have hsink : T₁.graph.IsSink v₀.1 := (T₁.gateType_eq_be_iff v₀.1).mp v₀.2
    by_cases hroot : T₁.root = v₀.1
    · rw [dite_eq_left hroot]
      rintro (u₁ | w₂)
      · have hr : ReflTransGen T₁.graph.Adj v₀.1 u₁.1 := by
          have := T₁.root_reaches u₁.1; rwa [hroot] at this
        exact (u₁.2 (hsink.eq_of_reflTransGen hr)).elim
      · exact vertical_reflTransGen_inr T₁ T₂ v₀ (T₂.root_reaches w₂)
    · rw [dite_eq_right hroot]
      rintro (u₁ | w₂)
      · exact vertical_reflTransGen_inl T₁ T₂ v₀ hroot u₁.2 (T₁.root_reaches u₁.1)
      · rcases reflTransGen_iff_eq_or_transGen.mp (T₁.root_reaches v₀.1) with heq | htr
        · exact (hroot heq.symm).elim
        · obtain ⟨p, hrp, hpv₀⟩ := TransGen.tail'_iff.mp htr
          have hp : p ≠ v₀.1 := T₁.isAcyclic.isLoopless.ne_of_adj hpv₀
          have h1 := vertical_reflTransGen_inl T₁ T₂ v₀ hroot hp hrp
          have h2 : verticalAdj T₁ T₂ v₀ (.inl ⟨p, hp⟩) (.inr T₂.root) := ⟨rfl, hpv₀⟩
          exact (h1.tail h2).trans (vertical_reflTransGen_inr T₁ T₂ v₀ (T₂.root_reaches w₂))
  gateType_eq_be_iff := by
    rintro (u₁ | w₂)
    · rw [T₁.gateType_eq_be_iff u₁.1]
      refine ⟨fun hsink y hy ↦ ?_, fun hsink x hx ↦ ?_⟩
      · rcases y with w₁ | _; exacts [hsink w₁.1 hy, hsink v₀.1 hy.2]
      · by_cases hxv : x = v₀.1
        · exact hsink (.inr T₂.root) ⟨rfl, hxv ▸ hx⟩
        · exact hsink (.inl ⟨x, hxv⟩) hx
    · rw [T₂.gateType_eq_be_iff w₂]
      refine ⟨fun hsink y hy ↦ ?_, fun hsink z hz ↦ hsink (.inr z) hz⟩
      rcases y with _ | z; exacts [hy, hsink z hy]

@[simp]
theorem verticalCombine_gateType_inl [DecidableEq V₁] (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (v₀ : T₁.BasicEvent) (u : {v : V₁ // v ≠ v₀.1}) :
    (verticalCombine T₁ T₂ v₀).gateType (.inl u) = T₁.gateType u.1 := by rfl

@[simp]
theorem verticalCombine_gateType_inr [DecidableEq V₁] (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (v₀ : T₁.BasicEvent) (w : V₂) :
    (verticalCombine T₁ T₂ v₀).gateType (.inr w) = T₂.gateType w := by rfl

/-- Canonical embedding of retained basic events `u ≠ v₀` of `T₁` into `verticalCombine T₁ T₂ v₀`.
-/
def verticalInlBE [DecidableEq V₁] (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (v₀ : T₁.BasicEvent)
    (u : T₁.BasicEvent) (hu : u.1 ≠ v₀.1) : (verticalCombine T₁ T₂ v₀).BasicEvent :=
  ⟨.inl ⟨u.1, hu⟩, (verticalCombine_gateType_inl T₁ T₂ v₀ ⟨u.1, hu⟩).trans u.2⟩

/-- Canonical embedding of basic events of `T₂` into `verticalCombine T₁ T₂ v₀`. -/
def verticalInrBE [DecidableEq V₁] (T₁ : FaultTree V₁) (T₂ : FaultTree V₂) (v₀ : T₁.BasicEvent)
    (w : T₂.BasicEvent) : (verticalCombine T₁ T₂ v₀).BasicEvent :=
  ⟨.inr w.1, (verticalCombine_gateType_inr T₁ T₂ v₀ w.1).trans w.2⟩

/-- Vertex cardinality of `verticalCombine`: `|{v : V₁ // v ≠ v₀} ⊕ V₂| = |V₁| - 1 + |V₂|`. -/
theorem verticalCombine_card [DecidableEq V₁] (T₁ : FaultTree V₁) (v₀ : T₁.BasicEvent) :
    Fintype.card ({v : V₁ // v ≠ v₀.1} ⊕ V₂) = Fintype.card V₁ - 1 + Fintype.card V₂ := by
  rw [Fintype.card_sum]
  have hsub : Fintype.card {v : V₁ // v ≠ v₀.1} = (Finset.univ.erase v₀.1).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ v₀.1), Finset.card_univ]

/-- Vertical combination preserves `IsTreeStructured`. -/
theorem verticalCombine_isTreeStructured [DecidableEq V₁] {T₁ : FaultTree V₁} {T₂ : FaultTree V₂}
    (v₀ : T₁.BasicEvent) (h₁ : T₁.IsTreeStructured) (h₂ : T₂.IsTreeStructured) :
    (verticalCombine T₁ T₂ v₀).IsTreeStructured := by
  rw [isTreeStructured_iff] at h₁ h₂ ⊢
  rintro (u₁ | w₂) x hx y hy
  · rcases x with a₁ | _ <;> rcases y with b₁ | _
    exacts [congrArg Sum.inl (Subtype.ext (h₁ u₁.1 hx hy)), hy.elim, hx.elim, hx.elim]
  · rcases x with a₁ | a₂ <;> rcases y with b₁ | b₂
    exacts [congrArg Sum.inl (Subtype.ext (h₁ v₀.1 hx.2 hy.2)),
      (T₂.isSource_root b₂ (hx.1 ▸ hy)).elim, (T₂.isSource_root a₂ (hy.1 ▸ hx)).elim,
      congrArg Sum.inr (h₂ w₂ hx hy)]

/-- Structure function of `verticalCombine` on vertices in `T₂`. -/
theorem verticalCombine_structureFunc_inr [DecidableEq V₁] (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (v₀ : T₁.BasicEvent) (w₂ : V₂) (b : (verticalCombine T₁ T₂ v₀).StatusVec) :
    (verticalCombine T₁ T₂ v₀).structureFunc (.inr w₂) b =
      T₂.structureFunc w₂ (fun u ↦ b (verticalInrBE T₁ T₂ v₀ u)) := by
  let K := verticalCombine T₁ T₂ v₀
  refine T₂.adj_induction
    (motive := fun u ↦
      K.structureFunc (.inr u) b = T₂.structureFunc u (fun x ↦ b (verticalInrBE T₁ T₂ v₀ x)))
    (fun u ih ↦ ?_) w₂
  have hch : K.children (.inr u) = (T₂.children u).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext y; rcases y with _ | z <;> simp [K, verticalCombine, verticalAdj]
  rcases hu : T₂.gateType u with _ | _ | _
  · have hu' : K.gateType (.inr u) = .be := hu
    rw [K.structureFunc_be hu', T₂.structureFunc_be hu]; rfl
  · have hu' : K.gateType (.inr u) = .or := hu
    rw [K.structureFunc_or hu', T₂.structureFunc_or hu, hch, Finset.sup_map]
    exact Finset.sup_congr rfl fun w hw ↦ ih w hw
  · have hu' : K.gateType (.inr u) = .and := hu
    rw [K.structureFunc_and hu', T₂.structureFunc_and hu, hch, Finset.inf_map]
    exact Finset.inf_congr rfl fun w hw ↦ ih w hw

/-- Structure function of `verticalCombine` on retained vertices `u₁` of `T₁`, substituting
`T₂.rootStructureFunc` at basic event `v₀`. -/
theorem verticalCombine_structureFunc_inl [DecidableEq V₁] (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (v₀ : T₁.BasicEvent) (u₁ : {v : V₁ // v ≠ v₀.1})
    (b : (verticalCombine T₁ T₂ v₀).StatusVec) :
    (verticalCombine T₁ T₂ v₀).structureFunc (.inl u₁) b =
      T₁.structureFunc u₁.1 (fun u ↦
        if hu : u.1 = v₀.1 then T₂.rootStructureFunc (fun w ↦ b (verticalInrBE T₁ T₂ v₀ w))
        else b (verticalInlBE T₁ T₂ v₀ u hu)) := by
  let K := verticalCombine T₁ T₂ v₀
  let b₂ : T₂.StatusVec := fun w ↦ b (verticalInrBE T₁ T₂ v₀ w)
  let b₁ : T₁.StatusVec := fun u ↦
    if hu : u.1 = v₀.1 then T₂.rootStructureFunc b₂ else b (verticalInlBE T₁ T₂ v₀ u hu)
  have h_inr_root : K.structureFunc (.inr T₂.root) b = T₂.rootStructureFunc b₂ := by
    rw [T₂.rootStructureFunc_def]
    exact verticalCombine_structureFunc_inr T₁ T₂ v₀ T₂.root b
  have h_v₀ : T₁.structureFunc v₀.1 b₁ = T₂.rootStructureFunc b₂ := by
    rw [T₁.structureFunc_be v₀.2]; simp [b₁]
  refine T₁.adj_induction
    (motive := fun v ↦ ∀ hv : v ≠ v₀.1, K.structureFunc (.inl ⟨v, hv⟩) b = T₁.structureFunc v b₁)
    (fun u ih hu_ne ↦ ?_) u₁.1 u₁.2
  let φ : V₁ → {v : V₁ // v ≠ v₀.1} ⊕ V₂ := fun w ↦
    if hw : w = v₀.1 then .inr T₂.root else .inl ⟨w, hw⟩
  have hch_eq : (K.children (.inl ⟨u, hu_ne⟩) : Set ({v : V₁ // v ≠ v₀.1} ⊕ V₂)) =
      φ '' (T₁.children u : Set V₁) := by
    ext y; simp only [Finset.mem_coe, mem_children_iff, Set.mem_image]
    rcases y with w₁ | w₂
    · refine ⟨fun h ↦ ⟨w₁.1, h, by simp [φ, w₁.2]⟩, fun ⟨w, huw, hwφ⟩ ↦ ?_⟩
      by_cases hw : w = v₀.1
      · simp [φ, hw] at hwφ
      · simp only [φ, hw, dite_false, Sum.inl.injEq] at hwφ; cases hwφ; exact huw
    · refine ⟨fun h ↦ ⟨v₀.1, h.2, by simp [φ, h.1]⟩, fun ⟨w, huw, hwφ⟩ ↦ ?_⟩
      by_cases hw : w = v₀.1
      · simp only [φ, hw, dite_true, Sum.inr.injEq] at hwφ; exact ⟨hwφ.symm, hw ▸ huw⟩
      · simp [φ, hw] at hwφ
  have hval : ∀ w ∈ T₁.children u, K.structureFunc (φ w) b = T₁.structureFunc w b₁ := fun w hw ↦ by
    by_cases hw₀ : w = v₀.1
    · subst hw₀; simp only [φ, dite_true]; exact h_inr_root.trans h_v₀.symm
    · simp only [φ, hw₀, dite_false]; exact ih w hw hw₀
  rcases hu_gate : T₁.gateType u with _ | _ | _
  · have hu' : K.gateType (.inl ⟨u, hu_ne⟩) = .be := hu_gate
    rw [K.structureFunc_be hu', T₁.structureFunc_be hu_gate]; simp [b₁, hu_ne, verticalInlBE]
  · have hu' : K.gateType (.inl ⟨u, hu_ne⟩) = .or := hu_gate
    apply Bool.eq_iff_iff.mpr
    rw [K.structureFunc_or_eq_true_iff hu', T₁.structureFunc_or_eq_true_iff hu_gate]
    simp_rw [← Finset.mem_coe, hch_eq, Set.mem_image]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, ht⟩ ↦ ⟨w, hw, (hval w (Finset.mem_coe.mp hw)).symm.trans ht⟩,
      fun ⟨w, hw, ht⟩ ↦ ⟨φ w, ⟨w, hw, rfl⟩, (hval w (Finset.mem_coe.mp hw)).trans ht⟩⟩
  · have hu' : K.gateType (.inl ⟨u, hu_ne⟩) = .and := hu_gate
    apply Bool.eq_iff_iff.mpr
    rw [K.structureFunc_and_eq_true_iff hu', T₁.structureFunc_and_eq_true_iff hu_gate]
    simp_rw [← Finset.mem_coe, hch_eq, Set.mem_image]
    exact ⟨fun h w hw ↦ (hval w (Finset.mem_coe.mp hw)).symm.trans (h (φ w) ⟨w, hw, rfl⟩),
      fun h _ ⟨w, hw, hy⟩ ↦ hy ▸ (hval w (Finset.mem_coe.mp hw)).trans (h w hw)⟩

/-- **Compositional root structure function of `verticalCombine`**: replacing basic event `v₀` of
`T₁` with fault tree `T₂` substitutes `T₂.rootStructureFunc` into the `v₀` coordinate of
`T₁.rootStructureFunc`. -/
theorem verticalCombine_rootStructureFunc [DecidableEq V₁] (T₁ : FaultTree V₁) (T₂ : FaultTree V₂)
    (v₀ : T₁.BasicEvent) (b : (verticalCombine T₁ T₂ v₀).StatusVec) :
    (verticalCombine T₁ T₂ v₀).rootStructureFunc b =
      T₁.rootStructureFunc (fun u ↦
        if hu : u.1 = v₀.1 then T₂.rootStructureFunc (fun w ↦ b (verticalInrBE T₁ T₂ v₀ w))
        else b (verticalInlBE T₁ T₂ v₀ u hu)) := by
  rw [rootStructureFunc_def, rootStructureFunc_def]
  change (verticalCombine T₁ T₂ v₀).structureFunc
    (if h : T₁.root = v₀.1 then .inr T₂.root else .inl ⟨T₁.root, h⟩) b = _
  by_cases hroot : T₁.root = v₀.1
  · rw [dite_eq_left hroot, verticalCombine_structureFunc_inr, ← rootStructureFunc_def, hroot,
      T₁.structureFunc_be v₀.2]; simp
  · rw [dite_eq_right hroot, verticalCombine_structureFunc_inl]

end VerticalCombine
end FaultTree
end Papers.arxiv_2507_02886
