/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Closed
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Ring

/-! # Products of star games -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory Limits
universe u
variable {A B : Type u} [Fintype A] [Fintype B]

/-- A nonempty star has one root and a finite set of leaves. -/
abbrev star (A : Type u) [Fintype A] : Game.{u} where
  Position := Option A
  options
    | none => Finset.univ.map ⟨some, Option.some_injective _⟩
    | some _ => ∅
  finiteTime := ⟨fun p => by
    have leaf {x : Option A} {y : Option A} (h : y ∈ (match x with
        | none => Finset.univ.map ⟨some, Option.some_injective _⟩ | some _ => ∅ : Finset _)) :
        ∃ a, y = some a := by
      cases x with
      | none =>
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
        exact ⟨_, rfl⟩
      | some a => exact False.elim (Finset.notMem_empty _ h)
    obtain ⟨a, e⟩ := leaf (x := p.val 0) (p.property 0)
    have h := p.property 1
    rw [e] at h
    exact Finset.notMem_empty _ h⟩

theorem star_move (p q : Option A) : q ∈ (star A).options p ↔ p = none ∧ q ≠ none := by
  cases p <;> cases q <;> simp [star]

/-- The states above the leaves of a product of two stars are precisely the subdirect relations. -/
abbrev CoverRelation (A B : Type u) :=
  {R : Finset (A × B) // (∀ a, ∃ b, (a, b) ∈ R) ∧ ∀ b, ∃ a, (a, b) ∈ R}

open Classical in
/-- A leaf is a pair of leaves; each root points to all the members of its covering relation. -/
noncomputable abbrev starProduct (A B : Type u) : Game.{u} where
  Position := Sum (CoverRelation A B) (A × B)
  options
    | .inl r => r.val.map ⟨Sum.inr, Sum.inr_injective⟩
    | .inr _ => ∅
  finiteTime := ⟨fun p => by
    have h := p.property 0
    cases e : p.val 0 with
    | inr _ => rw [e] at h; exact Finset.notMem_empty _ h
    | inl r =>
      rw [e] at h
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp h
      have h' := p.property 1
      change Sum.inr z = p.val 1 at hz
      rw [← hz] at h'
      exact Finset.notMem_empty _ h'⟩

/-- First coordinate in the categorical product of stars. -/
@[expose] def starFst : starProduct A B ⟶ star A where
  fn
    | .inl _ => none
    | .inr p => some p.1
  preserve p q h := by
    cases p with
    | inl r =>
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp h
      exact (star_move _ _).mpr ⟨rfl, Option.some_ne_none _⟩
    | inr _ => exact False.elim (Finset.notMem_empty _ h)
  liftMove p q h := by
    cases p with
    | inl r =>
      cases q with
      | none => exact False.elim (((star_move _ _).mp h).right rfl)
      | some a =>
        obtain ⟨b, hb⟩ := r.property.left a
        exact ⟨.inr (a, b), Finset.mem_map.mpr ⟨_, hb, rfl⟩, rfl⟩
    | inr p => exact False.elim (Finset.notMem_empty _ h)

/-- Second coordinate in the categorical product of stars. -/
@[expose] def starSnd : starProduct A B ⟶ star B where
  fn
    | .inl _ => none
    | .inr p => some p.2
  preserve p q h := by
    cases p with
    | inl r =>
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp h
      exact (star_move _ _).mpr ⟨rfl, Option.some_ne_none _⟩
    | inr _ => exact False.elim (Finset.notMem_empty _ h)
  liftMove p q h := by
    cases p with
    | inl r =>
      cases q with
      | none => exact False.elim (((star_move _ _).mp h).right rfl)
      | some b =>
        obtain ⟨a, ha⟩ := r.property.right b
        exact ⟨.inr (a, b), Finset.mem_map.mpr ⟨_, ha, rfl⟩, rfl⟩
    | inr p => exact False.elim (Finset.notMem_empty _ h)

theorem star_root_iff {G : Game.{u}} [Nonempty A] (f : G ⟶ star A) (x) :
    f.fn x = none ↔ (G.options x).Nonempty := by
  constructor
  · intro h
    let a := Classical.arbitrary A
    obtain ⟨t, ht, _⟩ := f.liftMove x (some a) ((star_move _ _).mpr ⟨h, Option.some_ne_none _⟩)
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ((star_move _ _).mp (f.preserve _ _ ht)).left

/-- The equivalence between star morphisms and surjections of leaf sets. -/
@[expose] noncomputable def starHomEquiv [Nonempty A] [Nonempty B] :
    (star A ⟶ star B) ≃ {f : A → B // Function.Surjective f} := by
  classical
  let leaf (f : star A ⟶ star B) (a : A) : B :=
    (f.fn (some a)).get (by
      cases h : f.fn (some a) with
      | some _ => rfl
      | none => exact False.elim (Finset.not_nonempty_empty ((star_root_iff f _).mp h)))
  have hv (f : star A ⟶ star B) (a) : some (leaf f a) = f.fn (some a) := Option.some_get _
  have root (f : star A ⟶ star B) : f.fn none = none :=
    (star_root_iff f _).mpr ⟨some (Classical.arbitrary A), (star_move _ _).mpr ⟨rfl, by simp⟩⟩
  let mk (f : {f : A → B // Function.Surjective f}) : star A ⟶ star B :=
    { fn := Option.map f.val
      preserve := fun x y hy => (star_move _ _).mpr (by
        obtain ⟨rfl, h⟩ := (star_move _ _).mp hy
        exact ⟨rfl, by simpa using h⟩)
      liftMove := fun x y hy => by
        obtain ⟨hx, hy⟩ := (star_move _ _).mp hy
        have h : x = none := by simpa using hx
        subst x
        cases y with
        | none => exact False.elim (((star_move _ _).mp hy).right rfl)
        | some b =>
          obtain ⟨a, rfl⟩ := f.property b
          exact ⟨some a, (star_move _ _).mpr ⟨rfl, by simp⟩, rfl⟩ }
  refine ⟨fun f => ⟨leaf f, fun b => ?_⟩, mk, fun f => ?_, fun f => ?_⟩
  · obtain ⟨x, hx, e⟩ := f.liftMove none (some b) ((star_move _ _).mpr ⟨root f, by simp⟩)
    cases x with
    | none => exact False.elim (((star_move _ _).mp hx).right rfl)
    | some a => exact ⟨a, Option.some.inj ((hv f a).trans e)⟩
  · apply GameHom.ext
    funext t
    cases t with
    | none => exact (root f).symm
    | some a => exact hv f a
  · apply Subtype.ext
    funext a
    exact Option.some.inj (hv (mk f) a)

section Product
variable [Nonempty A] [Nonempty B] {G : Game.{u}} (f : G ⟶ star A) (g : G ⟶ star B)

/-- Coordinates of a pair of leaf images, with an arbitrary extension to roots. -/
noncomputable def coordinates (x : G.Position) : A × B :=
  ((f.fn x).getD (Classical.arbitrary A), (g.fn x).getD (Classical.arbitrary B))

private theorem nonroot_coords {x : G.Position} (hx : f.fn x ≠ none) :
    some (coordinates f g x).1 = f.fn x ∧ some (coordinates f g x).2 = g.fn x := by
  have hg : g.fn x ≠ none := fun h => hx ((star_root_iff f x).mpr ((star_root_iff g x).mp h))
  cases h₁ : f.fn x <;> cases h₂ : g.fn x <;> simp_all [coordinates]

open Classical in
theorem coords_cover {x : G.Position} (hx : f.fn x = none) :
    (∀ a, ∃ b, (a, b) ∈ (G.options x).image (coordinates f g)) ∧
    ∀ b, ∃ a, (a, b) ∈ (G.options x).image (coordinates f g) := by
  have hg := (star_root_iff g x).mpr ((star_root_iff f x).mp hx)
  constructor
  · intro a
    obtain ⟨y, hy, he⟩ := f.liftMove x (some a) ((star_move _ _).mpr ⟨hx, by simp⟩)
    refine ⟨(coordinates f g y).2, Finset.mem_image.mpr ⟨y, hy, Prod.ext ?_ rfl⟩⟩
    simp [coordinates, he]
  · intro b
    obtain ⟨y, hy, he⟩ := g.liftMove x (some b) ((star_move _ _).mpr ⟨hg, by simp⟩)
    refine ⟨(coordinates f g y).1, Finset.mem_image.mpr ⟨y, hy, Prod.ext rfl ?_⟩⟩
    simp [coordinates, he]

open Classical in
/-- Pairing maps into stars records the joint images of all followers of each root. -/
noncomputable def starLift : G ⟶ starProduct A B := by
  let _ : DecidableEq (starProduct A B).Position := fun a b => Classical.propDecidable (a = b)
  let F (x : G.Position) : (starProduct A B).Position := if h : f.fn x = none then
    Sum.inl ⟨(G.options x).image (coordinates f g), coords_cover f g h⟩ else
    Sum.inr (coordinates f g x)
  refine ofImage F (fun x => ?_)
  by_cases h : f.fn x = none
  · rw [show F x = Sum.inl ⟨_, coords_cover f g h⟩ from dite_eq_left h]
    change _ = Finset.map _ _
    rw [Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro y hy
    exact dite_eq_right ((star_move _ _).mp (f.preserve x y hy)).right
  · have he := Finset.not_nonempty_iff_eq_empty.mp (fun hn => h ((star_root_iff f x).mpr hn))
    rw [he, Finset.image_empty, show F x = Sum.inr _ from dite_eq_right h]

theorem starLift_fst : starLift f g ≫ starFst = f := by
  apply GameHom.ext
  funext x
  change starFst.fn ((starLift f g).fn x) = f.fn x
  by_cases h : f.fn x = none
  · simp [starLift, ofImage, h, starFst]
  · simpa [starLift, ofImage, h, starFst] using (nonroot_coords f g h).left

theorem starLift_snd : starLift f g ≫ starSnd = g := by
  apply GameHom.ext
  funext x
  change starSnd.fn ((starLift f g).fn x) = g.fn x
  by_cases h : f.fn x = none
  · have hg := (star_root_iff g x).mpr ((star_root_iff f x).mp h)
    simpa [starLift, ofImage, h, starSnd] using hg.symm
  · simpa [starLift, ofImage, h, starSnd] using (nonroot_coords f g h).right

end Product

/-- The projections jointly distinguish arrows. Roots with identical projections are
distinguished using their successor sets. -/
theorem star_joint {G : Game.{u}} {f g : G ⟶ starProduct A B}
    (hl : f ≫ starFst = g ≫ starFst) (hr : f ≫ starSnd = g ≫ starSnd) : f = g := by
  classical
  let _ : DecidableEq (starProduct A B).Position := fun a b => Classical.propDecidable (a = b)
  have wf : WellFounded (fun y x => y ∈ G.options x) :=
    wellFounded_iff_isEmpty_descending_chain.2 G.finiteTime
  apply GameHom.ext
  funext x
  induction x using wf.induction with
  | h x ih =>
    have hh := (f.image_options x).symm.trans ((Finset.image_congr ih).trans (g.image_options x))
    have h₁ := congrArg (fun k : G ⟶ star A => k.fn x) hl
    have h₂ := congrArg (fun k : G ⟶ star B => k.fn x) hr
    change starFst.fn (f.fn x) = starFst.fn (g.fn x) at h₁
    change starSnd.fn (f.fn x) = starSnd.fn (g.fn x) at h₂
    cases e : f.fn x <;> cases e' : g.fn x <;>
      simp_all [starFst, starSnd, starProduct, Prod.ext_iff, Subtype.ext_iff]

/-- Concrete product in Game, as used in Appendix B.3.4. -/
noncomputable def starsIsProduct (A B : Type u) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    IsLimit (BinaryFan.mk (starFst (A := A) (B := B)) starSnd) :=
  BinaryFan.isLimitMk (fun s => starLift s.fst s.snd) (fun _ => starLift_fst _ _)
    (fun _ => starLift_snd _ _) (fun s _ h₁ h₂ =>
      star_joint (h₁.trans (starLift_fst s.fst s.snd).symm)
        (h₂.trans (starLift_snd s.fst s.snd).symm))

private theorem stirling_aux (n : ℕ) :
    let s := Nat.stirlingSecond (n + 1)
    s 2 * s 2 = 6 * s 4 + 6 * s 3 + s 2 ∧
    s 2 * s 3 = 60 * s 6 + 60 * s 5 + 24 * s 4 + 3 * s 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let s := Nat.stirlingSecond (n + 1)
    have h : s 2 * s 2 = 6 * s 4 + 6 * s 3 + s 2 := ih.left
    have k : s 2 * s 3 = 60 * s 6 + 60 * s 5 + 24 * s 4 + 3 * s 3 := ih.right
    dsimp only
    rw [Nat.stirlingSecond_succ_succ (n + 1) 1,
      Nat.stirlingSecond_succ_succ (n + 1) 2,
      Nat.stirlingSecond_succ_succ (n + 1) 3,
      Nat.stirlingSecond_succ_succ (n + 1) 4,
      Nat.stirlingSecond_succ_succ (n + 1) 5]
    -- Fold the previous row back into the abbreviation used by the induction hypothesis.
    rw [show Nat.stirlingSecond (n + 1) = s from rfl]
    rw [show s 1 = 1 from Nat.stirlingSecond_one_right _]
    constructor
    · calc
        _ = 4*(s 2*s 2)+4*s 2+1 := by ring
        _ = _ := by
          rw [h]
          ring
    · calc
        _ = 2*(s 2*s 2)+6*(s 2*s 3)+s 2+3*s 3 := by ring
        _ = _ := by
          rw [h, k]
          ring

/-- The numerical Stirling identity from the product of the two- and three-leaf stars. -/
theorem star_stirling_identity (n : ℕ) :
    let s := Nat.stirlingSecond n
    (2 * s 2) * (6 * s 3) = 720 * s 6 + 720 * s 5 + 288 * s 4 + 36 * s 3 := by
  cases n with
  | zero => decide
  | succ n =>
    let s := Nat.stirlingSecond (n + 1)
    change (2*s 2)*(6*s 3) = _
    calc
      _ = 12*(s 2*s 3) := by ring
      _ = _ := by rw [(stirling_aux n).right]; ring

end Papers.arxiv_2510_22886
