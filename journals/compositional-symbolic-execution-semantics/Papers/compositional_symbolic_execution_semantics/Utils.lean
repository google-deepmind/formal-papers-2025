module

/- Source paper attribution (adapted work):
Erik Voogd, Åsmund Aqissiaq Arild Kløvstad, Einar Broch Johnsen and Andrzej Wąsowski,
“Compositional symbolic execution semantics”, https://doi.org/10.1016/j.tcs.2025.115263.
Copyright © 2025 the authors. The article and Åsmund Kløvstad's accompanying Rocq development
(https://doi.org/10.5281/zenodo.14698419) are licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/) and provided without warranties.
This AI-assisted Lean 4 adaptation translates the development and documents discrepancies.
No endorsement by the original authors is implied. See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_semantics.Maps

public section

namespace Papers.compositional_symbolic_execution_semantics

theorem nat_eq_dec (n m : Nat) : n = m ∨ n ≠ m := Decidable.em _
section
variable {X Y Z I : Type}
/-- A set with at most one element, as for the outcomes of a deterministic program. -/
@[expose] def subSingleton (A : Ensemble X) := A = emptySet ∨ ∃ x, A = Singleton x
theorem sub_singleton_empty : subSingleton (emptySet (X := X)) := .inl rfl
theorem sub_singleton_singleton (x : X) : subSingleton (Singleton x) := .inr ⟨x,rfl⟩
theorem singleton_not_empty (x : X) : emptySet ≠ Singleton x := by
  intro e
  have h : emptySet x := by rw [e]; rfl
  exact h

/-- Relational composition that takes a step of `f` followed by a step of `g`. -/
@[expose] def setCompose (f : X → Ensemble Y) (g : Y → Ensemble Z) : X → Ensemble Z :=
  fun x z => ∃ y, f x y ∧ g y z

section
variable (X : Type) (A B C : Ensemble X)
theorem intersect_full : Intersection fullSet A = A := by
  funext x; exact true_and (A x)
theorem intersect_comm : Intersection A B = Intersection B A := by
  funext x; exact propext and_comm
theorem intersect_assoc : Intersection A (Intersection B C) =
    Intersection (Intersection A B) C := by
  funext x; exact propext and_assoc.symm
end


theorem intersect_full' (A : Ensemble X) : Intersection A fullSet = A := by
  rw [intersect_comm,intersect_full]
/-- The inputs that `F` maps into `B`. -/
@[expose] def inverseImage (F : X → X) (B : Ensemble X) : Ensemble X := fun x => B (F x)
theorem inverse_id (A : Ensemble X) : inverseImage (fun x => x) A = A := rfl
theorem inverse_full (F : X → X) : inverseImage F fullSet = fullSet := rfl
theorem inverse_empty (F : X → X) : inverseImage F emptySet = emptySet := rfl
theorem inverse_complement (F : X → X) (B : Ensemble X) :
    inverseImage F (Complement B) = Complement (inverseImage F B) := rfl
theorem inverse_intersection (F : X → X) (A B : Ensemble X) :
    inverseImage F (Intersection A B) = Intersection (inverseImage F A) (inverseImage F B) := rfl
theorem inverse_inverse (F G : X → X) (B : Ensemble X) :
    inverseImage F (inverseImage G B) = inverseImage (fun x => G (F x)) B := rfl
theorem inverse_union (f : X → X) (A B : Ensemble X) :
    inverseImage f (Union A B) = Union (inverseImage f A) (inverseImage f B) := rfl

/-- The set of elements that belong to at least one set in the indexed family `Fs`. -/
inductive Union_Fam {X I : Type} (Fs : I → Ensemble X) : X → Prop where
  | Fam_intro {i x} : Fs i x → Union_Fam Fs x


theorem fam_iff (F : I → Ensemble X) (x : X) : Union_Fam F x ↔ ∃ i, F i x := by
  constructor
  · rintro ⟨h⟩; exact ⟨_,h⟩
  · rintro ⟨_,h⟩; exact .Fam_intro h

theorem union_fam_singleton (d : ∀ i j : I, i = j ∨ i ≠ j) (F : I → Ensemble X) (x : X)
    (h : ∃ i, F i = Singleton x ∧ ∀ j, j ≠ i → F j = emptySet) : Union_Fam F = Singleton x := by
  obtain ⟨i,e,k⟩ := h
  funext y; apply propext
  rw [fam_iff]
  constructor
  · rintro ⟨j,l⟩
    rcases d j i with rfl|n
    · rwa [e] at l
    · rw [k j n] at l; exact False.elim l
  · intro l; exact ⟨i,by rwa [e]⟩

theorem union_fam_empty (F : I →
    Ensemble X) (h : ∀ i, F i = emptySet) : Union_Fam F = emptySet := by
  funext x; simp [fam_iff,h,emptySet]

theorem union_fam_sub_singleton (d : ∀ i j : I, i = j ∨ i ≠ j) (F : I → Ensemble X)
    (h : (∃ x i, F i = Singleton x ∧ ∀ j, j ≠ i → F j = emptySet) ∨ ∀ i, F i = emptySet) :
    subSingleton (Union_Fam F) := by
  rcases h with ⟨x,k⟩|k
  · exact .inr ⟨x,union_fam_singleton d F x k⟩
  · exact .inl (union_fam_empty F k)

variable (f : X → Ensemble Y) (g : Y → Ensemble Z) (x : X) (y : Y) (z : Z)
theorem set_compose_singleton_first (h : f x = Singleton y) : setCompose f g x = g y := by
  funext v; simp [setCompose,h,Singleton]
theorem set_compose_singleton (i : f x = Singleton y) (j : g y = Singleton z) :
    setCompose f g x = Singleton z := (set_compose_singleton_first f g x y i).trans j
theorem singleton_inv (x' : X) : Singleton x = Singleton x' ↔ x = x' :=
  ⟨fun h => show Singleton x' x from h ▸ (show Singleton x x from rfl),congrArg Singleton⟩
theorem set_compose_empty (h : f x = emptySet) : setCompose f g x = emptySet := by
  funext v; simp [setCompose,h,emptySet]
theorem set_compose_inv (h : setCompose f g x = Singleton z) (y : Y) (i : f x y) :
    Included (g y) (Singleton z) := by
  intro v j; rw [← h]; exact ⟨y,i,j⟩
theorem set_compose_inv' (h : setCompose f g x = Singleton z) :
    ∃ u, f x u ∧ Included (g u) (Singleton z) := by
  have k : setCompose f g x z := by rw [h]; rfl
  obtain ⟨u,i,_⟩ := k
  exact ⟨u,i,set_compose_inv f g x z h u i⟩
theorem union_unit_r (A : Ensemble X) : Union A emptySet = A := by funext v; simp [Union,emptySet]
theorem union_unit_l (A : Ensemble X) : Union emptySet A = A := by funext v; simp [Union,emptySet]
theorem sub_singleton_set_compose_first (i : subSingleton (f x)) (j : ∀ u, subSingleton (g u)) :
    subSingleton (setCompose f g x) := by
  rcases i with h|⟨u,h⟩
  · exact .inl (set_compose_empty f g x h)
  · rw [set_compose_singleton_first f g x u h]; apply j
theorem sub_singleton_set_compose_snd (i : f x = Singleton y) (j : subSingleton (g y)) :
    subSingleton (setCompose f g x) := by rwa [set_compose_singleton_first f g x y i]
theorem sub_singleton_if (b : Bool) (u : X) : subSingleton (bif b then Singleton u else emptySet)
    := by
  cases b; exact sub_singleton_empty; exact sub_singleton_singleton _
theorem sub_singleton_if' (b : Bool) (u : X) : subSingleton (bif b then emptySet else Singleton u)
    := by
  cases b; exact sub_singleton_singleton _; exact sub_singleton_empty
end

section
variable {A : Type} {R : A → A → Prop}

/-- Reflexive transitive closure built by appending one last step to a path. -/
inductive clos_refl_trans_n1 {X : Type} (r : X → X → Prop) (x : X) : X → Prop where
  | refl : clos_refl_trans_n1 r x x
  | tail {y z} : r y z → clos_refl_trans_n1 r x y → clos_refl_trans_n1 r x z

/-- Reflexive transitive closure built by prepending one first step to a path. -/
inductive clos_refl_trans_1n {X : Type} (r : X → X → Prop) : X → X → Prop where
  | refl {x} : clos_refl_trans_1n r x x
  | head {x y z} : r x y → clos_refl_trans_1n r y z → clos_refl_trans_1n r x z

theorem clos_rtn1_trans {x y z : A} (i : clos_refl_trans_n1 R x y)
    (j : clos_refl_trans_n1 R y z) : clos_refl_trans_n1 R x z := by
  induction j with
  | refl => exact i
  | tail e _ ih => exact .tail e ih

theorem clos_rtn1_rt1n {x y : A} (i : clos_refl_trans_n1 R x y) :
    clos_refl_trans_1n R x y := by
  induction i with
  | refl => exact .refl
  | tail e prev ih =>
    clear prev
    revert e
    induction ih with
    | refl => exact fun e => .head e .refl
    | head a _ k => exact fun e => .head a (k e)

theorem clos_rt1n_rtn1 {x y : A} (i : clos_refl_trans_1n R x y) :
    clos_refl_trans_n1 R x y := by
  induction i with
  | refl => exact .refl
  | head e _ ih => exact clos_rtn1_trans (.tail e .refl) ih

theorem clos_rt1n_rtn1_iff (x y : A) :
    clos_refl_trans_1n R x y ↔ clos_refl_trans_n1 R x y :=
  ⟨clos_rt1n_rtn1,clos_rtn1_rt1n⟩

theorem clos_rtn1_refl (x : A) : clos_refl_trans_n1 R x x := .refl

theorem app_tail_inj (t s u : List A) (h : t ++ s = t ++ u) : s = u :=
  List.append_cancel_left h

theorem app_nil_unique_r (t s : List A) (h : t = t ++ s) : s = [] :=
  List.append_cancel_left (show t ++ s = t ++ [] by simpa using h.symm)

theorem app_nil_unique_l (t s : List A) (h : t = s ++ t) : s = [] :=
  by
    have e := congrArg List.length h.symm
    rw [List.length_append] at e
    exact List.eq_nil_of_length_eq_zero (Nat.add_right_cancel (e.trans (Nat.zero_add _).symm))
end


/-- Run `f` on a successful result of `m` and propagate `none` on failure. -/
@[expose] def optionBind {X Y : Type} (m : Option X) (f : X → Option Y) : Option Y :=
  match m with
  | none => none
  | some x => f x

/-- Run the partial computation `f`, then run `g` if `f` succeeds. -/
@[expose] def optionCompose {X Y Z : Type} (f : X → Option Y) (g : Y → Option Z) : X → Option Z :=
  fun x => optionBind (f x) g

/-- View a total function as a partial computation that always succeeds. -/
@[expose] def optionLift {X Y : Type} (f : X → Y) : X → Option Y := fun x => some (f x)


theorem option_inversion {X Y : Type} {x : Option X} {f : X → Option Y} {y : Y}
    (h : optionBind x f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => contradiction
  | some a => exact ⟨a, rfl, h⟩


theorem option_inversion' {X Y : Type} {x : Option X} {f : X → Option Y} {y : Y}
    (h : ∃ a, x = some a ∧ f a = some y) : optionBind x f = some y := by
  obtain ⟨_,rfl,h⟩ := h; exact h
theorem some_not_none {X : Type} (x : X) : some x ≠ none := by intro h; cases h
theorem option_inversion_none {X Y : Type} (x : Option X) (f : X → Option Y)
    (h : optionBind x f = none) : x = none ∨ ∃ a, x = some a ∧ f a = none := by
  cases x with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a,rfl,h⟩

section
variable {X : Type}
/-- `nFold n g x` applies `g` exactly `n` times starting at `x`. -/
@[expose] def nFold : Nat → (X → X) → X → X
  | 0, _, x => x
  | n+1, g, x => g (nFold n g x)
theorem n_fold_inversion (n : Nat) (g : X → X) (x : X) :
    g (nFold n g x) = nFold (n+1) g x := rfl
theorem n_fold_step (n : Nat) (g : X → X) (x y : X) (h : nFold (n+1) g x = y) :
    ∃ z, nFold n g x = z ∧ g z = y := ⟨_, rfl, h⟩
theorem n_fold_construct (n : Nat) (g : X → X) (x y z : X)
    (h : nFold n g x = y) (k : g y = z) : nFold (n+1) g x = z := (congrArg g h).trans k
/-- `nFoldSet n f x` collects the states reachable from `x` in exactly `n` steps of `f`. -/
@[expose] def nFoldSet : Nat → (X → Ensemble X) → X → Ensemble X
  | 0, _ => Singleton
  | n+1, f => setCompose f (nFoldSet n f)

theorem sub_singleton_n_fold_set (n : Nat) (f : X → Ensemble X) (x : X)
    (h : ∀ a, subSingleton (f a)) : subSingleton (nFoldSet n f x) := by
  induction n generalizing x with
  | zero => exact sub_singleton_singleton _
  | succ n ih => exact sub_singleton_set_compose_first _ _ _ (h x) ih
end

section
variable {A : Type}
theorem head_app (xs : List A) (x : A) (h : xs ≠ []) (d : A) :
    (xs ++ [x]).headD d = xs.headD d := by cases xs <;> simp_all
theorem last_cons (xs : List A) (x : A) (h : xs ≠ []) (d : A) :
    (x::xs).getLastD d = xs.getLastD d := by cases xs <;> simp_all
theorem last_non_empty (xs : List A) (h : xs ≠ []) (d e : A) :
    xs.getLastD d = xs.getLastD e := by cases xs <;> simp_all [List.getLastD]
theorem head_non_empty (xs : List A) (h : xs ≠ []) (d e : A) :
    xs.headD d = xs.headD e := by cases xs <;> simp_all
theorem nth_cons (xs : List A) (j : Nat) (x : A) (_ : xs ≠ []) (d : A) :
    (List.drop (j) xs).headD d = (List.drop (j+1) (x::xs)).headD d := by rfl
theorem nth_last (xs : List A) (d : A) :
    xs.getLastD d = (List.drop (xs.length.pred) xs).headD d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [last_cons _ _ (by simp),ih]; rfl
theorem nth_length_cons (xs : List A) (x : A) (h : xs ≠ []) (d : A) :
    (List.drop (xs.length) (x::xs)).headD d = xs.getLastD d := by
  rw [nth_last]; cases xs; contradiction; rfl
theorem nth_length_app (xs : List A) (x : A) (_ : xs ≠ []) (d : A) :
    (List.drop (xs.length) (xs ++ [x])).headD d = x := by simp
theorem length_one_iff_singl (l : List A) : l.length = 1 ↔ ∃ a, l = [a] :=
  List.length_eq_one_iff
theorem length_two_iff (l : List A) : l.length = 2 ↔ ∃ a b, l = [a,b] := by
  cases l <;> simp [List.length_eq_one_iff]
theorem length_SSm_iff (l : List A) (m : Nat) :
    l.length = m+2 ↔ ∃ a b u, l = [a] ++ u ++ [b] ∧ u.length = m := by
  constructor
  · cases l with
    | nil => exact fun h => Nat.noConfusion h
    | cons x xs =>
      intro h
      have ne : xs ≠ [] := by intro e; subst xs; exact Nat.noConfusion (Nat.succ.inj h)
      exact ⟨x,xs.getLast ne,xs.dropLast,
        by simp [List.dropLast_concat_getLast ne],by rw [List.length_dropLast,Nat.succ.inj h]; rfl⟩
  · rintro ⟨a,b,u,rfl,h⟩; rw [List.singleton_append,List.length_append,List.length_cons,h]; rfl
end
end Papers.compositional_symbolic_execution_semantics
