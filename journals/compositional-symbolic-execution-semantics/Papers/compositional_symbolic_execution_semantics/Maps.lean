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

public import Papers.compositional_symbolic_execution_semantics.Expr

public section

namespace Papers.compositional_symbolic_execution_semantics

open Aexpr Bexpr

/-- A Boolean equality test that agrees with propositional equality. -/
class HasEqb (X : Type) where
  /-- Test two elements for equality. -/
  eqb : X → X → Bool
  /-- The test returns `true` exactly when the elements are equal. -/
  eqb_spec : ∀ x y, Bool.Reflects (eqb x y) (x = y)

open HasEqb

instance stringEqb : HasEqb string where
  eqb x y := decide (x = y)
  eqb_spec x y := by
    cases h : decide (x = y) <;> simp_all [Bool.Reflects]

instance natEqb : HasEqb Nat where
  eqb x y := decide (x = y)
  eqb_spec x y := by
    cases h : decide (x = y) <;> simp_all [Bool.Reflects]

variable {X A : Type}

theorem eqb_refl [HasEqb X] (x : X) : eqb x x = true := by
  have h := eqb_spec x x
  cases e : eqb x x <;> simp_all [Bool.Reflects]

theorem eqb_neq [HasEqb X] (x y : X) : eqb x y = false ↔ x ≠ y := by
  have h := eqb_spec x y
  cases e : eqb x y <;> simp_all [Bool.Reflects]

/-- A map that supplies a value for every key. -/
abbrev TotalMap (X A : Type) := X → A

/-- Replace the binding of `x` in `s` with `e`, preserving all other bindings. -/
@[expose] def update [HasEqb X] (s : TotalMap X A) (x : X) (e : A) : TotalMap X A :=
  fun y => bif eqb x y then e else s y

/-- The initial map that assigns the default value `x` to every key. -/
@[expose] def emptyMap (x : A) : TotalMap X A := fun _ => x

theorem apply_empty (x : X) (v : A) : emptyMap v x = v := rfl

theorem update_eq [HasEqb X] (x : X) (m : TotalMap X A) (v : A) :
    update m x v x = v := by simp [update, eqb_refl]

theorem update_neq [HasEqb X] (m : TotalMap X A) (x y : X) (v : A) (h : x ≠ y) :
    update m x v y = m y := by simp [update, (eqb_neq x y).mpr h]

theorem equal_maps {m m' : TotalMap X A} (h : m = m') (x : X) : m x = m' x :=
  congrFun h x

theorem update_shadow [HasEqb X] (m : TotalMap X A) (x : X) (v1 v2 : A) :
    update (update m x v1) x v2 = update m x v2 := by
  funext y
  unfold update
  cases eqb x y <;> rfl

theorem update_comm [HasEqb X] (m : TotalMap X A) (x1 x2 : X) (v1 v2 : A)
    (h : x1 ≠ x2) : update (update m x2 v2) x1 v1 = update (update m x1 v1) x2 v2 := by
  funext y
  by_cases e : x1 = y
  · subst y
    rw [update_eq, update_neq _ _ _ _ (Ne.symm h), update_eq]
  · rw [update_neq _ _ _ _ e]
    unfold update
    rw [(eqb_neq x1 y).mpr e]
    rfl

/-- A symbolic state mapping each variable to an arithmetic expression. -/
abbrev sub := TotalMap string Aexpr
/-- The substitution that sends each variable to itself. -/
@[expose] def idSub : sub := AVar
/-- A concrete state mapping each variable to a natural number. -/
abbrev Valuation := TotalMap string Nat

/-- Simultaneously replace the variables of an arithmetic expression according to `s`. -/
@[expose] def Aapply (s : sub) : Aexpr → Aexpr
  | AConst n => AConst n
  | AVar x => s x
  | APlus a b => APlus (Aapply s a) (Aapply s b)

theorem Aapply_id (e : Aexpr) : Aapply idSub e = e := by
  induction e <;> simp_all [Aapply, idSub]

/-- Apply `s` to the arithmetic expressions in a Boolean formula. -/
@[expose] def Bapply (s : sub) : Bexpr → Bexpr
  | BTrue => BTrue
  | BFalse => BFalse
  | BNot b => BNot (Bapply s b)
  | BAnd a b => BAnd (Bapply s a) (Bapply s b)
  | BImpl a b => BImpl (Bapply s a) (Bapply s b)
  | BLeq a b => BLeq (Aapply s a) (Aapply s b)

theorem Bapply_id (e : Bexpr) : Bapply idSub e = e := by
  induction e <;> simp_all [Bapply, Aapply_id]

/-- Evaluate an arithmetic expression under the valuation `V`. -/
@[expose] def Aeval (V : Valuation) : Aexpr → Nat
  | AConst n => n
  | AVar x => V x
  | APlus a b => Aeval V a + Aeval V b

/-- Compute the truth value of a Boolean formula under the valuation `V`. -/
@[expose] def Beval (V : Valuation) : Bexpr → Bool
  | BTrue => true
  | BFalse => false
  | BNot b => !(Beval V b)
  | BAnd a b => Beval V a && Beval V b
  | BImpl a b => !(Beval V a) || Beval V b
  | BLeq a b => Nat.ble (Aeval V a) (Aeval V b)

/-- The valuation obtained by evaluating every binding of `s` under `V`. -/
@[expose] def Comp (V : Valuation) (s : sub) : Valuation := fun x => Aeval V (s x)

theorem comp_sub (V : Valuation) (s : sub) (e : Aexpr) :
    Aeval (Comp V s) e = Aeval V (Aapply s e) := by
  induction e <;> simp_all [Aapply, Aeval, Comp]

theorem comp_subB (V : Valuation) (s : sub) (e : Bexpr) :
    Beval (Comp V s) e = Beval V (Bapply s e) := by
  induction e <;> simp_all [Bapply, Beval, comp_sub]

theorem asgn_sound (V : Valuation) (s : sub) (x : string) (e : Aexpr) :
    Comp V (update s x (Aapply s e)) = update (Comp V s) x (Aeval (Comp V s) e) := by
  funext y
  rw [comp_sub]
  unfold Comp update
  cases eqb x y <;> rfl

theorem comp_id (V : Valuation) : Comp V idSub = V := rfl


theorem asgn_sound' (V : Valuation) (x : string) (e : Aexpr) :
    Comp V (update idSub x e) = update V x (Aeval V e) := by
  simpa only [comp_id,Aapply_id] using asgn_sound V idSub x e

/-- The concrete state transformer denoted by substitution `s`. -/
@[expose] def denotSub (s : sub) : Valuation → Valuation := fun v => Comp v s
theorem denot_id_sub : denotSub idSub = fun v => v := rfl

/-- Compose `s` followed by `t` by substituting `s` into each expression in `t`. -/
@[expose] def composeSubs (s t : sub) : sub := fun x => Aapply s (t x)

theorem compose_subs_id (s : sub) : composeSubs idSub s = s := funext fun _ => Aapply_id _
theorem compose_subs_id' (s : sub) : composeSubs s idSub = s := rfl

theorem Aapply_compose (s t : sub) (e : Aexpr) :
    Aapply s (Aapply t e) = Aapply (composeSubs s t) e := by
  induction e with
  | APlus _ _ i j => simp only [Aapply,i,j]
  | _ => rfl

theorem Bapply_compose (s t : sub) (b : Bexpr) :
    Bapply s (Bapply t b) = Bapply (composeSubs s t) b := by
  induction b <;> simp_all only [Bapply,Aapply_compose]

theorem compose_subs_assoc (s t r : sub) :
    composeSubs s (composeSubs t r) = composeSubs (composeSubs s t) r :=
  funext fun x => Aapply_compose s t (r x)
theorem compose_comp (v : Valuation) (s t : sub) :
    Comp v (composeSubs s t) = (fun x => Comp (Comp v s) t x) :=
  funext fun x => (comp_sub v s (t x)).symm
theorem compose_sub_spec (s t : sub) :
    denotSub (composeSubs s t) = fun v => denotSub t (denotSub s v) :=
  funext fun v => compose_comp v s t

theorem asgn_compose (s : sub) (x : string) (e : Aexpr) :
    update s x (Aapply s e) = composeSubs s (update idSub x e) := by
  funext y
  unfold composeSubs update
  cases eqb x y <;> rfl

theorem asgn_compose' (s t : sub) (x : string) (e : Aexpr) :
    update (composeSubs s t) x (Aapply (composeSubs s t) e) =
      composeSubs s (update t x (Aapply t e)) := by
  rw [asgn_compose,asgn_compose t,compose_subs_assoc]


/-- A set represented by its membership predicate. -/
abbrev Ensemble (X : Type) := X → Prop
/-- The set of all elements of the given type. -/
@[expose] def fullSet {X : Type} : Ensemble X := fun _ => True
/-- The set with no elements. -/
@[expose] def emptySet {X : Type} : Ensemble X := fun _ => False
/-- The set whose only element is `x`. -/
@[expose] def Singleton {X : Type} (x : X) : Ensemble X := fun y => y = x
/-- The set of elements belonging to both `A` and `B`. -/
@[expose] def Intersection {X : Type} (A B : Ensemble X) : Ensemble X := fun x => A x ∧ B x
/-- The set of all elements of the given type outside `A`. -/
@[expose] def Complement {X : Type} (A : Ensemble X) : Ensemble X := fun x => ¬ A x
/-- The set of elements belonging to `A`, to `B`, or to both. -/
@[expose] def Union {X : Type} (A B : Ensemble X) : Ensemble X := fun x => A x ∨ B x
/-- Every member of `A` is also a member of `B`. -/
@[expose] def Included {X : Type} (A B : Ensemble X) := ∀ x, A x → B x
/-- The set of valuations that satisfy the Boolean formula `g`. -/
@[expose] def denotB (g : Bexpr) : Ensemble Valuation := fun v => Beval v g = true
theorem denotB_true (v : Valuation) (g : Bexpr) : denotB g v ↔ Beval v g = true := Iff.rfl
theorem denotB_false (v : Valuation) (g : Bexpr) :
    Complement (denotB g) v ↔ Beval v g = false := by simp [Complement, denotB]
theorem denotB_top : denotB .BTrue = fullSet := by funext v; simp [denotB, Beval, fullSet]
theorem denotB_bot : denotB .BFalse = emptySet := by funext v; simp [denotB, Beval, emptySet]
theorem denotB_neg (g : Bexpr) : denotB (.BNot g) = Complement (denotB g) := by
  funext v; simp [denotB, Beval, Complement]
theorem denotB_and (g h : Bexpr) : denotB (.BAnd g h) =
    Intersection (denotB g) (denotB h) := by
  funext v; simp [denotB, Beval, Intersection]

theorem denotB_impl (b c : Bexpr) :
    denotB (.BImpl b c) = Union (Complement (denotB b)) (denotB c) := by
  funext v; simp [denotB,Beval,Union,Complement]
end Papers.compositional_symbolic_execution_semantics
