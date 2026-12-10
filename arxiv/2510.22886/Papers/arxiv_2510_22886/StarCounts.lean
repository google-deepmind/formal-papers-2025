/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Stars
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! # Counting the maps between two star games -/

@[expose] public section

namespace Papers.arxiv_2510_22886

private abbrev Onto (A B : Type) := {f : A → B // Function.Surjective f}

private def recode {A B C D : Type} (i : A ≃ B) (j : C ≃ D) : Onto A C ≃ Onto B D where
  toFun f := ⟨j ∘ f.val ∘ i.symm, j.surjective.comp (f.property.comp i.symm.surjective)⟩
  invFun f := ⟨j.symm ∘ f.val ∘ i, j.symm.surjective.comp (f.property.comp i.surjective)⟩
  left_inv f := Subtype.ext (funext (fun _ => by simp))
  right_inv f := Subtype.ext (funext (fun _ => by simp))

private def coveredTail {A : Type} {k : ℕ} (b : Fin (k + 1)) :
    (Onto A (Fin (k + 1)) ⊕ Onto A (Fin k)) →
    {t : A → Fin (k + 1) // ∀ y, y ≠ b → y ∈ Set.range t}
  | .inl f => ⟨f.val, fun y _ => f.property y⟩
  | .inr g => ⟨b.succAbove ∘ g.val, fun y hy => by
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hy
    obtain ⟨a, rfl⟩ := g.property z
    exact ⟨a, hz⟩⟩

private theorem coveredTail_bijective {A : Type} {k : ℕ} (b : Fin (k + 1)) :
    Function.Bijective (coveredTail (A := A) b) := by
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    cases x with
    | inl f =>
      cases y with
      | inl g => exact congrArg Sum.inl (Subtype.ext e)
      | inr g =>
        obtain ⟨a, ha⟩ := f.property b
        exact False.elim (Fin.succAbove_ne b _ ((congrFun e a).symm.trans ha))
    | inr f =>
      cases y with
      | inl g =>
        obtain ⟨a, ha⟩ := g.property b
        exact False.elim (Fin.succAbove_ne b _ ((congrFun e a).trans ha))
      | inr g =>
        exact congrArg Sum.inr (Subtype.ext (funext (fun a => b.succAbove_right_injective
          (congrFun e a))))
  · intro t
    by_cases hb : b ∈ Set.range t.val
    · exact ⟨.inl ⟨_, fun y => by
        by_cases h : y = b
        · exact h ▸ hb
        · exact t.property y h⟩, rfl⟩
    · have lift (a : A) := Fin.exists_succAbove_eq
          (show t.val a ≠ b from fun h => hb ⟨a, h⟩)
      choose g hg using lift
      refine ⟨.inr ⟨g, fun z => ?_⟩, Subtype.ext (funext hg)⟩
      obtain ⟨a, ha⟩ := t.property _ (Fin.succAbove_ne b z)
      exact ⟨a, b.succAbove_right_injective ((hg a).trans ha)⟩

private def consOnto {A B : Type} :
    (Σ b : B, {t : A → B // ∀ y, y ≠ b → y ∈ Set.range t}) ≃ Onto (Option A) B where
  toFun
    | ⟨b,t⟩ => ⟨fun x => x.elim b t.val, fun y => by
      by_cases h : y = b
      · exact ⟨none, h.symm⟩
      · obtain ⟨a, ha⟩ := t.property y h
        exact ⟨some a, ha⟩⟩
  invFun f := ⟨f.val none, ⟨fun a => f.val (some a), fun y h => by
    obtain ⟨a, ha⟩ := f.property y
    cases a with
    | none => exact False.elim (h ha.symm)
    | some a => exact ⟨a, ha⟩⟩⟩
  left_inv x := by cases x; rfl
  right_inv f := Subtype.ext (funext (fun x => by cases x <;> rfl))

open Classical in
private theorem onto_card (n k : ℕ) :
    Fintype.card (Onto (Fin n) (Fin k)) = k.factorial * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      have : IsEmpty (Onto (Fin 0) (Fin (k + 1))) :=
        ⟨fun f => (f.property 0).elim (fun x _ => Fin.elim0 x)⟩
      simp [Nat.stirlingSecond]
  | succ n ih =>
    cases k with
    | zero =>
      have : IsEmpty (Onto (Fin (n + 1)) (Fin 0)) := ⟨fun f => Fin.elim0 (f.val 0)⟩
      simp [Nat.stirlingSecond]
    | succ k =>
      let T := Onto (Fin n) (Fin (k + 1)) ⊕ Onto (Fin n) (Fin k)
      let e (b : Fin (k + 1)) := Equiv.ofBijective _ (coveredTail_bijective (A := Fin n) b)
      let iso : (Fin (k + 1) × T) ≃ Onto (Fin (n + 1)) (Fin (k + 1)) :=
        (Equiv.sigmaEquivProd _ _).symm |>.trans (Equiv.sigmaCongrRight e) |>.trans consOnto
          |>.trans (recode (finSuccEquiv _).symm (Equiv.refl _))
      rw [← Fintype.card_congr iso, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
        ih, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

/-- Appendix B.3.4. Star morphisms are counted by labelled set partitions. -/
theorem star_hom_count (n k : ℕ) [NeZero n] [NeZero k] :
    Nat.card (star (Fin n) ⟶ star (Fin k)) = k.factorial * Nat.stirlingSecond n k := by
  classical
  rw [Nat.card_congr starHomEquiv, Nat.card_eq_fintype_card, onto_card]

/-- The numbers of covering relations with six, five, four and three edges in Figure 16. -/
theorem figure_sixteen_counts :
    let count (k : ℕ) := ((Finset.univ : Finset (Fin 2 × Fin 3)).powerset.filter (fun r =>
      r.card = k ∧ (∀ a, ∃ b, (a,b) ∈ r) ∧ ∀ b, ∃ a, (a,b) ∈ r)).card
    (count 6, count 5, count 4, count 3) = (1, 6, 12, 6) := by decide

end Papers.arxiv_2510_22886
