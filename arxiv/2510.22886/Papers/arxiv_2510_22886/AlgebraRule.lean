/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Nim

/-! # The Rota–Baxter equation for Conway-sum Bouton monoids -/

@[expose] public section

namespace Papers.arxiv_2510_22886

open CategoryTheory
universe u
attribute [local instance] conwayMonoidal conwayLax

theorem canonical_terminal_surjective {A : Type u} (v : GameValue.{u} A) :
    Function.Surjective ((canonicalBouton v).value.eval hfGame) := by
  intro z
  obtain ⟨x, rfl⟩ := (boutonCon v).mk'_surjective z
  refine ⟨x, congrArg (boutonCon v).mk' ?_⟩
  exact congrArg (fun f : hfGame ⟶ hfGame => f.fn x) (hfTerminal.hom_ext (collapse _) (𝟙 _))

open Classical in
/-- Proposition 5.2 for any surjective, algebra-induced evaluation that decomposes Conway sum. -/
theorem conway_algebra_rule {B : Type u} [Monoid B] (a : Finset B → B)
    (onto : Function.Surjective (hfGame.{u}.fold a))
    (mul : ∀ (G H : Game.{u}) x y,
      (conwaySum G H).fold a (x, y) = G.fold a x * H.fold a y) (S T : Finset B) :
    a S * a T = a ((S.image (fun s => s * a T)) ∪ (T.image (fun t => a S * t))) := by
  let _ : DecidableEq B := fun x y => Classical.propDecidable (x = y)
  let p : B → hfGame.{u}.Position := Function.surjInv onto
  let lift (S : Finset B) := hfOptions.symm (S.image p)
  have opt (S : Finset B) : hfGame.options (lift S) = S.image p := hfOptions.apply_symm_apply _
  have ev (b : B) : hfGame.fold a (p b) = b := Function.surjInv_eq onto b
  have val (S : Finset B) : hfGame.fold a (lift S) = a S := by
    rw [Game.fold_eq, opt, Finset.image_image]
    apply congrArg a
    ext b
    simp [Function.comp_def, ev]
  have step := (conwaySum hfGame hfGame).fold_eq a (lift S, lift T)
  rw [mul, val, val] at step
  refine step.trans (congrArg a ?_)
  ext b
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨q, (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩
    · change x ∈ hfGame.options (lift S) at hx
      rw [opt] at hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact Or.inl ⟨s, hs, by rw [mul, ev, val]⟩
    · change y ∈ hfGame.options (lift T) at hy
      rw [opt] at hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact Or.inr ⟨t, ht, by rw [mul, ev, val]⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨(p s, lift T), Or.inl ⟨p s, ?_, rfl⟩, ?_⟩
      · change p s ∈ hfGame.options (lift S)
        rw [opt]
        exact Finset.mem_image_of_mem _ hs
      · rw [mul, ev, val]
    · refine ⟨(lift S, p t), Or.inr ⟨p t, ?_, rfl⟩, ?_⟩
      · change p t ∈ hfGame.options (lift T)
        rw [opt]
        exact Finset.mem_image_of_mem _ ht
      · rw [mul, ev, val]

open Classical in
/-- Proposition 5.2 specialized to the Bouton monoid furnished by Theorem 4.8. -/
theorem bouton_algebra_rule {A : Type u} (v : GameValue.{u} A)
    (a : Finset (boutonCon v).Quotient → (boutonCon v).Quotient)
    (induced : ∀ (G : Game.{u}) x, (canonicalBouton v).value.eval G x = G.fold a x)
    (S T : Finset (boutonCon v).Quotient) :
    a S * a T = a ((S.image (fun s => s * a T)) ∪ (T.image (fun t => a S * t))) := by
  convert conway_algebra_rule a ?_ ?_ S T using 2
  · ext b
    simp only [Finset.mem_union, Finset.mem_image]
  · rw [← funext (induced hfGame)]
    exact canonical_terminal_surjective v
  · intro G H x y
    exact ((induced _ _).symm.trans ((canonicalBouton v).decomposable G H x y)).trans
      (congrArg₂ (· * ·) (induced _ _) (induced _ _))

end Papers.arxiv_2510_22886
