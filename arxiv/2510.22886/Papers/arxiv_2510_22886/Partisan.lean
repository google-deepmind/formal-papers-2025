/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Recursion
public import Mathlib.Data.Nat.Pairing

/-! # The terminal recursive coalgebra for short partisan games -/

@[expose] public section

namespace Papers.arxiv_2510_22886

open CategoryTheory Endofunctor
universe u

open Classical in
/-- The two independent finite option sets, for Left and Right. -/
noncomputable def partisanFunctor : Type u ⥤ Type u where
  obj X := Finset X × Finset X
  map f := ↾(fun p => (p.1.image f, p.2.image f))
  map_id _ := by ext ⟨a, b⟩ <;> simp
  map_comp f g := by ext ⟨a, b⟩ <;> simp [Finset.image_image]

/-- A Short Conway form is uniquely encoded by a pair of finite sets of smaller forms.
The bit indices encode each finite set and the pairing function distinguishes the players. -/
noncomputable def partisanOptions :
    ULift.{u} ℕ ≃ Finset (ULift.{u} ℕ) × Finset (ULift.{u} ℕ) :=
  Equiv.ulift.trans (Nat.pairEquiv.symm.trans
    ((Equiv.ulift.symm.trans hfOptions).prodCongr (Equiv.ulift.symm.trans hfOptions)))

theorem hfOption_lt {x y : ULift.{u} ℕ} (h : y ∈ hfOptions x) : y.down < x.down := by
  change y ∈ x.down.bitIndices.toFinset.map Equiv.ulift.symm.toEmbedding at h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h
  exact i.lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi))

theorem partisan_left_lt {x y : ULift.{u} ℕ} (h : y ∈ (partisanOptions x).1) : y.down < x.down :=
  (hfOption_lt (x := ⟨(Nat.unpair x.down).1⟩) h).trans_le (Nat.unpair_left_le x.down)

theorem partisan_right_lt {x y : ULift.{u} ℕ} (h : y ∈ (partisanOptions x).2) : y.down < x.down :=
  (hfOption_lt (x := ⟨(Nat.unpair x.down).2⟩) h).trans_le (Nat.unpair_right_le x.down)

/-- The algebra forming a position from its two finite sets of followers. -/
noncomputable abbrev partisanAlgebra : Algebra partisanFunctor.{u} :=
  ⟨ULift.{u} ℕ, ↾partisanOptions.symm⟩

open Classical in
theorem partisan_fold_exists (A : Algebra partisanFunctor.{u}) :
    ∃! f : ULift.{u} ℕ → A.a, ∀ x, f x = A.str
      (((partisanOptions x).1.image f), ((partisanOptions x).2.image f)) := by
  let step (x : ULift.{u} ℕ) (rec : ∀ y : ULift.{u} ℕ, y.down < x.down → A.a) :=
    A.str (((partisanOptions x).1.attach.image (fun y => rec y.val (partisan_left_lt y.property))),
      ((partisanOptions x).2.attach.image (fun y => rec y.val (partisan_right_lt y.property))))
  let wf := (measure (ULift.down : ULift.{u} ℕ → ℕ)).wf
  let f := wf.fix step
  have eqn (x) : f x = A.str ((partisanOptions x).1.image f, (partisanOptions x).2.image f) := by
    unfold f
    rw [WellFounded.fix_eq]
    change A.str (_, _) = _
    apply congrArg (fun p => A.str p)
    apply Prod.ext <;> ext b <;> simp [step, Finset.mem_image]
  refine ⟨f, eqn, ?_⟩
  intro g hg
  funext x
  induction x using wf.induction with
  | h x ih =>
    rw [hg, eqn]
    exact congrArg (fun p => A.str p) (Prod.ext
      (Finset.image_congr (fun _ hy => ih _ (partisan_left_lt hy)))
      (Finset.image_congr (fun _ hy => ih _ (partisan_right_lt hy))))

/-- The free construction of all short partisan positions. -/
noncomputable def partisanInitial : Limits.IsInitial partisanAlgebra.{u} := by
  classical
  refine Limits.IsInitial.ofUniqueHom (fun A => (⟨↾(partisan_fold_exists A).exists.choose, ?_⟩ :
    partisanAlgebra ⟶ A)) ?_
  · apply ConcreteCategory.hom_ext
    intro s
    have e := (partisan_fold_exists A).exists.choose_spec (partisanOptions.symm s)
    change Finset (ULift ℕ) × Finset (ULift ℕ) at s
    rw [Equiv.apply_symm_apply] at e
    exact e.symm
  · intro A g
    apply Algebra.Hom.ext
    apply ConcreteCategory.hom_ext
    intro x
    apply congrFun ((partisan_fold_exists A).unique _ (partisan_fold_exists A).exists.choose_spec) x
    intro t
    have h := ConcreteCategory.congr_hom g.h (partisanOptions t)
    change _ = g.f (partisanOptions.symm (partisanOptions t)) at h
    rwa [Equiv.symm_apply_apply, eq_comm] at h

/-- The terminal structure map reads off the actual Left and Right option sets. -/
theorem partisan_terminal_options (x : ULift.{u} ℕ) :
    (reverseInitial partisanAlgebra partisanInitial).str x = partisanOptions x := by
  let _ := Algebra.Initial.str_isIso partisanInitial.{u}
  apply partisanOptions.symm.injective
  rw [Equiv.symm_apply_apply]
  exact types_congr_hom (IsIso.inv_hom_id partisanAlgebra.str) x

/-- Proposition 5.4. Terminality in the category of recursive two-colour coalgebras. -/
noncomputable def partisanTerminal :=
  reverseInitialTerminal partisanAlgebra.{u} partisanInitial

end Papers.arxiv_2510_22886
