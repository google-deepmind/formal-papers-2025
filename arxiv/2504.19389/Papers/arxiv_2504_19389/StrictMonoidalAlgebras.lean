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

public import Papers.arxiv_2504_19389.FinFamMonads
public import Papers.arxiv_2504_19389.StrictTensorFin
public import PaperLib.CategoryTheory.Monoidal.Cocartesian
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Cocartesian and Cartesian Strict Monoidal Algebras for Finite Family Monads

Formalization of Section 3.4, Example 1601 (`directories.tex` lines 1643–1644) of Lynch and
Lohmayer (2025, `arXiv:2504.19389v2`): every cocartesian (resp. cartesian) strict monoidal
category carries a strict algebra structure for `finFamFunEqMonad` (resp. `finFamFunEqOpMonad`),
together with the generic pullback `TwoAlgebra.ofMonadHom` along a monad morphism into a strict
monad on `Cat`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
  CategoryTheory.SymmetricCategory Opposite

universe v u

/-! ### Part 3: Cocartesian and Cartesian Strict Monoidal Algebras -/

section CocartesianAlgebra

variable {C : Type u} [Category.{v} C] [CocartesianMonoidalCategory.{v} C]

/-- Canonical `i`-th coproduct injection into `strictTensorFin n X`. -/
@[expose] def coprodInjFin : ∀ {n : ℕ} (X : Fin n → C) (i : Fin n), X i ⟶ strictTensorFin n X
  | 0, _, i => Fin.elim0 i
  | _ + 1, X, i => Fin.cases
      (CocartesianMonoidalCategory.inl (X 0) (strictTensorFin _ (X ∘ Fin.succ)))
      (fun j ↦ coprodInjFin (X ∘ Fin.succ) j ≫
        CocartesianMonoidalCategory.inr (X 0) (strictTensorFin _ (X ∘ Fin.succ)))
      i

@[simp] theorem coprodInjFin_zero {n : ℕ} (X : Fin (n + 1) → C) :
    coprodInjFin X 0 =
      CocartesianMonoidalCategory.inl (X 0) (strictTensorFin n (X ∘ Fin.succ)) := rfl

@[simp] theorem coprodInjFin_succ {n : ℕ} (X : Fin (n + 1) → C) (j : Fin n) :
    coprodInjFin X j.succ = coprodInjFin (X ∘ Fin.succ) j ≫
      CocartesianMonoidalCategory.inr (X 0) (strictTensorFin n (X ∘ Fin.succ)) := rfl

/-- Canonical copairing morphism out of `strictTensorFin n X`. -/
@[expose] def coprodDescFin : ∀ {n : ℕ} {X : Fin n → C} {Z : C},
    (∀ i, X i ⟶ Z) → (strictTensorFin n X ⟶ Z)
  | 0, _, Z, _ => CocartesianMonoidalCategory.fromUnit Z
  | _ + 1, _, _, f => CocartesianMonoidalCategory.desc (f 0) (coprodDescFin (fun j ↦ f j.succ))

@[simp] theorem coprodDescFin_zero {X : Fin 0 → C} {Z : C} (f : ∀ i, X i ⟶ Z) :
    coprodDescFin f = CocartesianMonoidalCategory.fromUnit Z := rfl

@[simp] theorem coprodDescFin_succ {n : ℕ} {X : Fin (n + 1) → C} {Z : C} (f : ∀ i, X i ⟶ Z) :
    coprodDescFin f = CocartesianMonoidalCategory.desc (f 0) (coprodDescFin (fun j ↦ f j.succ)) :=
  rfl

@[reassoc (attr := simp)]
theorem coprodInjFin_comp_descFin {n : ℕ} {X : Fin n → C} {Z : C}
    (f : ∀ i, X i ⟶ Z) (i : Fin n) :
    coprodInjFin X i ≫ coprodDescFin f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp [ih]

theorem coprodFin_hom_ext {n : ℕ} {X : Fin n → C} {Z : C} {f g : strictTensorFin n X ⟶ Z}
    (h : ∀ i, coprodInjFin X i ≫ f = coprodInjFin X i ≫ g) : f = g := by
  induction n with
  | zero => exact CocartesianMonoidalCategory.fromUnit_unique f g
  | succ n ih =>
    let f' : X 0 ⊗ strictTensorFin n (X ∘ Fin.succ) ⟶ Z := f
    let g' : X 0 ⊗ strictTensorFin n (X ∘ Fin.succ) ⟶ Z := g
    exact CocartesianMonoidalCategory.hom_ext (f := f') (g := g') (h 0) (ih fun j ↦ by
      have hj : (coprodInjFin (X ∘ Fin.succ) j ≫
          CocartesianMonoidalCategory.inr (X 0) (strictTensorFin n (X ∘ Fin.succ))) ≫ f' =
        (coprodInjFin (X ∘ Fin.succ) j ≫
          CocartesianMonoidalCategory.inr (X 0) (strictTensorFin n (X ∘ Fin.succ))) ≫ g' :=
        h j.succ
      rwa [Category.assoc, Category.assoc] at hj)

@[reassoc]
theorem coprodDescFin_comp {n : ℕ} {X : Fin n → C} {Z W : C}
    (f : ∀ i, X i ⟶ Z) (g : Z ⟶ W) :
    coprodDescFin f ≫ g = coprodDescFin (fun i ↦ f i ≫ g) :=
  coprodFin_hom_ext fun i ↦ by simp [coprodInjFin_comp_descFin_assoc]

@[simp] theorem coprodDescFin_inj {n : ℕ} (X : Fin n → C) :
    coprodDescFin (coprodInjFin X) = 𝟙 (strictTensorFin n X) :=
  coprodFin_hom_ext fun i ↦ by simp

private lemma coprodInjFin_heq_congr {n m : ℕ} (h : n = m) {X : Fin n → C} {Y : Fin m → C}
    (hXY : ∀ i, X i = Y (Fin.cast h i)) {i : Fin n} {j : Fin m} (hij : Fin.cast h i = j) :
    coprodInjFin X i ≍ coprodInjFin Y j := by
  subst h; have h1 : X = Y := funext hXY; subst h1; subst hij; rfl

private lemma inl_heq_congr {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') :
    CocartesianMonoidalCategory.inl X Y ≍ CocartesianMonoidalCategory.inl X' Y' := by
  subst hX hY; rfl

private lemma inr_heq_congr {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') :
    CocartesianMonoidalCategory.inr X Y ≍ CocartesianMonoidalCategory.inr X' Y' := by
  subst hX hY; rfl

section StrictCocartesian

variable [StrictMonoidalCategory C]

private lemma coprodInjFin_one (X : Fin 1 → C) :
    coprodInjFin X 0 = eqToHom (strictTensorFin_one X).symm := by
  change CocartesianMonoidalCategory.inl (X 0) (𝟙_ C) = eqToHom (strictTensorFin_one X).symm
  rw [CocartesianMonoidalCategory.inl_def]
  have h0 : CocartesianMonoidalCategory.isInitialTensorUnit.to (𝟙_ C) = 𝟙 (𝟙_ C) :=
    CocartesianMonoidalCategory.fromUnit_unique _ _
  rw [h0, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  exact congrArg Iso.inv (StrictMonoidalCategory.rightUnitor_eqToIso (X 0))

private lemma inr_unit_left_eqToHom (Y : C) :
    CocartesianMonoidalCategory.inr (𝟙_ C) Y =
      eqToHom (StrictMonoidalCategory.tensor_left_unit Y).symm := by
  rw [CocartesianMonoidalCategory.inr_def]
  have h0 : CocartesianMonoidalCategory.isInitialTensorUnit.to (𝟙_ C) = 𝟙 (𝟙_ C) :=
    CocartesianMonoidalCategory.fromUnit_unique _ _
  rw [h0, MonoidalCategory.id_whiskerRight, Category.comp_id]
  exact congrArg Iso.inv (StrictMonoidalCategory.leftUnitor_eqToIso Y)

private lemma inl_inl_heq (X Y Z : C) :
    CocartesianMonoidalCategory.inl X Y ≫ CocartesianMonoidalCategory.inl (X ⊗ Y) Z ≍
      CocartesianMonoidalCategory.inl X (Y ⊗ Z) := by
  have ha := CocartesianMonoidalCategory.inl_inl_associator_hom X Y Z
  rw [StrictMonoidalCategory.associator_hom_eqToHom, ← Category.assoc] at ha
  exact (heq_of_comp_eqToHom _ _).symm.trans (heq_of_eq ha)

private lemma inr_inl_heq (X Y Z : C) :
    CocartesianMonoidalCategory.inr X Y ≫ CocartesianMonoidalCategory.inl (X ⊗ Y) Z ≍
      CocartesianMonoidalCategory.inl Y Z ≫ CocartesianMonoidalCategory.inr X (Y ⊗ Z) := by
  have ha := CocartesianMonoidalCategory.inr_inl_associator_hom X Y Z
  rw [StrictMonoidalCategory.associator_hom_eqToHom, ← Category.assoc] at ha
  exact (heq_of_comp_eqToHom _ _).symm.trans (heq_of_eq ha)

private lemma inr_inr_heq (X Y Z : C) :
    CocartesianMonoidalCategory.inr (X ⊗ Y) Z ≍
      CocartesianMonoidalCategory.inr Y Z ≫ CocartesianMonoidalCategory.inr X (Y ⊗ Z) := by
  have ha := CocartesianMonoidalCategory.inr_associator_hom X Y Z
  rw [StrictMonoidalCategory.associator_hom_eqToHom] at ha
  exact (heq_of_comp_eqToHom _ _).symm.trans (heq_of_eq ha)

private lemma coprodInjFin_add_castAdd_heq (m n : ℕ) (X : Fin (m + n) → C) (i : Fin m) :
    coprodInjFin X (Fin.castAdd n i) ≍
      coprodInjFin (X ∘ Fin.castAdd n) i ≫
        CocartesianMonoidalCategory.inl
          (strictTensorFin m (X ∘ Fin.castAdd n)) (strictTensorFin n (X ∘ Fin.natAdd m)) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    let X' : Fin (m + n + 1) → C := fun t ↦ X (Fin.cast (Nat.succ_add m n).symm t)
    have hX' : ∀ t, X t = X' (Fin.cast (Nat.succ_add m n) t) :=
      fun t ↦ congrArg X (Fin.ext (by simp))
    have hX0 : X' 0 = X 0 := congrArg X (Fin.ext (by simp))
    have hLval : ∀ t : Fin m, ((X' ∘ Fin.succ) ∘ Fin.castAdd n) t =
        (X ∘ Fin.castAdd n ∘ Fin.succ) t := fun t ↦ congrArg X (Fin.ext (by simp))
    have hRval : ∀ t : Fin n, ((X' ∘ Fin.succ) ∘ Fin.natAdd m) t =
        (X ∘ Fin.natAdd (m + 1)) t :=
      fun t ↦ congrArg X (Fin.ext (by simp [Fin.natAdd]; omega))
    let A := strictTensorFin m (X ∘ Fin.castAdd n ∘ Fin.succ)
    let B := strictTensorFin n (X ∘ Fin.natAdd (m + 1))
    have hL : strictTensorFin m ((X' ∘ Fin.succ) ∘ Fin.castAdd n) = A :=
      strictTensorFin_congr rfl hLval
    have hR : strictTensorFin n ((X' ∘ Fin.succ) ∘ Fin.natAdd m) = B :=
      strictTensorFin_congr rfl hRval
    have htail : strictTensorFin (m + n) (X' ∘ Fin.succ) = A ⊗ B :=
      (strictTensorFin_add m n (X' ∘ Fin.succ)).trans (congrArg₂ (· ⊗ ·) hL hR)
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · have h1 := coprodInjFin_heq_congr (Nat.succ_add m n) hX' (i := Fin.castAdd n 0) (j := 0)
        (Fin.ext (by simp))
      rw [coprodInjFin_zero] at h1
      exact h1.trans ((inl_heq_congr hX0 htail).trans (inl_inl_heq _ _ _).symm)
    · have h1 := coprodInjFin_heq_congr (Nat.succ_add m n) hX'
        (i := Fin.castAdd n i'.succ) (j := (Fin.castAdd n i').succ) (Fin.ext (by simp))
      rw [coprodInjFin_succ] at h1
      have h2 := (ih (X' ∘ Fin.succ) i').trans (heq_comp_of_heq (hLval i') hL
        (congrArg₂ (· ⊗ ·) hL hR) (coprodInjFin_heq_congr rfl hLval rfl) (inl_heq_congr hL hR))
      have h3 : coprodInjFin (X' ∘ Fin.succ) (Fin.castAdd n i') ≫
          CocartesianMonoidalCategory.inr (X' 0) (strictTensorFin (m + n) (X' ∘ Fin.succ)) ≍
          coprodInjFin (X ∘ Fin.castAdd n ∘ Fin.succ) i' ≫
            CocartesianMonoidalCategory.inl A B ≫
              CocartesianMonoidalCategory.inr (X 0) (A ⊗ B) := by
        rw [← Category.assoc]
        exact heq_comp_of_heq (hLval i') htail (congrArg₂ (· ⊗ ·) hX0 htail)
          h2 (inr_heq_congr hX0 htail)
      have h4 : coprodInjFin (X ∘ Fin.castAdd n ∘ Fin.succ) i' ≫
          CocartesianMonoidalCategory.inl A B ≫ CocartesianMonoidalCategory.inr (X 0) (A ⊗ B) ≍
          (coprodInjFin (X ∘ Fin.castAdd n ∘ Fin.succ) i' ≫
            CocartesianMonoidalCategory.inr (X 0) A) ≫
            CocartesianMonoidalCategory.inl (X 0 ⊗ A) B := by
        rw [Category.assoc]
        exact heq_comp_of_heq rfl rfl (StrictMonoidalCategory.tensor_assoc (X 0) A B).symm
          HEq.rfl (inr_inl_heq (X 0) A B).symm
      exact h1.trans (h3.trans h4)

private lemma coprodInjFin_add_natAdd_heq (m n : ℕ) (X : Fin (m + n) → C) (j : Fin n) :
    coprodInjFin X (Fin.natAdd m j) ≍
      coprodInjFin (X ∘ Fin.natAdd m) j ≫
        CocartesianMonoidalCategory.inr
          (strictTensorFin m (X ∘ Fin.castAdd n)) (strictTensorFin n (X ∘ Fin.natAdd m)) := by
  induction m with
  | zero =>
    have h1 := coprodInjFin_heq_congr (Nat.zero_add n)
      (X := X) (Y := X ∘ Fin.natAdd 0) (fun t ↦ congrArg X (Fin.ext (by simp)))
      (i := Fin.natAdd 0 j) (j := j) (Fin.ext (by simp))
    rw [strictTensorFin_zero, inr_unit_left_eqToHom]
    exact h1.trans (heq_of_comp_eqToHom _ _).symm
  | succ m ih =>
    let X' : Fin (m + n + 1) → C := fun t ↦ X (Fin.cast (Nat.succ_add m n).symm t)
    have hX' : ∀ t, X t = X' (Fin.cast (Nat.succ_add m n) t) :=
      fun t ↦ congrArg X (Fin.ext (by simp))
    have hX0 : X' 0 = X 0 := congrArg X (Fin.ext (by simp))
    have hLval : ∀ t : Fin m, ((X' ∘ Fin.succ) ∘ Fin.castAdd n) t =
        (X ∘ Fin.castAdd n ∘ Fin.succ) t := fun t ↦ congrArg X (Fin.ext (by simp))
    have hRval : ∀ t : Fin n, ((X' ∘ Fin.succ) ∘ Fin.natAdd m) t =
        (X ∘ Fin.natAdd (m + 1)) t :=
      fun t ↦ congrArg X (Fin.ext (by simp [Fin.natAdd]; omega))
    let A := strictTensorFin m (X ∘ Fin.castAdd n ∘ Fin.succ)
    let B := strictTensorFin n (X ∘ Fin.natAdd (m + 1))
    have hL : strictTensorFin m ((X' ∘ Fin.succ) ∘ Fin.castAdd n) = A :=
      strictTensorFin_congr rfl hLval
    have hR : strictTensorFin n ((X' ∘ Fin.succ) ∘ Fin.natAdd m) = B :=
      strictTensorFin_congr rfl hRval
    have htail : strictTensorFin (m + n) (X' ∘ Fin.succ) = A ⊗ B :=
      (strictTensorFin_add m n (X' ∘ Fin.succ)).trans (congrArg₂ (· ⊗ ·) hL hR)
    have h1 := coprodInjFin_heq_congr (Nat.succ_add m n) hX'
      (i := Fin.natAdd (m + 1) j) (j := (Fin.natAdd m j).succ) (Fin.ext (by simp; omega))
    rw [coprodInjFin_succ] at h1
    have h2 := (ih (X' ∘ Fin.succ)).trans (heq_comp_of_heq (hRval j) hR (congrArg₂ (· ⊗ ·) hL hR)
      (coprodInjFin_heq_congr rfl hRval rfl) (inr_heq_congr hL hR))
    have h3 : coprodInjFin (X' ∘ Fin.succ) (Fin.natAdd m j) ≫
        CocartesianMonoidalCategory.inr (X' 0) (strictTensorFin (m + n) (X' ∘ Fin.succ)) ≍
        coprodInjFin (X ∘ Fin.natAdd (m + 1)) j ≫
          CocartesianMonoidalCategory.inr A B ≫ CocartesianMonoidalCategory.inr (X 0) (A ⊗ B) := by
      rw [← Category.assoc]
      exact heq_comp_of_heq (hRval j) htail (congrArg₂ (· ⊗ ·) hX0 htail)
        h2 (inr_heq_congr hX0 htail)
    have h4 : coprodInjFin (X ∘ Fin.natAdd (m + 1)) j ≫
        CocartesianMonoidalCategory.inr A B ≫ CocartesianMonoidalCategory.inr (X 0) (A ⊗ B) ≍
        coprodInjFin (X ∘ Fin.natAdd (m + 1)) j ≫
          CocartesianMonoidalCategory.inr (X 0 ⊗ A) B :=
      heq_comp_of_heq rfl rfl (StrictMonoidalCategory.tensor_assoc (X 0) A B).symm
        HEq.rfl (inr_inr_heq (X 0) A B).symm
    exact h1.trans (h3.trans h4)

private lemma coprodInjFin_sigma_heq (k : ℕ) (m : Fin k → ℕ)
    (X : (i : Fin k) → Fin (m i) → C) (p : Fin (∑ i, m i)) :
    coprodInjFin (fun q ↦ X (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) p ≍
      coprodInjFin (X (finSigmaFinEquiv.symm p).1) (finSigmaFinEquiv.symm p).2 ≫
        coprodInjFin (fun i ↦ strictTensorFin (m i) (X i)) (finSigmaFinEquiv.symm p).1 := by
  induction k with
  | zero =>
    have h0 : (∑ i : Fin 0, m i) = 0 := by simp
    exact Fin.elim0 (Fin.cast h0 p)
  | succ k ih =>
    let F : Fin (∑ i : Fin (k + 1), m i) → C :=
      fun q ↦ X (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2
    let F' : Fin (m 0 + ∑ i : Fin k, m i.succ) → C :=
      fun q ↦ F (Fin.cast (Fin.sum_univ_succ m).symm q)
    have hF' : ∀ q, F q = F' (Fin.cast (Fin.sum_univ_succ m) q) :=
      fun q ↦ congrArg F (Fin.ext (by simp))
    have hLval : ∀ t, (F' ∘ Fin.castAdd (∑ i : Fin k, m i.succ)) t = X 0 t := fun t ↦ by
      change X (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 = X 0 t
      rw [finSigmaFinEquiv_succ_castAdd]
    have hRval : ∀ q, (F' ∘ Fin.natAdd (m 0)) q =
        X (finSigmaFinEquiv.symm q).1.succ (finSigmaFinEquiv.symm q).2 := fun q ↦ by
      change X (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 =
        X (finSigmaFinEquiv.symm q).1.succ (finSigmaFinEquiv.symm q).2
      rw [finSigmaFinEquiv_succ_natAdd]
    have hL : strictTensorFin (m 0) (F' ∘ Fin.castAdd (∑ i : Fin k, m i.succ)) =
        strictTensorFin (m 0) (X 0) := strictTensorFin_congr rfl hLval
    have hR : strictTensorFin (∑ i : Fin k, m i.succ) (F' ∘ Fin.natAdd (m 0)) =
        strictTensorFin k (fun i ↦ strictTensorFin (m i.succ) (X i.succ)) :=
      (strictTensorFin_congr rfl hRval).trans
        (strictTensorFin_sigma k (m ∘ Fin.succ) (fun i ↦ X i.succ))
    have hsymm : ∀ (i : Fin (k + 1)) (j : Fin (m i)),
        finSigmaFinEquiv.symm p = ⟨i, j⟩ →
        coprodInjFin F p ≍
          coprodInjFin (X i) j ≫ coprodInjFin (fun r ↦ strictTensorFin (m r) (X r)) i := by
      intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro j hs
        have hp : p = finSigmaFinEquiv ⟨0, j⟩ := by rw [← hs, Equiv.apply_symm_apply]
        have hcast : Fin.cast (Fin.sum_univ_succ m) p =
            Fin.castAdd (∑ r : Fin k, m r.succ) j := by
          apply Fin.ext; change (p : ℕ) = (j : ℕ); rw [hp, finSigmaFinEquiv_apply]; simp
        have h1 := coprodInjFin_heq_congr (Fin.sum_univ_succ m) hF' hcast
        have h2 := coprodInjFin_add_castAdd_heq (m 0) (∑ r : Fin k, m r.succ) F' j
        exact h1.trans (h2.trans (heq_comp_of_heq (hLval j) hL (congrArg₂ (· ⊗ ·) hL hR)
          (coprodInjFin_heq_congr rfl hLval rfl) (inl_heq_congr hL hR)))
      · intro j hs
        have hp : p = finSigmaFinEquiv ⟨i'.succ, j⟩ := by rw [← hs, Equiv.apply_symm_apply]
        let q : Fin (∑ r : Fin k, m r.succ) := finSigmaFinEquiv (n := m ∘ Fin.succ) ⟨i', j⟩
        have hcast : Fin.cast (Fin.sum_univ_succ m) p = Fin.natAdd (m 0) q := by
          apply Fin.ext
          change (p : ℕ) = m 0 + (finSigmaFinEquiv (n := m ∘ Fin.succ) ⟨i', j⟩ : ℕ)
          rw [hp, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
          change (∑ a : Fin (i'.1 + 1), m (Fin.castLE i'.succ.2.le a)) + j.1 =
            m 0 + ((∑ a : Fin i'.1, m (Fin.castLE i'.2.le a).succ) + j.1)
          rw [Fin.sum_univ_succ, ← add_assoc]
          congr 2
        have hqsymm : finSigmaFinEquiv.symm q = (⟨i', j⟩ : (r : Fin k) × Fin (m r.succ)) :=
          Equiv.symm_apply_apply (finSigmaFinEquiv (n := m ∘ Fin.succ)) ⟨i', j⟩
        have h1 := coprodInjFin_heq_congr (Fin.sum_univ_succ m) hF' hcast
        have h2 := coprodInjFin_add_natAdd_heq (m 0) (∑ r : Fin k, m r.succ) F' q
        have h3 := (coprodInjFin_heq_congr rfl hRval rfl (i := q)).trans
          (ih (m ∘ Fin.succ) (fun r ↦ X r.succ) q)
        have h3' : coprodInjFin (F' ∘ Fin.natAdd (m 0)) q ≍
            coprodInjFin (X i'.succ) j ≫
              coprodInjFin (fun r ↦ strictTensorFin (m r.succ) (X r.succ)) i' := by
          refine h3.trans ?_
          have hpair : ∀ (s : (r : Fin k) × Fin (m r.succ)), s = ⟨i', j⟩ →
              coprodInjFin (X s.1.succ) s.2 ≫
                coprodInjFin (fun r ↦ strictTensorFin (m r.succ) (X r.succ)) s.1 ≍
              coprodInjFin (X i'.succ) j ≫
                coprodInjFin (fun r ↦ strictTensorFin (m r.succ) (X r.succ)) i' := by
            rintro s rfl; rfl
          exact hpair (finSigmaFinEquiv.symm q) hqsymm
        have h4 := heq_comp_of_heq (by rw [hRval, hqsymm]) hR (congrArg₂ (· ⊗ ·) hL hR)
          h3' (inr_heq_congr hL hR)
        exact h1.trans (h2.trans (h4.trans (heq_of_eq (Category.assoc _ _ _))))
    exact hsymm (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 rfl

private lemma coprodInjFin_sigma (k : ℕ) (m : Fin k → ℕ)
    (X : (i : Fin k) → Fin (m i) → C) (p : Fin (∑ i, m i)) :
    coprodInjFin (fun q ↦ X (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) p ≫
        eqToHom (strictTensorFin_sigma k m X) =
      coprodInjFin (X (finSigmaFinEquiv.symm p).1) (finSigmaFinEquiv.symm p).2 ≫
        coprodInjFin (fun i ↦ strictTensorFin (m i) (X i)) (finSigmaFinEquiv.symm p).1 :=
  eq_of_heq ((heq_of_comp_eqToHom _ _).trans (coprodInjFin_sigma_heq k m X p))

end StrictCocartesian

end CocartesianAlgebra

/-- Action functor `FinFamFunEq C ⥤ C` of a cocartesian monoidal category. -/
@[expose] def cocartStrictMonoidalFinFamFunEqFunctor (C : Type u) [Category.{v} C]
    [CocartesianMonoidalCategory.{v} C] :
    FinFamFunEq C ⥤ C where
  obj X := strictTensorFin X.len X.obj
  map {X Y} α := coprodDescFin (fun i ↦ α.φ i ≫ coprodInjFin Y.obj (α.f i))
  map_id X := coprodFin_hom_ext fun i ↦ by simp
  map_comp α β := coprodFin_hom_ext fun i ↦ by simp [Category.assoc]

@[simp] theorem cocartStrictMonoidalFinFamFunEqFunctor_obj (C : Type u) [Category.{v} C]
    [CocartesianMonoidalCategory.{v} C] (X : FinFamFunEq C) :
    (cocartStrictMonoidalFinFamFunEqFunctor C).obj X = strictTensorFin X.len X.obj := rfl

@[simp] theorem cocartStrictMonoidalFinFamFunEqFunctor_map (C : Type u) [Category.{v} C]
    [CocartesianMonoidalCategory.{v} C] {X Y : FinFamFunEq C} (α : X ⟶ Y) :
    (cocartStrictMonoidalFinFamFunEqFunctor C).map α =
      coprodDescFin (fun i ↦ α.φ i ≫ coprodInjFin Y.obj (α.f i)) := rfl

/-- Strict unit law for `cocartStrictMonoidalFinFamFunEqFunctor`. -/
theorem cocartStrictMonoidalFinFamFunEqFunctor_unit (C : Type u) [Category.{v} C]
    [CocartesianMonoidalCategory.{v} C] [StrictMonoidalCategory C] :
    finFamFunEqSingle C ⋙ cocartStrictMonoidalFinFamFunEqFunctor C = 𝟭 C :=
  CategoryTheory.Functor.ext
    (fun X ↦ strictTensorFin_one (fun _ : Fin 1 ↦ X))
    (fun {X Y} f ↦ by
      change coprodDescFin (fun _ : Fin 1 ↦ f ≫ coprodInjFin (fun _ : Fin 1 ↦ Y) 0) =
        eqToHom (strictTensorFin_one _) ≫ f ≫ eqToHom (strictTensorFin_one _).symm
      refine coprodFin_hom_ext fun i ↦ ?_
      obtain rfl : i = 0 := Fin.ext (by omega)
      rw [coprodInjFin_comp_descFin, coprodInjFin_one, coprodInjFin_one]
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])

/-- Strict associativity law for `cocartStrictMonoidalFinFamFunEqFunctor`. -/
theorem cocartStrictMonoidalFinFamFunEqFunctor_assoc (C : Type u) [Category.{v} C]
    [CocartesianMonoidalCategory.{v} C] [StrictMonoidalCategory C] :
    finFamFunEqJoin C ⋙ cocartStrictMonoidalFinFamFunEqFunctor C =
      finFamFunEqMap (cocartStrictMonoidalFinFamFunEqFunctor C) ⋙
        cocartStrictMonoidalFinFamFunEqFunctor C :=
  strict_functor_ext
    (fun X ↦ strictTensorFin_sigma X.len (fun i ↦ (X.obj i).len) (fun i ↦ (X.obj i).obj))
    (fun {X Y} α ↦ by
      have hX := strictTensorFin_sigma X.len (fun i ↦ (X.obj i).len) (fun i ↦ (X.obj i).obj)
      have hY := strictTensorFin_sigma Y.len (fun i ↦ (Y.obj i).len) (fun i ↦ (Y.obj i).obj)
      have hEq : (finFamFunEqJoin C ⋙ cocartStrictMonoidalFinFamFunEqFunctor C).map α ≫
          eqToHom hY =
          eqToHom hX ≫ (finFamFunEqMap (cocartStrictMonoidalFinFamFunEqFunctor C) ⋙
            cocartStrictMonoidalFinFamFunEqFunctor C).map α := by
        let Xf : Fin (∑ i, (X.obj i).len) → C :=
          fun p ↦ (X.obj (finSigmaFinEquiv.symm p).1).obj (finSigmaFinEquiv.symm p).2
        let Yf : Fin (∑ i, (Y.obj i).len) → C :=
          fun p ↦ (Y.obj (finSigmaFinEquiv.symm p).1).obj (finSigmaFinEquiv.symm p).2
        let g : ∀ p : Fin (∑ i, (X.obj i).len), Xf p ⟶ strictTensorFin (∑ i, (Y.obj i).len) Yf :=
          fun p ↦ ((finFamFunEqJoin C).map α).φ p ≫
            coprodInjFin Yf (((finFamFunEqJoin C).map α).f p)
        let h : ∀ i : Fin X.len, strictTensorFin (X.obj i).len (X.obj i).obj ⟶
            strictTensorFin Y.len (fun j ↦ strictTensorFin (Y.obj j).len (Y.obj j).obj) :=
          fun i ↦ (cocartStrictMonoidalFinFamFunEqFunctor C).map (α.φ i) ≫
            coprodInjFin (fun j ↦ strictTensorFin (Y.obj j).len (Y.obj j).obj) (α.f i)
        change coprodDescFin g ≫ eqToHom hY = eqToHom hX ≫ coprodDescFin h
        refine coprodFin_hom_ext fun p ↦ ?_
        set q := finSigmaFinEquiv.symm p
        rw [← Category.assoc, coprodInjFin_comp_descFin, ← Category.assoc]
        dsimp only [Xf]
        rw [coprodInjFin_sigma (X := fun i ↦ (X.obj i).obj), Category.assoc,
          coprodInjFin_comp_descFin]
        change (((α.φ q.1).φ q.2 ≫ eqToHom (congrArg
            (fun r : (i : Fin Y.len) × Fin (Y.obj i).len ↦ (Y.obj r.1).obj r.2)
            (Equiv.symm_apply_apply (finSigmaFinEquiv (n := fun k ↦ (Y.obj k).len))
              ⟨α.f q.1, (α.φ q.1).f q.2⟩).symm)) ≫
            coprodInjFin (fun r ↦ (Y.obj (finSigmaFinEquiv.symm r).1).obj
              (finSigmaFinEquiv.symm r).2)
              (finSigmaFinEquiv (n := fun k ↦ (Y.obj k).len)
                ⟨α.f q.1, (α.φ q.1).f q.2⟩)) ≫ eqToHom hY =
          coprodInjFin (X.obj q.1).obj q.2 ≫
            (coprodDescFin (fun j ↦ (α.φ q.1).φ j ≫
                coprodInjFin (Y.obj (α.f q.1)).obj ((α.φ q.1).f j)) ≫
              coprodInjFin (fun i ↦ strictTensorFin (Y.obj i).len (Y.obj i).obj) (α.f q.1))
        rw [← Category.assoc (coprodInjFin (X.obj q.1).obj q.2), coprodInjFin_comp_descFin,
          Category.assoc, Category.assoc, Category.assoc,
          coprodInjFin_sigma (X := fun i ↦ (Y.obj i).obj)]
        have haux : ∀ (r : (i : Fin Y.len) × Fin (Y.obj i).len)
            (hr : r = ⟨α.f q.1, (α.φ q.1).f q.2⟩),
            (α.φ q.1).φ q.2 ≫ eqToHom (congrArg
                (fun s : (i : Fin Y.len) × Fin (Y.obj i).len ↦ (Y.obj s.1).obj s.2) hr.symm) ≫
              coprodInjFin (Y.obj r.1).obj r.2 ≫
              coprodInjFin (fun i ↦ strictTensorFin (Y.obj i).len (Y.obj i).obj) r.1 =
            (α.φ q.1).φ q.2 ≫ coprodInjFin (Y.obj (α.f q.1)).obj ((α.φ q.1).f q.2) ≫
              coprodInjFin (fun i ↦ strictTensorFin (Y.obj i).len (Y.obj i).obj) (α.f q.1) := by
          rintro _ rfl; simp
        exact haux _ (Equiv.symm_apply_apply (finSigmaFinEquiv (n := fun k ↦ (Y.obj k).len))
          ⟨α.f q.1, (α.φ q.1).f q.2⟩)
      exact (heq_of_comp_eqToHom _ hY).symm.trans
        ((heq_of_eq hEq).trans (heq_of_eqToHom_comp hX _)))

/-- Any cocartesian strict monoidal category forms a strict `finFamFunEqMonad`-algebra. -/
@[expose] def cocartStrictMonoidalFinFamFunEqAlgebra (C : Type u) [Category.{v} C]
    [CocartesianMonoidalCategory.{v} C] [StrictMonoidalCategory C] :
    finFamFunEqMonad.{v, u}.Algebra where
  A := Cat.of C
  a := (cocartStrictMonoidalFinFamFunEqFunctor C).toCatHom
  unit := Cat.Hom.ext (cocartStrictMonoidalFinFamFunEqFunctor_unit C)
  assoc := Cat.Hom.ext (cocartStrictMonoidalFinFamFunEqFunctor_assoc C)

@[simp] theorem cocartStrictMonoidalFinFamFunEqAlgebra_A (C : Type u) [Category.{v} C]
    [CocartesianMonoidalCategory.{v} C] [StrictMonoidalCategory C] :
    (cocartStrictMonoidalFinFamFunEqAlgebra C).A = Cat.of C := rfl

@[simp] theorem cocartStrictMonoidalFinFamFunEqAlgebra_a (C : Type u) [Category.{v} C]
    [CocartesianMonoidalCategory.{v} C] [StrictMonoidalCategory C] :
    (cocartStrictMonoidalFinFamFunEqAlgebra C).a =
      (cocartStrictMonoidalFinFamFunEqFunctor C).toCatHom := rfl

section CartesianAlgebra

/-- Strict monoidal structure on `Cᵒᵖ` inherited from `StrictMonoidalCategory C`. -/
instance instStrictMonoidalCategoryOpposite {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [StrictMonoidalCategory C] :
    StrictMonoidalCategory Cᵒᵖ where
  tensor_assoc X Y Z := congrArg op (StrictMonoidalCategory.tensor_assoc X.unop Y.unop Z.unop)
  tensor_left_unit X := congrArg op (StrictMonoidalCategory.tensor_left_unit X.unop)
  tensor_right_unit X := congrArg op (StrictMonoidalCategory.tensor_right_unit X.unop)
  associator_eqToIso X Y Z := Iso.ext <| Quiver.Hom.unop_inj <| by
    change (α_ X.unop Y.unop Z.unop).inv =
      (eqToHom (congrArg op (StrictMonoidalCategory.tensor_assoc X.unop Y.unop Z.unop))).unop
    rw [StrictMonoidalCategory.associator_inv_eqToHom, eqToHom_unop]
  leftUnitor_eqToIso X := Iso.ext <| Quiver.Hom.unop_inj <| by
    change (λ_ X.unop).inv =
      (eqToHom (congrArg op (StrictMonoidalCategory.tensor_left_unit X.unop))).unop
    rw [congrArg Iso.inv (StrictMonoidalCategory.leftUnitor_eqToIso X.unop), eqToHom_unop]; rfl
  rightUnitor_eqToIso X := Iso.ext <| Quiver.Hom.unop_inj <| by
    change (ρ_ X.unop).inv =
      (eqToHom (congrArg op (StrictMonoidalCategory.tensor_right_unit X.unop))).unop
    rw [congrArg Iso.inv (StrictMonoidalCategory.rightUnitor_eqToIso X.unop), eqToHom_unop]; rfl

/-- Action functor `FinFamFunEqOp C ⥤ C` of a cartesian monoidal category, obtained by
dualizing `cocartStrictMonoidalFinFamFunEqFunctor Cᵒᵖ`. -/
@[expose] def cartStrictMonoidalFinFamFunEqOpFunctor (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] :
    FinFamFunEqOp C ⥤ C :=
  (cocartStrictMonoidalFinFamFunEqFunctor Cᵒᵖ).leftOp

@[simp] theorem cartStrictMonoidalFinFamFunEqOpFunctor_obj (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] (X : FinFamFunEqOp C) :
    (cartStrictMonoidalFinFamFunEqOpFunctor C).obj X =
      ((cocartStrictMonoidalFinFamFunEqFunctor Cᵒᵖ).obj X.unop).unop := rfl

@[simp] theorem cartStrictMonoidalFinFamFunEqOpFunctor_map (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] {X Y : FinFamFunEqOp C} (α : X ⟶ Y) :
    (cartStrictMonoidalFinFamFunEqOpFunctor C).map α =
      ((cocartStrictMonoidalFinFamFunEqFunctor Cᵒᵖ).map α.unop).unop := rfl

/-- Any cartesian strict monoidal category forms a strict `finFamFunEqOpMonad`-algebra. -/
@[expose] def cartStrictMonoidalFinFamFunEqOpAlgebra (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [StrictMonoidalCategory C] :
    finFamFunEqOpMonad.{v, u}.Algebra where
  A := Cat.of C
  a := (cartStrictMonoidalFinFamFunEqOpFunctor C).toCatHom
  unit := Cat.Hom.ext <| by
    let F := cocartStrictMonoidalFinFamFunEqFunctor Cᵒᵖ
    have hL : finFamFunEqOpSingle C ⋙ F.leftOp =
        (opOpEquivalence C).inverse ⋙ (finFamFunEqSingle Cᵒᵖ ⋙ F).leftOp :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    have hR : (opOpEquivalence C).inverse ⋙ (𝟭 Cᵒᵖ).leftOp = 𝟭 C :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    change finFamFunEqOpSingle C ⋙ F.leftOp = 𝟭 C
    rw [hL, cocartStrictMonoidalFinFamFunEqFunctor_unit Cᵒᵖ, hR]
  assoc := Cat.Hom.ext <| by
    let F := cocartStrictMonoidalFinFamFunEqFunctor Cᵒᵖ
    have hcompat : F.leftOp.op = opUnopOpFunctor C ⋙ F :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    have hL : finFamFunEqOpJoin C ⋙ F.leftOp =
        (finFamFunEqMap (opUnopOpFunctor C) ⋙ finFamFunEqJoin Cᵒᵖ ⋙ F).leftOp :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    have hR : (finFamFunEqMap F.leftOp.op).op ⋙ F.leftOp =
        (finFamFunEqMap F.leftOp.op ⋙ F).leftOp :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    change finFamFunEqOpJoin C ⋙ F.leftOp = (finFamFunEqMap F.leftOp.op).op ⋙ F.leftOp
    rw [hL, hR, hcompat, finFamFunEqMap_comp, CategoryTheory.Functor.assoc,
      cocartStrictMonoidalFinFamFunEqFunctor_assoc Cᵒᵖ]

@[simp] theorem cartStrictMonoidalFinFamFunEqOpAlgebra_A (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [StrictMonoidalCategory C] :
    (cartStrictMonoidalFinFamFunEqOpAlgebra C).A = Cat.of C := rfl

@[simp] theorem cartStrictMonoidalFinFamFunEqOpAlgebra_a (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [StrictMonoidalCategory C] :
    (cartStrictMonoidalFinFamFunEqOpAlgebra C).a =
      (cartStrictMonoidalFinFamFunEqOpFunctor C).toCatHom := rfl

end CartesianAlgebra

/-! ### Part 4: Generic Pullback `TwoAlgebra.ofMonadHom` -/

/-- Pull back a strict Eilenberg–Moore algebra `A : S.Algebra` along a monad morphism
`π : M.toMonad ⟶ S` to obtain a strict `TwoAlgebra M`. -/
@[expose] def TwoAlgebra.ofMonadHom {M : CatTwoMonad.{v, u}} {S : Monad Cat.{v, u}}
    (π : M.toMonad ⟶ S) (A : S.Algebra) : TwoAlgebra M where
  obj := A.A
  alg := π.app A.A ≫ A.a
  assoc := by
    change M.toMonad.map (π.app A.A ≫ A.a) ≫ (π.app A.A ≫ A.a) =
      M.toMonad.μ.app A.A ≫ π.app A.A ≫ A.a
    rw [M.toMonad.map_comp, Category.assoc, ← Category.assoc (M.toMonad.map A.a),
      π.naturality A.a, Category.assoc, ← A.assoc, ← Category.assoc, ← Category.assoc,
      ← π.app_μ A.A, Category.assoc]
  unit := by
    change M.toMonad.η.app A.A ≫ π.app A.A ≫ A.a = 𝟙 A.A
    rw [← Category.assoc, π.app_η A.A, A.unit]

@[simp] theorem TwoAlgebra.ofMonadHom_obj {M : CatTwoMonad.{v, u}} {S : Monad Cat.{v, u}}
    (π : M.toMonad ⟶ S) (A : S.Algebra) :
    (TwoAlgebra.ofMonadHom π A).obj = A.A := rfl

@[simp] theorem TwoAlgebra.ofMonadHom_alg {M : CatTwoMonad.{v, u}} {S : Monad Cat.{v, u}}
    (π : M.toMonad ⟶ S) (A : S.Algebra) :
    (TwoAlgebra.ofMonadHom π A).alg = π.app A.A ≫ A.a := rfl

end Papers.arxiv_2504_19389
