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

public import Papers.arxiv_2504_19389.StrictTensorFin
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric Strict Monoidal Algebras for `finFamEqMonad`

Formalization of Section 3.4, Example 1601 (`directories.tex` lines 1601–1642) of Lynch and
Lohmayer (2025, `arXiv:2504.19389v2`): canonical symmetry permutation isomorphisms `extractIso`,
`permIso`, `equivIso` on iterated strict tensor products `strictTensorFin` and the strict
`finFamEqMonad`-algebra of any symmetric strict monoidal category. All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
  CategoryTheory.SymmetricCategory Opposite

universe v u

/-! ### Part 2: Symmetric Strict Monoidal Algebra of `finFamEqMonad` -/

section SymmetricAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]

private def swapHead (A B Z : C) : A ⊗ (B ⊗ Z) ⟶ B ⊗ (A ⊗ Z) :=
  (α_ A B Z).inv ≫ ((β_ A B).hom ▷ Z) ≫ (α_ B A Z).hom

private lemma swapHead_natural {A A' B B' Z Z' : C} (f : A ⟶ A') (g : B ⟶ B') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ swapHead A' B' Z' = swapHead A B Z ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  dsimp only [swapHead]
  rw [← Category.assoc, MonoidalCategory.associator_inv_naturality, Category.assoc,
    ← Category.assoc ((f ⊗ₘ g) ⊗ₘ h), MonoidalCategory.tensorHom_comp_whiskerRight,
    BraidedCategory.braiding_naturality, ← MonoidalCategory.whiskerRight_comp_tensorHom,
    Category.assoc, MonoidalCategory.associator_naturality, Category.assoc, Category.assoc]

private lemma swapHead_invol (A B Z : C) :
    swapHead A B Z ≫ swapHead B A Z = 𝟙 (A ⊗ (B ⊗ Z)) := by
  dsimp only [swapHead]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

private lemma swapHead_yang_baxter (A B D Z : C) :
    swapHead A B (D ⊗ Z) ≫ (B ◁ swapHead A D Z) ≫ swapHead B D (A ⊗ Z) =
      (A ◁ swapHead B D Z) ≫ swapHead A D (B ⊗ Z) ≫ (D ◁ swapHead A B Z) := by
  dsimp only [swapHead]
  simp only [Category.assoc]
  have h1 : (α_ A B (D ⊗ Z)).inv ≫ ((β_ A B).hom ▷ (D ⊗ Z)) ≫ (α_ B A (D ⊗ Z)).hom ≫
        (B ◁ ((α_ A D Z).inv ≫ ((β_ A D).hom ▷ Z) ≫ (α_ D A Z).hom)) ≫
        (α_ B D (A ⊗ Z)).inv ≫ ((β_ B D).hom ▷ (A ⊗ Z)) ≫ (α_ D B (A ⊗ Z)).hom =
      (A ◁ (α_ B D Z).inv) ≫ (α_ A (B ⊗ D) Z).inv ≫
        (((α_ A B D).inv ≫ ((β_ A B).hom ▷ D) ≫ (α_ B A D).hom ≫ (B ◁ (β_ A D).hom) ≫
          (α_ B D A).inv ≫ ((β_ B D).hom ▷ A) ≫ (α_ D B A).hom) ▷ Z) ≫
        (α_ D (B ⊗ A) Z).hom ≫ (D ◁ (α_ B A Z).hom) := by
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    monoidal
  have h2 : (A ◁ (α_ B D Z).inv) ≫ (α_ A (B ⊗ D) Z).inv ≫
        (((α_ A B D).inv ≫ (α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv ≫
          ((β_ A D).hom ▷ B) ≫ (α_ D A B).hom ≫ (D ◁ (β_ A B).hom)) ▷ Z) ≫
        (α_ D (B ⊗ A) Z).hom ≫ (D ◁ (α_ B A Z).hom) =
      (A ◁ ((α_ B D Z).inv ≫ ((β_ B D).hom ▷ Z) ≫ (α_ D B Z).hom)) ≫
        (α_ A D (B ⊗ Z)).inv ≫ ((β_ A D).hom ▷ (B ⊗ Z)) ≫ (α_ D A (B ⊗ Z)).hom ≫
        (D ◁ ((α_ A B Z).inv ≫ ((β_ A B).hom ▷ Z) ≫ (α_ B A Z).hom)) := by
    simp only [Iso.inv_hom_id_assoc, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  have hyb : (α_ A B D).inv ≫ ((β_ A B).hom ▷ D) ≫ (α_ B A D).hom ≫ (B ◁ (β_ A D).hom) ≫
        (α_ B D A).inv ≫ ((β_ B D).hom ▷ A) ≫ (α_ D B A).hom =
      (α_ A B D).inv ≫ (α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv ≫
        ((β_ A D).hom ▷ B) ≫ (α_ D A B).hom ≫ (D ◁ (β_ A B).hom) := by
    have h := BraidedCategory.yang_baxter A B D
    rw [Iso.inv_hom_id_assoc]
    exact h
  calc _ = _ := h1
    _ = _ := by rw [hyb]
    _ = _ := h2

omit [MonoidalCategory C] [SymmetricCategory C] in
private lemma eqToHom_heq_id {a b : C} (h : a = b) : eqToHom h ≍ 𝟙 a := by
  cases h; rfl

omit [MonoidalCategory C] [SymmetricCategory C] in
private lemma heq_id_of_eq {a b : C} (h : a = b) : 𝟙 a ≍ 𝟙 b := by
  subst h; rfl

/-- Extract the `i`-th factor of `strictTensorFin (n + 1) X` to the front using symmetries. -/
def extractIso : ∀ {n : ℕ} (X : Fin (n + 1) → C) (i : Fin (n + 1)),
    strictTensorFin (n + 1) X ≅ X i ⊗ strictTensorFin n (X ∘ i.succAbove)
  | 0, X, i => eqToIso (by
      obtain rfl : i = 0 := Fin.ext (by omega)
      simp)
  | _ + 1, X, i => Fin.cases
      (eqToIso (by simp))
      (fun j ↦
        (Iso.refl (X 0) ⊗ᵢ extractIso (X ∘ Fin.succ) j) ≪≫
        (α_ (X 0) (X j.succ) _).symm ≪≫
        (β_ (X 0) (X j.succ) ⊗ᵢ Iso.refl _) ≪≫
        α_ (X j.succ) (X 0) _ ≪≫
        eqToIso (by
          refine congrArg (X j.succ ⊗ ·) ?_
          rw [strictTensorFin_succ]
          refine congrArg₂ (· ⊗ ·)
            (congrArg X (Fin.succ_succAbove_zero j).symm)
            (strictTensorFin_congr rfl fun k ↦
              congrArg X (Fin.succ_succAbove_succ j k).symm)))
      i

/-- Extracting index `0` is heterogeneously equal to the identity morphism. -/
theorem extractIso_zero_heq {n : ℕ} (X : Fin (n + 1) → C) :
    (extractIso X 0).hom ≍ 𝟙 (strictTensorFin (n + 1) X) := by
  cases n with
  | zero =>
    exact eqToHom_heq_id
      (by simp : strictTensorFin 1 X = X 0 ⊗ strictTensorFin 0 (X ∘ Fin.succAbove 0))
  | succ n =>
    exact eqToHom_heq_id
      (by simp : strictTensorFin (n + 2) X = X 0 ⊗ strictTensorFin (n + 1) (X ∘ Fin.succAbove 0))

/-- Extracting a successor index `j.succ` factors through extracting `j` and swapping the head. -/
theorem extractIso_succ_heq {n : ℕ} (X : Fin (n + 2) → C) (j : Fin (n + 1)) :
    (extractIso X j.succ).hom ≍
      (X 0 ◁ (extractIso (X ∘ Fin.succ) j).hom) ≫
        (α_ (X 0) (X j.succ) (strictTensorFin n (X ∘ Fin.succ ∘ j.succAbove))).inv ≫
          ((β_ (X 0) (X j.succ)).hom ▷ strictTensorFin n (X ∘ Fin.succ ∘ j.succAbove)) ≫
            (α_ (X j.succ) (X 0) (strictTensorFin n (X ∘ Fin.succ ∘ j.succAbove))).hom := by
  have htail : X j.succ ⊗ (X 0 ⊗ strictTensorFin n (X ∘ Fin.succ ∘ j.succAbove)) =
      X j.succ ⊗ strictTensorFin (n + 1) (X ∘ j.succ.succAbove) := by
    refine congrArg (X j.succ ⊗ ·) ?_
    rw [strictTensorFin_succ]
    exact congrArg₂ (· ⊗ ·) (congrArg X (Fin.succ_succAbove_zero j).symm)
      (strictTensorFin_congr rfl fun k ↦ congrArg X (Fin.succ_succAbove_succ j k).symm)
  change (𝟙 (X 0) ⊗ₘ (extractIso (X ∘ Fin.succ) j).hom) ≫
      (α_ (X 0) (X j.succ) _).inv ≫ ((β_ (X 0) (X j.succ)).hom ⊗ₘ 𝟙 _) ≫
      (α_ (X j.succ) (X 0) _).hom ≫ eqToHom htail ≍ _
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine (heq_of_comp_eqToHom _ htail).trans (heq_of_eq ?_)
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, Category.assoc]
  rfl

private lemma extractIso_succ_swapHead_heq {n : ℕ} (X : Fin (n + 2) → C) (j : Fin (n + 1)) :
    (extractIso X j.succ).hom ≍
      (X 0 ◁ (extractIso (X ∘ Fin.succ) j).hom) ≫
        swapHead (X 0) (X j.succ) (strictTensorFin n (X ∘ Fin.succ ∘ j.succAbove)) :=
  extractIso_succ_heq X j

private lemma extractIso_congr_heq {n : ℕ} {X Y : Fin (n + 1) → C} (hXY : ∀ k, X k = Y k)
    {i j : Fin (n + 1)} (hij : i = j) :
    (extractIso X i).hom ≍ (extractIso Y j).hom := by
  have h : X = Y := funext hXY; subst h hij; rfl

private lemma extractIso_succ_eq_heq {n : ℕ} {X : Fin (n + 2) → C} {A : C} {Y : Fin (n + 1) → C}
    (h0 : X 0 = A) (hS : ∀ k, X k.succ = Y k) (j : Fin (n + 1)) :
    (extractIso X j.succ).hom ≍
      (A ◁ (extractIso Y j).hom) ≫ swapHead A (Y j) (strictTensorFin n (Y ∘ j.succAbove)) := by
  have hXY : X ∘ Fin.succ = Y := funext hS
  subst h0 hXY; exact extractIso_succ_swapHead_heq X j

/-- Naturality of `extractIso` with respect to componentwise morphisms. -/
theorem extractIso_natural {n : ℕ} {X Y : Fin (n + 1) → C} (φ : ∀ k, X k ⟶ Y k)
    (i : Fin (n + 1)) :
    strictTensorFinMap φ ≫ (extractIso Y i).hom =
      (extractIso X i).hom ≫ (φ i ⊗ₘ strictTensorFinMap (fun k ↦ φ (i.succAbove k))) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by omega)
    refine eq_of_heq ?_
    have h1 : strictTensorFinMap φ ≫ (extractIso Y 0).hom ≍ strictTensorFinMap φ :=
      (heq_comp_of_heq rfl rfl (by simp) HEq.rfl
        (extractIso_zero_heq Y)).trans (heq_of_eq (Category.comp_id _))
    have h2 : (extractIso X 0).hom ≫
          (φ 0 ⊗ₘ strictTensorFinMap (fun k ↦ φ ((0 : Fin 1).succAbove k))) ≍
        strictTensorFinMap φ := by
      have hmap : (φ 0 ⊗ₘ strictTensorFinMap (fun k ↦ φ ((0 : Fin 1).succAbove k))) ≍
          strictTensorFinMap φ := by
        rw [strictTensorFinMap_succ]
        exact heq_tensorHom_of_heq rfl rfl (by simp) (by simp) HEq.rfl
          (strictTensorFinMap_heq_congr rfl (fun k ↦ Fin.elim0 k) (fun k ↦ Fin.elim0 k) _ _
            (fun k ↦ Fin.elim0 k))
      exact (heq_comp_of_heq rfl (by simp) (by simp)
        (extractIso_zero_heq X) hmap).trans (heq_of_eq (Category.id_comp _))
    exact h1.trans h2.symm
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · refine eq_of_heq ?_
      have hXtail : strictTensorFin (n + 1) (X ∘ (0 : Fin (n + 2)).succAbove) =
          strictTensorFin (n + 1) (X ∘ Fin.succ) :=
        strictTensorFin_congr rfl fun k ↦ by simp
      have hYtail : strictTensorFin (n + 1) (Y ∘ (0 : Fin (n + 2)).succAbove) =
          strictTensorFin (n + 1) (Y ∘ Fin.succ) :=
        strictTensorFin_congr rfl fun k ↦ by simp
      have hX0 : X 0 ⊗ strictTensorFin (n + 1) (X ∘ (0 : Fin (n + 2)).succAbove) =
          strictTensorFin (n + 2) X := by rw [hXtail]; exact (strictTensorFin_succ X).symm
      have hY0 : Y 0 ⊗ strictTensorFin (n + 1) (Y ∘ (0 : Fin (n + 2)).succAbove) =
          strictTensorFin (n + 2) Y := by rw [hYtail]; exact (strictTensorFin_succ Y).symm
      have h1 : strictTensorFinMap φ ≫ (extractIso Y 0).hom ≍ strictTensorFinMap φ :=
        (heq_comp_of_heq rfl rfl hY0 HEq.rfl
          (extractIso_zero_heq Y)).trans (heq_of_eq (Category.comp_id _))
      have h2 : (extractIso X 0).hom ≫
            (φ 0 ⊗ₘ strictTensorFinMap (fun k ↦ φ ((0 : Fin (n + 2)).succAbove k))) ≍
          strictTensorFinMap φ := by
        have hmap : (φ 0 ⊗ₘ strictTensorFinMap (fun k ↦ φ ((0 : Fin (n + 2)).succAbove k))) ≍
            φ 0 ⊗ₘ strictTensorFinMap (fun k ↦ φ k.succ) :=
          heq_tensorHom_of_heq rfl rfl hXtail hYtail HEq.rfl
            (strictTensorFinMap_heq_congr rfl (fun k ↦ by simp) (fun k ↦ by simp) _ _
              (fun k ↦ by simp))
        have hmap' : (φ 0 ⊗ₘ strictTensorFinMap (fun k ↦ φ ((0 : Fin (n + 2)).succAbove k))) ≍
            strictTensorFinMap φ := by
          rw [strictTensorFinMap_succ]; exact hmap
        exact (heq_comp_of_heq rfl hX0 hY0
          (extractIso_zero_heq X) hmap').trans (heq_of_eq (Category.id_comp _))
      exact h1.trans h2.symm
    · refine eq_of_heq ?_
      have htailX : strictTensorFin (n + 1) (X ∘ j.succ.succAbove) =
          X 0 ⊗ strictTensorFin n (X ∘ Fin.succ ∘ j.succAbove) := by
        rw [strictTensorFin_succ]
        exact congrArg₂ (· ⊗ ·) (congrArg X (Fin.succ_succAbove_zero j))
          (strictTensorFin_congr rfl fun k ↦ congrArg X (Fin.succ_succAbove_succ j k))
      have htailY : strictTensorFin (n + 1) (Y ∘ j.succ.succAbove) =
          Y 0 ⊗ strictTensorFin n (Y ∘ Fin.succ ∘ j.succAbove) := by
        rw [strictTensorFin_succ]
        exact congrArg₂ (· ⊗ ·) (congrArg Y (Fin.succ_succAbove_zero j))
          (strictTensorFin_congr rfl fun k ↦ congrArg Y (Fin.succ_succAbove_succ j k))
      have hL : strictTensorFinMap φ ≫ (extractIso Y j.succ).hom ≍
          strictTensorFinMap φ ≫ (Y 0 ◁ (extractIso (Y ∘ Fin.succ) j).hom) ≫
            swapHead (Y 0) (Y j.succ) _ :=
        heq_comp_of_heq rfl rfl (congrArg (Y j.succ ⊗ ·) htailY) HEq.rfl
          (extractIso_succ_swapHead_heq Y j)
      have hmid : (φ 0 ⊗ₘ strictTensorFinMap (fun k ↦ φ k.succ)) ≫
            (Y 0 ◁ (extractIso (Y ∘ Fin.succ) j).hom) ≫
            swapHead (Y 0) (Y j.succ) (strictTensorFin n ((Y ∘ Fin.succ) ∘ j.succAbove)) =
          ((X 0 ◁ (extractIso (X ∘ Fin.succ) j).hom) ≫
            swapHead (X 0) (X j.succ) (strictTensorFin n ((X ∘ Fin.succ) ∘ j.succAbove))) ≫
            (φ j.succ ⊗ₘ (φ 0 ⊗ₘ strictTensorFinMap (fun k ↦ φ (j.succAbove k).succ))) := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
          ih (X := X ∘ Fin.succ) (Y := Y ∘ Fin.succ) (fun k ↦ φ k.succ) j,
          ← MonoidalCategory.whiskerLeft_comp_tensorHom, Category.assoc]
        exact (congrArg (X 0 ◁ (extractIso (X ∘ Fin.succ) j).hom ≫ ·)
          (swapHead_natural (φ 0) (φ j.succ)
            (strictTensorFinMap (X := (X ∘ Fin.succ) ∘ j.succAbove)
              (Y := (Y ∘ Fin.succ) ∘ j.succAbove) (fun k ↦ φ (j.succAbove k).succ)))).trans
          (Category.assoc _ _ _).symm
      have hφ : ∀ {a b : Fin (n + 2)}, a = b → φ a ≍ φ b := fun h ↦ by subst h; rfl
      have hmap : strictTensorFinMap (fun k ↦ φ (j.succ.succAbove k)) ≍
          φ 0 ⊗ₘ strictTensorFinMap (fun k : Fin n ↦ φ (j.succAbove k).succ) := by
        change (φ (j.succ.succAbove 0) ⊗ₘ
            strictTensorFinMap (fun k : Fin n ↦ φ (j.succ.succAbove k.succ))) ≍ _
        refine heq_tensorHom_of_heq
          (congrArg X (Fin.succ_succAbove_zero j)) (congrArg Y (Fin.succ_succAbove_zero j))
          (strictTensorFin_congr rfl fun k : Fin n ↦ congrArg X (Fin.succ_succAbove_succ j k))
          (strictTensorFin_congr rfl fun k : Fin n ↦ congrArg Y (Fin.succ_succAbove_succ j k))
          (hφ (Fin.succ_succAbove_zero j))
          (strictTensorFinMap_heq_congr rfl
            (fun k : Fin n ↦ congrArg X (Fin.succ_succAbove_succ j k))
            (fun k : Fin n ↦ congrArg Y (Fin.succ_succAbove_succ j k)) _ _
            (fun k : Fin n ↦ by
              change φ (j.succ.succAbove k.succ) ≍ φ (j.succAbove k).succ
              exact hφ (Fin.succ_succAbove_succ j k)))
      have hR := heq_comp_of_heq rfl (congrArg (X j.succ ⊗ ·) htailX)
        (congrArg (Y j.succ ⊗ ·) htailY) (extractIso_succ_swapHead_heq X j)
        (heq_tensorHom_of_heq rfl rfl htailX htailY (HEq.rfl : φ j.succ ≍ φ j.succ) hmap)
      exact hL.trans ((heq_of_eq hmid).trans hR.symm)

private lemma succAbove_succ_of_le {n : ℕ} {a b : Fin (n + 1)} (h : a ≤ b) :
    b.succ.succAbove a = a.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact Nat.lt_succ_of_le h)

private lemma succAbove_castSucc_of_le {n : ℕ} {a b : Fin (n + 1)} (h : a ≤ b) :
    a.castSucc.succAbove b = b.succ :=
  Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; exact h)

private lemma succAbove_comm_of_le {n : ℕ} {a b : Fin (n + 1)} (h : a ≤ b) (k : Fin n) :
    b.succ.succAbove (a.succAbove k) = a.castSucc.succAbove (b.succAbove k) := by
  by_cases h1 : k.castSucc < a
  · have h2 : k.castSucc < b := lt_of_lt_of_le h1 h
    have h1' : (a.succAbove k).castSucc < b.succ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.lt_def]; exact Nat.lt_succ_of_lt h2
    have h2' : (b.succAbove k).castSucc < a.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h2, Fin.lt_def]; exact h1
    rw [Fin.succAbove_of_castSucc_lt _ _ h1', Fin.succAbove_of_castSucc_lt _ _ h1,
      Fin.succAbove_of_castSucc_lt _ _ h2', Fin.succAbove_of_castSucc_lt _ _ h2]
  · push Not at h1
    by_cases h2 : k.castSucc < b
    · have h1' : (a.succAbove k).castSucc < b.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.lt_def]; exact Nat.succ_lt_succ h2
      have h2' : a.castSucc ≤ (b.succAbove k).castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ h2, Fin.le_def]; exact h1
      rw [Fin.succAbove_of_castSucc_lt _ _ h1', Fin.succAbove_of_le_castSucc _ _ h1,
        Fin.succAbove_of_le_castSucc _ _ h2', Fin.succAbove_of_castSucc_lt _ _ h2]
      exact Fin.ext rfl
    · push Not at h2
      have h1' : b.succ ≤ (a.succAbove k).castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.le_def]; exact Nat.succ_le_succ h2
      have h2' : a.castSucc ≤ (b.succAbove k).castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ h2, Fin.le_def]
        exact le_trans h (Nat.le_succ_of_le h2)
      rw [Fin.succAbove_of_le_castSucc _ _ h1', Fin.succAbove_of_le_castSucc _ _ h1,
        Fin.succAbove_of_le_castSucc _ _ h2', Fin.succAbove_of_le_castSucc _ _ h2]

private lemma succAbove_comm_ne {n : ℕ} {i k : Fin (n + 2)} (hik : i ≠ k) (t : Fin n) :
    i.succAbove (((finSuccAboveEquiv i).symm ⟨k, hik.symm⟩).succAbove t) =
      k.succAbove (((finSuccAboveEquiv k).symm ⟨i, hik⟩).succAbove t) := by
  let j := (finSuccAboveEquiv i).symm ⟨k, hik.symm⟩
  let i' := (finSuccAboveEquiv k).symm ⟨i, hik⟩
  have hj : i.succAbove j = k := congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply _)
  have hi' : k.succAbove i' = i := congrArg Subtype.val ((finSuccAboveEquiv k).apply_symm_apply _)
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · have hk0 : k ≠ 0 := by intro h; subst h; exact absurd hlt (Fin.not_lt_zero _)
    let b : Fin (n + 1) := k.pred hk0
    have hkb : k = b.succ := (Fin.succ_pred k hk0).symm
    have hi_le : i.1 ≤ b.1 := by
      have : i.1 < b.1 + 1 := by simpa [hkb, Fin.lt_def] using hlt
      omega
    let a : Fin (n + 1) := ⟨i.1, Nat.lt_of_le_of_lt hi_le b.2⟩
    have hia : i = a.castSucc := Fin.ext rfl
    have hab : a ≤ b := hi_le
    have hjb : j = b := Fin.succAbove_right_injective (p := i) (by
      rw [hj, hia, hkb, succAbove_castSucc_of_le hab])
    have hi'a : i' = a := Fin.succAbove_right_injective (p := k) (by
      rw [hi', hia, hkb, succAbove_succ_of_le hab])
    change i.succAbove (j.succAbove t) = k.succAbove (i'.succAbove t)
    rw [hia, hkb, hjb, hi'a]; exact (succAbove_comm_of_le hab t).symm
  · have hi0 : i ≠ 0 := by intro h; subst h; exact absurd hgt (Fin.not_lt_zero _)
    let b : Fin (n + 1) := i.pred hi0
    have hib : i = b.succ := (Fin.succ_pred i hi0).symm
    have hk_le : k.1 ≤ b.1 := by
      have : k.1 < b.1 + 1 := by simpa [hib, Fin.lt_def] using hgt
      omega
    let a : Fin (n + 1) := ⟨k.1, Nat.lt_of_le_of_lt hk_le b.2⟩
    have hka : k = a.castSucc := Fin.ext rfl
    have hab : a ≤ b := hk_le
    have hja : j = a := Fin.succAbove_right_injective (p := i) (by
      rw [hj, hib, hka, succAbove_succ_of_le hab])
    have hi'b : i' = b := Fin.succAbove_right_injective (p := k) (by
      rw [hi', hib, hka, succAbove_castSucc_of_le hab])
    change i.succAbove (j.succAbove t) = k.succAbove (i'.succAbove t)
    rw [hib, hka, hja, hi'b]; exact succAbove_comm_of_le hab t

private lemma extract_swap_step {A B D T T_b T_a Z : C}
    (fB : T ⟶ B ⊗ T_b) (fA : T_b ⟶ D ⊗ Z) (gA : T ⟶ D ⊗ T_a) (gB : T_a ⟶ B ⊗ Z)
    (h_ih : fB ≫ (B ◁ fA) ≫ swapHead B D Z = gA ≫ (D ◁ gB)) :
    ((A ◁ fB) ≫ swapHead A B T_b) ≫
      (B ◁ ((A ◁ fA) ≫ swapHead A D Z)) ≫ swapHead B D (A ⊗ Z) =
    ((A ◁ gA) ≫ swapHead A D T_a) ≫ (D ◁ ((A ◁ gB) ≫ swapHead A B Z)) := by
  have h1 : swapHead A B T_b ≫ (B ◁ (A ◁ fA)) = (A ◁ (B ◁ fA)) ≫ swapHead A B (D ⊗ Z) := by
    simpa [MonoidalCategory.id_tensorHom] using (swapHead_natural (𝟙 A) (𝟙 B) fA).symm
  have h2 : swapHead A D T_a ≫ (D ◁ (A ◁ gB)) = (A ◁ (D ◁ gB)) ≫ swapHead A D (B ⊗ Z) := by
    simpa [MonoidalCategory.id_tensorHom] using (swapHead_natural (𝟙 A) (𝟙 D) gB).symm
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (swapHead A B T_b), h1, Category.assoc,
    ← Category.assoc (A ◁ fB), ← MonoidalCategory.whiskerLeft_comp,
    swapHead_yang_baxter,
    ← Category.assoc (A ◁ _), ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc fB, h_ih, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← Category.assoc (A ◁ (D ◁ gB)), ← h2, Category.assoc]

private lemma swapHead_heq {A A' B B' Z Z' : C} (hA : A = A') (hB : B = B') (hZ : Z = Z') :
    swapHead A B Z ≍ swapHead A' B' Z' := by
  subst hA hB hZ; rfl

private lemma extractIso_swap_le_heq {n : ℕ} (X : Fin (n + 2) → C)
    {a b : Fin (n + 1)} (hab : a ≤ b) :
    (extractIso X b.succ).hom ≫ (X b.succ ◁ (extractIso (X ∘ b.succ.succAbove) a).hom) ≫
        swapHead (X b.succ) (X (b.succ.succAbove a))
          (strictTensorFin n (X ∘ b.succ.succAbove ∘ a.succAbove)) ≍
      (extractIso X a.castSucc).hom ≫
        (X a.castSucc ◁ (extractIso (X ∘ a.castSucc.succAbove) b).hom) := by
  induction n with
  | zero =>
    obtain rfl : a = 0 := Fin.ext (by omega)
    obtain rfl : b = 0 := Fin.ext (by omega)
    have hL1 : (extractIso X (0 : Fin 1).succ).hom ≫
          (X (0 : Fin 1).succ ◁ (extractIso (X ∘ (0 : Fin 1).succ.succAbove) 0).hom) ≫
          swapHead (X (0 : Fin 1).succ) (X ((0 : Fin 1).succ.succAbove 0)) (𝟙_ C) ≍
        ((X 0 ◁ (extractIso (X ∘ Fin.succ) 0).hom) ≫ swapHead (X 0) (X (0 : Fin 1).succ) (𝟙_ C)) ≫
          swapHead (X (0 : Fin 1).succ) (X 0) (𝟙_ C) := by
      have h0 : X ((0 : Fin 1).succ.succAbove 0) = X 0 := congrArg X (Fin.succ_succAbove_zero 0)
      have htail : strictTensorFin 1 (X ∘ (0 : Fin 1).succ.succAbove) = X 0 ⊗ 𝟙_ C := by
        rw [strictTensorFin_succ, strictTensorFin_zero]; exact congrArg (· ⊗ 𝟙_ C) h0
      have hstep := (heq_comp_of_heq (congrArg (X (0 : Fin 1).succ ⊗ ·) htail)
        (congrArg (X (0 : Fin 1).succ ⊗ ·) (congrArg (· ⊗ 𝟙_ C) h0))
        (congrArg (· ⊗ (X (0 : Fin 1).succ ⊗ 𝟙_ C)) h0)
        ((heq_whiskerLeft_of_heq rfl htail (congrArg (· ⊗ 𝟙_ C) h0)
          ((extractIso_zero_heq (X ∘ (0 : Fin 1).succ.succAbove)).trans (heq_id_of_eq htail))).trans
          (heq_of_eq (MonoidalCategory.whiskerLeft_id _ _)))
        (swapHead_heq rfl h0 rfl)).trans (heq_of_eq (Category.id_comp _))
      exact heq_comp_of_heq rfl (congrArg (X (0 : Fin 1).succ ⊗ ·) htail)
        (congrArg (· ⊗ (X (0 : Fin 1).succ ⊗ 𝟙_ C)) h0)
        (extractIso_succ_swapHead_heq X 0) hstep
    have hL2 : ((X 0 ◁ (extractIso (X ∘ Fin.succ) 0).hom) ≫
          swapHead (X 0) (X (0 : Fin 1).succ) (𝟙_ C)) ≫ swapHead (X (0 : Fin 1).succ) (X 0) (𝟙_ C) =
        X 0 ◁ (extractIso (X ∘ Fin.succ) 0).hom := by
      let f : X 0 ⊗ strictTensorFin 1 (X ∘ Fin.succ) ⟶ X 0 ⊗ (X (0 : Fin 1).succ ⊗ 𝟙_ C) :=
        X 0 ◁ (extractIso (X ∘ Fin.succ) 0).hom
      change (f ≫ swapHead (X 0) (X (0 : Fin 1).succ) (𝟙_ C)) ≫
        swapHead (X (0 : Fin 1).succ) (X 0) (𝟙_ C) = f
      rw [Category.assoc, swapHead_invol, Category.comp_id]
    have hR : (extractIso X (0 : Fin 1).castSucc).hom ≫
          (X (0 : Fin 1).castSucc ◁ (extractIso (X ∘ (0 : Fin 1).castSucc.succAbove) 0).hom) ≍
        X 0 ◁ (extractIso (X ∘ Fin.succ) 0).hom :=
      (heq_comp_of_heq rfl (by simp) (by simp)
        (extractIso_zero_heq X)
        (heq_whiskerLeft_of_heq rfl (by simp) (by simp)
          (extractIso_congr_heq (fun k ↦ by simp) rfl))).trans (heq_of_eq (Category.id_comp _))
    exact hL1.trans ((heq_of_eq hL2).trans hR.symm)
  | succ n ih =>
    revert hab
    refine Fin.cases (fun _ ↦ ?_) (fun a' ↦ ?_) a
    · have h0 : X (b.succ.succAbove 0) = X 0 := congrArg X (Fin.succ_succAbove_zero b)
      have htail : strictTensorFin (n + 2) (X ∘ b.succ.succAbove) =
          X 0 ⊗ strictTensorFin (n + 1) (X ∘ Fin.succ ∘ b.succAbove) := by
        rw [strictTensorFin_succ]
        exact congrArg₂ (· ⊗ ·) h0
          (strictTensorFin_congr rfl fun k ↦ congrArg X (Fin.succ_succAbove_succ b k))
      have hZ : strictTensorFin (n + 1) (X ∘ b.succ.succAbove ∘ (0 : Fin (n + 2)).succAbove) =
          strictTensorFin (n + 1) (X ∘ Fin.succ ∘ b.succAbove) :=
        strictTensorFin_congr rfl fun k ↦ by
          change X (b.succ.succAbove k.succ) = X (b.succAbove k).succ; rw [Fin.succ_succAbove_succ]
      have hstep := (heq_comp_of_heq (congrArg (X b.succ ⊗ ·) htail)
        (congrArg (X b.succ ⊗ ·) (congrArg₂ (· ⊗ ·) h0 hZ))
        (congrArg₂ (· ⊗ ·) h0 (congrArg (X b.succ ⊗ ·) hZ))
        ((heq_whiskerLeft_of_heq rfl htail (congrArg₂ (· ⊗ ·) h0 hZ)
          ((extractIso_zero_heq (X ∘ b.succ.succAbove)).trans (heq_id_of_eq htail))).trans
          (heq_of_eq (MonoidalCategory.whiskerLeft_id _ _)))
        (swapHead_heq rfl h0 hZ)).trans (heq_of_eq (Category.id_comp _))
      have hL1 := heq_comp_of_heq rfl (congrArg (X b.succ ⊗ ·) htail)
        (congrArg₂ (· ⊗ ·) h0 (congrArg (X b.succ ⊗ ·) hZ))
        (extractIso_succ_swapHead_heq X b) hstep
      have hL2 : ((X 0 ◁ (extractIso (X ∘ Fin.succ) b).hom) ≫
            swapHead (X 0) (X b.succ) (strictTensorFin (n + 1) (X ∘ Fin.succ ∘ b.succAbove))) ≫
            swapHead (X b.succ) (X 0) (strictTensorFin (n + 1) (X ∘ Fin.succ ∘ b.succAbove)) =
          X 0 ◁ (extractIso (X ∘ Fin.succ) b).hom := by
        let f : X 0 ⊗ strictTensorFin (n + 2) (X ∘ Fin.succ) ⟶
            X 0 ⊗ (X b.succ ⊗ strictTensorFin (n + 1) (X ∘ Fin.succ ∘ b.succAbove)) :=
          X 0 ◁ (extractIso (X ∘ Fin.succ) b).hom
        change (f ≫ swapHead _ _ _) ≫ swapHead _ _ _ = f
        rw [Category.assoc, swapHead_invol, Category.comp_id]
      have hR : (extractIso X (0 : Fin (n + 2)).castSucc).hom ≫
            (X (0 : Fin (n + 2)).castSucc ◁
              (extractIso (X ∘ (0 : Fin (n + 2)).castSucc.succAbove) b).hom) ≍
          X 0 ◁ (extractIso (X ∘ Fin.succ) b).hom :=
        (heq_comp_of_heq rfl (by simp) (by simp)
          (extractIso_zero_heq X)
          (heq_whiskerLeft_of_heq rfl (by simp) (by simp)
            (extractIso_congr_heq (fun k ↦ by simp) rfl))).trans (heq_of_eq (Category.id_comp _))
      exact hL1.trans ((heq_of_eq hL2).trans hR.symm)
    · refine Fin.cases (fun h0 ↦ absurd h0 (by simp)) (fun b' hab' ↦ ?_) b
      have hab : a' ≤ b' := Fin.succ_le_succ_iff.mp hab'
      let A := X 0; let B := X b'.succ.succ; let D := X a'.succ.castSucc
      let T_b := strictTensorFin (n + 1) (X ∘ Fin.succ ∘ b'.succ.succAbove)
      let T_a := strictTensorFin (n + 1) (X ∘ Fin.succ ∘ a'.castSucc.succAbove)
      let Z := strictTensorFin n (X ∘ Fin.succ ∘ b'.succ.succAbove ∘ a'.succAbove)
      have hZZ' : strictTensorFin n (X ∘ Fin.succ ∘ a'.castSucc.succAbove ∘ b'.succAbove) = Z :=
        strictTensorFin_congr rfl fun k ↦ congrArg (X ∘ Fin.succ) (succAbove_comm_of_le hab k).symm
      have hDb : X (b'.succ.succ.succAbove a'.succ) = D := congrArg X (succAbove_succ_of_le hab')
      have hBa : X (a'.succ.castSucc.succAbove b'.succ) = B :=
        congrArg X (succAbove_castSucc_of_le hab')
      have hDb' : X (b'.succ.succAbove a').succ = D := by rw [succAbove_succ_of_le hab]; rfl
      have hBa' : X (a'.castSucc.succAbove b').succ = B := by rw [succAbove_castSucc_of_le hab]
      have ha_eq : a'.succ.castSucc = a'.castSucc.succ := Fin.ext rfl
      have hBtail : strictTensorFin (n + 2) (X ∘ b'.succ.succ.succAbove) = A ⊗ T_b := by
        rw [strictTensorFin_succ]
        exact congrArg₂ (· ⊗ ·) (congrArg X (Fin.succ_succAbove_zero b'.succ))
          (strictTensorFin_congr rfl fun k ↦ congrArg X (Fin.succ_succAbove_succ b'.succ k))
      have hAtail : strictTensorFin (n + 2) (X ∘ a'.succ.castSucc.succAbove) = A ⊗ T_a := by
        rw [strictTensorFin_succ]
        exact congrArg₂ (· ⊗ ·)
          (congrArg X (by rw [ha_eq, Fin.succ_succAbove_zero]))
          (strictTensorFin_congr rfl fun k ↦
            congrArg X (by rw [ha_eq, Fin.succ_succAbove_succ]; rfl))
      have hBtail2 : strictTensorFin (n + 1) (X ∘ b'.succ.succ.succAbove ∘ a'.succ.succAbove) =
          A ⊗ Z := by
        rw [strictTensorFin_succ]
        refine congrArg₂ (· ⊗ ·) ?_ (strictTensorFin_congr rfl fun k ↦ ?_)
        · change X (b'.succ.succ.succAbove (a'.succ.succAbove 0)) = X 0
          rw [Fin.succ_succAbove_zero, Fin.succ_succAbove_zero]
        · change X (b'.succ.succ.succAbove (a'.succ.succAbove k.succ)) =
            X (b'.succ.succAbove (a'.succAbove k)).succ
          rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_succ]
      have hAtail2 : strictTensorFin (n + 1) (X ∘ a'.succ.castSucc.succAbove ∘ b'.succ.succAbove) =
          A ⊗ Z := by
        rw [strictTensorFin_succ]
        refine congrArg₂ (· ⊗ ·) ?_ ((strictTensorFin_congr rfl fun k ↦ ?_).trans hZZ')
        · change X (a'.succ.castSucc.succAbove (b'.succ.succAbove 0)) = X 0
          rw [ha_eq, Fin.succ_succAbove_zero, Fin.succ_succAbove_zero]
        · change X (a'.succ.castSucc.succAbove (b'.succ.succAbove k.succ)) =
            X (a'.castSucc.succAbove (b'.succAbove k)).succ
          rw [ha_eq, Fin.succ_succAbove_succ, Fin.succ_succAbove_succ]
      let fB := (extractIso (X ∘ Fin.succ) b'.succ).hom
      let fA := homCast rfl (congrArg (· ⊗ Z) hDb')
        (extractIso (X ∘ Fin.succ ∘ b'.succ.succAbove) a').hom
      let gA := (extractIso (X ∘ Fin.succ) a'.castSucc).hom
      let gB := homCast rfl (congrArg₂ (· ⊗ ·) hBa' hZZ')
        (extractIso (X ∘ Fin.succ ∘ a'.castSucc.succAbove) b').hom
      have h_ih : fB ≫ (B ◁ fA) ≫ swapHead B D Z = gA ≫ (D ◁ gB) := by
        refine eq_of_heq ?_
        have h1 : fB ≫ (B ◁ fA) ≫ swapHead B D Z ≍
            fB ≫ (B ◁ (extractIso (X ∘ Fin.succ ∘ b'.succ.succAbove) a').hom) ≫
              swapHead B (X (b'.succ.succAbove a').succ) Z :=
          heq_comp_of_heq rfl rfl (congrArg (· ⊗ (B ⊗ Z)) hDb'.symm) HEq.rfl
            (heq_comp_of_heq rfl (congrArg (B ⊗ ·) (congrArg (· ⊗ Z) hDb'.symm))
              (congrArg (· ⊗ (B ⊗ Z)) hDb'.symm)
              (heq_whiskerLeft_of_heq rfl rfl (congrArg (· ⊗ Z) hDb'.symm) (homCast_heq _ _ _))
              (swapHead_heq rfl hDb'.symm rfl))
        have h2 : gA ≫ (D ◁ gB) ≍
            gA ≫ (D ◁ (extractIso (X ∘ Fin.succ ∘ a'.castSucc.succAbove) b').hom) :=
          heq_comp_of_heq rfl rfl (congrArg (D ⊗ ·) (congrArg₂ (· ⊗ ·) hBa'.symm hZZ'.symm))
            HEq.rfl (heq_whiskerLeft_of_heq rfl rfl
              (congrArg₂ (· ⊗ ·) hBa'.symm hZZ'.symm) (homCast_heq _ _ _))
        exact h1.trans ((ih (X ∘ Fin.succ) hab).trans h2.symm)
      have hExtA : (extractIso (X ∘ b'.succ.succ.succAbove) a'.succ).hom ≍
          (A ◁ fA) ≫ swapHead A D Z :=
        (extractIso_succ_eq_heq (X := X ∘ b'.succ.succ.succAbove)
          (Y := X ∘ Fin.succ ∘ b'.succ.succAbove)
          (congrArg X (Fin.succ_succAbove_zero b'.succ))
          (fun k ↦ congrArg X (Fin.succ_succAbove_succ b'.succ k)) a').trans
          (heq_comp_of_heq rfl (congrArg (A ⊗ ·) (congrArg (· ⊗ Z) hDb'))
            (congrArg (· ⊗ (A ⊗ Z)) hDb')
            (heq_whiskerLeft_of_heq rfl rfl (congrArg (· ⊗ Z) hDb') (homCast_heq _ _ _).symm)
            (swapHead_heq rfl hDb' rfl))
      have hExtB : (extractIso (X ∘ a'.succ.castSucc.succAbove) b'.succ).hom ≍
          (A ◁ gB) ≫ swapHead A B Z :=
        (extractIso_succ_eq_heq (X := X ∘ a'.succ.castSucc.succAbove)
          (Y := X ∘ Fin.succ ∘ a'.castSucc.succAbove)
          (congrArg X (by rw [ha_eq, Fin.succ_succAbove_zero]))
          (fun k ↦ congrArg X (by rw [ha_eq, Fin.succ_succAbove_succ]; rfl)) b').trans
          (heq_comp_of_heq rfl (congrArg (A ⊗ ·) (congrArg₂ (· ⊗ ·) hBa' hZZ'))
            (congrArg₂ (· ⊗ ·) hBa' (congrArg (A ⊗ ·) hZZ'))
            (heq_whiskerLeft_of_heq rfl rfl (congrArg₂ (· ⊗ ·) hBa' hZZ') (homCast_heq _ _ _).symm)
            (swapHead_heq rfl hBa' hZZ'))
      have hL : (extractIso X b'.succ.succ).hom ≫
            (B ◁ (extractIso (X ∘ b'.succ.succ.succAbove) a'.succ).hom) ≫
            swapHead B (X (b'.succ.succ.succAbove a'.succ)) _ ≍
          ((A ◁ fB) ≫ swapHead A B T_b) ≫
            (B ◁ ((A ◁ fA) ≫ swapHead A D Z)) ≫ swapHead B D (A ⊗ Z) :=
        heq_comp_of_heq rfl (congrArg (B ⊗ ·) hBtail)
          (congrArg₂ (· ⊗ ·) hDb (congrArg (B ⊗ ·) hBtail2))
          (extractIso_succ_swapHead_heq X b'.succ)
          (heq_comp_of_heq (congrArg (B ⊗ ·) hBtail)
            (congrArg (B ⊗ ·) (congrArg₂ (· ⊗ ·) hDb hBtail2))
            (congrArg₂ (· ⊗ ·) hDb (congrArg (B ⊗ ·) hBtail2))
            (heq_whiskerLeft_of_heq rfl hBtail (congrArg₂ (· ⊗ ·) hDb hBtail2) hExtA)
            (swapHead_heq rfl hDb hBtail2))
      have hR : (extractIso X a'.succ.castSucc).hom ≫
            (D ◁ (extractIso (X ∘ a'.succ.castSucc.succAbove) b'.succ).hom) ≍
          ((A ◁ gA) ≫ swapHead A D T_a) ≫ (D ◁ ((A ◁ gB) ≫ swapHead A B Z)) :=
        heq_comp_of_heq rfl (congrArg (D ⊗ ·) hAtail)
          (congrArg (D ⊗ ·) (congrArg₂ (· ⊗ ·) hBa hAtail2))
          (extractIso_succ_swapHead_heq X a'.castSucc)
          (heq_whiskerLeft_of_heq rfl hAtail (congrArg₂ (· ⊗ ·) hBa hAtail2) hExtB)
      exact hL.trans ((heq_of_eq (extract_swap_step fB fA gA gB h_ih)).trans hR.symm)

private lemma extractIso_swap_general_heq {n : ℕ} (X : Fin (n + 2) → C)
    (i k : Fin (n + 2)) (hik : i ≠ k) :
    (extractIso X i).hom ≫
        (X i ◁ (extractIso (X ∘ i.succAbove) ((finSuccAboveEquiv i).symm ⟨k, hik.symm⟩)).hom) ≫
        swapHead (X i) (X (i.succAbove ((finSuccAboveEquiv i).symm ⟨k, hik.symm⟩)))
          (strictTensorFin n (X ∘ i.succAbove ∘
            ((finSuccAboveEquiv i).symm ⟨k, hik.symm⟩).succAbove)) ≍
      (extractIso X k).hom ≫
        (X k ◁ (extractIso (X ∘ k.succAbove) ((finSuccAboveEquiv k).symm ⟨i, hik⟩)).hom) := by
  let j := (finSuccAboveEquiv i).symm ⟨k, hik.symm⟩
  let i' := (finSuccAboveEquiv k).symm ⟨i, hik⟩
  have hj : i.succAbove j = k := congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply _)
  have hi' : k.succAbove i' = i := congrArg Subtype.val ((finSuccAboveEquiv k).apply_symm_apply _)
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · have hk0 : k ≠ 0 := by intro h; subst h; exact absurd hlt (Fin.not_lt_zero _)
    let b : Fin (n + 1) := k.pred hk0
    have hkb : k = b.succ := (Fin.succ_pred k hk0).symm
    have hi_le : i.1 ≤ b.1 := by
      have : i.1 < b.1 + 1 := by simpa [hkb, Fin.lt_def] using hlt
      omega
    let a : Fin (n + 1) := ⟨i.1, Nat.lt_of_le_of_lt hi_le b.2⟩
    have hia : i = a.castSucc := Fin.ext rfl
    have hab : a ≤ b := hi_le
    have hjb : j = b := Fin.succAbove_right_injective (p := i) (by
      rw [hj, hia, hkb, succAbove_castSucc_of_le hab])
    have hi'a : i' = a := Fin.succAbove_right_injective (p := k) (by
      rw [hi', hia, hkb, succAbove_succ_of_le hab])
    have haux : ∀ {i₁ k₁ : Fin (n + 2)} {j₁ i'₁ : Fin (n + 1)},
        i₁ = a.castSucc → k₁ = b.succ → j₁ = b → i'₁ = a →
        (extractIso X i₁).hom ≫ (X i₁ ◁ (extractIso (X ∘ i₁.succAbove) j₁).hom) ≫
            swapHead (X i₁) (X (i₁.succAbove j₁))
              (strictTensorFin n (X ∘ i₁.succAbove ∘ j₁.succAbove)) ≍
          (extractIso X k₁).hom ≫ (X k₁ ◁ (extractIso (X ∘ k₁.succAbove) i'₁).hom) := by
      rintro _ _ _ _ rfl rfl rfl rfl
      have hle := extractIso_swap_le_heq X hab
      have hZ : strictTensorFin n (X ∘ b.succ.succAbove ∘ a.succAbove) =
          strictTensorFin n (X ∘ a.castSucc.succAbove ∘ b.succAbove) :=
        strictTensorFin_congr rfl fun t ↦ congrArg X (succAbove_comm_of_le hab t)
      have h1 : X (b.succ.succAbove a) = X a.castSucc := congrArg X (succAbove_succ_of_le hab)
      have h2 : X (a.castSucc.succAbove b) = X b.succ := congrArg X (succAbove_castSucc_of_le hab)
      let Z := strictTensorFin n (X ∘ b.succ.succAbove ∘ a.succAbove)
      let u : strictTensorFin (n + 2) X ⟶ X b.succ ⊗ (X a.castSucc ⊗ Z) :=
        homCast rfl (congrArg (X b.succ ⊗ ·) (congrArg (· ⊗ Z) h1))
          ((extractIso X b.succ).hom ≫ (X b.succ ◁ (extractIso (X ∘ b.succ.succAbove) a).hom))
      let v : strictTensorFin (n + 2) X ⟶ X a.castSucc ⊗ (X b.succ ⊗ Z) :=
        homCast rfl (congrArg (X a.castSucc ⊗ ·) (congrArg₂ (· ⊗ ·) h2 hZ.symm))
          ((extractIso X a.castSucc).hom ≫
            (X a.castSucc ◁ (extractIso (X ∘ a.castSucc.succAbove) b).hom))
      have huv : u ≫ swapHead (X b.succ) (X a.castSucc) Z = v := by
        refine eq_of_heq ?_
        have hL : u ≫ swapHead (X b.succ) (X a.castSucc) Z ≍
            (extractIso X b.succ).hom ≫
              (X b.succ ◁ (extractIso (X ∘ b.succ.succAbove) a).hom) ≫
              swapHead (X b.succ) (X (b.succ.succAbove a)) Z := by
          have hStep : u ≫ swapHead (X b.succ) (X a.castSucc) Z ≍
              ((extractIso X b.succ).hom ≫
                (X b.succ ◁ (extractIso (X ∘ b.succ.succAbove) a).hom)) ≫
                swapHead (X b.succ) (X (b.succ.succAbove a)) Z :=
            heq_comp_of_heq rfl (congrArg (X b.succ ⊗ ·) (congrArg (· ⊗ Z) h1.symm))
              (congrArg (· ⊗ (X b.succ ⊗ Z)) h1.symm) (homCast_heq _ _ _)
              (swapHead_heq rfl h1.symm rfl)
          exact hStep.trans (heq_of_eq (Category.assoc _ _ _))
        exact hL.trans (hle.trans (homCast_heq _ _ _).symm)
      have hvu : v ≫ swapHead (X a.castSucc) (X b.succ) Z = u := by
        rw [← huv, Category.assoc, swapHead_invol, Category.comp_id]
      have hL' : (extractIso X a.castSucc).hom ≫
            (X a.castSucc ◁ (extractIso (X ∘ a.castSucc.succAbove) b).hom) ≫
            swapHead (X a.castSucc) (X (a.castSucc.succAbove b))
              (strictTensorFin n (X ∘ a.castSucc.succAbove ∘ b.succAbove)) ≍
          v ≫ swapHead (X a.castSucc) (X b.succ) Z :=
        (heq_of_eq (Category.assoc _ _ _).symm).trans
          (heq_comp_of_heq rfl (congrArg (X a.castSucc ⊗ ·) (congrArg₂ (· ⊗ ·) h2 hZ.symm))
            (congrArg₂ (· ⊗ ·) h2 (congrArg (X a.castSucc ⊗ ·) hZ.symm))
            (homCast_heq _ _ _).symm (swapHead_heq rfl h2 hZ.symm))
      exact hL'.trans ((heq_of_eq hvu).trans (homCast_heq _ _ _))
    exact haux hia hkb hjb hi'a
  · have hi0 : i ≠ 0 := by intro h; subst h; exact absurd hgt (Fin.not_lt_zero _)
    let b : Fin (n + 1) := i.pred hi0
    have hib : i = b.succ := (Fin.succ_pred i hi0).symm
    have hk_le : k.1 ≤ b.1 := by
      have : k.1 < b.1 + 1 := by simpa [hib, Fin.lt_def] using hgt
      omega
    let a : Fin (n + 1) := ⟨k.1, Nat.lt_of_le_of_lt hk_le b.2⟩
    have hka : k = a.castSucc := Fin.ext rfl
    have hab : a ≤ b := hk_le
    have hja : j = a := Fin.succAbove_right_injective (p := i) (by
      rw [hj, hib, hka, succAbove_succ_of_le hab])
    have hi'b : i' = b := Fin.succAbove_right_injective (p := k) (by
      rw [hi', hib, hka, succAbove_castSucc_of_le hab])
    have haux : ∀ {i₁ k₁ : Fin (n + 2)} {j₁ i'₁ : Fin (n + 1)},
        i₁ = b.succ → k₁ = a.castSucc → j₁ = a → i'₁ = b →
        (extractIso X i₁).hom ≫ (X i₁ ◁ (extractIso (X ∘ i₁.succAbove) j₁).hom) ≫
            swapHead (X i₁) (X (i₁.succAbove j₁))
              (strictTensorFin n (X ∘ i₁.succAbove ∘ j₁.succAbove)) ≍
          (extractIso X k₁).hom ≫ (X k₁ ◁ (extractIso (X ∘ k₁.succAbove) i'₁).hom) := by
      rintro _ _ _ _ rfl rfl rfl rfl
      exact extractIso_swap_le_heq X hab
    exact haux hib hka hja hi'b

/-- Permutation on `Fin n` induced by restricting `σ : Perm (Fin (n + 1))` to the complement of
`σ.symm k` and reindexing the complement of `k`. -/
noncomputable def removeAtPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv (σ.symm k)).trans
    ((Equiv.subtypeEquiv σ fun _ ↦
      ⟨fun h ↦ by intro h'; exact h (σ.injective (by simpa using h')),
       fun h h' ↦ h (by rw [h', Equiv.apply_symm_apply])⟩).trans
      (finSuccAboveEquiv k).symm)

theorem succAbove_removeAtPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1))
    (t : Fin n) :
    k.succAbove (removeAtPerm σ k t) = σ ((σ.symm k).succAbove t) := by
  change ((finSuccAboveEquiv k) ((finSuccAboveEquiv k).symm _)).val = _
  rw [Equiv.apply_symm_apply]; rfl

private lemma removeAtPerm_one {n : ℕ} (k : Fin (n + 1)) :
    removeAtPerm (1 : Equiv.Perm (Fin (n + 1))) k = 1 := by
  ext t
  exact congrArg Fin.val (Fin.succAbove_right_injective (p := k) (by
    rw [succAbove_removeAtPerm]; rfl))

private lemma removeAtPerm_mul {n : ℕ} (τ σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    removeAtPerm (τ * σ) k = removeAtPerm τ k * removeAtPerm σ (τ.symm k) := by
  ext t
  exact congrArg Fin.val (Fin.succAbove_right_injective (p := k) (by
    change k.succAbove (removeAtPerm (τ * σ) k t) =
      k.succAbove (removeAtPerm τ k (removeAtPerm σ (τ.symm k) t))
    rw [succAbove_removeAtPerm, succAbove_removeAtPerm, succAbove_removeAtPerm]; rfl))

/-- Canonical symmetry isomorphism `strictTensorFin n (X ∘ σ) ≅ strictTensorFin n X`. -/
noncomputable def permIso : ∀ {n : ℕ} (X : Fin n → C) (σ : Equiv.Perm (Fin n)),
    strictTensorFin n (X ∘ σ) ≅ strictTensorFin n X
  | 0, _, _ => Iso.refl (𝟙_ C)
  | n + 1, X, σ =>
    extractIso (X ∘ σ) (σ.symm 0) ≪≫
    eqToIso (by
      congr 1
      · simp
      · exact strictTensorFin_congr rfl fun t ↦ by
          change X (σ ((σ.symm 0).succAbove t)) = X (Fin.succ (removeAtPerm σ 0 t))
          rw [← Fin.succAbove_zero, succAbove_removeAtPerm]) ≪≫
    (Iso.refl (X 0) ⊗ᵢ permIso (X ∘ Fin.succ) (removeAtPerm σ 0))

theorem permIso_succ_heq {n : ℕ} (X : Fin (n + 1) → C) (σ : Equiv.Perm (Fin (n + 1))) :
    (permIso X σ).hom ≍
      (extractIso (X ∘ σ) (σ.symm 0)).hom ≫
        (X (σ (σ.symm 0)) ◁ (eqToHom (strictTensorFin_congr rfl fun t ↦ by
            change X (σ ((σ.symm 0).succAbove t)) = X (Fin.succ (removeAtPerm σ 0 t))
            rw [← Fin.succAbove_zero, succAbove_removeAtPerm]) ≫
          (permIso (X ∘ Fin.succ) (removeAtPerm σ 0)).hom)) := by
  have h0 : X (σ (σ.symm 0)) = X 0 := by simp
  have htail : strictTensorFin n ((X ∘ σ) ∘ (σ.symm 0).succAbove) =
      strictTensorFin n ((X ∘ Fin.succ) ∘ removeAtPerm σ 0) :=
    strictTensorFin_congr rfl fun t ↦ by
      change X (σ ((σ.symm 0).succAbove t)) = X (Fin.succ (removeAtPerm σ 0 t))
      rw [← Fin.succAbove_zero, succAbove_removeAtPerm]
  change (extractIso (X ∘ σ) (σ.symm 0)).hom ≫ eqToHom (congrArg₂ (· ⊗ ·) h0 htail) ≫
      (𝟙 (X 0) ⊗ₘ (permIso (X ∘ Fin.succ) (removeAtPerm σ 0)).hom) ≍ _
  refine heq_comp_of_heq rfl rfl (congrArg (· ⊗ _) h0.symm) HEq.rfl ?_
  refine (heq_of_eqToHom_comp _ _).trans ?_
  rw [MonoidalCategory.id_tensorHom]
  exact heq_whiskerLeft_of_heq h0.symm htail.symm rfl (heq_of_eqToHom_comp _ _).symm

@[simp] theorem permIso_one {n : ℕ} (X : Fin n → C) :
    permIso X (1 : Equiv.Perm (Fin n)) = Iso.refl (strictTensorFin n X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Iso.ext
    refine eq_of_heq ((permIso_succ_heq X (1 : Equiv.Perm (Fin (n + 1)))).trans ?_)
    have h1 := extractIso_zero_heq (X ∘ (1 : Equiv.Perm (Fin (n + 1))))
    have h2 : (X 0 ◁ (eqToHom (strictTensorFin_congr rfl fun t ↦ by
          change X ((1 : Equiv.Perm (Fin (n + 1)))
              (((1 : Equiv.Perm (Fin (n + 1))).symm 0).succAbove t)) =
            X (Fin.succ (removeAtPerm (1 : Equiv.Perm (Fin (n + 1))) 0 t))
          rw [← Fin.succAbove_zero, succAbove_removeAtPerm]) ≫
        (permIso (X ∘ Fin.succ) (removeAtPerm (1 : Equiv.Perm (Fin (n + 1))) 0)).hom)) ≍
        𝟙 (X 0 ⊗ strictTensorFin n (X ∘ Fin.succ)) := by
      have hrm : removeAtPerm (1 : Equiv.Perm (Fin (n + 1))) 0 = 1 := removeAtPerm_one 0
      have hpm : (permIso (X ∘ Fin.succ) (removeAtPerm (1 : Equiv.Perm (Fin (n + 1))) 0)).hom ≍
          𝟙 (strictTensorFin n (X ∘ Fin.succ)) := by rw [hrm, ih]; rfl
      refine (heq_whiskerLeft_of_heq rfl (strictTensorFin_congr rfl fun t ↦ by
            change X ((0 : Fin (n + 1)).succAbove t) = X t.succ; simp) rfl
          ((heq_of_eqToHom_comp _ _).trans hpm)).trans
        (heq_of_eq (MonoidalCategory.whiskerLeft_id _ _))
    exact (heq_comp_of_heq rfl (by simp) rfl h1 h2).trans
      (heq_of_eq (Category.id_comp _))

theorem permIso_natural {n : ℕ} {X Y : Fin n → C} (φ : ∀ i, X i ⟶ Y i)
    (σ : Equiv.Perm (Fin n)) :
    strictTensorFinMap (fun i ↦ φ (σ i)) ≫ (permIso Y σ).hom =
      (permIso X σ).hom ≫ strictTensorFinMap φ := by
  induction n with
  | zero => simp [permIso]
  | succ n ih =>
    have hYeq : (Y ∘ σ) (σ.symm 0) ⊗ strictTensorFin n ((Y ∘ σ) ∘ (σ.symm 0).succAbove) =
        Y 0 ⊗ strictTensorFin n ((Y ∘ Fin.succ) ∘ removeAtPerm σ 0) :=
      congrArg₂ (· ⊗ ·) (by simp) (strictTensorFin_congr rfl fun t ↦ by
        change Y (σ ((σ.symm 0).succAbove t)) = Y (Fin.succ (removeAtPerm σ 0 t))
        rw [← Fin.succAbove_zero, succAbove_removeAtPerm])
    have hXeq : (X ∘ σ) (σ.symm 0) ⊗ strictTensorFin n ((X ∘ σ) ∘ (σ.symm 0).succAbove) =
        X 0 ⊗ strictTensorFin n ((X ∘ Fin.succ) ∘ removeAtPerm σ 0) :=
      congrArg₂ (· ⊗ ·) (by simp) (strictTensorFin_congr rfl fun t ↦ by
        change X (σ ((σ.symm 0).succAbove t)) = X (Fin.succ (removeAtPerm σ 0 t))
        rw [← Fin.succAbove_zero, succAbove_removeAtPerm])
    change strictTensorFinMap (fun i ↦ φ (σ i)) ≫ (extractIso (Y ∘ σ) (σ.symm 0)).hom ≫
        eqToHom hYeq ≫ (𝟙 (Y 0) ⊗ₘ (permIso (Y ∘ Fin.succ) (removeAtPerm σ 0)).hom) =
      ((extractIso (X ∘ σ) (σ.symm 0)).hom ≫ eqToHom hXeq ≫
        (𝟙 (X 0) ⊗ₘ (permIso (X ∘ Fin.succ) (removeAtPerm σ 0)).hom)) ≫
      (φ 0 ⊗ₘ strictTensorFinMap (fun i ↦ φ i.succ))
    have hex := extractIso_natural (X := X ∘ σ) (Y := Y ∘ σ) (fun i ↦ φ (σ i)) (σ.symm 0)
    rw [← Category.assoc, hex]
    simp only [Category.assoc]
    refine congrArg ((extractIso (X ∘ σ) (σ.symm 0)).hom ≫ ·) (eq_of_heq ?_)
    have hL : (φ (σ (σ.symm 0)) ⊗ₘ
          strictTensorFinMap (fun k ↦ φ (σ ((σ.symm 0).succAbove k)))) ≫
        eqToHom hYeq ≫ (𝟙 (Y 0) ⊗ₘ (permIso (Y ∘ Fin.succ) (removeAtPerm σ 0)).hom) ≍
        φ 0 ⊗ₘ (strictTensorFinMap (fun k ↦ φ (Fin.succ (removeAtPerm σ 0 k))) ≫
          (permIso (Y ∘ Fin.succ) (removeAtPerm σ 0)).hom) := by
      have hφ : ∀ {a b : Fin (n + 1)}, a = b → φ a ≍ φ b := fun h ↦ by subst h; rfl
      have h1 : (φ (σ (σ.symm 0)) ⊗ₘ
            strictTensorFinMap (fun k ↦ φ (σ ((σ.symm 0).succAbove k)))) ≍
          (φ 0 ⊗ₘ strictTensorFinMap (fun k ↦ φ (Fin.succ (removeAtPerm σ 0 k)))) :=
        heq_tensorHom_of_heq (by simp) (by simp)
          (strictTensorFin_congr rfl fun t ↦ by
            change X (σ ((σ.symm 0).succAbove t)) = X (Fin.succ (removeAtPerm σ 0 t))
            rw [← Fin.succAbove_zero, succAbove_removeAtPerm])
          (strictTensorFin_congr rfl fun t ↦ by
            change Y (σ ((σ.symm 0).succAbove t)) = Y (Fin.succ (removeAtPerm σ 0 t))
            rw [← Fin.succAbove_zero, succAbove_removeAtPerm])
          (hφ (Equiv.apply_symm_apply σ 0))
          (strictTensorFinMap_heq_congr rfl
            (fun t ↦ by
              change X (σ ((σ.symm 0).succAbove t)) = X (Fin.succ (removeAtPerm σ 0 t))
              rw [← Fin.succAbove_zero, succAbove_removeAtPerm])
            (fun t ↦ by
              change Y (σ ((σ.symm 0).succAbove t)) = Y (Fin.succ (removeAtPerm σ 0 t))
              rw [← Fin.succAbove_zero, succAbove_removeAtPerm]) _ _
            (fun t ↦ by
              change φ (σ ((σ.symm 0).succAbove t)) ≍ φ (Fin.succ (removeAtPerm σ 0 t))
              exact hφ (by rw [← Fin.succAbove_zero, succAbove_removeAtPerm])))
      refine (heq_comp_of_heq (by
          congr 1; · simp
          · exact strictTensorFin_congr rfl fun t ↦ by
              change X (σ ((σ.symm 0).succAbove t)) = X (Fin.succ (removeAtPerm σ 0 t))
              rw [← Fin.succAbove_zero, succAbove_removeAtPerm])
        (by
          congr 1; · simp
          · exact strictTensorFin_congr rfl fun t ↦ by
              change Y (σ ((σ.symm 0).succAbove t)) = Y (Fin.succ (removeAtPerm σ 0 t))
              rw [← Fin.succAbove_zero, succAbove_removeAtPerm])
        rfl h1 (heq_of_eqToHom_comp _ _)).trans (heq_of_eq (by
          rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]))
    have hR : eqToHom hXeq ≫ (𝟙 (X 0) ⊗ₘ (permIso (X ∘ Fin.succ) (removeAtPerm σ 0)).hom) ≫
        (φ 0 ⊗ₘ strictTensorFinMap (fun i ↦ φ i.succ)) ≍
        φ 0 ⊗ₘ ((permIso (X ∘ Fin.succ) (removeAtPerm σ 0)).hom ≫
          strictTensorFinMap (fun i ↦ φ i.succ)) :=
      (heq_of_eqToHom_comp hXeq _).trans (heq_of_eq (by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]))
    exact hL.trans ((heq_of_eq (by
      rw [ih (X := X ∘ Fin.succ) (Y := Y ∘ Fin.succ) (fun i ↦ φ i.succ)
        (removeAtPerm σ 0)])).trans hR.symm)

private lemma perm_extract_step {A B T T_i T_r U Z₀ Z₁ : C}
    (e_i : T ⟶ A ⊗ T_i) (e_j : T_i ⟶ B ⊗ Z₀) (e_r : T ⟶ B ⊗ T_r) (e_i' : T_r ⟶ A ⊗ Z₀)
    (p₀ : T_i ⟶ U) (e_k' : U ⟶ B ⊗ Z₁) (p_τ : Z₀ ⟶ Z₁) (p_k : T_r ⟶ A ⊗ Z₁)
    (h_ih : p₀ ≫ e_k' = e_j ≫ (B ◁ p_τ))
    (h_swap : e_i ≫ (A ◁ e_j) ≫ swapHead A B Z₀ = e_r ≫ (B ◁ e_i'))
    (h_pk : p_k = e_i' ≫ (A ◁ p_τ)) :
    (e_i ≫ (A ◁ p₀)) ≫ ((A ◁ e_k') ≫ swapHead A B Z₁) = e_r ≫ (B ◁ p_k) := by
  have hnat : (A ◁ (B ◁ p_τ)) ≫ swapHead A B Z₁ = swapHead A B Z₀ ≫ (B ◁ (A ◁ p_τ)) := by
    simpa [MonoidalCategory.id_tensorHom] using swapHead_natural (𝟙 A) (𝟙 B) p_τ
  rw [Category.assoc, ← Category.assoc (A ◁ p₀), ← MonoidalCategory.whiskerLeft_comp, h_ih,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, hnat, ← Category.assoc, ← Category.assoc,
    Category.assoc e_i, h_swap, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h_pk]

private lemma permIso_comp_extractIso_heq {n : ℕ} (X : Fin (n + 1) → C)
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (permIso X σ).hom ≫ (extractIso X k).hom ≍
      (extractIso (X ∘ σ) (σ.symm k)).hom ≫
        (X (σ (σ.symm k)) ◁ (eqToHom (strictTensorFin_congr rfl fun t ↦ by
            change X (σ ((σ.symm k).succAbove t)) = X (k.succAbove (removeAtPerm σ k t))
            rw [succAbove_removeAtPerm]) ≫
          (permIso (X ∘ k.succAbove) (removeAtPerm σ k)).hom)) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Fin.ext (by omega)
    have hσ : σ = 1 := Equiv.ext fun x ↦ Fin.ext (by omega)
    subst hσ
    have hL : (permIso X (1 : Equiv.Perm (Fin 1))).hom ≫ (extractIso X 0).hom ≍
        𝟙 (strictTensorFin 1 X) := by
      have hcomp : (permIso X (1 : Equiv.Perm (Fin 1))).hom ≫ (extractIso X 0).hom =
          (extractIso X 0).hom := by
        rw [permIso_one]; exact Category.id_comp _
      exact (heq_of_eq hcomp).trans (extractIso_zero_heq X)
    have hR : (extractIso (X ∘ (1 : Equiv.Perm (Fin 1))) 0).hom ≫
          (X 0 ◁ (eqToHom (strictTensorFin_congr rfl fun t ↦ Fin.elim0 t) ≫
            (permIso (X ∘ (0 : Fin 1).succAbove) (removeAtPerm 1 0)).hom)) ≍
        𝟙 (strictTensorFin 1 X) := by
      have hrm : removeAtPerm (1 : Equiv.Perm (Fin 1)) 0 = 1 := removeAtPerm_one 0
      refine (heq_comp_of_heq rfl (by simp) (by simp) (extractIso_zero_heq _)
        ((heq_whiskerLeft_of_heq rfl (by simp) (by simp)
          ((heq_of_eqToHom_comp _ _).trans (by rw [hrm, permIso_one]; rfl))).trans
          (heq_of_eq (MonoidalCategory.whiskerLeft_id _ _)))).trans
        (heq_of_eq (Category.id_comp _))
    exact hL.trans hR.symm
  | succ n ih =>
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · have h0 : X (σ (σ.symm 0)) = X 0 := by simp
      have hX0 : strictTensorFin (n + 2) X =
          X (σ (σ.symm 0)) ⊗ strictTensorFin (n + 1) (X ∘ Fin.succ) := by
        rw [strictTensorFin_succ, h0]
      have hX0' : X 0 ⊗ strictTensorFin (n + 1) (X ∘ (0 : Fin (n + 2)).succAbove) =
          X (σ (σ.symm 0)) ⊗ strictTensorFin (n + 1) (X ∘ Fin.succ) :=
        congrArg₂ (· ⊗ ·) h0.symm (strictTensorFin_congr rfl fun t ↦ by simp)
      have h1 : (permIso X σ).hom ≫ (extractIso X 0).hom ≍
          (extractIso (X ∘ σ) (σ.symm 0)).hom ≫
            (X (σ (σ.symm 0)) ◁ (eqToHom (strictTensorFin_congr rfl fun t ↦ by
                change X (σ ((σ.symm 0).succAbove t)) = X (Fin.succ (removeAtPerm σ 0 t))
                rw [← Fin.succAbove_zero, succAbove_removeAtPerm]) ≫
              (permIso (X ∘ Fin.succ) (removeAtPerm σ 0)).hom)) :=
        (heq_comp_of_heq rfl hX0 hX0' (permIso_succ_heq X σ)
          ((extractIso_zero_heq X).trans (heq_id_of_eq hX0))).trans
          (heq_of_eq (Category.comp_id _))
      refine h1.trans ?_
      have hfun : X ∘ (0 : Fin (n + 2)).succAbove = X ∘ Fin.succ := funext fun t ↦ by simp
      refine heq_comp_of_heq rfl rfl (by rw [hfun]) HEq.rfl ?_
      refine heq_whiskerLeft_of_heq rfl rfl (by rw [hfun]) ?_
      exact (heq_of_eqToHom_comp _ _).trans ((by rw [hfun] : (permIso (X ∘ Fin.succ) _).hom ≍
        (permIso (X ∘ (0 : Fin (n + 2)).succAbove) _).hom).trans (heq_of_eqToHom_comp _ _).symm)
    · let σ₀ := removeAtPerm σ 0; let σₖ := removeAtPerm σ k'.succ
      let i := σ.symm 0; let r := σ.symm k'.succ
      have hir : i ≠ r := fun h ↦ Fin.succ_ne_zero k' (by
        have := congrArg σ h; simpa [i, r] using this.symm)
      let j := (finSuccAboveEquiv i).symm ⟨r, hir.symm⟩
      let i' := (finSuccAboveEquiv r).symm ⟨i, hir⟩
      have hj : i.succAbove j = r :=
        congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply _)
      have hi' : r.succAbove i' = i :=
        congrArg Subtype.val ((finSuccAboveEquiv r).apply_symm_apply _)
      have hj_eq : j = σ₀.symm k' := by
        apply σ₀.injective; apply Fin.succ_injective
        change (0 : Fin (n + 2)).succAbove (σ₀ j) = (0 : Fin (n + 2)).succAbove (σ₀ (σ₀.symm k'))
        rw [Equiv.apply_symm_apply, succAbove_removeAtPerm, hj, Equiv.apply_symm_apply]
        rfl
      have hi'_eq : i' = σₖ.symm 0 := by
        apply σₖ.injective; apply Fin.succAbove_right_injective (p := k'.succ)
        rw [Equiv.apply_symm_apply, succAbove_removeAtPerm, hi', Equiv.apply_symm_apply,
          Fin.succ_succAbove_zero]
      have hcomm : removeAtPerm σ₀ k' = removeAtPerm σₖ 0 := by
        ext t; apply congrArg Fin.val; apply Fin.succ_injective
        apply Fin.succAbove_right_injective (p := k'.succ)
        have h1 : k'.succ.succAbove (Fin.succ (removeAtPerm σ₀ k' t)) =
            σ (i.succAbove (j.succAbove t)) := by
          rw [Fin.succ_succAbove_succ, succAbove_removeAtPerm, ← hj_eq]
          change (0 : Fin (n + 2)).succAbove (σ₀ (j.succAbove t)) = _
          rw [succAbove_removeAtPerm]
        have h2 : k'.succ.succAbove (Fin.succ (removeAtPerm σₖ 0 t)) =
            σ (r.succAbove (i'.succAbove t)) := by
          change k'.succ.succAbove ((0 : Fin (n + 1)).succAbove (removeAtPerm σₖ 0 t)) = _
          rw [succAbove_removeAtPerm, ← hi'_eq, succAbove_removeAtPerm]
        rw [h1, h2, succAbove_comm_ne hir t]
      let A := X 0; let B := X k'.succ
      let T := strictTensorFin (n + 2) (X ∘ σ)
      let T_i := strictTensorFin (n + 1) ((X ∘ σ) ∘ i.succAbove)
      let T_r := strictTensorFin (n + 1) ((X ∘ σ) ∘ r.succAbove)
      let U := strictTensorFin (n + 1) (X ∘ Fin.succ)
      let Z₀ := strictTensorFin n ((X ∘ σ) ∘ i.succAbove ∘ j.succAbove)
      let Z₁ := strictTensorFin n (X ∘ Fin.succ ∘ k'.succAbove)
      have h0 : X (σ i) = A := by simp [i, A]
      have hkr : X (σ r) = B := by simp [r, B]
      have hB_ij : ((X ∘ σ) ∘ i.succAbove) j = B := by
        change X (σ (i.succAbove j)) = B; rw [hj]; exact hkr
      have hA_ri : ((X ∘ σ) ∘ r.succAbove) i' = A := by
        change X (σ (r.succAbove i')) = A; rw [hi']; exact h0
      have hTi : T_i = strictTensorFin (n + 1) ((X ∘ Fin.succ) ∘ σ₀) :=
        strictTensorFin_congr rfl fun t ↦ by
          change X (σ (i.succAbove t)) = X (Fin.succ (σ₀ t))
          rw [← Fin.succAbove_zero, succAbove_removeAtPerm]
      have hTr : T_r = strictTensorFin (n + 1) ((X ∘ k'.succ.succAbove) ∘ σₖ) :=
        strictTensorFin_congr rfl fun t ↦ by
          change X (σ (r.succAbove t)) = X (k'.succ.succAbove (σₖ t))
          rw [succAbove_removeAtPerm]
      have hZ₀_ih : Z₀ = strictTensorFin n ((X ∘ Fin.succ ∘ k'.succAbove) ∘ removeAtPerm σ₀ k') :=
        strictTensorFin_congr rfl fun t ↦ by
          change X (σ (i.succAbove (j.succAbove t))) =
            X (Fin.succ (k'.succAbove (removeAtPerm σ₀ k' t)))
          rw [succAbove_removeAtPerm, ← hj_eq, ← Fin.succAbove_zero, succAbove_removeAtPerm]
      have hZ₀_r : strictTensorFin n ((X ∘ σ) ∘ r.succAbove ∘ i'.succAbove) = Z₀ :=
        strictTensorFin_congr rfl fun t ↦ congrArg (X ∘ σ) (succAbove_comm_ne hir t).symm
      have hKtail : strictTensorFin (n + 1) (X ∘ k'.succ.succAbove) = A ⊗ Z₁ := by
        rw [strictTensorFin_succ]
        exact congrArg₂ (· ⊗ ·) (congrArg X (Fin.succ_succAbove_zero k'))
          (strictTensorFin_congr rfl fun t ↦ congrArg X (Fin.succ_succAbove_succ k' t))
      let e_i : T ⟶ A ⊗ T_i := homCast rfl (congrArg (· ⊗ T_i) h0) (extractIso (X ∘ σ) i).hom
      let e_j : T_i ⟶ B ⊗ Z₀ := homCast rfl (congrArg (· ⊗ Z₀) hB_ij)
        (extractIso ((X ∘ σ) ∘ i.succAbove) j).hom
      let e_r : T ⟶ B ⊗ T_r := homCast rfl (congrArg (· ⊗ T_r) hkr) (extractIso (X ∘ σ) r).hom
      let e_i' : T_r ⟶ A ⊗ Z₀ := homCast rfl (congrArg₂ (· ⊗ ·) hA_ri hZ₀_r)
        (extractIso ((X ∘ σ) ∘ r.succAbove) i').hom
      let p₀ : T_i ⟶ U := homCast hTi.symm rfl (permIso (X ∘ Fin.succ) σ₀).hom
      let e_k' : U ⟶ B ⊗ Z₁ := (extractIso (X ∘ Fin.succ) k').hom
      let p_τ : Z₀ ⟶ Z₁ := homCast hZ₀_ih.symm rfl
        (permIso (X ∘ Fin.succ ∘ k'.succAbove) (removeAtPerm σ₀ k')).hom
      let p_k : T_r ⟶ A ⊗ Z₁ := homCast hTr.symm hKtail
        (permIso (X ∘ k'.succ.succAbove) σₖ).hom
      have h_ih : p₀ ≫ e_k' = e_j ≫ (B ◁ p_τ) := by
        refine eq_of_heq ?_
        have hL : p₀ ≫ e_k' ≍ (permIso (X ∘ Fin.succ) σ₀).hom ≫ e_k' :=
          heq_comp_of_heq hTi rfl rfl (homCast_heq _ _ _) HEq.rfl
        have hBσ : (X ∘ Fin.succ) (σ₀ (σ₀.symm k')) = B := by simp [B]
        have hR : e_j ≫ (B ◁ p_τ) ≍
            (extractIso ((X ∘ Fin.succ) ∘ σ₀) (σ₀.symm k')).hom ≫
              ((X ∘ Fin.succ) (σ₀ (σ₀.symm k')) ◁
                (eqToHom (strictTensorFin_congr rfl fun t ↦ by
                    change X (Fin.succ (σ₀ ((σ₀.symm k').succAbove t))) =
                      X (Fin.succ (k'.succAbove (removeAtPerm σ₀ k' t)))
                    rw [succAbove_removeAtPerm]) ≫
                  (permIso (X ∘ Fin.succ ∘ k'.succAbove) (removeAtPerm σ₀ k')).hom)) := by
          refine heq_comp_of_heq hTi
            (congrArg₂ (· ⊗ ·) hBσ.symm (strictTensorFin_congr rfl fun t ↦ by
              change X (σ (i.succAbove (j.succAbove t))) =
                X (Fin.succ (σ₀ ((σ₀.symm k').succAbove t)))
              rw [← hj_eq, ← Fin.succAbove_zero, succAbove_removeAtPerm]))
            (congrArg (· ⊗ Z₁) hBσ.symm)
            ((homCast_heq _ _ _).trans (extractIso_congr_heq (fun t ↦ by
              change X (σ (i.succAbove t)) = X (Fin.succ (σ₀ t))
              rw [← Fin.succAbove_zero, succAbove_removeAtPerm]) hj_eq))
            (heq_whiskerLeft_of_heq hBσ.symm (strictTensorFin_congr rfl fun t ↦ by
              change X (σ (i.succAbove (j.succAbove t))) =
                X (Fin.succ (σ₀ ((σ₀.symm k').succAbove t)))
              rw [← hj_eq, ← Fin.succAbove_zero, succAbove_removeAtPerm]) rfl
              ((homCast_heq _ _ _).trans (heq_of_eqToHom_comp _ _).symm))
        exact hL.trans ((ih (X ∘ Fin.succ) σ₀ k').trans hR.symm)
      have h_swap : e_i ≫ (A ◁ e_j) ≫ swapHead A B Z₀ = e_r ≫ (B ◁ e_i') := by
        refine eq_of_heq ?_
        have hL : e_i ≫ (A ◁ e_j) ≫ swapHead A B Z₀ ≍
            (extractIso (X ∘ σ) i).hom ≫
              (X (σ i) ◁ (extractIso ((X ∘ σ) ∘ i.succAbove) j).hom) ≫
              swapHead (X (σ i)) (X (σ (i.succAbove j))) Z₀ :=
          heq_comp_of_heq rfl (congrArg (· ⊗ T_i) h0.symm)
            (congrArg₂ (· ⊗ ·) hB_ij.symm (congrArg (· ⊗ Z₀) h0.symm))
            (homCast_heq _ _ _)
            (heq_comp_of_heq (congrArg (· ⊗ T_i) h0.symm)
              (congrArg₂ (· ⊗ ·) h0.symm (congrArg (· ⊗ Z₀) hB_ij.symm))
              (congrArg₂ (· ⊗ ·) hB_ij.symm (congrArg (· ⊗ Z₀) h0.symm))
              (heq_whiskerLeft_of_heq h0.symm rfl (congrArg (· ⊗ Z₀) hB_ij.symm)
                (homCast_heq _ _ _))
              (swapHead_heq h0.symm hB_ij.symm rfl))
        have hR : e_r ≫ (B ◁ e_i') ≍
            (extractIso (X ∘ σ) r).hom ≫
              (X (σ r) ◁ (extractIso ((X ∘ σ) ∘ r.succAbove) i').hom) :=
          heq_comp_of_heq rfl (congrArg (· ⊗ T_r) hkr.symm)
            (congrArg₂ (· ⊗ ·) hkr.symm (congrArg₂ (· ⊗ ·) hA_ri.symm hZ₀_r.symm))
            (homCast_heq _ _ _)
            (heq_whiskerLeft_of_heq hkr.symm rfl
              (congrArg₂ (· ⊗ ·) hA_ri.symm hZ₀_r.symm) (homCast_heq _ _ _))
        exact hL.trans ((extractIso_swap_general_heq (X ∘ σ) i r hir).trans hR.symm)
      have h_pk : p_k = e_i' ≫ (A ◁ p_τ) := by
        refine eq_of_heq ((homCast_heq _ _ _).trans
          ((permIso_succ_heq (X ∘ k'.succ.succAbove) σₖ).trans ?_))
        have h1 : (extractIso ((X ∘ k'.succ.succAbove) ∘ σₖ) (σₖ.symm 0)).hom ≍ e_i' :=
          (extractIso_congr_heq (fun t ↦ by
            change X (k'.succ.succAbove (σₖ t)) = X (σ (r.succAbove t))
            rw [succAbove_removeAtPerm]) hi'_eq.symm).trans (homCast_heq _ _ _).symm
        have heq_k : strictTensorFin n (((X ∘ k'.succ.succAbove) ∘ σₖ) ∘ (σₖ.symm 0).succAbove) =
            strictTensorFin n (((X ∘ k'.succ.succAbove) ∘ Fin.succ) ∘ removeAtPerm σₖ 0) :=
          strictTensorFin_congr rfl fun t ↦ congrArg (X ∘ k'.succ.succAbove) (by
            change σₖ ((σₖ.symm 0).succAbove t) = Fin.succ (removeAtPerm σₖ 0 t)
            rw [← Fin.succAbove_zero, succAbove_removeAtPerm])
        have h0k : ((X ∘ k'.succ.succAbove) ∘ σₖ) (σₖ.symm 0) = A := by
          change X (k'.succ.succAbove (σₖ (σₖ.symm 0))) = X 0
          rw [Equiv.apply_symm_apply, Fin.succ_succAbove_zero]
        have hZ₀_k : strictTensorFin n (((X ∘ k'.succ.succAbove) ∘ σₖ) ∘ (σₖ.symm 0).succAbove) =
            Z₀ :=
          strictTensorFin_congr rfl fun t ↦ by
            change X (k'.succ.succAbove (σₖ ((σₖ.symm 0).succAbove t))) =
              X (σ (i.succAbove (j.succAbove t)))
            rw [← hi'_eq, succAbove_removeAtPerm, succAbove_comm_ne hir t]
        have hZ₁_k : strictTensorFin n ((X ∘ k'.succ.succAbove) ∘ Fin.succ) = Z₁ :=
          strictTensorFin_congr rfl fun t ↦ congrArg X (Fin.succ_succAbove_succ k' t)
        have h2 : (((X ∘ k'.succ.succAbove) ∘ σₖ) (σₖ.symm 0) ◁
            (eqToHom heq_k ≫
              (permIso ((X ∘ k'.succ.succAbove) ∘ Fin.succ) (removeAtPerm σₖ 0)).hom)) ≍
            (A ◁ p_τ) := by
          have hfun : (X ∘ k'.succ.succAbove) ∘ Fin.succ = X ∘ Fin.succ ∘ k'.succAbove :=
            funext fun t ↦ congrArg X (Fin.succ_succAbove_succ k' t)
          refine heq_whiskerLeft_of_heq h0k hZ₀_k hZ₁_k
            ((heq_of_eqToHom_comp heq_k _).trans ((by
              rw [hfun, ← hcomm] :
                (permIso ((X ∘ k'.succ.succAbove) ∘ Fin.succ) (removeAtPerm σₖ 0)).hom ≍
                (permIso (X ∘ Fin.succ ∘ k'.succAbove) (removeAtPerm σ₀ k')).hom).trans
              (homCast_heq _ _ _).symm))
        exact heq_comp_of_heq hTr.symm (congrArg₂ (· ⊗ ·) h0k hZ₀_k) (congrArg₂ (· ⊗ ·) h0k hZ₁_k)
          h1 h2
      have hLHS : (permIso X σ).hom ≫ (extractIso X k'.succ).hom ≍
          (e_i ≫ (A ◁ p₀)) ≫ ((A ◁ e_k') ≫ swapHead A B Z₁) :=
        heq_comp_of_heq rfl rfl (congrArg (B ⊗ ·) hKtail)
          ((permIso_succ_heq X σ).trans (heq_comp_of_heq rfl (congrArg (· ⊗ T_i) h0)
            (congrArg (· ⊗ U) h0) (homCast_heq _ _ _).symm
            (heq_whiskerLeft_of_heq h0 rfl rfl
              ((heq_of_eqToHom_comp _ _).trans (homCast_heq _ _ _).symm))))
          (extractIso_succ_swapHead_heq X k')
      have hRHS : (extractIso (X ∘ σ) r).hom ≫
            (X (σ r) ◁ (eqToHom hTr ≫ (permIso (X ∘ k'.succ.succAbove) σₖ).hom)) ≍
          e_r ≫ (B ◁ p_k) :=
        heq_comp_of_heq rfl (congrArg (· ⊗ T_r) hkr) (congrArg₂ (· ⊗ ·) hkr hKtail)
          (homCast_heq _ _ _).symm
          (heq_whiskerLeft_of_heq hkr rfl hKtail
            ((heq_of_eqToHom_comp hTr _).trans (homCast_heq _ _ _).symm))
      exact hLHS.trans ((heq_of_eq (perm_extract_step e_i e_j e_r e_i' p₀ e_k' p_τ p_k
        h_ih h_swap h_pk)).trans hRHS.symm)

theorem permIso_mul {n : ℕ} (X : Fin n → C) (τ σ : Equiv.Perm (Fin n)) :
    (permIso (X ∘ τ) σ).hom ≫ (permIso X τ).hom = (permIso X (τ * σ)).hom := by
  induction n with
  | zero => simp [permIso]
  | succ n ih =>
    refine eq_of_heq ?_
    let σ' := removeAtPerm σ (τ.symm 0)
    let τ' := removeAtPerm τ 0
    have h0 : X (τ (τ.symm 0)) = X 0 := by simp
    have h0σ : X (τ (σ (σ.symm (τ.symm 0)))) = X (τ (τ.symm 0)) := by simp
    have hL1 : (permIso (X ∘ τ) σ).hom ≫ (permIso X τ).hom ≍
        (permIso (X ∘ τ) σ).hom ≫
          ((extractIso (X ∘ τ) (τ.symm 0)).hom ≫
            (X (τ (τ.symm 0)) ◁ (eqToHom (strictTensorFin_congr rfl fun t ↦ by
                change X (τ ((τ.symm 0).succAbove t)) = X (Fin.succ (τ' t))
                rw [← Fin.succAbove_zero, succAbove_removeAtPerm]) ≫
              (permIso (X ∘ Fin.succ) τ').hom))) :=
      heq_comp_of_heq rfl rfl (congrArg (· ⊗ _) h0.symm) HEq.rfl (permIso_succ_heq X τ)
    rw [← Category.assoc] at hL1
    have hstep := permIso_comp_extractIso_heq (X ∘ τ) σ (τ.symm 0)
    have htail1 : strictTensorFin n ((X ∘ (τ * σ)) ∘ ((τ * σ).symm 0).succAbove) =
        strictTensorFin n (((X ∘ τ) ∘ (τ.symm 0).succAbove) ∘ σ') :=
      strictTensorFin_congr rfl fun t ↦ by
        change X (τ (σ ((σ.symm (τ.symm 0)).succAbove t))) = X (τ ((τ.symm 0).succAbove (σ' t)))
        rw [succAbove_removeAtPerm]
    have htail2 : strictTensorFin n ((X ∘ τ) ∘ (τ.symm 0).succAbove) =
        strictTensorFin n ((X ∘ Fin.succ) ∘ τ') :=
      strictTensorFin_congr rfl fun t ↦ by
        change X (τ ((τ.symm 0).succAbove t)) = X (Fin.succ (τ' t))
        rw [← Fin.succAbove_zero, succAbove_removeAtPerm]
    have htail3 : strictTensorFin n (((X ∘ τ) ∘ (τ.symm 0).succAbove) ∘ σ') =
        strictTensorFin n (((X ∘ Fin.succ) ∘ τ') ∘ σ') :=
      strictTensorFin_congr rfl fun t ↦ by
        change X (τ ((τ.symm 0).succAbove (σ' t))) = X (Fin.succ (τ' (σ' t)))
        rw [← Fin.succAbove_zero, succAbove_removeAtPerm τ 0 (σ' t)]
    have hL2 : ((permIso (X ∘ τ) σ).hom ≫ (extractIso (X ∘ τ) (τ.symm 0)).hom) ≫
          (X (τ (τ.symm 0)) ◁ (eqToHom htail2 ≫ (permIso (X ∘ Fin.succ) τ').hom)) ≍
        (extractIso (X ∘ (τ * σ)) ((τ * σ).symm 0)).hom ≫
          ((X ∘ (τ * σ)) ((τ * σ).symm 0) ◁ (eqToHom (htail1.trans htail3) ≫
            (permIso ((X ∘ Fin.succ) ∘ τ') σ').hom ≫ (permIso (X ∘ Fin.succ) τ').hom)) := by
      refine (heq_comp_of_heq rfl (congrArg (· ⊗ _) h0σ.symm)
        (congrArg (· ⊗ _) h0σ.symm) hstep
        (heq_whiskerLeft_of_heq h0σ.symm rfl rfl HEq.rfl)).trans ?_
      rw [Category.assoc]
      refine heq_comp_of_heq (strictTensorFin_congr rfl fun t ↦ rfl)
        (congrArg₂ (· ⊗ ·) rfl (strictTensorFin_congr rfl fun t ↦ rfl)) rfl
        (extractIso_congr_heq (fun t ↦ rfl) rfl) ?_
      change (X (τ (σ (σ.symm (τ.symm 0)))) ◁ _) ≫ (X (τ (σ (σ.symm (τ.symm 0)))) ◁ _) ≍ _
      rw [← MonoidalCategory.whiskerLeft_comp]
      refine heq_whiskerLeft_of_heq rfl (strictTensorFin_congr rfl fun t ↦ rfl) rfl ?_
      have hp : (permIso ((X ∘ τ) ∘ (τ.symm 0).succAbove) σ').hom ≍
          (permIso ((X ∘ Fin.succ) ∘ τ') σ').hom := by
        have hfun : (X ∘ τ) ∘ (τ.symm 0).succAbove = (X ∘ Fin.succ) ∘ τ' := funext fun t ↦ by
          change X (τ ((τ.symm 0).succAbove t)) = X (Fin.succ (τ' t))
          rw [← Fin.succAbove_zero, succAbove_removeAtPerm]
        rw [hfun]
      have htail1' : strictTensorFin n (((X ∘ τ) ∘ σ) ∘ (σ.symm (τ.symm 0)).succAbove) =
          strictTensorFin n (((X ∘ τ) ∘ (τ.symm 0).succAbove) ∘ σ') :=
        strictTensorFin_congr rfl fun t ↦ by
          change X (τ (σ ((σ.symm (τ.symm 0)).succAbove t))) = X (τ ((τ.symm 0).succAbove (σ' t)))
          rw [succAbove_removeAtPerm]
      exact (heq_comp_of_heq (strictTensorFin_congr rfl fun t ↦ rfl) htail2 rfl
        ((heq_of_eqToHom_comp htail1' _).trans
          (hp.trans (heq_of_eqToHom_comp (htail1.trans htail3) _).symm))
        (heq_of_eqToHom_comp htail2 _)).trans (heq_of_eq (Category.assoc _ _ _))
    have hR : (extractIso (X ∘ (τ * σ)) ((τ * σ).symm 0)).hom ≫
          ((X ∘ (τ * σ)) ((τ * σ).symm 0) ◁ (eqToHom (htail1.trans htail3) ≫
            (permIso ((X ∘ Fin.succ) ∘ τ') σ').hom ≫ (permIso (X ∘ Fin.succ) τ').hom)) ≍
        (permIso X (τ * σ)).hom := by
      rw [ih (X ∘ Fin.succ) τ' σ']
      have hperm : (permIso (X ∘ Fin.succ) (τ' * σ')).hom ≍
          (permIso (X ∘ Fin.succ) (removeAtPerm (τ * σ) 0)).hom := by
        rw [removeAtPerm_mul]
      refine (heq_comp_of_heq rfl rfl rfl HEq.rfl
        (heq_whiskerLeft_of_heq rfl rfl rfl
          ((heq_of_eqToHom_comp _ _).trans
            (hperm.trans (heq_of_eqToHom_comp _ _).symm)))).trans
        (permIso_succ_heq X (τ * σ)).symm
    exact hL1.trans (hL2.trans hR)

/-- Canonical symmetry isomorphism `strictTensorFin n (Y ∘ e) ≅ strictTensorFin m Y` for any
equivalence `e : Fin n ≃ Fin m`. -/
noncomputable def equivIso {n m : ℕ} (Y : Fin m → C) (e : Fin n ≃ Fin m) :
    strictTensorFin n (Y ∘ e) ≅ strictTensorFin m Y :=
  have h : n = m := by simpa using Fintype.card_congr e
  eqToIso (strictTensorFin_congr h fun i ↦ by
    change Y (e i) = Y (e ((finCongr h).symm (Fin.cast h i)))
    simp) ≪≫
  permIso Y ((finCongr h).symm.trans e)

theorem equivIso_hom_heq {n m : ℕ} (Y : Fin m → C) (e : Fin n ≃ Fin m) (h : n = m) :
    (equivIso Y e).hom ≍ (permIso Y ((finCongr h).symm.trans e)).hom := by
  simp only [equivIso, Iso.trans_hom, eqToIso.hom]
  exact heq_of_eqToHom_comp _ _

@[simp] theorem equivIso_refl {n : ℕ} (Y : Fin n → C) :
    equivIso Y (Equiv.refl (Fin n)) = Iso.refl (strictTensorFin n Y) := by
  apply Iso.ext
  refine eq_of_heq ((equivIso_hom_heq Y (Equiv.refl (Fin n)) rfl).trans ?_)
  have h1 : (finCongr (rfl : n = n)).symm.trans (Equiv.refl (Fin n)) =
      (1 : Equiv.Perm (Fin n)) := by ext i; rfl
  rw [h1, permIso_one]

theorem equivIso_natural {n m : ℕ} {X Y : Fin m → C} (φ : ∀ j, X j ⟶ Y j) (e : Fin n ≃ Fin m) :
    strictTensorFinMap (fun i ↦ φ (e i)) ≫ (equivIso Y e).hom =
      (equivIso X e).hom ≫ strictTensorFinMap φ := by
  have h : n = m := by simpa using Fintype.card_congr e
  subst h
  have he : (finCongr (rfl : n = n)).symm.trans e = e := by ext i; rfl
  refine eq_of_heq ?_
  have hL : strictTensorFinMap (fun i ↦ φ (e i)) ≫ (equivIso Y e).hom ≍
      strictTensorFinMap (fun i ↦ φ (e i)) ≫ (permIso Y e).hom :=
    heq_comp_of_heq rfl rfl rfl HEq.rfl ((equivIso_hom_heq Y e rfl).trans (by rw [he]))
  have hR : (equivIso X e).hom ≫ strictTensorFinMap φ ≍
      (permIso X e).hom ≫ strictTensorFinMap φ :=
    heq_comp_of_heq rfl rfl rfl ((equivIso_hom_heq X e rfl).trans (by rw [he])) HEq.rfl
  exact hL.trans ((heq_of_eq (permIso_natural φ e)).trans hR.symm)

theorem equivIso_trans {n m k : ℕ} (Z : Fin k → C) (e₁ : Fin n ≃ Fin m) (e₂ : Fin m ≃ Fin k) :
    (equivIso (Z ∘ e₂) e₁).hom ≫ (equivIso Z e₂).hom = (equivIso Z (e₁.trans e₂)).hom := by
  have h₁ : n = m := by simpa using Fintype.card_congr e₁
  have h₂ : m = k := by simpa using Fintype.card_congr e₂
  subst h₁ h₂
  have he₁ : (finCongr (rfl : n = n)).symm.trans e₁ = e₁ := by ext i; rfl
  have he₂ : (finCongr (rfl : n = n)).symm.trans e₂ = e₂ := by ext i; rfl
  have he₁₂ : (finCongr (rfl : n = n)).symm.trans (e₁.trans e₂) = e₂ * e₁ := by ext i; rfl
  refine eq_of_heq ?_
  have hL : (equivIso (Z ∘ e₂) e₁).hom ≫ (equivIso Z e₂).hom ≍
      (permIso (Z ∘ e₂) e₁).hom ≫ (permIso Z e₂).hom :=
    heq_comp_of_heq rfl rfl rfl
      ((equivIso_hom_heq (Z ∘ e₂) e₁ rfl).trans (by rw [he₁]))
      ((equivIso_hom_heq Z e₂ rfl).trans (by rw [he₂]))
  have hR : (equivIso Z (e₁.trans e₂)).hom ≍ (permIso Z (e₂ * e₁)).hom :=
    (equivIso_hom_heq Z (e₁.trans e₂) rfl).trans (by rw [he₁₂])
  exact hL.trans ((heq_of_eq (permIso_mul Z e₂ e₁)).trans hR.symm)

end SymmetricAlgebra

end Papers.arxiv_2504_19389
