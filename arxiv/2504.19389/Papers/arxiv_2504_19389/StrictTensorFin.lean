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

public import Papers.arxiv_2504_19389.TwoAlgebras
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Iterated Strict Tensor Products `strictTensorFin`

Formalization of Section 3.4, Example 1601 (`directories.tex` lines 1601–1644) of Lynch and
Lohmayer (2025, `arXiv:2504.19389v2`): every symmetric, cocartesian, or cartesian strict monoidal
category carries a strict algebra structure for `finFamEqMonad`, `finFamFunEqMonad`, or
`finFamFunEqOpMonad`, respectively, together with the generic pullback `TwoAlgebra.ofMonadHom`
along a monad morphism into a strict monad on `Cat`. All results are proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
  CategoryTheory.SymmetricCategory Opposite

universe v u

/-! ### Part 1: Iterated Strict Tensor Product `strictTensorFin` -/

section StrictTensorFin

variable {C : Type u} [Category.{v} C]

theorem heq_comp_of_heq {a b c a' b' c' : C} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c} {g' : b' ⟶ c'}
    (hf : f ≍ f') (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst ha hb hc; cases hf; cases hg; rfl

theorem heq_of_eqToHom_comp {a b c : C} (h : a = b) (f : b ⟶ c) :
    eqToHom h ≫ f ≍ f := by subst h; simp

theorem heq_of_comp_eqToHom {a b c : C} (f : a ⟶ b) (h : b = c) :
    f ≫ eqToHom h ≍ f := by subst h; simp

/-- Transport a morphism `a ⟶ b` along endpoint equalities `a = a'` and `b = b'`. -/
abbrev homCast {a b a' b' : C} (ha : a = a') (hb : b = b') (f : a ⟶ b) : a' ⟶ b' :=
  eqToHom ha.symm ≫ f ≫ eqToHom hb

theorem homCast_heq {a b a' b' : C} (ha : a = a') (hb : b = b') (f : a ⟶ b) :
    homCast ha hb f ≍ f := by subst ha hb; simp [homCast]

theorem eq_of_heq_homCast {a b a' b' : C} {ha : a = a'} {hb : b = b'}
    {f : a ⟶ b} {g : a' ⟶ b'} (h : f ≍ g) : homCast ha hb f = g := by
  subst ha hb; simpa [homCast] using eq_of_heq h

theorem strict_functor_ext {D : Type*} [Category* D] {F G : D ⥤ C}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ {X Y} (f : X ⟶ Y), F.map f ≍ G.map f) : F = G :=
  CategoryTheory.Functor.ext hobj fun _ _ f ↦ eq_of_heq ((hmap f).trans
    ((heq_eqToHom_comp_iff _ _ _).mpr ((heq_comp_eqToHom_iff _ _ _).mpr HEq.rfl)))

variable [MonoidalCategory.{v} C]

/-- Right-associated iterated tensor product `X 0 ⊗ (X 1 ⊗ ... ⊗ (X (n - 1) ⊗ 𝟙_ C))`. -/
@[expose] def strictTensorFin : ∀ (n : ℕ), (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | n + 1, X => X 0 ⊗ strictTensorFin n (X ∘ Fin.succ)

@[simp] theorem strictTensorFin_zero (X : Fin 0 → C) : strictTensorFin 0 X = 𝟙_ C := rfl

@[simp] theorem strictTensorFin_succ {n : ℕ} (X : Fin (n + 1) → C) :
    strictTensorFin (n + 1) X = X 0 ⊗ strictTensorFin n (X ∘ Fin.succ) := rfl

/-- Functorial action of `strictTensorFin` on families of component morphisms. -/
@[expose] def strictTensorFinMap : ∀ {n : ℕ} {X Y : Fin n → C},
    (∀ i, X i ⟶ Y i) → (strictTensorFin n X ⟶ strictTensorFin n Y)
  | 0, _, _, _ => 𝟙 (𝟙_ C)
  | _ + 1, _, _, φ => φ 0 ⊗ₘ strictTensorFinMap (fun i ↦ φ i.succ)

@[simp] theorem strictTensorFinMap_zero {X Y : Fin 0 → C} (φ : ∀ i, X i ⟶ Y i) :
    strictTensorFinMap φ = 𝟙 (𝟙_ C) := rfl

@[simp] theorem strictTensorFinMap_succ {n : ℕ} {X Y : Fin (n + 1) → C} (φ : ∀ i, X i ⟶ Y i) :
    strictTensorFinMap φ = φ 0 ⊗ₘ strictTensorFinMap (fun i ↦ φ i.succ) := rfl

@[simp] theorem strictTensorFinMap_id {n : ℕ} (X : Fin n → C) :
    strictTensorFinMap (fun i ↦ 𝟙 (X i)) = 𝟙 (strictTensorFin n X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 𝟙 (X 0) ⊗ₘ strictTensorFinMap (fun i ↦ 𝟙 ((X ∘ Fin.succ) i)) =
      𝟙 (X 0 ⊗ strictTensorFin n (X ∘ Fin.succ))
    rw [ih, MonoidalCategory.id_tensorHom_id]

theorem strictTensorFinMap_comp {n : ℕ} {X Y Z : Fin n → C}
    (φ : ∀ i, X i ⟶ Y i) (ψ : ∀ i, Y i ⟶ Z i) :
    strictTensorFinMap (fun i ↦ φ i ≫ ψ i) = strictTensorFinMap φ ≫ strictTensorFinMap ψ := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

theorem strictTensorFin_congr {n m : ℕ} (h : n = m) {X : Fin n → C} {Y : Fin m → C}
    (hXY : ∀ i, X i = Y (Fin.cast h i)) : strictTensorFin n X = strictTensorFin m Y := by
  subst h; congr 1; funext i; exact hXY i

theorem strictTensorFinMap_eqToHom {n : ℕ} {X Y : Fin n → C} (h : ∀ i, X i = Y i) :
    strictTensorFinMap (fun i ↦ eqToHom (h i)) = eqToHom (strictTensorFin_congr rfl h) := by
  have hXY : X = Y := funext h
  subst hXY; simp

theorem heq_tensorHom_of_heq {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    {f : a₁ ⟶ b₁} {f' : a₂ ⟶ b₂} {g : c₁ ⟶ d₁} {g' : c₂ ⟶ d₂}
    (hf : f ≍ f') (hg : g ≍ g') : f ⊗ₘ g ≍ f' ⊗ₘ g' := by
  subst ha hb hc hd; cases hf; cases hg; rfl

theorem heq_whiskerLeft_of_heq {x x' a b a' b' : C}
    (hx : x = x') (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : f ≍ f') : x ◁ f ≍ x' ◁ f' := by
  subst hx ha hb; cases hf; rfl

theorem heq_whiskerRight_of_heq {a b a' b' x x' : C}
    (ha : a = a') (hb : b = b') (hx : x = x')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : f ≍ f') : f ▷ x ≍ f' ▷ x' := by
  subst ha hb hx; cases hf; rfl

theorem strictTensorFinMap_heq_congr {n m : ℕ} (h : n = m) {X X' : Fin n → C}
    {Y Y' : Fin m → C} (hX : ∀ i, X i = Y (Fin.cast h i)) (hX' : ∀ i, X' i = Y' (Fin.cast h i))
    (φ : ∀ i, X i ⟶ X' i) (ψ : ∀ j, Y j ⟶ Y' j) (hφ : ∀ i, φ i ≍ ψ (Fin.cast h i)) :
    strictTensorFinMap φ ≍ strictTensorFinMap ψ := by
  subst h
  have h1 : X = Y := funext hX; have h2 : X' = Y' := funext hX'; subst h1 h2
  have h3 : φ = ψ := funext fun i ↦ eq_of_heq (hφ i); subst h3; rfl

section Strict

variable [StrictMonoidalCategory C]

theorem strictTensorFin_one (X : Fin 1 → C) : strictTensorFin 1 X = X 0 :=
  StrictMonoidalCategory.tensor_right_unit (X 0)

theorem strictTensorFin_add (m n : ℕ) (X : Fin (m + n) → C) :
    strictTensorFin (m + n) X =
      strictTensorFin m (X ∘ Fin.castAdd n) ⊗ strictTensorFin n (X ∘ Fin.natAdd m) := by
  induction m with
  | zero =>
    rw [strictTensorFin_zero, StrictMonoidalCategory.tensor_left_unit]
    exact strictTensorFin_congr (Nat.zero_add n) fun i ↦ congrArg X (Fin.ext (by simp))
  | succ m ih =>
    have hc := strictTensorFin_congr (Nat.succ_add m n) (X := X)
      (Y := fun j ↦ X (Fin.cast (Nat.succ_add m n).symm j))
      (fun i ↦ congrArg X (Fin.ext (by simp)))
    rw [hc, strictTensorFin_succ, ih, ← StrictMonoidalCategory.tensor_assoc, strictTensorFin_succ]
    congr 1
    exact strictTensorFin_congr rfl fun j ↦ congrArg X (Fin.ext (by simp [Fin.natAdd]; omega))

theorem finSigmaFinEquiv_succ_castAdd {k : ℕ} (m : Fin (k + 1) → ℕ) (j : Fin (m 0)) :
    finSigmaFinEquiv.symm (Fin.cast (Fin.sum_univ_succ m).symm
      (Fin.castAdd (∑ i : Fin k, m i.succ) j)) = ⟨0, j⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  change (j : ℕ) = (finSigmaFinEquiv ⟨0, j⟩ : ℕ)
  rw [finSigmaFinEquiv_apply]; simp

theorem finSigmaFinEquiv_succ_natAdd {k : ℕ} (m : Fin (k + 1) → ℕ)
    (q : Fin (∑ i : Fin k, m i.succ)) :
    finSigmaFinEquiv.symm (Fin.cast (Fin.sum_univ_succ m).symm (Fin.natAdd (m 0) q)) =
      ⟨(finSigmaFinEquiv.symm q).1.succ, (finSigmaFinEquiv.symm q).2⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  set r := finSigmaFinEquiv.symm q
  have hq : (q : ℕ) = (finSigmaFinEquiv r : ℕ) :=
    congrArg Fin.val (Equiv.apply_symm_apply _ q).symm
  change m 0 + (q : ℕ) = (finSigmaFinEquiv ⟨r.1.succ, r.2⟩ : ℕ)
  rw [hq, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  change m 0 + ((∑ a : Fin r.1.1, m (Fin.castLE r.1.2.le a).succ) + r.2.1) =
    (∑ a : Fin (r.1.1 + 1), m (Fin.castLE r.1.succ.2.le a)) + r.2.1
  rw [Fin.sum_univ_succ, ← add_assoc]
  congr 2

theorem strictTensorFin_sigma (k : ℕ) (m : Fin k → ℕ) (X : (i : Fin k) → Fin (m i) → C) :
    strictTensorFin (∑ i, m i)
        (fun p ↦ X (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) =
      strictTensorFin k (fun i ↦ strictTensorFin (m i) (X i)) := by
  induction k with
  | zero =>
    have h0 : (∑ i : Fin 0, m i) = 0 := by simp
    exact strictTensorFin_congr h0 (fun i ↦ Fin.elim0 (Fin.cast h0 i))
  | succ k ih =>
    let F : Fin (∑ i : Fin (k + 1), m i) → C :=
      fun p ↦ X (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2
    have hcast : strictTensorFin (∑ i : Fin (k + 1), m i) F =
        strictTensorFin (m 0 + ∑ i : Fin k, m i.succ)
          (fun q ↦ F (Fin.cast (Fin.sum_univ_succ m).symm q)) :=
      strictTensorFin_congr (Fin.sum_univ_succ m) fun i ↦ congrArg F (Fin.ext (by simp))
    rw [hcast, strictTensorFin_add, strictTensorFin_succ]
    congr 1
    · refine strictTensorFin_congr rfl fun j ↦ ?_
      change X (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 = X 0 j
      rw [finSigmaFinEquiv_succ_castAdd]
    · have hih := ih (m ∘ Fin.succ) (fun i ↦ X i.succ)
      refine Eq.trans ?_ hih
      refine strictTensorFin_congr rfl fun q ↦ ?_
      change X (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 =
        X (finSigmaFinEquiv.symm q).1.succ (finSigmaFinEquiv.symm q).2
      rw [finSigmaFinEquiv_succ_natAdd]

theorem strict_whiskerLeft_unit_heq {X Y : C} (f : X ⟶ Y) : 𝟙_ C ◁ f ≍ f := by
  have h := MonoidalCategory.leftUnitor_naturality f
  rw [StrictMonoidalCategory.leftUnitor_hom_eqToHom,
    StrictMonoidalCategory.leftUnitor_hom_eqToHom] at h
  exact (heq_of_comp_eqToHom _ _).symm.trans ((heq_of_eq h).trans (heq_of_eqToHom_comp _ _))

theorem strict_whiskerRight_unit_heq {X Y : C} (f : X ⟶ Y) : f ▷ 𝟙_ C ≍ f := by
  have h := MonoidalCategory.rightUnitor_naturality f
  rw [StrictMonoidalCategory.rightUnitor_hom_eqToHom,
    StrictMonoidalCategory.rightUnitor_hom_eqToHom] at h
  exact (heq_of_comp_eqToHom _ _).symm.trans ((heq_of_eq h).trans (heq_of_eqToHom_comp _ _))

theorem strict_tensorHom_assoc_heq {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Z₁ ⟶ Z₂) :
    (f ⊗ₘ g) ⊗ₘ h ≍ f ⊗ₘ (g ⊗ₘ h) := by
  have hn := MonoidalCategory.associator_naturality f g h
  rw [StrictMonoidalCategory.associator_hom_eqToHom,
    StrictMonoidalCategory.associator_hom_eqToHom] at hn
  exact (heq_of_comp_eqToHom _ _).symm.trans ((heq_of_eq hn).trans (heq_of_eqToHom_comp _ _))

private lemma strict_whiskerLeft_tensor_heq (A B : C) {X Y : C} (f : X ⟶ Y) :
    (A ⊗ B) ◁ f ≍ A ◁ (B ◁ f) := by
  simpa [MonoidalCategory.tensorHom_def] using strict_tensorHom_assoc_heq (𝟙 A) (𝟙 B) f

private lemma strict_whiskerRight_tensor_heq {X Y : C} (f : X ⟶ Y) (A B : C) :
    f ▷ (A ⊗ B) ≍ (f ▷ A) ▷ B := by
  simpa [MonoidalCategory.tensorHom_def] using (strict_tensorHom_assoc_heq f (𝟙 A) (𝟙 B)).symm

private lemma strict_whisker_assoc_heq (A : C) {X Y : C} (f : X ⟶ Y) (B : C) :
    (A ◁ f) ▷ B ≍ A ◁ (f ▷ B) := by
  simpa [MonoidalCategory.tensorHom_def] using strict_tensorHom_assoc_heq (𝟙 A) f (𝟙 B)

omit [MonoidalCategory C] [StrictMonoidalCategory C] in
private lemma dep_fn_heq_of_eq {α : Type*} {P Q : α → C} {f : ∀ a, P a ⟶ Q a}
    {a b : α} (h : a = b) : f a ≍ f b := by
  subst h; rfl

theorem strictTensorFinMap_add_heq {m n : ℕ} {X Y : Fin (m + n) → C} (φ : ∀ i, X i ⟶ Y i) :
    strictTensorFinMap φ ≍
      strictTensorFinMap (fun i ↦ φ (Fin.castAdd n i)) ⊗ₘ
        strictTensorFinMap (fun j ↦ φ (Fin.natAdd m j)) := by
  induction m with
  | zero =>
    refine (strictTensorFinMap_heq_congr (Nat.zero_add n)
      (fun _ ↦ congrArg X (Fin.ext (by simp))) (fun _ ↦ congrArg Y (Fin.ext (by simp)))
      φ (fun j ↦ φ (Fin.natAdd 0 j))
      (fun i ↦ dep_fn_heq_of_eq (Fin.ext (by simp)))).trans ?_
    simpa [MonoidalCategory.id_tensorHom] using
      (strict_whiskerLeft_unit_heq (strictTensorFinMap (fun j ↦ φ (Fin.natAdd 0 j)))).symm
  | succ m ih =>
    let X' : Fin (m + n + 1) → C := fun t ↦ X (Fin.cast (Nat.succ_add m n).symm t)
    let Y' : Fin (m + n + 1) → C := fun t ↦ Y (Fin.cast (Nat.succ_add m n).symm t)
    let φ' : ∀ t, X' t ⟶ Y' t := fun t ↦ φ (Fin.cast (Nat.succ_add m n).symm t)
    have h0 : strictTensorFinMap φ ≍ strictTensorFinMap φ' :=
      strictTensorFinMap_heq_congr (Nat.succ_add m n)
        (fun i ↦ congrArg X (Fin.ext (by simp))) (fun i ↦ congrArg Y (Fin.ext (by simp)))
        φ φ' (fun i ↦ dep_fn_heq_of_eq (Fin.ext (by simp)))
    have hcast_succ : ∀ i : Fin m,
        Fin.cast (Nat.succ_add m n).symm (Fin.castAdd n i).succ = Fin.castAdd n i.succ :=
      fun i ↦ Fin.ext (by simp)
    have hnat_succ : ∀ j : Fin n,
        Fin.cast (Nat.succ_add m n).symm (Fin.natAdd m j).succ = Fin.natAdd (m + 1) j :=
      fun j ↦ Fin.ext (by simp [Fin.natAdd]; omega)
    have hX1 : strictTensorFin m ((X' ∘ Fin.succ) ∘ Fin.castAdd n) =
        strictTensorFin m (fun i : Fin m ↦ X (Fin.castAdd n i.succ)) :=
      strictTensorFin_congr rfl fun i ↦ congrArg X (hcast_succ i)
    have hY1 : strictTensorFin m ((Y' ∘ Fin.succ) ∘ Fin.castAdd n) =
        strictTensorFin m (fun i : Fin m ↦ Y (Fin.castAdd n i.succ)) :=
      strictTensorFin_congr rfl fun i ↦ congrArg Y (hcast_succ i)
    have hX2 : strictTensorFin n ((X' ∘ Fin.succ) ∘ Fin.natAdd m) =
        strictTensorFin n (fun j : Fin n ↦ X (Fin.natAdd (m + 1) j)) :=
      strictTensorFin_congr rfl fun j ↦ congrArg X (hnat_succ j)
    have hY2 : strictTensorFin n ((Y' ∘ Fin.succ) ∘ Fin.natAdd m) =
        strictTensorFin n (fun j : Fin n ↦ Y (Fin.natAdd (m + 1) j)) :=
      strictTensorFin_congr rfl fun j ↦ congrArg Y (hnat_succ j)
    have h1 : strictTensorFinMap φ' ≍
        φ 0 ⊗ₘ (strictTensorFinMap (fun i : Fin m ↦ φ (Fin.castAdd n i.succ)) ⊗ₘ
          strictTensorFinMap (fun j : Fin n ↦ φ (Fin.natAdd (m + 1) j))) := by
      rw [strictTensorFinMap_succ]
      have htail : strictTensorFinMap (fun t ↦ φ' t.succ) ≍
          strictTensorFinMap (fun i : Fin m ↦ φ (Fin.castAdd n i.succ)) ⊗ₘ
            strictTensorFinMap (fun j : Fin n ↦ φ (Fin.natAdd (m + 1) j)) :=
        (ih (fun t ↦ φ' t.succ)).trans (heq_tensorHom_of_heq hX1 hY1 hX2 hY2
          (strictTensorFinMap_heq_congr (n := m) rfl
            (fun i ↦ congrArg X (hcast_succ i)) (fun i ↦ congrArg Y (hcast_succ i))
            (fun i ↦ φ' (Fin.castAdd n i).succ) (fun i ↦ φ (Fin.castAdd n i.succ))
            (fun i ↦ dep_fn_heq_of_eq (hcast_succ i)))
          (strictTensorFinMap_heq_congr (n := n) rfl
            (fun j ↦ congrArg X (hnat_succ j)) (fun j ↦ congrArg Y (hnat_succ j))
            (fun j ↦ φ' (Fin.natAdd m j).succ) (fun j ↦ φ (Fin.natAdd (m + 1) j))
            (fun j ↦ dep_fn_heq_of_eq (hnat_succ j))))
      exact heq_tensorHom_of_heq
        (congrArg X (Fin.ext (by simp))) (congrArg Y (Fin.ext (by simp)))
        ((strictTensorFin_add m n (X' ∘ Fin.succ)).trans (congrArg₂ (· ⊗ ·) hX1 hX2))
        ((strictTensorFin_add m n (Y' ∘ Fin.succ)).trans (congrArg₂ (· ⊗ ·) hY1 hY2))
        (dep_fn_heq_of_eq (f := φ) (Fin.ext (by simp)))
        htail
    exact h0.trans (h1.trans (strict_tensorHom_assoc_heq _ _ _).symm)

theorem strictTensorFinMap_sigma_heq {k : ℕ} (m : Fin k → ℕ)
    {X Y : (i : Fin k) → Fin (m i) → C} (φ : ∀ i j, X i j ⟶ Y i j) :
    strictTensorFinMap (fun p : Fin (∑ i, m i) ↦
        φ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) ≍
      strictTensorFinMap (fun i ↦ strictTensorFinMap (φ i)) := by
  induction k with
  | zero =>
    have h0 : (∑ i : Fin 0, m i) = 0 := by simp
    exact strictTensorFinMap_heq_congr h0
      (fun i ↦ Fin.elim0 (Fin.cast h0 i)) (fun i ↦ Fin.elim0 (Fin.cast h0 i))
      _ _ (fun i ↦ Fin.elim0 (Fin.cast h0 i))
  | succ k ih =>
    let F : Fin (∑ i : Fin (k + 1), m i) → C :=
      fun p ↦ X (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2
    let G : Fin (∑ i : Fin (k + 1), m i) → C :=
      fun p ↦ Y (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2
    let ψ : ∀ p, F p ⟶ G p := fun p ↦ φ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2
    let ψ' : ∀ q : Fin (m 0 + ∑ i : Fin k, m i.succ),
        F (Fin.cast (Fin.sum_univ_succ m).symm q) ⟶ G (Fin.cast (Fin.sum_univ_succ m).symm q) :=
      fun q ↦ ψ (Fin.cast (Fin.sum_univ_succ m).symm q)
    have hcast : strictTensorFinMap ψ ≍ strictTensorFinMap ψ' :=
      strictTensorFinMap_heq_congr (Fin.sum_univ_succ m)
        (fun i ↦ congrArg F (Fin.ext (by simp))) (fun i ↦ congrArg G (Fin.ext (by simp)))
        ψ ψ' (fun i ↦ dep_fn_heq_of_eq (Fin.ext (by simp)))
    have hadd := strictTensorFinMap_add_heq ψ'
    have hL : strictTensorFinMap (fun j ↦ ψ' (Fin.castAdd (∑ i : Fin k, m i.succ) j)) ≍
        strictTensorFinMap (φ 0) :=
      strictTensorFinMap_heq_congr rfl
        (fun j ↦ by
          change X (finSigmaFinEquiv.symm _).1 _ = X 0 j; rw [finSigmaFinEquiv_succ_castAdd])
        (fun j ↦ by
          change Y (finSigmaFinEquiv.symm _).1 _ = Y 0 j; rw [finSigmaFinEquiv_succ_castAdd])
        _ _ (fun j ↦ by
          change φ (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 ≍ φ 0 j
          rw [finSigmaFinEquiv_succ_castAdd])
    have hR : strictTensorFinMap (fun q ↦ ψ' (Fin.natAdd (m 0) q)) ≍
        strictTensorFinMap (fun i : Fin k ↦ strictTensorFinMap (φ i.succ)) :=
      (strictTensorFinMap_heq_congr rfl
        (fun q ↦ by
          change X (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 =
            X (finSigmaFinEquiv.symm q).1.succ (finSigmaFinEquiv.symm q).2
          rw [finSigmaFinEquiv_succ_natAdd])
        (fun q ↦ by
          change Y (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 =
            Y (finSigmaFinEquiv.symm q).1.succ (finSigmaFinEquiv.symm q).2
          rw [finSigmaFinEquiv_succ_natAdd])
        _ _ (fun q ↦ by
          change φ (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 ≍
            φ (finSigmaFinEquiv.symm q).1.succ (finSigmaFinEquiv.symm q).2
          rw [finSigmaFinEquiv_succ_natAdd])).trans (ih (m ∘ Fin.succ) (fun i ↦ φ i.succ))
    refine hcast.trans (hadd.trans (heq_tensorHom_of_heq
      (strictTensorFin_congr rfl fun j ↦ by
        change X (finSigmaFinEquiv.symm _).1 _ = X 0 j; rw [finSigmaFinEquiv_succ_castAdd])
      (strictTensorFin_congr rfl fun j ↦ by
        change Y (finSigmaFinEquiv.symm _).1 _ = Y 0 j; rw [finSigmaFinEquiv_succ_castAdd])
      ((strictTensorFin_congr rfl fun q ↦ by
        change X (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 =
          X (finSigmaFinEquiv.symm q).1.succ (finSigmaFinEquiv.symm q).2
        rw [finSigmaFinEquiv_succ_natAdd]).trans
          (strictTensorFin_sigma k (m ∘ Fin.succ) (fun i ↦ X i.succ)))
      ((strictTensorFin_congr rfl fun q ↦ by
        change Y (finSigmaFinEquiv.symm _).1 (finSigmaFinEquiv.symm _).2 =
          Y (finSigmaFinEquiv.symm q).1.succ (finSigmaFinEquiv.symm q).2
        rw [finSigmaFinEquiv_succ_natAdd]).trans
          (strictTensorFin_sigma k (m ∘ Fin.succ) (fun i ↦ Y i.succ)))
      hL hR))

end Strict

end StrictTensorFin

end Papers.arxiv_2504_19389
