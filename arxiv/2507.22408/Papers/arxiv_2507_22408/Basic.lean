/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Chernov, "On the generators of
   coordinate algebras of affine ind-varieties", arXiv:2507.22408 (v3),
   https://arxiv.org/abs/2507.22408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22408.AffineVariety
public import Papers.arxiv_2507_22408.ProjectiveLimit

/-!
# Affine Ind-Varieties and Coordinate Algebras

This file formalizes affine ind-varieties, their coordinate algebras, and strictness from
`arXiv:2507.22408v3` (following Furter-Kraft):

- `AffineIndVariety K` (Definition 1): an ascending sequence $X_0 \hookrightarrow X_1
  \hookrightarrow \cdots$ of affine varieties connected by closed immersions, its underlying
  point set $X = \bigcup_{k \in \mathbb{N}} X_k$, morphisms (with identity and composition), and
  isomorphisms.
- `AffineIndVariety.CoordinateRing` and `AffineIndVariety.IsAffineIndAlgebra` (Definition 2): the
  inverse limit $\mathcal{O}(X) = \varprojlim_k \mathcal{O}(X_k)$ equipped with the inverse-limit
  topology, functorial pullback along morphisms and isomorphisms, and realization of continuous
  `K`-algebra homomorphisms and isomorphisms.
- `AffineIndVariety.IsStrict` (Definition 3): strict affine ind-varieties (not isomorphic to an
  affine algebraic variety), non-strictness of `ofAffineVariety V`, and equivalence with
  non-stabilization of the defining filtration.

## Main declarations

- `Papers.arxiv_2507_22408.AffineIndVariety`: affine ind-variety over `K`.
- `Papers.arxiv_2507_22408.AffineIndVariety.CoordinateRing`: coordinate algebra $\mathcal{O}(X)$
  with inverse-limit topology.
- `Papers.arxiv_2507_22408.AffineIndVariety.IsAffineIndAlgebra`: topological `K`-algebras
  isomorphic to the coordinate algebra of an affine ind-variety.
- `Papers.arxiv_2507_22408.AffineIndVariety.exists_hom_of_continuous_algHom`: realization of
  continuous `K`-algebra homomorphisms $\mathcal{O}(Y) \toₐ[K] \mathcal{O}(X)$.
- `Papers.arxiv_2507_22408.AffineIndVariety.exists_iso_of_continuous_algEquiv`: realization of
  continuous `K`-algebra isomorphisms $\mathcal{O}(Y) \simeqₐ[K] \mathcal{O}(X)$.
- `Papers.arxiv_2507_22408.AffineIndVariety.Iso.pullbackHomeomorph`: induced homeomorphism
  $\mathcal{O}(Y) \simeqₜ \mathcal{O}(X)$.
- `Papers.arxiv_2507_22408.AffineIndVariety.IsStrict`: strictness predicate for affine
  ind-varieties.
- `Papers.arxiv_2507_22408.AffineIndVariety.isStrict_iff_not_eventually_iso`: characterization
  of strictness by non-stabilization of the filtration.

## Source correspondence

- Definition 1 (`main.tex`, lines 121-128, citing
  Furter-Kraft Definition 1.1.1).
- Definition 2 (`main.tex`, lines 140-145, citing
  Furter-Kraft Definition 1.1.4 (3)).
- Definition 3 (`main.tex`, lines 149-151).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22408

open scoped Papers.arxiv_2507_22408

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

/-! ### Affine Ind-Varieties and Coordinate Algebras (Definitions 1, 2, 3) -/

/-- An affine ind-variety $X = \bigcup_{k \in \mathbb{N}} X_k$ over a field `K`: an ascending
sequence of affine varieties connected by closed immersions over `Spec ↧K`. -/
structure AffineIndVariety (K : Type u) [Field K] where
  /-- The `k`-th affine variety $X_k$ in the filtration. -/
  level : ℕ → AffineVariety K
  /-- The inclusion morphism $X_k \hookrightarrow X_{k+1}$ over `Spec ↧K`. -/
  step : ∀ k : ℕ, AffineVarietyHom (level k) (level (k + 1))
  /-- Each transition morphism is a closed immersion. -/
  [isClosedImmersion_step : ∀ k : ℕ, IsClosedImmersion (step k).toHom]

attribute [scoped instance] AffineIndVariety.isClosedImmersion_step

namespace AffineIndVariety

section

variable {K : Type u} [Field K]

/-- Iterated inclusion morphism $X_k \hookrightarrow X_m$ for `k ≤ m`. -/
def transition (X : AffineIndVariety K) :
    ∀ {k m : ℕ}, k ≤ m → AffineVarietyHom (X.level k) (X.level m)
  | _, 0, h => by
    obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero h
    exact AffineVarietyHom.id (X.level 0)
  | k, m + 1, h =>
    if hkm : k = m + 1 then
      hkm ▸ AffineVarietyHom.id (X.level (m + 1))
    else
      AffineVarietyHom.comp
        (transition X (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hkm))) (X.step m)

@[simp]
lemma transition_self (X : AffineIndVariety K) (k : ℕ) :
    X.transition (le_refl k) = AffineVarietyHom.id (X.level k) := by
  cases k <;> simp [transition]

lemma transition_succ_right (X : AffineIndVariety K) {k m : ℕ} (h : k ≤ m) :
    X.transition (Nat.le_succ_of_le h) = AffineVarietyHom.comp (X.transition h) (X.step m) := by
  have hne : k ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [transition, hne]

lemma transition_comp (X : AffineIndVariety K) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    AffineVarietyHom.comp (X.transition hkm) (X.transition hmn) =
      X.transition (le_trans hkm hmn) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
    simp
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [X.transition_succ_right hmn', X.transition_succ_right (le_trans hkm hmn'), ← ih hmn',
        AffineVarietyHom.comp_assoc]

instance isClosedImmersion_transition (X : AffineIndVariety K) {k m : ℕ} (h : k ≤ m) :
    IsClosedImmersion (X.transition h).toHom := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    rw [transition_self]
    exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [transition_self]
      exact inferInstanceAs (IsClosedImmersion (𝟙 _))
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [X.transition_succ_right hkm]
      have _ := ih hkm
      exact inferInstanceAs (IsClosedImmersion ((X.transition hkm).toHom ≫ (X.step m).toHom))

/-- Equivalence relation identifying points across levels of an affine ind-variety. -/
def indSetoid (X : AffineIndVariety K) : Setoid (Σ k : ℕ, (X.level k).carrier) where
  r a b := ∃ (N : ℕ) (ha : a.1 ≤ N) (hb : b.1 ≤ N),
    (X.transition ha).toHom a.2 = (X.transition hb).toHom b.2
  iseqv :=
    { refl := fun a ↦ ⟨a.1, le_refl _, le_refl _, rfl⟩
      symm := fun ⟨N, ha, hb, h⟩ ↦ ⟨N, hb, ha, h.symm⟩
      trans := fun {a b c} ⟨N₁, ha, hb₁, h₁⟩ ⟨N₂, hb₂, hc, h₂⟩ ↦ by
        refine ⟨max N₁ N₂, le_trans ha (le_max_left _ _), le_trans hc (le_max_right _ _), ?_⟩
        have hc₁ := congrArg (fun f ↦ f.toHom a.2) (X.transition_comp ha (le_max_left N₁ N₂))
        have hc₂ := congrArg (fun f ↦ f.toHom b.2) (X.transition_comp hb₁ (le_max_left N₁ N₂))
        have hc₃ := congrArg (fun f ↦ f.toHom b.2) (X.transition_comp hb₂ (le_max_right N₁ N₂))
        have hc₄ := congrArg (fun f ↦ f.toHom c.2) (X.transition_comp hc (le_max_right N₁ N₂))
        simp only [AffineVarietyHom.comp_toHom] at hc₁ hc₂ hc₃ hc₄
        exact hc₁.symm.trans (((congrArg (X.transition (le_max_left N₁ N₂)).toHom h₁).trans
          (hc₂.trans hc₃.symm)).trans
          ((congrArg (X.transition (le_max_right N₁ N₂)).toHom h₂).trans hc₄)) }

/-- The underlying point set $X = \bigcup_{k \in \mathbb{N}} X_k$ of an affine ind-variety. -/
abbrev Carrier (X : AffineIndVariety K) : Type u := Quotient (indSetoid X)

/-- Canonical inclusion of the `k`-th level $X_k \hookrightarrow X$. -/
def ι (X : AffineIndVariety K) (k : ℕ) (x : (X.level k).carrier) : X.Carrier :=
  Quotient.mk (indSetoid X) ⟨k, x⟩

lemma ι_injective (X : AffineIndVariety K) (k : ℕ) : Function.Injective (X.ι k) := by
  intro x y hxy
  obtain ⟨N, h₁, h₂, heq⟩ := Quotient.exact hxy
  exact (X.transition h₁).toHom.isClosedEmbedding.injective heq

lemma ι_step (X : AffineIndVariety K) (k : ℕ) (x : (X.level k).carrier) :
    X.ι (k + 1) ((X.step k).toHom x) = X.ι k x := by
  apply Quotient.sound
  refine ⟨k + 1, le_refl _, Nat.le_succ k, ?_⟩
  rw [X.transition_self, X.transition_succ_right (le_refl k), X.transition_self]
  simp

lemma ι_transition (X : AffineIndVariety K) {k m : ℕ} (h : k ≤ m) (x : (X.level k).carrier) :
    X.ι m ((X.transition h).toHom x) = X.ι k x := by
  apply Quotient.sound
  exact ⟨m, le_refl m, h, by simp [transition_self]⟩

/-- Every point of an affine ind-variety lies in the image of some level `X_k`. -/
lemma exists_level_eq_ι (X : AffineIndVariety K) (x : X.Carrier) :
    ∃ (k : ℕ) (p : (X.level k).carrier), X.ι k p = x :=
  Quotient.inductionOn x fun ⟨k, p⟩ ↦ ⟨k, p, rfl⟩

/-- A morphism $\varphi : X \to Y$ of affine ind-varieties: each $X_k$ maps into some
$Y_{l(k)}$ via a morphism of affine varieties compatibly with the filtrations. -/
structure Hom (X Y : AffineIndVariety K) where
  /-- Bounding index $l(k)$ for each level $k$. -/
  bound : ℕ → ℕ
  /-- Levelwise morphism $X_k \to Y_{l(k)}$. -/
  levelHom : ∀ k : ℕ, AffineVarietyHom (X.level k) (Y.level (bound k))
  /-- Compatibility with transition inclusions in some common stage $N$. -/
  comm_step : ∀ k : ℕ, ∃ (N : ℕ) (h₁ : bound k ≤ N) (h₂ : bound (k + 1) ≤ N),
    AffineVarietyHom.comp (levelHom k) (Y.transition h₁) =
      AffineVarietyHom.comp (X.step k) (AffineVarietyHom.comp (levelHom (k + 1)) (Y.transition h₂))

namespace Hom

/-- The underlying map $X \to Y$ induced by a morphism of affine ind-varieties. -/
def toFun {X Y : AffineIndVariety K} (f : Hom X Y) : X.Carrier → Y.Carrier :=
  Quotient.lift (fun a ↦ Y.ι (f.bound a.1) ((f.levelHom a.1).toHom a.2)) fun a b hab ↦ by
    have htr : ∀ {k m : ℕ} (h : k ≤ m) (x : (X.level k).carrier),
        Y.ι (f.bound m) ((f.levelHom m).toHom ((X.transition h).toHom x)) =
          Y.ι (f.bound k) ((f.levelHom k).toHom x) := by
      intro k m h x
      induction m with
      | zero =>
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
        simp only [transition_self, AffineVarietyHom.id_toHom]; rfl
      | succ m ih =>
        rcases eq_or_lt_of_le h with rfl | hlt
        · simp only [transition_self, AffineVarietyHom.id_toHom]; rfl
        · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
          obtain ⟨N, h₁, h₂, hcomm⟩ := f.comm_step m
          have hcomm_to := congrArg (fun h ↦ h.toHom ((X.transition hkm).toHom x)) hcomm
          simp only [AffineVarietyHom.comp_toHom, Scheme.Hom.comp_apply] at hcomm_to
          rw [X.transition_succ_right hkm]
          change Y.ι (f.bound (m + 1))
            ((f.levelHom (m + 1)).toHom ((X.step m).toHom ((X.transition hkm).toHom x))) = _
          rw [← Y.ι_transition h₂, ← hcomm_to, Y.ι_transition h₁, ih hkm]
    obtain ⟨N, ha, hb, heq⟩ := hab
    rw [← htr ha, ← htr hb, heq]

@[simp]
lemma toFun_ι {X Y : AffineIndVariety K} (f : Hom X Y) (k : ℕ) (x : (X.level k).carrier) :
    f.toFun (X.ι k x) = Y.ι (f.bound k) ((f.levelHom k).toHom x) := rfl

/-- Identity morphism on an affine ind-variety. -/
def id (X : AffineIndVariety K) : Hom X X where
  bound k := k
  levelHom k := AffineVarietyHom.id (X.level k)
  comm_step k := ⟨k + 1, Nat.le_succ k, le_refl _, by
    rw [X.transition_succ_right (le_refl k), X.transition_self]
    ext1; simp⟩

@[simp]
lemma toFun_id (X : AffineIndVariety K) (x : X.Carrier) : (id X).toFun x = x := by
  refine Quotient.inductionOn x fun ⟨k, p⟩ ↦ ?_
  change (id X).toFun (X.ι k p) = X.ι k p
  rw [toFun_ι]
  simp only [id, AffineVarietyHom.id_toHom]
  rfl

/-- Composition of morphisms of affine ind-varieties. -/
def comp {X Y Z : AffineIndVariety K} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  bound k := g.bound (f.bound k)
  levelHom k := AffineVarietyHom.comp (f.levelHom k) (g.levelHom (f.bound k))
  comm_step k := by
    have htr_comp : ∀ {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w),
        (Z.transition huv).toHom ≫ (Z.transition hvw).toHom =
          (Z.transition (le_trans huv hvw)).toHom :=
      fun huv hvw ↦ congrArg AffineVarietyHom.toHom (Z.transition_comp huv hvw)
    have htr : ∀ {a b : ℕ} (hab : a ≤ b), ∃ (M : ℕ) (ha : g.bound a ≤ M) (hb : g.bound b ≤ M),
        AffineVarietyHom.comp (g.levelHom a) (Z.transition ha) =
          AffineVarietyHom.comp (Y.transition hab)
            (AffineVarietyHom.comp (g.levelHom b) (Z.transition hb)) := by
      intro a b hab
      induction b with
      | zero =>
        obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
        exact ⟨g.bound 0, le_refl _, le_refl _, by
          rw [Y.transition_self]; ext1; simp⟩
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact ⟨g.bound (b + 1), le_refl _, le_refl _, by
            rw [Y.transition_self]; ext1; simp⟩
        · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
          obtain ⟨M₁, ha₁, hb₁, hc₁⟩ := ih hab'
          obtain ⟨M₂, hb₂, hb₂', hc₂⟩ := g.comm_step b
          refine ⟨max M₁ M₂, le_trans ha₁ (le_max_left _ _),
            le_trans hb₂' (le_max_right _ _), ?_⟩
          ext1
          have hc₁' := congrArg AffineVarietyHom.toHom hc₁
          have hc₂' := congrArg AffineVarietyHom.toHom hc₂
          have ty := congrArg AffineVarietyHom.toHom (Y.transition_succ_right hab')
          simp only [AffineVarietyHom.comp_toHom] at hc₁' hc₂' ty ⊢
          calc
            (g.levelHom a).toHom ≫ (Z.transition (le_trans ha₁ (le_max_left M₁ M₂))).toHom
              = ((g.levelHom a).toHom ≫ (Z.transition ha₁).toHom) ≫
                  (Z.transition (le_max_left M₁ M₂)).toHom := by
                rw [← htr_comp ha₁ (le_max_left M₁ M₂), Category.assoc]
            _ = (Y.transition hab').toHom ≫ (g.levelHom b).toHom ≫
                  ((Z.transition hb₁).toHom ≫ (Z.transition (le_max_left M₁ M₂)).toHom) := by
                rw [hc₁', Category.assoc, Category.assoc]
            _ = (Y.transition hab').toHom ≫ ((g.levelHom b).toHom ≫ (Z.transition hb₂).toHom) ≫
                  (Z.transition (le_max_right M₁ M₂)).toHom := by
                rw [htr_comp hb₁ (le_max_left M₁ M₂), ← htr_comp hb₂ (le_max_right M₁ M₂),
                  Category.assoc]
            _ = ((Y.transition hab').toHom ≫ (Y.step b).toHom) ≫ (g.levelHom (b + 1)).toHom ≫
                  ((Z.transition hb₂').toHom ≫ (Z.transition (le_max_right M₁ M₂)).toHom) := by
                rw [hc₂', Category.assoc, Category.assoc, Category.assoc]
            _ = (Y.transition (Nat.le_succ_of_le hab')).toHom ≫ (g.levelHom (b + 1)).toHom ≫
                  (Z.transition (le_trans hb₂' (le_max_right M₁ M₂))).toHom := by
                rw [ty, htr_comp hb₂' (le_max_right M₁ M₂)]
    obtain ⟨N₁, hf₁, hf₂, hcf⟩ := f.comm_step k
    obtain ⟨M₁, hm₁, hmN₁, hcg₁⟩ := htr hf₁
    obtain ⟨M₂, hm₂, hmN₂, hcg₂⟩ := htr hf₂
    refine ⟨max M₁ M₂, le_trans hm₁ (le_max_left _ _), le_trans hm₂ (le_max_right _ _), ?_⟩
    ext1
    have hcf' := congrArg AffineVarietyHom.toHom hcf
    have hcg₁' := congrArg AffineVarietyHom.toHom hcg₁
    have hcg₂' := congrArg AffineVarietyHom.toHom hcg₂
    simp only [AffineVarietyHom.comp_toHom] at hcf' hcg₁' hcg₂' ⊢
    calc
      ((f.levelHom k).toHom ≫ (g.levelHom (f.bound k)).toHom) ≫
          (Z.transition (le_trans hm₁ (le_max_left M₁ M₂))).toHom
        = (f.levelHom k).toHom ≫ ((g.levelHom (f.bound k)).toHom ≫ (Z.transition hm₁).toHom) ≫
            (Z.transition (le_max_left M₁ M₂)).toHom := by
          rw [← htr_comp hm₁ (le_max_left M₁ M₂), Category.assoc, Category.assoc]
      _ = ((f.levelHom k).toHom ≫ (Y.transition hf₁).toHom) ≫ (g.levelHom N₁).toHom ≫
            ((Z.transition hmN₁).toHom ≫ (Z.transition (le_max_left M₁ M₂)).toHom) := by
          rw [hcg₁', Category.assoc, Category.assoc, Category.assoc]
      _ = (X.step k).toHom ≫ (f.levelHom (k + 1)).toHom ≫
            ((Y.transition hf₂).toHom ≫ (g.levelHom N₁).toHom ≫ (Z.transition hmN₂).toHom) ≫
            (Z.transition (le_max_right M₁ M₂)).toHom := by
          rw [hcf', htr_comp hmN₁ (le_max_left M₁ M₂), ← htr_comp hmN₂ (le_max_right M₁ M₂),
            Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      _ = (X.step k).toHom ≫ ((f.levelHom (k + 1)).toHom ≫
            (g.levelHom (f.bound (k + 1))).toHom) ≫
            (Z.transition (le_trans hm₂ (le_max_right M₁ M₂))).toHom := by
          rw [← hcg₂', ← htr_comp hm₂ (le_max_right M₁ M₂), Category.assoc, Category.assoc]

@[simp]
lemma toFun_comp {X Y Z : AffineIndVariety K} (f : Hom X Y) (g : Hom Y Z) (x : X.Carrier) :
    (comp f g).toFun x = g.toFun (f.toFun x) := by
  refine Quotient.inductionOn x fun ⟨k, p⟩ ↦ ?_
  change (comp f g).toFun (X.ι k p) = g.toFun (f.toFun (X.ι k p))
  simp only [toFun_ι]
  rfl

end Hom

/-- An isomorphism $\varphi : X \simeq Y$ of affine ind-varieties (Definition 1). -/
structure Iso (X Y : AffineIndVariety K) where
  /-- Forward morphism. -/
  hom : Hom X Y
  /-- Inverse morphism. -/
  inv : Hom Y X
  /-- Left inverse on underlying sets. -/
  left_inv : Function.LeftInverse inv.toFun hom.toFun
  /-- Right inverse on underlying sets. -/
  right_inv : Function.RightInverse inv.toFun hom.toFun

/-- The underlying map of an isomorphism of affine ind-varieties is bijective. -/
lemma Iso.bijective {X Y : AffineIndVariety K} (e : Iso X Y) :
    Function.Bijective e.hom.toFun :=
  Function.bijective_iff_has_inverse.mpr ⟨e.inv.toFun, e.left_inv, e.right_inv⟩

/-- Identity isomorphism on an affine ind-variety. -/
def Iso.refl (X : AffineIndVariety K) : Iso X X where
  hom := Hom.id X
  inv := Hom.id X
  left_inv x := (Hom.toFun_id X _).trans (Hom.toFun_id X x)
  right_inv x := (Hom.toFun_id X _).trans (Hom.toFun_id X x)

/-- Inverse of an isomorphism of affine ind-varieties. -/
def Iso.symm {X Y : AffineIndVariety K} (e : Iso X Y) : Iso Y X where
  hom := e.inv
  inv := e.hom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of isomorphisms of affine ind-varieties. -/
def Iso.trans {X Y Z : AffineIndVariety K} (e₁ : Iso X Y) (e₂ : Iso Y Z) : Iso X Z where
  hom := Hom.comp e₁.hom e₂.hom
  inv := Hom.comp e₂.inv e₁.inv
  left_inv x := by simp only [Hom.toFun_comp]; rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by simp only [Hom.toFun_comp]; rw [e₁.right_inv, e₂.right_inv]

/-- View an affine algebraic variety `V` as an affine ind-variety with constant filtration. -/
def ofAffineVariety (V : AffineVariety K) : AffineIndVariety K where
  level _ := V
  step _ := AffineVarietyHom.id V
  isClosedImmersion_step _ := inferInstanceAs (IsClosedImmersion (𝟙 V.carrier))

private lemma ofAffineVariety_transition (V : AffineVariety K) {k m : ℕ} (h : k ≤ m) :
    (ofAffineVariety V).transition h = AffineVarietyHom.id V := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [transition_self, ofAffineVariety]
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [(ofAffineVariety V).transition_succ_right hkm, ih hkm]
      ext1
      simp [ofAffineVariety]

/-- Definition 3: an affine ind-variety `X` is *strict* if it is not
isomorphic to an affine algebraic variety. -/
def IsStrict (X : AffineIndVariety K) : Prop :=
  ¬ ∃ V : AffineVariety K, Nonempty (Iso X (ofAffineVariety V))

/-- An affine algebraic variety viewed as an affine ind-variety is not strict. -/
theorem not_isStrict_ofAffineVariety (V : AffineVariety K) :
    ¬ (ofAffineVariety V).IsStrict :=
  fun h ↦ h ⟨V, ⟨⟨Hom.id (ofAffineVariety V), Hom.id (ofAffineVariety V),
    fun x ↦ (Hom.toFun_id _ _).trans (Hom.toFun_id _ x),
    fun x ↦ (Hom.toFun_id _ _).trans (Hom.toFun_id _ x)⟩⟩⟩

/-- Characterization of strictness: an affine ind-variety over an algebraically closed field `K`
is strict if and only if its defining filtration does not stabilize at any finite stage. -/
theorem isStrict_iff_not_eventually_iso [IsAlgClosed K] (X : AffineIndVariety K) :
    X.IsStrict ↔ ¬ ∃ N : ℕ, ∀ k ≥ N, IsIso (X.step k).toHom := by
  constructor
  · intro hstrict ⟨N, hN⟩
    apply hstrict
    refine ⟨X.level N, ⟨?_⟩⟩
    have htr_iso : ∀ {k m : ℕ} (hkm : k ≤ m) (hNk : N ≤ k), IsIso (X.transition hkm).toHom := by
      intro k m hkm hNk
      induction m with
      | zero =>
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
        simp only [transition_self, AffineVarietyHom.id_toHom]
        infer_instance
      | succ m ih =>
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · simp only [transition_self, AffineVarietyHom.id_toHom]
          infer_instance
        · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
          rw [X.transition_succ_right hkm']
          have _ := ih hkm'
          have _ := hN m (le_trans hNk hkm')
          change IsIso ((X.transition hkm').toHom ≫ (X.step m).toHom)
          infer_instance
    let homMap : ∀ k : ℕ, AffineVarietyHom (X.level k) (X.level N) := fun k ↦
      if hk : k ≤ N then
        X.transition hk
      else
        have hNk : N ≤ k := le_of_not_ge hk
        have _ := htr_iso hNk (le_refl N)
        { toHom := inv (X.transition hNk).toHom
          over_struct := by
            rw [IsIso.inv_comp_eq, (X.transition hNk).over_struct] }
    have htr1 : ∀ m : ℕ, X.transition (Nat.le_succ m) = X.step m := fun m ↦ by
      rw [X.transition_succ_right (le_refl m), X.transition_self]
      ext1; simp
    have hhom_comm : ∀ (k : ℕ) (x : (X.level k).carrier),
        (homMap (k + 1)).toHom ((X.step k).toHom x) = (homMap k).toHom x := by
      intro k x
      dsimp only [homMap]
      split_ifs with hk1 hk hk'
      · rw [← Scheme.Hom.comp_apply]
        have hc := congrArg AffineVarietyHom.toHom (X.transition_comp (Nat.le_succ k) hk1)
        rw [htr1 k] at hc
        exact congrArg (fun f ↦ f x) hc
      · omega
      · obtain rfl : k = N := le_antisymm hk' (Nat.lt_succ_iff.mp (lt_of_not_ge hk1))
        have _ := htr_iso (Nat.le_succ k) (le_refl k)
        have hcomp_inv : (X.step k).toHom ≫ inv (X.transition (le_of_not_ge hk1)).toHom =
            (X.transition (le_refl k)).toHom := by
          rw [IsIso.comp_inv_eq, htr1 k]
          simp
        rw [← Scheme.Hom.comp_apply]
        exact congrArg (fun f ↦ f x) hcomp_inv
      · have hNk : N ≤ k := le_of_not_ge hk'
        have hNk1 : N ≤ k + 1 := le_of_not_ge hk1
        have _ := htr_iso hNk (le_refl N)
        have _ := htr_iso hNk1 (le_refl N)
        have hcomp_inv : (X.step k).toHom ≫ inv (X.transition hNk1).toHom =
            inv (X.transition hNk).toHom := by
          rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp]
          have hc := congrArg AffineVarietyHom.toHom (X.transition_comp hNk (Nat.le_succ k))
          rw [htr1 k] at hc
          exact hc
        rw [← Scheme.Hom.comp_apply]
        exact congrArg (fun f ↦ f x) hcomp_inv
    refine
      { hom :=
          { bound := fun _ ↦ N
            levelHom := homMap
            comm_step := fun k ↦ ⟨N, le_refl N, le_refl N,
              AffineVarietyHom.ext_of_apply_eq fun x ↦ by
                change ((ofAffineVariety (X.level N)).transition (le_refl N)).toHom
                  ((homMap k).toHom x) =
                  ((ofAffineVariety (X.level N)).transition (le_refl N)).toHom
                    ((homMap (k + 1)).toHom ((X.step k).toHom x))
                rw [hhom_comm k x]⟩ }
        inv :=
          { bound := fun _ ↦ N
            levelHom := fun _ ↦ AffineVarietyHom.id (X.level N)
            comm_step := fun _ ↦ ⟨N, le_refl N, le_refl N, by
              ext1
              rw [X.transition_self]
              rfl⟩ }
        left_inv := ?_
        right_inv := ?_ }
    · intro z
      refine Quotient.inductionOn z fun ⟨k, x⟩ ↦ ?_
      change X.ι N ((homMap k).toHom x) = X.ι k x
      dsimp only [homMap]
      split_ifs with hk
      · exact X.ι_transition hk x
      · have hNk : N ≤ k := le_of_not_ge hk
        have _ := htr_iso hNk (le_refl N)
        rw [← X.ι_transition hNk, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
        simp
    · intro z
      rcases z with ⟨⟨k, x⟩⟩
      apply Quotient.sound
      refine ⟨N + k, Nat.le_add_right N k, Nat.le_add_left k N, ?_⟩
      have hN_eq : (homMap N).toHom x = x := by
        dsimp only [homMap]
        split_ifs with h
        · rw [X.transition_self]; rfl
        · exact False.elim (h (le_refl N))
      change ((ofAffineVariety (X.level N)).transition (Nat.le_add_right N k)).toHom
        ((homMap N).toHom ((AffineVarietyHom.id (X.level N)).toHom x)) =
        ((ofAffineVariety (X.level N)).transition (Nat.le_add_left k N)).toHom x
      rw [ofAffineVariety_transition, ofAffineVariety_transition]
      dsimp only [ofAffineVariety] at x
      rw [AffineVarietyHom.id_toHom]
      exact hN_eq
  · rintro hnot ⟨V, ⟨e⟩⟩
    apply hnot
    let M : ℕ := e.inv.bound 0
    refine ⟨M, fun k hk ↦ ?_⟩
    have hcomp_id : ∀ (j : ℕ) (hj : M ≤ j),
        AffineVarietyHom.comp (AffineVarietyHom.comp (e.hom.levelHom j) (e.inv.levelHom 0))
          (X.transition hj) = AffineVarietyHom.id (X.level j) := by
      intro j hj
      refine AffineVarietyHom.ext_of_apply_eq fun x ↦ ?_
      apply X.ι_injective j
      have hinv := e.left_inv (X.ι j x)
      rw [Hom.toFun_ι] at hinv
      have heq0 : (ofAffineVariety V).ι 0 ((e.hom.levelHom j).toHom x) =
          (ofAffineVariety V).ι (e.hom.bound j) ((e.hom.levelHom j).toHom x) := by
        apply Quotient.sound
        refine ⟨e.hom.bound j, Nat.zero_le _, le_refl _, ?_⟩
        rw [ofAffineVariety_transition, transition_self]
        rfl
      have heq : X.ι M ((e.inv.levelHom 0).toHom ((e.hom.levelHom j).toHom x)) =
          X.ι (e.inv.bound (e.hom.bound j))
            ((e.inv.levelHom (e.hom.bound j)).toHom ((e.hom.levelHom j).toHom x)) :=
        congrArg e.inv.toFun heq0
      have hM : X.ι M ((e.inv.levelHom 0).toHom ((e.hom.levelHom j).toHom x)) = X.ι j x :=
        heq.trans hinv
      rw [← X.ι_transition hj] at hM
      exact hM
    have hk0 := congrArg AffineVarietyHom.toHom (hcomp_id k hk)
    have hk1 := congrArg AffineVarietyHom.toHom (hcomp_id (k + 1) (Nat.le_succ_of_le hk))
    rw [X.transition_succ_right hk] at hk1
    dsimp only [ofAffineVariety] at hk0 hk1
    simp only [AffineVarietyHom.comp_toHom, AffineVarietyHom.id_toHom] at hk0 hk1
    refine ⟨(e.hom.levelHom (k + 1)).toHom ≫ (e.inv.levelHom 0).toHom ≫
        (X.transition hk).toHom, ?_, ?_⟩
    · dsimp only [ofAffineVariety]
      have hcomm_step : (e.hom.levelHom k).toHom =
          (X.step k).toHom ≫ (e.hom.levelHom (k + 1)).toHom := by
        obtain ⟨K₀, h₁, h₂, hc⟩ := e.hom.comm_step k
        rw [ofAffineVariety_transition V h₁, ofAffineVariety_transition V h₂] at hc
        have hc' := congrArg AffineVarietyHom.toHom hc
        dsimp only [ofAffineVariety] at hc'
        simp only [AffineVarietyHom.comp_toHom, AffineVarietyHom.id_toHom] at hc'
        rw [Category.comp_id, Category.comp_id] at hc'
        exact hc'
      have h2 : (X.step k).toHom ≫ (e.hom.levelHom (k + 1)).toHom ≫
          (e.inv.levelHom 0).toHom ≫ (X.transition hk).toHom =
          (e.hom.levelHom k).toHom ≫ (e.inv.levelHom 0).toHom ≫
          (X.transition hk).toHom := by
        rw [← Category.assoc, ← hcomm_step]
        rfl
      rw [Category.assoc] at hk0
      exact h2.trans hk0
    · dsimp only [ofAffineVariety]
      simp only [Category.assoc] at hk1 ⊢
      exact hk1

/-- Characterization of strictness via non-surjectivity of the step inclusions: over an
algebraically closed field `K`, `X` is strict if and only if `(X.step k).toHom` does not
eventually become surjective. -/
theorem isStrict_iff_not_eventually_surjective [IsAlgClosed K] (X : AffineIndVariety K) :
    X.IsStrict ↔ ¬ ∃ N : ℕ, ∀ k ≥ N, Function.Surjective (X.step k).toHom := by
  rw [X.isStrict_iff_not_eventually_iso]
  refine not_congr ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun k hk y ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ ?_⟩⟩
  · have _ := hN k hk
    exact ⟨(inv (X.step k).toHom) y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
  · by_contra hnot
    obtain ⟨p, hp⟩ := exists_closedPoint_notMem_range_of_not_isIso (X.step k) hnot
    exact hp (hN k hk p.1)

/-! ### Coordinate Algebra $\mathcal{O}(X) = \varprojlim_k \mathcal{O}(X_k)$ (Definition 2) -/

/-- The projective system of coordinate rings $\mathcal{O}(X_k)$ of an affine ind-variety `X`. -/
noncomputable abbrev coordProjSystem (X : AffineIndVariety K) : ProjSystem.{u, u} K where
  obj k := (X.level k).coordinateRing
  map k := (X.step k).pullbackAlgHom

@[simp]
lemma coordProjSystem_obj (X : AffineIndVariety K) (k : ℕ) :
    (X.coordProjSystem).obj k = (X.level k).coordinateRing := rfl

@[simp]
lemma coordProjSystem_map (X : AffineIndVariety K) (k : ℕ) :
    (X.coordProjSystem).map k = (X.step k).pullbackAlgHom := rfl

/-- Definition 2 (`\cite[Definition 1.1.4 (3)]{FK}`): the coordinate algebra
$\mathcal{O}(X) = \varprojlim_k \mathcal{O}(X_k)$ of an affine ind-variety `X`, endowed with the
inverse-limit topology. -/
abbrev CoordinateRing (X : AffineIndVariety K) : Type u :=
  ProjLimit (X.coordProjSystem)

lemma pullback_val_transition (X : AffineIndVariety K) (y : X.CoordinateRing)
    {k m : ℕ} (h : k ≤ m) :
    (X.transition h).pullbackAlgHom (y.val m) = y.val k := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [X.transition_succ_right hkm, AffineVarietyHom.pullbackAlgHom_comp,
        AlgHom.comp_apply, y.compatible m, ih hkm]

/-- Each canonical projection $\mathcal{O}(X) \toₐ[K] \mathcal{O}(X_k)$ from the coordinate
algebra of an affine ind-variety is surjective. -/
theorem proj_surjective (X : AffineIndVariety K) (k : ℕ) :
    Function.Surjective (ProjLimit.proj X.coordProjSystem k) :=
  ProjLimit.proj_surjective (fun n ↦ (X.step n).surjective_pullbackAlgHom_of_isClosedImmersion) k

/-- Pullback continuous `K`-algebra homomorphism $\psi : \mathcal{O}(Y) \toₐ[K] \mathcal{O}(X)$
induced by a morphism $\varphi : X \to Y$ of affine ind-varieties. -/
noncomputable def Hom.pullbackAlgHom {X Y : AffineIndVariety K} (f : Hom X Y) :
    Y.CoordinateRing →ₐ[K] X.CoordinateRing where
  toFun y :=
    { val := fun k ↦ (f.levelHom k).pullbackAlgHom (y.val (f.bound k))
      compatible := fun k ↦ by
        obtain ⟨N, h₁, h₂, hcomm⟩ := f.comm_step k
        rw [← pullback_val_transition Y y h₁, ← pullback_val_transition Y y h₂,
          ← AlgHom.comp_apply, ← AffineVarietyHom.pullbackAlgHom_comp,
          ← AlgHom.comp_apply, ← AffineVarietyHom.pullbackAlgHom_comp,
          ← AlgHom.comp_apply, ← AffineVarietyHom.pullbackAlgHom_comp,
          AffineVarietyHom.comp_assoc, hcomm] }
  map_one' := by ext k; simp
  map_mul' _ _ := by ext k; simp
  map_zero' := by ext k; simp
  map_add' _ _ := by ext k; simp
  commutes' _ := by ext k; simp

@[simp]
lemma Hom.pullbackAlgHom_id (X : AffineIndVariety K) :
    (Hom.id X).pullbackAlgHom = AlgHom.id K X.CoordinateRing := by
  ext y k
  change (AffineVarietyHom.id (X.level k)).pullbackAlgHom (y.val k) = y.val k
  simp

lemma Hom.pullbackAlgHom_comp {X Y Z : AffineIndVariety K} (f : Hom X Y) (g : Hom Y Z) :
    (Hom.comp f g).pullbackAlgHom = f.pullbackAlgHom.comp g.pullbackAlgHom := by
  ext z k
  exact DFunLike.congr_fun
    (AffineVarietyHom.pullbackAlgHom_comp (f.levelHom k) (g.levelHom (f.bound k)))
    (z.val (g.bound (f.bound k)))

lemma Hom.continuous_pullbackAlgHom {X Y : AffineIndVariety K} (f : Hom X Y) :
    Continuous f.pullbackAlgHom := by
  let _ : ∀ k, TopologicalSpace ((X.coordProjSystem).obj k) := fun _ ↦ ⊥
  rw [continuous_induced_rng]
  refine continuous_pi fun k ↦ ?_
  let _ : TopologicalSpace ((Y.coordProjSystem).obj (f.bound k)) := ⊥
  let _ : TopologicalSpace ((X.coordProjSystem).obj k) := ⊥
  have _ : DiscreteTopology ((Y.coordProjSystem).obj (f.bound k)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := (f.levelHom k).pullbackAlgHom)).comp
    (ProjLimit.continuous_proj (f.bound k))

/-- An isomorphism of affine ind-varieties $X \simeq Y$ over an algebraically closed field `K`
induces a `K`-algebra isomorphism $\mathcal{O}(Y) \simeqₐ[K] \mathcal{O}(X)$. -/
noncomputable def Iso.pullbackAlgEquiv [IsAlgClosed K] {X Y : AffineIndVariety K} (e : Iso X Y) :
    Y.CoordinateRing ≃ₐ[K] X.CoordinateRing where
  toFun := e.hom.pullbackAlgHom
  invFun := e.inv.pullbackAlgHom
  left_inv y := by
    ext k
    set l := e.inv.bound k
    set m := e.hom.bound l
    have heqN : AffineVarietyHom.comp
        (AffineVarietyHom.comp (e.inv.levelHom k) (e.hom.levelHom l))
        (Y.transition (le_max_right k m)) = Y.transition (le_max_left k m) := by
      refine AffineVarietyHom.ext_of_apply_eq fun p ↦ Y.ι_injective (max k m) ?_
      change Y.ι (max k m) ((Y.transition (le_max_right k m)).toHom
        ((e.hom.levelHom l).toHom ((e.inv.levelHom k).toHom p))) =
        Y.ι (max k m) ((Y.transition (le_max_left k m)).toHom p)
      rw [Y.ι_transition, Y.ι_transition]
      simpa [Hom.toFun_ι] using e.right_inv (Y.ι k p)
    change (e.inv.levelHom k).pullbackAlgHom ((e.hom.levelHom l).pullbackAlgHom (y.val m)) =
      y.val k
    rw [← pullback_val_transition Y y (le_max_right k m),
      ← pullback_val_transition Y y (le_max_left k m)]
    simpa [AffineVarietyHom.pullbackAlgHom_comp] using congrArg
      (fun φ : AffineVarietyHom (Y.level k) (Y.level (max k m)) ↦
        φ.pullbackAlgHom (y.val (max k m))) heqN
  right_inv x := by
    ext k
    set l := e.hom.bound k
    set m := e.inv.bound l
    have heqN : AffineVarietyHom.comp
        (AffineVarietyHom.comp (e.hom.levelHom k) (e.inv.levelHom l))
        (X.transition (le_max_right k m)) = X.transition (le_max_left k m) := by
      refine AffineVarietyHom.ext_of_apply_eq fun p ↦ X.ι_injective (max k m) ?_
      change X.ι (max k m) ((X.transition (le_max_right k m)).toHom
        ((e.inv.levelHom l).toHom ((e.hom.levelHom k).toHom p))) =
        X.ι (max k m) ((X.transition (le_max_left k m)).toHom p)
      rw [X.ι_transition, X.ι_transition]
      simpa [Hom.toFun_ι] using e.left_inv (X.ι k p)
    change (e.hom.levelHom k).pullbackAlgHom ((e.inv.levelHom l).pullbackAlgHom (x.val m)) =
      x.val k
    rw [← pullback_val_transition X x (le_max_right k m),
      ← pullback_val_transition X x (le_max_left k m)]
    simpa [AffineVarietyHom.pullbackAlgHom_comp] using congrArg
      (fun φ : AffineVarietyHom (X.level k) (X.level (max k m)) ↦
        φ.pullbackAlgHom (x.val (max k m))) heqN
  map_mul' := e.hom.pullbackAlgHom.map_mul
  map_add' := e.hom.pullbackAlgHom.map_add
  commutes' := e.hom.pullbackAlgHom.commutes

/-- An isomorphism of affine ind-varieties $X \simeq Y$ over an algebraically closed field `K`
induces a homeomorphism $\mathcal{O}(Y) \simeqₜ \mathcal{O}(X)$ for the inverse-limit
topologies. -/
noncomputable def Iso.pullbackHomeomorph [IsAlgClosed K] {X Y : AffineIndVariety K} (e : Iso X Y) :
    Y.CoordinateRing ≃ₜ X.CoordinateRing where
  toEquiv := e.pullbackAlgEquiv.toEquiv
  continuous_toFun := e.hom.continuous_pullbackAlgHom
  continuous_invFun := e.inv.continuous_pullbackAlgHom

/-- The coordinate algebra of `ofAffineVariety V` is isomorphic to $\mathcal{O}(V)$. -/
noncomputable def coordinateRingOfAffineVarietyEquiv (V : AffineVariety K) :
    (ofAffineVariety V).CoordinateRing ≃ₐ[K] V.coordinateRing where
  toFun x := x.val 0
  invFun f := ⟨fun _ ↦ f, fun _ ↦ by change (AffineVarietyHom.id V).pullbackAlgHom f = f; simp⟩
  left_inv x := by
    ext k
    have h := pullback_val_transition (ofAffineVariety V) x (Nat.zero_le k)
    rw [ofAffineVariety_transition] at h
    dsimp [ofAffineVariety] at h
    simp only [AffineVarietyHom.pullbackAlgHom_id] at h
    exact h.symm
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end

/-- An affine ind-algebra over `K`: a topological `K`-algebra topologically isomorphic to the
coordinate algebra $\mathcal{O}(X)$ of some affine ind-variety `X` over `K`. -/
def IsAffineIndAlgebra (K : Type u) [Field K] (A : Type u) [CommRing A] [Algebra K A]
    [TopologicalSpace A] : Prop :=
  ∃ X : AffineIndVariety K, ∃ e : A ≃ₐ[K] X.CoordinateRing, Continuous e ∧ Continuous e.symm

section

variable {K : Type u} [Field K]

/-- The coordinate algebra $\mathcal{O}(X)$ of any affine ind-variety `X` is an affine
ind-algebra. -/
theorem isAffineIndAlgebra_coordinateRing (X : AffineIndVariety K) :
    IsAffineIndAlgebra K X.CoordinateRing :=
  ⟨X, AlgEquiv.refl, continuous_id, continuous_id⟩

/-- Being an affine ind-algebra is invariant under continuous `K`-algebra isomorphisms. -/
theorem isAffineIndAlgebra_of_continuous_algEquiv {A B : Type u} [CommRing A] [Algebra K A]
    [TopologicalSpace A] [CommRing B] [Algebra K B] [TopologicalSpace B]
    (e : A ≃ₐ[K] B) (hcont : Continuous e) (hinv : Continuous e.symm)
    (hB : IsAffineIndAlgebra K B) : IsAffineIndAlgebra K A := by
  obtain ⟨X, eX, heX, heX_inv⟩ := hB
  exact ⟨X, e.trans eX, heX.comp hcont, hinv.comp heX_inv⟩

/-- Every continuous `K`-algebra homomorphism $\psi : \mathcal{O}(Y) \toₐ[K] \mathcal{O}(X)$ is
induced by a morphism $\varphi : X \to Y$ of affine ind-varieties. -/
theorem exists_hom_of_continuous_algHom {X Y : AffineIndVariety K}
    (ψ : Y.CoordinateRing →ₐ[K] X.CoordinateRing) (hψ : Continuous ψ) :
    ∃ f : Hom X Y, f.pullbackAlgHom = ψ := by
  have hlevel : ∀ k : ℕ, ∃ (l : ℕ)
      (α : (Y.level l).coordinateRing →ₐ[K] (X.level k).coordinateRing),
      ∀ y : Y.CoordinateRing, α (y.val l) = (ψ y).val k := by
    intro k
    let _ : TopologicalSpace ((X.coordProjSystem).obj k) := ⊥
    have _ : DiscreteTopology ((X.coordProjSystem).obj k) := ⟨rfl⟩
    have hcont : Continuous ((ProjLimit.proj X.coordProjSystem k).comp ψ) :=
      (ProjLimit.continuous_proj (S := X.coordProjSystem) k).comp hψ
    have hnhds : ((ProjLimit.proj X.coordProjSystem k).comp ψ) ⁻¹' {0} ∈
        nhds (0 : Y.CoordinateRing) :=
      hcont.continuousAt.preimage_mem_nhds <| by
        rw [AlgHom.comp_apply, map_zero, map_zero]
        exact (isOpen_discrete _).mem_nhds rfl
    obtain ⟨l, hl⟩ := ProjLimit.mem_nhds_iff.mp hnhds
    have hsurj := Y.proj_surjective l
    let s := Function.surjInv hsurj
    have hs : ∀ a, (s a).val l = a := Function.surjInv_eq hsurj
    have hfac : ∀ y : Y.CoordinateRing, (ψ (s (y.val l))).val k = (ψ y).val k := fun y ↦ by
      rw [← sub_eq_zero]
      change (ψ (s (y.val l)) - ψ y).val k = 0
      rw [← map_sub]
      exact hl <| by change (s (y.val l)).val l - y.val l = 0; rw [hs, sub_self]
    refine ⟨l,
      { toFun := fun a ↦ (ψ (s a)).val k
        map_one' := by simpa using hfac 1
        map_mul' := fun a b ↦ by simpa [hs] using hfac (s a * s b)
        map_zero' := by simpa using hfac 0
        map_add' := fun a b ↦ by simpa [hs] using hfac (s a + s b)
        commutes' := fun c ↦ by simpa using hfac (algebraMap K Y.CoordinateRing c) },
      hfac⟩
  choose bound α hα using hlevel
  refine ⟨
    { bound := bound
      levelHom := fun k ↦ AffineVarietyHom.ofAlgHom (α k)
      comm_step := fun k ↦ ⟨max (bound k) (bound (k + 1)), le_max_left _ _, le_max_right _ _,
        AffineVarietyHom.ext_of_pullbackAlgHom <| by
          ext a
          obtain ⟨y, hy⟩ := Y.proj_surjective (max (bound k) (bound (k + 1))) a
          change y.val _ = a at hy
          subst hy
          simp only [AffineVarietyHom.pullbackAlgHom_comp, AlgHom.comp_apply,
            AffineVarietyHom.pullbackAlgHom_ofAlgHom, pullback_val_transition, hα]
          exact ((ψ y).compatible k).symm⟩ }, ?_⟩
  ext y k
  change (AffineVarietyHom.ofAlgHom (α k)).pullbackAlgHom (y.val (bound k)) = (ψ y).val k
  rw [AffineVarietyHom.pullbackAlgHom_ofAlgHom, hα]

/-- Every continuous `K`-algebra isomorphism $e : \mathcal{O}(Y) \simeqₐ[K] \mathcal{O}(X)$ is
induced by an isomorphism $\varphi : X \simeq Y$ of affine ind-varieties. -/
theorem exists_iso_of_continuous_algEquiv {X Y : AffineIndVariety K}
    (e : Y.CoordinateRing ≃ₐ[K] X.CoordinateRing) (he : Continuous e) (he_inv : Continuous e.symm) :
    Nonempty (Iso X Y) := by
  obtain ⟨f, hf⟩ := exists_hom_of_continuous_algHom e.toAlgHom he
  obtain ⟨g, hg⟩ := exists_hom_of_continuous_algHom e.symm.toAlgHom he_inv
  have hcomp_id : ∀ {Z : AffineIndVariety K} (h : Hom Z Z),
      h.pullbackAlgHom = AlgHom.id K Z.CoordinateRing → ∀ z, h.toFun z = z := fun {Z} h hh z ↦ by
    refine Quotient.inductionOn z fun ⟨k, p⟩ ↦ ?_
    change Z.ι (h.bound k) ((h.levelHom k).toHom p) = Z.ι k p
    rw [← Z.ι_transition (le_max_right k (h.bound k)),
      ← Z.ι_transition (le_max_left k (h.bound k))]
    congr 1
    suffices heq : AffineVarietyHom.comp (h.levelHom k)
        (Z.transition (le_max_right k (h.bound k))) =
        Z.transition (le_max_left k (h.bound k)) from congrArg (fun φ ↦ φ.toHom p) heq
    refine AffineVarietyHom.ext_of_pullbackAlgHom ?_
    ext a
    obtain ⟨w, hw⟩ := Z.proj_surjective (max k (h.bound k)) a
    change w.val _ = a at hw
    subst hw
    simp only [AffineVarietyHom.pullbackAlgHom_comp, AlgHom.comp_apply, pullback_val_transition]
    change (h.pullbackAlgHom w).val k = w.val k
    rw [hh, AlgHom.id_apply]
  refine ⟨⟨f, g, fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · rw [← Hom.toFun_comp]
    exact hcomp_id (Hom.comp f g) (by ext x k; simp [Hom.pullbackAlgHom_comp, hf, hg]) x
  · rw [← Hom.toFun_comp]
    exact hcomp_id (Hom.comp g f) (by ext y k; simp [Hom.pullbackAlgHom_comp, hf, hg]) y

end

end AffineIndVariety

end Papers.arxiv_2507_22408
