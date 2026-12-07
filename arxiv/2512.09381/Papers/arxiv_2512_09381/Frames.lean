module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Nat.Find
import Mathlib.Order.WellFounded

/-!
# Kripke Frames, 2-Frames, Depth, Clean Clusters, and E-Skeletons (`arXiv:2512.09381`)

Relational frame infrastructure for monadic modal logics and products with $\mathbf{S5}$, built on
Mathlib's `Equivalence`, `WellFounded`, `Quotient`, `Setoid`, `Fintype`, and `Fin` carriers:
unimodal Kripke frames and 2-frames, products, left/right commutativity, derived relation $Q$,
frame classes ($\mathbf{Grz}$,
$\mathbf{GL}$, $\mathbf{MS4}$, $\mathbf{MGrz}$, $\mathbf{MGL}$), strict chains and depth, clean
clusters, dirty-cluster example, reflexivization and irreflexivization, p-morphisms,
$E$-skeletons, and Kripke bundles.

## Main declarations

- `KripkeFrame`, `TwoFrame`, `TwoFrame.setoid`,
  `TwoFrame.toKripkeFrame`, `TwoFrame.E_refl`,
  `TwoFrame.E_symm`, `TwoFrame.E_trans`.
- `KripkeFrame.prod`, `KripkeFrame.totalS5`,
  `KripkeFrame.equivalence_totalS5`, `KripkeFrame.prod_leftComm`,
  `KripkeFrame.prod_rightComm`, `KripkeFrame.prod_isMKBFrame`.
- `TwoFrame.LeftComm`, `TwoFrame.RightComm`,
  `TwoFrame.IsMKFrame`, `TwoFrame.IsMKBFrame`, `TwoFrame.Q`,
  `TwoFrame.Q_trans`.
- `KripkeFrame.IsRefl`, `KripkeFrame.IsTrans`,
  `KripkeFrame.IsAntisymm`, `KripkeFrame.IsIrrefl`,
  `KripkeFrame.IsGrzFrame`, `KripkeFrame.IsGLFrame`,
  `TwoFrame.IsMS4Frame`, `TwoFrame.IsMS4BFrame`,
  `TwoFrame.IsMGrzFrame`, `TwoFrame.IsMGrzBFrame`,
  `TwoFrame.IsMGLFrame`, `TwoFrame.IsMGLBFrame`.
- `KripkeFrame.IsStrictChain`, `KripkeFrame.DepthLe`,
  `KripkeFrame.HasDepth`, `KripkeFrame.depthLe_of_finite_trans`,
  `KripkeFrame.isGrzFrame_of_poset_depthLe`,
  `KripkeFrame.isGLFrame_of_trans_irrefl_depthLe`, `KripkeFrame.relIter`,
  `KripkeFrame.isIrrefl_and_depthLe_iff_relIter_empty`.
- `TwoFrame.HasCleanClusters`, `TwoFrame.IsMPlusGrzFrame`,
  `TwoFrame.IsMPlusGrzBFrame`, `KripkeFrame.prod_hasCleanClusters`,
  `TwoFrame.not_R_of_E_of_isMGLFrame`, `dirtyClusterExample`,
  `KripkeFrame.refl`, `KripkeFrame.irrefl`,
  `TwoFrame.refl`, `TwoFrame.irrefl`,
  `KripkeFrame.prod_refl_eq`.
- `KripkeFrame.IsPMorphism`, `TwoFrame.IsPMorphism`,
  `TwoFrame.skeleton`, `TwoFrame.skeletonProj`,
  `KripkeBundle`, `TwoFrame.toBundle`,
  `KripkeFrame.prodTotalS5SkeletonEquiv`.

## Source correspondence

- `Product_Logics/Product_Logics.tex`:
  - Section 2: `KripkeFrame.prod`, `TwoFrame.LeftComm`, `TwoFrame.RightComm`,
    `IsStrictChain`, `DepthLe`, `HasDepth`.
  - Section 3: `TwoFrame.HasCleanClusters`,
    `dirtyClusterExample`, `KripkeFrame.refl`, `KripkeFrame.irrefl`, `TwoFrame.refl`,
    `TwoFrame.irrefl`, `KripkeFrame.prod_refl_eq`, `IsPMorphism`.
  - Section 4–5: `TwoFrame.Q`, `TwoFrame.skeleton`,
    `TwoFrame.skeletonProj`, `KripkeBundle`, `TwoFrame.toBundle`,
    `KripkeFrame.prodTotalS5SkeletonEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

universe u v w

/-! ### Unimodal Kripke frames and 2-frames -/

/-- A unimodal Kripke frame consisting of a type of worlds and a binary accessibility relation. -/
structure KripkeFrame : Type (u + 1) where
  /-- Underlying type of worlds. -/
  World : Type u
  /-- Binary accessibility relation on worlds. -/
  rel : World → World → Prop

/-- A 2-frame consisting of worlds with an accessibility relation `R` and an equivalence `E`. -/
structure TwoFrame : Type (u + 1) where
  /-- Underlying type of worlds. -/
  World : Type u
  /-- Accessibility relation interpreting `◇`. -/
  R : World → World → Prop
  /-- Equivalence relation interpreting `∃`. -/
  E : World → World → Prop
  /-- Witness that `E` is an equivalence relation. -/
  equiv_E : Equivalence E

namespace TwoFrame

/-- The `Setoid` on `F.World` induced by `F.E`. -/
def setoid (F : TwoFrame.{u}) : Setoid F.World := ⟨F.E, F.equiv_E⟩
/-- Definitional expansion of `TwoFrame.setoid`. -/
lemma setoid_def (F : TwoFrame.{u}) : F.setoid = ⟨F.E, F.equiv_E⟩ := rfl
/-- Characterization of equivalence under `TwoFrame.setoid`. -/
@[simp] theorem setoid_r (F : TwoFrame.{u}) (x y : F.World) : F.setoid.r x y ↔ F.E x y := Iff.rfl

/-- Underlying unimodal Kripke frame `(F.World, F.R)` of a 2-frame `F`. -/
def toKripkeFrame (F : TwoFrame.{u}) : KripkeFrame.{u} := ⟨F.World, F.R⟩
/-- Definitional expansion of `TwoFrame.toKripkeFrame`. -/
lemma toKripkeFrame_def (F : TwoFrame.{u}) : F.toKripkeFrame = ⟨F.World, F.R⟩ := rfl
/-- Underlying world type of `F.toKripkeFrame` agrees with `F.World`. -/
theorem toKripkeFrame_world (F : TwoFrame.{u}) : F.toKripkeFrame.World = F.World := rfl
/-- Accessibility on `F.toKripkeFrame` agrees with `F.R`. -/
@[simp] theorem toKripkeFrame_rel (F : TwoFrame.{u}) (x y : F.World) :
    F.toKripkeFrame.rel x y ↔ F.R x y := Iff.rfl

/-- Reflexivity of `F.E`. -/
@[simp] theorem E_refl (F : TwoFrame.{u}) (x : F.World) : F.E x x := F.equiv_E.refl x
/-- Symmetry of `F.E`. -/
theorem E_symm (F : TwoFrame.{u}) {x y : F.World} (h : F.E x y) : F.E y x := F.equiv_E.symm h
/-- Transitivity of `F.E`. -/
theorem E_trans (F : TwoFrame.{u}) {x y z : F.World} (hxy : F.E x y) (hyz : F.E y z) :
    F.E x z := F.equiv_E.trans hxy hyz
/-- Symmetry equivalence for `F.E`. -/
theorem E_comm (F : TwoFrame.{u}) (x y : F.World) : F.E x y ↔ F.E y x := ⟨F.E_symm, F.E_symm⟩

end TwoFrame

/-! ### Relational properties and frame classes on Kripke frames -/

namespace KripkeFrame

/-- Reflexivity of a Kripke frame. -/
def IsRefl (F : KripkeFrame.{u}) : Prop := ∀ x : F.World, F.rel x x
/-- Definitional expansion of `KripkeFrame.IsRefl`. -/
lemma isRefl_def (F : KripkeFrame.{u}) : F.IsRefl = ∀ x : F.World, F.rel x x := rfl
/-- Unfolding characterization of `KripkeFrame.IsRefl`. -/
theorem isRefl_iff (F : KripkeFrame.{u}) : F.IsRefl ↔ ∀ x : F.World, F.rel x x := Iff.rfl
/-- Reflexivity witness extraction from `KripkeFrame.IsRefl`. -/
theorem IsRefl.refl {F : KripkeFrame.{u}} (h : F.IsRefl) (x : F.World) : F.rel x x := h x

/-- Transitivity of a Kripke frame. -/
def IsTrans (F : KripkeFrame.{u}) : Prop :=
  ∀ x y z : F.World, F.rel x y → F.rel y z → F.rel x z
/-- Definitional expansion of `KripkeFrame.IsTrans`. -/
lemma isTrans_def (F : KripkeFrame.{u}) :
    F.IsTrans = ∀ x y z : F.World, F.rel x y → F.rel y z → F.rel x z := rfl
/-- Unfolding characterization of `KripkeFrame.IsTrans`. -/
theorem isTrans_iff (F : KripkeFrame.{u}) :
    F.IsTrans ↔ ∀ x y z : F.World, F.rel x y → F.rel y z → F.rel x z := Iff.rfl
/-- Transitivity witness extraction from `KripkeFrame.IsTrans`. -/
theorem IsTrans.trans {F : KripkeFrame.{u}} (h : F.IsTrans) {x y z : F.World}
    (hxy : F.rel x y) (hyz : F.rel y z) : F.rel x z := h x y z hxy hyz

/-- Antisymmetry of a Kripke frame. -/
def IsAntisymm (F : KripkeFrame.{u}) : Prop :=
  ∀ x y : F.World, F.rel x y → F.rel y x → x = y
/-- Definitional expansion of `KripkeFrame.IsAntisymm`. -/
lemma isAntisymm_def (F : KripkeFrame.{u}) :
    F.IsAntisymm = ∀ x y : F.World, F.rel x y → F.rel y x → x = y := rfl
/-- Unfolding characterization of `KripkeFrame.IsAntisymm`. -/
theorem isAntisymm_iff (F : KripkeFrame.{u}) :
    F.IsAntisymm ↔ ∀ x y : F.World, F.rel x y → F.rel y x → x = y := Iff.rfl
/-- Antisymmetry witness extraction from `KripkeFrame.IsAntisymm`. -/
theorem IsAntisymm.antisymm {F : KripkeFrame.{u}} (h : F.IsAntisymm) {x y : F.World}
    (hxy : F.rel x y) (hyx : F.rel y x) : x = y := h x y hxy hyx

/-- Irreflexivity of a Kripke frame. -/
def IsIrrefl (F : KripkeFrame.{u}) : Prop := ∀ x : F.World, ¬ F.rel x x
/-- Definitional expansion of `KripkeFrame.IsIrrefl`. -/
lemma isIrrefl_def (F : KripkeFrame.{u}) : F.IsIrrefl = ∀ x : F.World, ¬ F.rel x x := rfl
/-- Unfolding characterization of `KripkeFrame.IsIrrefl`. -/
theorem isIrrefl_iff (F : KripkeFrame.{u}) : F.IsIrrefl ↔ ∀ x : F.World, ¬ F.rel x x := Iff.rfl
/-- Irreflexivity witness extraction from `KripkeFrame.IsIrrefl`. -/
theorem IsIrrefl.irrefl {F : KripkeFrame.{u}} (h : F.IsIrrefl) (x : F.World) : ¬ F.rel x x := h x

/-- A `Grz`-frame is a Noetherian poset. -/
def IsGrzFrame (F : KripkeFrame.{u}) : Prop :=
  F.IsRefl ∧ F.IsTrans ∧ F.IsAntisymm ∧ WellFounded (fun y x ↦ F.rel x y ∧ x ≠ y)
/-- Definitional expansion of `KripkeFrame.IsGrzFrame`. -/
lemma isGrzFrame_def (F : KripkeFrame.{u}) :
    F.IsGrzFrame =
      (F.IsRefl ∧ F.IsTrans ∧ F.IsAntisymm ∧ WellFounded (fun y x ↦ F.rel x y ∧ x ≠ y)) := rfl
/-- Unfolding characterization of `KripkeFrame.IsGrzFrame`. -/
theorem isGrzFrame_iff (F : KripkeFrame.{u}) :
    F.IsGrzFrame ↔
      F.IsRefl ∧ F.IsTrans ∧ F.IsAntisymm ∧ WellFounded (fun y x ↦ F.rel x y ∧ x ≠ y) := Iff.rfl

/-- A `GL`-frame is a Noetherian strict order (transitive with no infinite ascending chains). -/
def IsGLFrame (F : KripkeFrame.{u}) : Prop :=
  F.IsTrans ∧ WellFounded (fun y x ↦ F.rel x y)
/-- Definitional expansion of `KripkeFrame.IsGLFrame`. -/
lemma isGLFrame_def (F : KripkeFrame.{u}) :
    F.IsGLFrame = (F.IsTrans ∧ WellFounded (fun y x ↦ F.rel x y)) := rfl
/-- Unfolding characterization of `KripkeFrame.IsGLFrame`. -/
theorem isGLFrame_iff (F : KripkeFrame.{u}) :
    F.IsGLFrame ↔ F.IsTrans ∧ WellFounded (fun y x ↦ F.rel x y) := Iff.rfl

/-- Every `GL`-frame is irreflexive. -/
theorem IsGLFrame.isIrrefl {F : KripkeFrame.{u}} (h : F.IsGLFrame) : F.IsIrrefl :=
  fun x ↦ h.2.irrefl.irrefl x

/-- Every `GL`-frame is antisymmetric (as it admits no 2-cycles). -/
theorem IsGLFrame.isAntisymm {F : KripkeFrame.{u}} (h : F.IsGLFrame) : F.IsAntisymm :=
  fun x _ hxy hyx ↦ False.elim (h.isIrrefl.irrefl x (h.1.trans hxy hyx))

end KripkeFrame

/-! ### Product frames -/

namespace KripkeFrame

/-- Product 2-frame `F × G` of a Kripke frame `F` and an `S5`-frame `(G.World, G.rel)`. -/
def prod (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel) :
    TwoFrame.{max u v} where
  World := F.World × G.World
  R p q := F.rel p.1 q.1 ∧ p.2 = q.2
  E p q := p.1 = q.1 ∧ G.rel p.2 q.2
  equiv_E :=
    ⟨fun p ↦ ⟨rfl, hE.refl p.2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h1.symm, hE.symm h2⟩,
     fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.trans h3, hE.trans h2 h4⟩⟩

/-- Definitional expansion of `KripkeFrame.prod`. -/
lemma prod_def (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel) :
    F.prod G hE =
      { World := F.World × G.World
        R := fun p q ↦ F.rel p.1 q.1 ∧ p.2 = q.2
        E := fun p q ↦ p.1 = q.1 ∧ G.rel p.2 q.2
        equiv_E := (F.prod G hE).equiv_E } := rfl
/-- Underlying world type of `F.prod G hE` is `F.World × G.World`. -/
theorem prod_world (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel) :
    (F.prod G hE).World = (F.World × G.World) := rfl
/-- Characterization of horizontal accessibility `R` in `F.prod G hE`. -/
@[simp] theorem prod_R (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel)
    (p q : F.World × G.World) :
    (F.prod G hE).R p q ↔ F.rel p.1 q.1 ∧ p.2 = q.2 := Iff.rfl
/-- Characterization of vertical equivalence `E` in `F.prod G hE`. -/
@[simp] theorem prod_E (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel)
    (p q : F.World × G.World) :
    (F.prod G hE).E p q ↔ p.1 = q.1 ∧ G.rel p.2 q.2 := Iff.rfl

/-- Total `S5`-frame `(D, D × D)` on a domain type `D`. -/
def totalS5 (D : Type u) : KripkeFrame.{u} := ⟨D, fun _ _ ↦ True⟩
/-- Definitional expansion of `KripkeFrame.totalS5`. -/
lemma totalS5_def (D : Type u) : totalS5 D = ⟨D, fun _ _ ↦ True⟩ := rfl
/-- Underlying world type of `totalS5 D` is `D`. -/
theorem totalS5_world (D : Type u) : (totalS5 D).World = D := rfl
/-- Every pair of worlds in `totalS5 D` is related. -/
@[simp] theorem totalS5_rel (D : Type u) (x y : D) : (totalS5 D).rel x y ↔ True := Iff.rfl
/-- Accessibility on `totalS5 D` is an equivalence relation. -/
theorem equivalence_totalS5 {D : Type u} : Equivalence (totalS5 D).rel :=
  ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

end KripkeFrame

/-! ### Left/Right commutativity, derived relation Q, and monadic frame classes -/

namespace TwoFrame

/-- Left commutativity `(LC)`: `a E b` and `b R c` imply `∃ d, a R d ∧ d E c`. -/
def LeftComm (F : TwoFrame.{u}) : Prop :=
  ∀ a b c : F.World, F.E a b → F.R b c → ∃ d : F.World, F.R a d ∧ F.E d c
/-- Definitional expansion of `TwoFrame.LeftComm`. -/
lemma leftComm_def (F : TwoFrame.{u}) :
    F.LeftComm = ∀ a b c : F.World, F.E a b → F.R b c → ∃ d : F.World, F.R a d ∧ F.E d c := rfl
/-- Unfolding characterization of `TwoFrame.LeftComm`. -/
theorem leftComm_iff (F : TwoFrame.{u}) :
    F.LeftComm ↔ ∀ a b c : F.World, F.E a b → F.R b c → ∃ d : F.World, F.R a d ∧ F.E d c :=
  Iff.rfl

/-- Right commutativity `(RC)`: `a R b` and `b E c` imply `∃ d, a E d ∧ d R c`. -/
def RightComm (F : TwoFrame.{u}) : Prop :=
  ∀ a b c : F.World, F.R a b → F.E b c → ∃ d : F.World, F.E a d ∧ F.R d c
/-- Definitional expansion of `TwoFrame.RightComm`. -/
lemma rightComm_def (F : TwoFrame.{u}) :
    F.RightComm = ∀ a b c : F.World, F.R a b → F.E b c → ∃ d : F.World, F.E a d ∧ F.R d c := rfl
/-- Unfolding characterization of `TwoFrame.RightComm`. -/
theorem rightComm_iff (F : TwoFrame.{u}) :
    F.RightComm ↔ ∀ a b c : F.World, F.R a b → F.E b c → ∃ d : F.World, F.E a d ∧ F.R d c :=
  Iff.rfl

/-- An `MK`-frame is a 2-frame satisfying left commutativity. -/
def IsMKFrame (F : TwoFrame.{u}) : Prop := F.LeftComm
/-- Definitional expansion of `TwoFrame.IsMKFrame`. -/
lemma isMKFrame_def (F : TwoFrame.{u}) : F.IsMKFrame = F.LeftComm := rfl
/-- Characterization of `TwoFrame.IsMKFrame`. -/
@[simp] theorem isMKFrame_iff (F : TwoFrame.{u}) : F.IsMKFrame ↔ F.LeftComm := Iff.rfl

/-- An `MKB`-frame is a 2-frame satisfying both left and right commutativity. -/
def IsMKBFrame (F : TwoFrame.{u}) : Prop := F.LeftComm ∧ F.RightComm
/-- Definitional expansion of `TwoFrame.IsMKBFrame`. -/
lemma isMKBFrame_def (F : TwoFrame.{u}) : F.IsMKBFrame = (F.LeftComm ∧ F.RightComm) := rfl
/-- Characterization of `TwoFrame.IsMKBFrame`. -/
@[simp] theorem isMKBFrame_iff (F : TwoFrame.{u}) :
    F.IsMKBFrame ↔ F.LeftComm ∧ F.RightComm := Iff.rfl

/-- Derived composition relation `Q = R ∘ E` on a 2-frame. -/
def Q (F : TwoFrame.{u}) (x y : F.World) : Prop := ∃ z : F.World, F.R x z ∧ F.E z y
/-- Definitional expansion of `TwoFrame.Q`. -/
lemma Q_def (F : TwoFrame.{u}) (x y : F.World) :
    F.Q x y = ∃ z : F.World, F.R x z ∧ F.E z y := rfl
/-- Unfolding characterization of `TwoFrame.Q`. -/
theorem Q_iff (F : TwoFrame.{u}) (x y : F.World) :
    F.Q x y ↔ ∃ z : F.World, F.R x z ∧ F.E z y := Iff.rfl

/-- `R` is contained in `Q = R ∘ E`. -/
theorem Q_of_R {F : TwoFrame.{u}} {x y : F.World} (h : F.R x y) : F.Q x y :=
  ⟨y, h, F.E_refl y⟩
/-- When `R` is reflexive, `E` is contained in `Q = R ∘ E`. -/
theorem Q_of_E_of_refl {F : TwoFrame.{u}} (hRefl : F.toKripkeFrame.IsRefl)
    {x y : F.World} (h : F.E x y) : F.Q x y := ⟨x, hRefl x, h⟩
/-- When `R` is reflexive, `Q` is reflexive. -/
theorem Q_refl_of_refl {F : TwoFrame.{u}} (hRefl : F.toKripkeFrame.IsRefl) (x : F.World) :
    F.Q x x := Q_of_R (hRefl x)
/-- Right composition with `E` preserves `Q`: `Q ∘ E ⊆ Q`. -/
theorem Q_comp_E {F : TwoFrame.{u}} {x y z : F.World} (hxy : F.Q x y) (hyz : F.E y z) :
    F.Q x z :=
  let ⟨w, hxw, hwy⟩ := hxy
  ⟨w, hxw, F.E_trans hwy hyz⟩
/-- Under left commutativity, left composition with `E` preserves `Q`: `E ∘ Q ⊆ Q`. -/
theorem E_comp_Q {F : TwoFrame.{u}} (hLC : F.LeftComm) {x y z : F.World}
    (hxy : F.E x y) (hyz : F.Q y z) : F.Q x z :=
  let ⟨w, hyw, hwz⟩ := hyz
  let ⟨d, hxd, hdw⟩ := hLC x y w hxy hyw
  ⟨d, hxd, F.E_trans hdw hwz⟩
/-- Under left commutativity and transitivity of `R`, `Q` is transitive. -/
theorem Q_trans {F : TwoFrame.{u}} (hLC : F.LeftComm) (hT : F.toKripkeFrame.IsTrans)
    {x y z : F.World} (hxy : F.Q x y) (hyz : F.Q y z) : F.Q x z :=
  let ⟨u, hxu, huy⟩ := hxy
  let ⟨v, hyv, hvz⟩ := hyz
  let ⟨d, hud, hdv⟩ := hLC u y v huy hyv
  ⟨d, hT.trans hxu hud, F.E_trans hdv hvz⟩
/-- `Q` is invariant under `E` on both arguments when `F` is left-commutative. -/
theorem Q_eq_of_E {F : TwoFrame.{u}} (hLC : F.LeftComm) {x₁ x₂ y₁ y₂ : F.World}
    (hx : F.E x₁ x₂) (hy : F.E y₁ y₂) : F.Q x₁ y₁ = F.Q x₂ y₂ :=
  propext
    ⟨fun h ↦ Q_comp_E (E_comp_Q hLC (F.E_symm hx) h) hy,
     fun h ↦ Q_comp_E (E_comp_Q hLC hx h) (F.E_symm hy)⟩

/-- An `MS4`-frame is an `MK`-frame with reflexive and transitive `R`. -/
def IsMS4Frame (F : TwoFrame.{u}) : Prop :=
  F.IsMKFrame ∧ F.toKripkeFrame.IsRefl ∧ F.toKripkeFrame.IsTrans
/-- Definitional expansion of `TwoFrame.IsMS4Frame`. -/
lemma isMS4Frame_def (F : TwoFrame.{u}) :
    F.IsMS4Frame = (F.IsMKFrame ∧ F.toKripkeFrame.IsRefl ∧ F.toKripkeFrame.IsTrans) := rfl
/-- Unfolding characterization of `TwoFrame.IsMS4Frame`. -/
theorem isMS4Frame_iff (F : TwoFrame.{u}) :
    F.IsMS4Frame ↔ F.IsMKFrame ∧ F.toKripkeFrame.IsRefl ∧ F.toKripkeFrame.IsTrans := Iff.rfl

/-- An `MS4B`-frame is an `MKB`-frame with reflexive and transitive `R`. -/
def IsMS4BFrame (F : TwoFrame.{u}) : Prop :=
  F.IsMKBFrame ∧ F.toKripkeFrame.IsRefl ∧ F.toKripkeFrame.IsTrans
/-- Definitional expansion of `TwoFrame.IsMS4BFrame`. -/
lemma isMS4BFrame_def (F : TwoFrame.{u}) :
    F.IsMS4BFrame = (F.IsMKBFrame ∧ F.toKripkeFrame.IsRefl ∧ F.toKripkeFrame.IsTrans) := rfl
/-- Unfolding characterization of `TwoFrame.IsMS4BFrame`. -/
theorem isMS4BFrame_iff (F : TwoFrame.{u}) :
    F.IsMS4BFrame ↔ F.IsMKBFrame ∧ F.toKripkeFrame.IsRefl ∧ F.toKripkeFrame.IsTrans := Iff.rfl

/-- An `MGrz`-frame is an `MK`-frame whose underlying Kripke frame is a `Grz`-frame. -/
def IsMGrzFrame (F : TwoFrame.{u}) : Prop := F.IsMKFrame ∧ F.toKripkeFrame.IsGrzFrame
/-- Definitional expansion of `TwoFrame.IsMGrzFrame`. -/
lemma isMGrzFrame_def (F : TwoFrame.{u}) :
    F.IsMGrzFrame = (F.IsMKFrame ∧ F.toKripkeFrame.IsGrzFrame) := rfl
/-- Unfolding characterization of `TwoFrame.IsMGrzFrame`. -/
theorem isMGrzFrame_iff (F : TwoFrame.{u}) :
    F.IsMGrzFrame ↔ F.IsMKFrame ∧ F.toKripkeFrame.IsGrzFrame := Iff.rfl

/-- An `MGrzB`-frame is an `MKB`-frame whose underlying Kripke frame is a `Grz`-frame. -/
def IsMGrzBFrame (F : TwoFrame.{u}) : Prop := F.IsMKBFrame ∧ F.toKripkeFrame.IsGrzFrame
/-- Definitional expansion of `TwoFrame.IsMGrzBFrame`. -/
lemma isMGrzBFrame_def (F : TwoFrame.{u}) :
    F.IsMGrzBFrame = (F.IsMKBFrame ∧ F.toKripkeFrame.IsGrzFrame) := rfl
/-- Unfolding characterization of `TwoFrame.IsMGrzBFrame`. -/
theorem isMGrzBFrame_iff (F : TwoFrame.{u}) :
    F.IsMGrzBFrame ↔ F.IsMKBFrame ∧ F.toKripkeFrame.IsGrzFrame := Iff.rfl

/-- An `MGL`-frame is an `MK`-frame whose underlying Kripke frame is a `GL`-frame. -/
def IsMGLFrame (F : TwoFrame.{u}) : Prop := F.IsMKFrame ∧ F.toKripkeFrame.IsGLFrame
/-- Definitional expansion of `TwoFrame.IsMGLFrame`. -/
lemma isMGLFrame_def (F : TwoFrame.{u}) :
    F.IsMGLFrame = (F.IsMKFrame ∧ F.toKripkeFrame.IsGLFrame) := rfl
/-- Unfolding characterization of `TwoFrame.IsMGLFrame`. -/
theorem isMGLFrame_iff (F : TwoFrame.{u}) :
    F.IsMGLFrame ↔ F.IsMKFrame ∧ F.toKripkeFrame.IsGLFrame := Iff.rfl

/-- An `MGLB`-frame is an `MKB`-frame whose underlying Kripke frame is a `GL`-frame. -/
def IsMGLBFrame (F : TwoFrame.{u}) : Prop := F.IsMKBFrame ∧ F.toKripkeFrame.IsGLFrame
/-- Definitional expansion of `TwoFrame.IsMGLBFrame`. -/
lemma isMGLBFrame_def (F : TwoFrame.{u}) :
    F.IsMGLBFrame = (F.IsMKBFrame ∧ F.toKripkeFrame.IsGLFrame) := rfl
/-- Unfolding characterization of `TwoFrame.IsMGLBFrame`. -/
theorem isMGLBFrame_iff (F : TwoFrame.{u}) :
    F.IsMGLBFrame ↔ F.IsMKBFrame ∧ F.toKripkeFrame.IsGLFrame := Iff.rfl

/-- Every `MS4B`-frame is an `MS4`-frame. -/
theorem IsMS4BFrame.isMS4Frame {F : TwoFrame.{u}} (h : F.IsMS4BFrame) : F.IsMS4Frame :=
  ⟨h.1.1, h.2⟩
/-- Every `MGrz`-frame is an `MS4`-frame. -/
theorem IsMGrzFrame.isMS4Frame {F : TwoFrame.{u}} (h : F.IsMGrzFrame) : F.IsMS4Frame :=
  ⟨h.1, h.2.1, h.2.2.1⟩
/-- Every `MGrzB`-frame is an `MGrz`-frame. -/
theorem IsMGrzBFrame.isMGrzFrame {F : TwoFrame.{u}} (h : F.IsMGrzBFrame) : F.IsMGrzFrame :=
  ⟨h.1.1, h.2⟩
/-- Every `MGrzB`-frame is an `MS4B`-frame. -/
theorem IsMGrzBFrame.isMS4BFrame {F : TwoFrame.{u}} (h : F.IsMGrzBFrame) : F.IsMS4BFrame :=
  ⟨h.1, h.2.1, h.2.2.1⟩
/-- Every `MGLB`-frame is an `MGL`-frame. -/
theorem IsMGLBFrame.isMGLFrame {F : TwoFrame.{u}} (h : F.IsMGLBFrame) : F.IsMGLFrame :=
  ⟨h.1.1, h.2⟩

end TwoFrame

namespace KripkeFrame

/-- Every product frame `F.prod G hE` satisfies left commutativity. -/
theorem prod_leftComm (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel) :
    (F.prod G hE).LeftComm := by
  intro a b c ⟨hab1, hab2⟩ ⟨hbc1, hbc2⟩
  exact ⟨(c.1, a.2), ⟨hab1 ▸ hbc1, rfl⟩, ⟨rfl, hbc2 ▸ hab2⟩⟩

/-- Every product frame `F.prod G hE` satisfies right commutativity. -/
theorem prod_rightComm (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel) :
    (F.prod G hE).RightComm := by
  intro a b c ⟨hab1, hab2⟩ ⟨hbc1, hbc2⟩
  exact ⟨(a.1, c.2), ⟨rfl, hab2 ▸ hbc2⟩, ⟨hbc1 ▸ hab1, rfl⟩⟩

/-- Every product frame `F.prod G hE` is an `MKB`-frame. -/
theorem prod_isMKBFrame (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel) :
    (F.prod G hE).IsMKBFrame := ⟨F.prod_leftComm G hE, F.prod_rightComm G hE⟩

end KripkeFrame

/-! ### Strict chains, depth, and relational iteration -/

namespace KripkeFrame

/-- A sequence `c : Fin k → F.World` is a strict chain in `F` if `F.rel (c i) (c (i + 1))` and
`¬ F.rel (c (i + 1)) (c i)` for all `i + 1 < k`. -/
def IsStrictChain (F : KripkeFrame.{u}) {k : ℕ} (c : Fin k → F.World) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < k),
    F.rel (c ⟨i, Nat.lt_of_succ_lt hi⟩) (c ⟨i + 1, hi⟩) ∧
      ¬ F.rel (c ⟨i + 1, hi⟩) (c ⟨i, Nat.lt_of_succ_lt hi⟩)

/-- Definitional expansion of `KripkeFrame.IsStrictChain`. -/
lemma isStrictChain_def (F : KripkeFrame.{u}) {k : ℕ} (c : Fin k → F.World) :
    F.IsStrictChain c =
      ∀ (i : ℕ) (hi : i + 1 < k),
        F.rel (c ⟨i, Nat.lt_of_succ_lt hi⟩) (c ⟨i + 1, hi⟩) ∧
          ¬ F.rel (c ⟨i + 1, hi⟩) (c ⟨i, Nat.lt_of_succ_lt hi⟩) := rfl

/-- Unfolding characterization of `KripkeFrame.IsStrictChain`. -/
theorem isStrictChain_iff (F : KripkeFrame.{u}) {k : ℕ} (c : Fin k → F.World) :
    F.IsStrictChain c ↔
      ∀ (i : ℕ) (hi : i + 1 < k),
        F.rel (c ⟨i, Nat.lt_of_succ_lt hi⟩) (c ⟨i + 1, hi⟩) ∧
          ¬ F.rel (c ⟨i + 1, hi⟩) (c ⟨i, Nat.lt_of_succ_lt hi⟩) := Iff.rfl

private theorem isStrictChain_rel_aux {F : KripkeFrame.{u}} (hT : F.IsTrans) {k : ℕ}
    {c : Fin k → F.World} (hc : F.IsStrictChain c) (i : Fin k) :
    ∀ (m : ℕ) (hm : m < k), i.1 < m → F.rel (c i) (c ⟨m, hm⟩)
  | 0, _, him => absurd him (Nat.not_lt_zero _)
  | m + 1, hm, him => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp him) with hlt | heq
    · exact hT.trans (isStrictChain_rel_aux hT hc i m (Nat.lt_of_succ_lt hm) hlt) (hc m hm).1
    · have hi : i = ⟨m, Nat.lt_of_succ_lt hm⟩ := Fin.ext heq
      rw [hi]
      exact (hc m hm).1

/-- In a transitive frame, any strict chain satisfies `F.rel (c i) (c j)` whenever `i < j`. -/
theorem IsStrictChain.rel_of_lt {F : KripkeFrame.{u}} (hT : F.IsTrans) {k : ℕ}
    {c : Fin k → F.World} (hc : F.IsStrictChain c) {i j : Fin k} (hij : i < j) :
    F.rel (c i) (c j) := by
  have h := isStrictChain_rel_aux hT hc i j.1 j.2 hij
  simpa using h

/-- In a transitive frame, any strict chain satisfies `¬ F.rel (c j) (c i)` whenever `i < j`. -/
theorem IsStrictChain.not_rel_of_lt {F : KripkeFrame.{u}} (hT : F.IsTrans) {k : ℕ}
    {c : Fin k → F.World} (hc : F.IsStrictChain c) {i j : Fin k} (hij : i < j) :
    ¬ F.rel (c j) (c i) := by
  intro hji
  have hi1 : i.1 + 1 < k := Nat.lt_of_le_of_lt hij j.2
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hij) with hlt | heq
  · have h1j : F.rel (c ⟨i.1 + 1, hi1⟩) (c j) := hc.rel_of_lt hT hlt
    have h1i : F.rel (c ⟨i.1 + 1, hi1⟩) (c i) := hT.trans h1j hji
    exact (hc i.1 hi1).2 h1i
  · have hj_eq : c j = c ⟨i.1 + 1, hi1⟩ := congrArg c (Fin.ext heq.symm)
    rw [hj_eq] at hji
    exact (hc i.1 hi1).2 hji

/-- In a transitive frame, every strict chain `c : Fin k → F.World` is injective. -/
theorem IsStrictChain.injective {F : KripkeFrame.{u}} (hT : F.IsTrans) {k : ℕ}
    {c : Fin k → F.World} (hc : F.IsStrictChain c) : Function.Injective c := by
  intro i j hcij
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : F.rel (c j) (c j) := by simpa [hcij] using hc.rel_of_lt hT hij
    have h2 : ¬ F.rel (c j) (c j) := by simpa [hcij] using hc.not_rel_of_lt hT hij
    exact absurd h1 h2
  · rfl
  · have h1 : F.rel (c j) (c j) := by simpa [hcij] using hc.rel_of_lt hT hji
    have h2 : ¬ F.rel (c j) (c j) := by simpa [hcij] using hc.not_rel_of_lt hT hji
    exact absurd h1 h2

/-- In a transitive frame, the finite image of a strict chain `c : Fin k → F.World` has
cardinality `k`. -/
theorem IsStrictChain.card_image {F : KripkeFrame.{u}} (hT : F.IsTrans)
    {k : ℕ} {c : Fin k → F.World} (hc : F.IsStrictChain c) [DecidableEq F.World] :
    (Finset.image c Finset.univ).card = k := by
  rw [Finset.card_image_of_injective _ (hc.injective hT), Finset.card_fin]

/-- Frame `F` has depth at most `n` if every strict chain in `F` has length `≤ n`. -/
def DepthLe (F : KripkeFrame.{u}) (n : ℕ) : Prop :=
  ∀ k : ℕ, ∀ c : Fin k → F.World, F.IsStrictChain c → k ≤ n

/-- Definitional expansion of `KripkeFrame.DepthLe`. -/
lemma depthLe_def (F : KripkeFrame.{u}) (n : ℕ) :
    F.DepthLe n = ∀ k : ℕ, ∀ c : Fin k → F.World, F.IsStrictChain c → k ≤ n := rfl

/-- Unfolding characterization of `KripkeFrame.DepthLe`. -/
theorem depthLe_iff (F : KripkeFrame.{u}) (n : ℕ) :
    F.DepthLe n ↔ ∀ k : ℕ, ∀ c : Fin k → F.World, F.IsStrictChain c → k ≤ n := Iff.rfl

/-- Frame `F` has depth `n` if it admits a strict chain of length `n` and has depth `≤ n`. -/
def HasDepth (F : KripkeFrame.{u}) (n : ℕ) : Prop :=
  (∃ c : Fin n → F.World, F.IsStrictChain c) ∧ F.DepthLe n

/-- Definitional expansion of `KripkeFrame.HasDepth`. -/
lemma hasDepth_def (F : KripkeFrame.{u}) (n : ℕ) :
    F.HasDepth n = ((∃ c : Fin n → F.World, F.IsStrictChain c) ∧ F.DepthLe n) := rfl

/-- Unfolding characterization of `KripkeFrame.HasDepth`. -/
theorem hasDepth_iff (F : KripkeFrame.{u}) (n : ℕ) :
    F.HasDepth n ↔ (∃ c : Fin n → F.World, F.IsStrictChain c) ∧ F.DepthLe n := Iff.rfl

/-- Monotonicity of `KripkeFrame.DepthLe` in the depth bound. -/
theorem depthLe_mono {F : KripkeFrame.{u}} {m n : ℕ} (hmn : m ≤ n) (hm : F.DepthLe m) :
    F.DepthLe n := fun k c hc ↦ (hm k c hc).trans hmn

/-- Any frame of depth at most `n` has a well-defined exact depth `m ≤ n`. -/
theorem exists_hasDepth_of_depthLe {F : KripkeFrame.{u}} {n : ℕ} (h : F.DepthLe n) :
    ∃ m : ℕ, m ≤ n ∧ F.HasDepth m := by
  classical
  have hex : ∃ m : ℕ, F.DepthLe m := ⟨n, h⟩
  let m := Nat.find hex
  have hm_le : m ≤ n := Nat.find_min' hex h
  have hm_depth : F.DepthLe m := Nat.find_spec hex
  refine ⟨m, hm_le, ?_, hm_depth⟩
  cases hm : m with
  | zero =>
    refine ⟨Fin.elim0, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
  | succ m' =>
    have hlt : m' < Nat.find hex := by change m' < m; rw [hm]; exact Nat.lt_succ_self m'
    have hnot : ¬ F.DepthLe m' := Nat.find_min hex hlt
    rw [depthLe_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨k, c, hc, hk⟩
    exact ⟨fun i ↦ c ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, fun i hi ↦ hc i (Nat.lt_of_lt_of_le hi hk)⟩

/-- Every finite transitive frame has depth at most `Nat.card F.World`. -/
theorem depthLe_of_finite_trans {F : KripkeFrame.{u}} (hT : F.IsTrans) [Finite F.World] :
    F.DepthLe (Nat.card F.World) := by
  intro k c hc
  have hle := Nat.card_le_card_of_injective c (hc.injective hT)
  rwa [Nat.card_fin] at hle

/-- Every finite transitive frame has a finite exact depth. -/
theorem exists_hasDepth_of_finite_trans {F : KripkeFrame.{u}} (hT : F.IsTrans) [Finite F.World] :
    ∃ n : ℕ, F.HasDepth n :=
  let ⟨n, _, hn⟩ := exists_hasDepth_of_depthLe (depthLe_of_finite_trans hT)
  ⟨n, hn⟩

/-- A poset frame with bounded depth `n` is a `Grz`-frame (Noetherian poset). -/
theorem isGrzFrame_of_poset_depthLe {F : KripkeFrame.{u}} {n : ℕ}
    (h : F.IsRefl ∧ F.IsTrans ∧ F.IsAntisymm ∧ F.DepthLe n) : F.IsGrzFrame := by
  refine ⟨h.1, h.2.1, h.2.2.1, wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ ↦ ?_⟩⟩
  let c : Fin (n + 1) → F.World := fun i ↦ f i.1
  have hc : F.IsStrictChain c :=
    fun i hi ↦ ⟨(hf i).1, fun hrel ↦ (hf i).2 (h.2.2.1.antisymm (hf i).1 hrel)⟩
  exact absurd (h.2.2.2 (n + 1) c hc) (Nat.not_succ_le_self n)

/-- A transitive irreflexive frame with bounded depth `n` is a `GL`-frame. -/
theorem isGLFrame_of_trans_irrefl_depthLe {F : KripkeFrame.{u}} {n : ℕ}
    (h : F.IsTrans ∧ F.IsIrrefl ∧ F.DepthLe n) : F.IsGLFrame := by
  refine ⟨h.1, wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ ↦ ?_⟩⟩
  let c : Fin (n + 1) → F.World := fun i ↦ f i.1
  have hc : F.IsStrictChain c :=
    fun i hi ↦ ⟨hf i, fun hrel ↦ h.2.1.irrefl (f i) (h.1.trans (hf i) hrel)⟩
  exact absurd (h.2.2 (n + 1) c hc) (Nat.not_succ_le_self n)

/-- `n`-step relational composition `R^n` on a Kripke frame. -/
def relIter (F : KripkeFrame.{u}) : ℕ → F.World → F.World → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z : F.World, F.rel x z ∧ F.relIter n z y

/-- Base case `n = 0` for `KripkeFrame.relIter`: `R^0` is equality. -/
@[simp] theorem relIter_zero (F : KripkeFrame.{u}) (x y : F.World) :
    F.relIter 0 x y ↔ x = y := Iff.rfl

/-- Step case `n + 1` for `KripkeFrame.relIter`. -/
@[simp] theorem relIter_succ (F : KripkeFrame.{u}) (n : ℕ) (x y : F.World) :
    F.relIter (n + 1) x y ↔ ∃ z : F.World, F.rel x z ∧ F.relIter n z y := Iff.rfl

/-- One-step iteration `R^1` coincides with `F.rel`. -/
theorem relIter_one (F : KripkeFrame.{u}) (x y : F.World) :
    F.relIter 1 x y ↔ F.rel x y :=
  ⟨fun ⟨_, hxz, hzy⟩ ↦ hzy ▸ hxz, fun hxy ↦ ⟨y, hxy, rfl⟩⟩

private theorem relIter_chain {F : KripkeFrame.{u}} :
    ∀ (m : ℕ) (x y : F.World), F.relIter m x y →
      ∃ c : Fin (m + 1) → F.World, c 0 = x ∧
        ∀ (i : ℕ) (hi : i + 1 < m + 1),
          F.rel (c ⟨i, Nat.lt_of_succ_lt hi⟩) (c ⟨i + 1, hi⟩)
  | 0, x, _, _ =>
    ⟨fun _ ↦ x, rfl, fun _ hi ↦ False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))⟩
  | m + 1, x, y, ⟨z, hxz, hzy⟩ => by
    obtain ⟨c', hc0, hc'⟩ := relIter_chain m z y hzy
    let c : Fin (m + 2) → F.World := fun i ↦ if h : i.1 = 0 then x else c' ⟨i.1 - 1, by omega⟩
    refine ⟨c, by simp [c], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      have hc0_eq : c ⟨0, Nat.lt_of_succ_lt hi⟩ = x := by simp [c]
      have hc1_eq : c ⟨1, hi⟩ = z := by simpa [c] using hc0
      rw [hc0_eq, hc1_eq]
      exact hxz
    | succ j =>
      have hij : j + 1 < m + 1 := Nat.lt_of_succ_lt_succ hi
      have hcL : c ⟨j + 1, Nat.lt_of_succ_lt hi⟩ = c' ⟨j, Nat.lt_of_succ_lt hij⟩ := by simp [c]
      have hcR : c ⟨j + 2, hi⟩ = c' ⟨j + 1, hij⟩ := by simp [c]
      rw [hcL, hcR]
      exact hc' j hij

private theorem isStrictChain_relIter_aux {F : KripkeFrame.{u}} {k : ℕ} {c : Fin k → F.World}
    (hc : F.IsStrictChain c) :
    ∀ (m a b : ℕ), a + m = b → ∀ (ha : a < k) (hb : b < k),
      F.relIter m (c ⟨a, ha⟩) (c ⟨b, hb⟩)
  | 0, a, b, hab, ha, hb => by
    simp only [Nat.add_zero] at hab
    subst hab
    rfl
  | m + 1, a, b, hab, ha, hb => by
    have ha1 : a + 1 < k := by omega
    exact ⟨c ⟨a + 1, ha1⟩, (hc a ha1).1,
      isStrictChain_relIter_aux hc m (a + 1) b (by omega) ha1 hb⟩

private theorem relIter_self_of_rel {F : KripkeFrame.{u}} {x : F.World} (hxx : F.rel x x) :
    ∀ k : ℕ, F.relIter k x x
  | 0 => rfl
  | k + 1 => ⟨x, hxx, relIter_self_of_rel hxx k⟩

/-- In a transitive frame, irreflexivity together with depth `≤ n` holds iff `R^n = ∅`. -/
theorem isIrrefl_and_depthLe_iff_relIter_empty {F : KripkeFrame.{u}} (hT : F.IsTrans) (n : ℕ) :
    (F.IsIrrefl ∧ F.DepthLe n) ↔ ∀ x y : F.World, ¬ F.relIter n x y := by
  constructor
  · rintro ⟨hIrrefl, hDepth⟩ x y hIter
    obtain ⟨c, -, hc⟩ := relIter_chain n x y hIter
    have hcStrict : F.IsStrictChain c :=
      fun i hi ↦ ⟨hc i hi, fun hrel ↦ hIrrefl.irrefl _ (hT.trans (hc i hi) hrel)⟩
    exact absurd (hDepth (n + 1) c hcStrict) (Nat.not_succ_le_self n)
  · intro hEmpty
    refine ⟨fun x hxx ↦ hEmpty x x (relIter_self_of_rel hxx n), fun k c hc ↦ ?_⟩
    by_contra hk
    have hnk : n < k := Nat.lt_of_not_le hk
    have h0k : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le n) hnk
    exact hEmpty (c ⟨0, h0k⟩) (c ⟨n, hnk⟩)
      (isStrictChain_relIter_aux hc n 0 n (Nat.zero_add n) h0k hnk)

end KripkeFrame

namespace TwoFrame

/-- Lifting of `KripkeFrame.IsStrictChain` to 2-frames. -/
def IsStrictChain (F : TwoFrame.{u}) {k : ℕ} (c : Fin k → F.World) : Prop :=
  F.toKripkeFrame.IsStrictChain c

/-- Definitional expansion of `TwoFrame.IsStrictChain`. -/
lemma isStrictChain_def (F : TwoFrame.{u}) {k : ℕ} (c : Fin k → F.World) :
    F.IsStrictChain c = F.toKripkeFrame.IsStrictChain c := rfl

/-- Characterization of `TwoFrame.IsStrictChain` via `F.toKripkeFrame`. -/
@[simp] theorem isStrictChain_iff (F : TwoFrame.{u}) {k : ℕ} (c : Fin k → F.World) :
    F.IsStrictChain c ↔ F.toKripkeFrame.IsStrictChain c := Iff.rfl

/-- Lifting of `KripkeFrame.DepthLe` to 2-frames. -/
def DepthLe (F : TwoFrame.{u}) (n : ℕ) : Prop := F.toKripkeFrame.DepthLe n

/-- Definitional expansion of `TwoFrame.DepthLe`. -/
lemma depthLe_def (F : TwoFrame.{u}) (n : ℕ) : F.DepthLe n = F.toKripkeFrame.DepthLe n := rfl

/-- Characterization of `TwoFrame.DepthLe` via `F.toKripkeFrame`. -/
@[simp] theorem depthLe_iff (F : TwoFrame.{u}) (n : ℕ) :
    F.DepthLe n ↔ F.toKripkeFrame.DepthLe n := Iff.rfl

/-- Lifting of `KripkeFrame.HasDepth` to 2-frames. -/
def HasDepth (F : TwoFrame.{u}) (n : ℕ) : Prop := F.toKripkeFrame.HasDepth n

/-- Definitional expansion of `TwoFrame.HasDepth`. -/
lemma hasDepth_def (F : TwoFrame.{u}) (n : ℕ) : F.HasDepth n = F.toKripkeFrame.HasDepth n := rfl

/-- Characterization of `TwoFrame.HasDepth` via `F.toKripkeFrame`. -/
@[simp] theorem hasDepth_iff (F : TwoFrame.{u}) (n : ℕ) :
    F.HasDepth n ↔ F.toKripkeFrame.HasDepth n := Iff.rfl

/-- Every finite transitive 2-frame has depth at most `Nat.card F.World`. -/
theorem depthLe_of_finite_trans {F : TwoFrame.{u}} (hT : F.toKripkeFrame.IsTrans)
    [Finite F.World] : F.DepthLe (Nat.card F.World) :=
  @KripkeFrame.depthLe_of_finite_trans F.toKripkeFrame hT ‹Finite F.World›

/-- Every finite transitive 2-frame has a finite exact depth. -/
theorem exists_hasDepth_of_finite_trans {F : TwoFrame.{u}} (hT : F.toKripkeFrame.IsTrans)
    [Finite F.World] : ∃ n : ℕ, F.HasDepth n :=
  @KripkeFrame.exists_hasDepth_of_finite_trans F.toKripkeFrame hT ‹Finite F.World›

end TwoFrame

/-! ### Clean clusters, dirty-cluster counterexample, and reflexivization/irreflexivization -/

namespace TwoFrame

/-- A 2-frame `F` has clean `E`-clusters if no distinct `E`-related points are `R`-related. -/
def HasCleanClusters (F : TwoFrame.{u}) : Prop :=
  ∀ u v : F.World, F.E u v → F.R u v → u = v

/-- Definitional expansion of `TwoFrame.HasCleanClusters`. -/
lemma hasCleanClusters_def (F : TwoFrame.{u}) :
    F.HasCleanClusters = ∀ u v : F.World, F.E u v → F.R u v → u = v := rfl

/-- Unfolding characterization of `TwoFrame.HasCleanClusters`. -/
theorem hasCleanClusters_iff (F : TwoFrame.{u}) :
    F.HasCleanClusters ↔ ∀ u v : F.World, F.E u v → F.R u v → u = v := Iff.rfl

/-- Cluster-indexed characterization of `TwoFrame.HasCleanClusters`. -/
theorem hasCleanClusters_iff_forall_cluster (F : TwoFrame.{u}) :
    F.HasCleanClusters ↔ ∀ x u v : F.World, F.E x u → F.E x v → F.R u v → u = v :=
  ⟨fun h _ u v hxu hxv huv ↦ h u v (F.E_trans (F.E_symm hxu) hxv) huv,
   fun h u v huv hR ↦ h u u v (F.E_refl u) huv hR⟩

/-- An `M+Grz`-frame is an `MGrz`-frame with clean `E`-clusters. -/
def IsMPlusGrzFrame (F : TwoFrame.{u}) : Prop := F.IsMGrzFrame ∧ F.HasCleanClusters

/-- Definitional expansion of `TwoFrame.IsMPlusGrzFrame`. -/
lemma isMPlusGrzFrame_def (F : TwoFrame.{u}) :
    F.IsMPlusGrzFrame = (F.IsMGrzFrame ∧ F.HasCleanClusters) := rfl

/-- Unfolding characterization of `TwoFrame.IsMPlusGrzFrame`. -/
theorem isMPlusGrzFrame_iff (F : TwoFrame.{u}) :
    F.IsMPlusGrzFrame ↔ F.IsMGrzFrame ∧ F.HasCleanClusters := Iff.rfl

/-- An `M+GrzB`-frame is an `MGrzB`-frame with clean `E`-clusters. -/
def IsMPlusGrzBFrame (F : TwoFrame.{u}) : Prop := F.IsMGrzBFrame ∧ F.HasCleanClusters

/-- Definitional expansion of `TwoFrame.IsMPlusGrzBFrame`. -/
lemma isMPlusGrzBFrame_def (F : TwoFrame.{u}) :
    F.IsMPlusGrzBFrame = (F.IsMGrzBFrame ∧ F.HasCleanClusters) := rfl

/-- Unfolding characterization of `TwoFrame.IsMPlusGrzBFrame`. -/
theorem isMPlusGrzBFrame_iff (F : TwoFrame.{u}) :
    F.IsMPlusGrzBFrame ↔ F.IsMGrzBFrame ∧ F.HasCleanClusters := Iff.rfl

/-- Every `M+GrzB`-frame is an `M+Grz`-frame. -/
theorem IsMPlusGrzBFrame.isMPlusGrzFrame {F : TwoFrame.{u}} (h : F.IsMPlusGrzBFrame) :
    F.IsMPlusGrzFrame := ⟨h.1.isMGrzFrame, h.2⟩

/-- In any `MGL`-frame, no two `E`-equivalent points can be `R`-related. -/
theorem not_R_of_E_of_isMGLFrame {F : TwoFrame.{u}} (hMGL : F.IsMGLFrame) :
    ∀ u v : F.World, F.E u v → ¬ F.R u v := by
  intro u v hE hR
  let P := { p : F.World × F.World // F.E p.1 p.2 ∧ F.R p.1 p.2 }
  let step : P → P := fun ⟨⟨a, b⟩, habE, habR⟩ ↦
    let hex := hMGL.1 b a b (F.E_symm habE) habR
    ⟨(b, hex.choose), F.E_symm hex.choose_spec.2, hex.choose_spec.1⟩
  let seq : ℕ → P := Nat.rec ⟨(u, v), hE, hR⟩ (fun _ cur ↦ step cur)
  exact (wellFounded_iff_isEmpty_descending_chain.mp hMGL.2.2).false
    ⟨fun n ↦ (seq n).1.1, fun n ↦ (seq n).2.2⟩

/-- Every `MGL`-frame automatically has clean `E`-clusters. -/
theorem hasCleanClusters_of_isMGLFrame {F : TwoFrame.{u}} (hMGL : F.IsMGLFrame) :
    F.HasCleanClusters :=
  fun u v hE hR ↦ False.elim (not_R_of_E_of_isMGLFrame hMGL u v hE hR)

end TwoFrame

namespace KripkeFrame

/-- Every product frame `F.prod G hE` has clean `E`-clusters. -/
theorem prod_hasCleanClusters (F : KripkeFrame.{u}) (G : KripkeFrame.{v})
    (hE : Equivalence G.rel) : (F.prod G hE).HasCleanClusters :=
  fun _ _ ⟨h1, _⟩ ⟨_, h2⟩ ↦ Prod.ext h1 h2

end KripkeFrame

/-- Two-point `MGrzB`-frame on `Bool` (`false ≤ true`, universal `E`) with a dirty cluster. -/
def dirtyClusterExample : TwoFrame.{0} where
  World := Bool
  R a b := a ≤ b
  E _ _ := True
  equiv_E := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

private theorem dirtyClusterExample_isTrans : dirtyClusterExample.toKripkeFrame.IsTrans := by
  intro a b c hab hbc
  dsimp [dirtyClusterExample] at hab hbc ⊢
  cases a <;> cases b <;> cases c <;> simp_all

/-- `dirtyClusterExample` is an `MGrzB`-frame. -/
theorem dirtyClusterExample_isMGrzBFrame : dirtyClusterExample.IsMGrzBFrame := by
  refine ⟨⟨fun a _ c _ _ ↦ ⟨a, ?_, trivial⟩, fun a b c _ _ ↦ ⟨c, trivial, ?_⟩⟩, ?_⟩
  · dsimp [dirtyClusterExample]; cases a <;> decide
  · dsimp [dirtyClusterExample]; cases c <;> decide
  · refine KripkeFrame.isGrzFrame_of_poset_depthLe (n := 2)
      ⟨fun a ↦ ?_, dirtyClusterExample_isTrans, fun a b hab hba ↦ ?_, ?_⟩
    · dsimp [dirtyClusterExample, TwoFrame.toKripkeFrame]; cases a <;> decide
    · dsimp [dirtyClusterExample, TwoFrame.toKripkeFrame] at hab hba
      cases a <;> cases b <;>
        first | rfl | exact absurd hab (by decide) | exact absurd hba (by decide)
    · have hle := @TwoFrame.depthLe_of_finite_trans dirtyClusterExample
        dirtyClusterExample_isTrans (inferInstanceAs (Finite Bool))
      change dirtyClusterExample.toKripkeFrame.DepthLe (Nat.card Bool) at hle
      simpa using hle

/-- `dirtyClusterExample` has exact depth `2`. -/
theorem dirtyClusterExample_hasDepth_two : dirtyClusterExample.HasDepth 2 := by
  refine ⟨⟨fun i ↦ decide (i.1 = 1), fun i hi ↦ ?_⟩, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    dsimp [dirtyClusterExample, TwoFrame.toKripkeFrame]
    exact ⟨by decide, by decide⟩
  · have hle := @TwoFrame.depthLe_of_finite_trans dirtyClusterExample
      dirtyClusterExample_isTrans (inferInstanceAs (Finite Bool))
    change dirtyClusterExample.toKripkeFrame.DepthLe (Nat.card Bool) at hle
    simpa using hle

/-- `dirtyClusterExample` fails to have clean `E`-clusters. -/
theorem dirtyClusterExample_not_hasCleanClusters : ¬ dirtyClusterExample.HasCleanClusters := by
  intro h
  exact Bool.false_ne_true (h false true trivial (by dsimp [dirtyClusterExample]; decide))

namespace KripkeFrame

/-- Reflexivization `F^r = (F.World, R ∪ Δ)` of a Kripke frame `F`. -/
def refl (F : KripkeFrame.{u}) : KripkeFrame.{u} := ⟨F.World, fun x y ↦ F.rel x y ∨ x = y⟩
/-- Definitional expansion of `KripkeFrame.refl`. -/
lemma refl_def (F : KripkeFrame.{u}) : F.refl = ⟨F.World, fun x y ↦ F.rel x y ∨ x = y⟩ := rfl
/-- Accessibility relation of `F.refl`. -/
@[simp] theorem refl_rel (F : KripkeFrame.{u}) (x y : F.World) :
    F.refl.rel x y ↔ F.rel x y ∨ x = y := Iff.rfl

/-- Irreflexivization `F^{ir} = (F.World, R \ Δ)` of a Kripke frame `F`. -/
def irrefl (F : KripkeFrame.{u}) : KripkeFrame.{u} := ⟨F.World, fun x y ↦ F.rel x y ∧ x ≠ y⟩
/-- Definitional expansion of `KripkeFrame.irrefl`. -/
lemma irrefl_def (F : KripkeFrame.{u}) : F.irrefl = ⟨F.World, fun x y ↦ F.rel x y ∧ x ≠ y⟩ := rfl
/-- Accessibility relation of `F.irrefl`. -/
@[simp] theorem irrefl_rel (F : KripkeFrame.{u}) (x y : F.World) :
    F.irrefl.rel x y ↔ F.rel x y ∧ x ≠ y := Iff.rfl

/-- The reflexivization `F.refl` is reflexive. -/
theorem refl_isRefl (F : KripkeFrame.{u}) : F.refl.IsRefl := fun _ ↦ Or.inr rfl
/-- The irreflexivization `F.irrefl` is irreflexive. -/
theorem irrefl_isIrrefl (F : KripkeFrame.{u}) : F.irrefl.IsIrrefl := fun _ h ↦ h.2 rfl

/-- Reflexivization preserves transitivity. -/
theorem refl_isTrans {F : KripkeFrame.{u}} (hT : F.IsTrans) : F.refl.IsTrans := by
  rintro x y z (hxy | rfl) (hyz | rfl)
  exacts [Or.inl (hT.trans hxy hyz), Or.inl hxy, Or.inl hyz, Or.inr rfl]

/-- Reflexivization preserves antisymmetry. -/
theorem refl_isAntisymm {F : KripkeFrame.{u}} (hA : F.IsAntisymm) : F.refl.IsAntisymm := by
  rintro x y (hxy | rfl) (hyx | h)
  exacts [hA.antisymm hxy hyx, h.symm, rfl, rfl]

/-- Irreflexivization preserves transitivity when `F` is transitive and antisymmetric. -/
theorem irrefl_isTrans {F : KripkeFrame.{u}} (hT : F.IsTrans) (hA : F.IsAntisymm) :
    F.irrefl.IsTrans := by
  rintro x y z ⟨hxy, hne1⟩ ⟨hyz, _⟩
  exact ⟨hT.trans hxy hyz, fun hxz ↦ hne1 (hA.antisymm hxy (hxz ▸ hyz))⟩

/-- For a reflexive Kripke frame `F`, `F.irrefl.refl = F`. -/
theorem irrefl_refl_eq {F : KripkeFrame.{u}} (hR : F.IsRefl) : F.irrefl.refl = F := by
  cases F with
  | mk W rel =>
    refine congrArg (KripkeFrame.mk W) (funext fun x ↦ funext fun y ↦ propext ⟨?_, ?_⟩)
    · rintro (⟨h, _⟩ | rfl); exacts [h, hR x]
    · intro h; rcases eq_or_ne x y with rfl | hne; exacts [Or.inr rfl, Or.inl ⟨h, hne⟩]

/-- For an irreflexive Kripke frame `F`, `F.refl.irrefl = F`. -/
theorem refl_irrefl_eq {F : KripkeFrame.{u}} (hI : F.IsIrrefl) : F.refl.irrefl = F := by
  cases F with
  | mk W rel =>
    refine congrArg (KripkeFrame.mk W) (funext fun x ↦ funext fun y ↦ propext ⟨?_, ?_⟩)
    · rintro ⟨h | h, hne⟩; exacts [h, False.elim (hne h)]
    · intro h; exact ⟨Or.inl h, fun hxy ↦ hI x (hxy ▸ h)⟩

/-- Reflexivization of a `GL`-frame is a `Grz`-frame. -/
theorem refl_isGrzFrame_of_isGLFrame {F : KripkeFrame.{u}} (hGL : F.IsGLFrame) :
    F.refl.IsGrzFrame :=
  ⟨F.refl_isRefl, refl_isTrans hGL.1, refl_isAntisymm hGL.isAntisymm,
    hGL.2.mono fun _ _ h ↦ h.1.resolve_right h.2⟩

/-- Irreflexivization of a `Grz`-frame is a `GL`-frame. -/
theorem irrefl_isGLFrame_of_isGrzFrame {F : KripkeFrame.{u}} (hGrz : F.IsGrzFrame) :
    F.irrefl.IsGLFrame := ⟨irrefl_isTrans hGrz.2.1 hGrz.2.2.1, hGrz.2.2.2⟩

/-- Reflexivization preserves a depth bound `DepthLe n`. -/
theorem refl_depthLe {F : KripkeFrame.{u}} {n : ℕ} (h : F.DepthLe n) : F.refl.DepthLe n := by
  intro k c hc
  refine h k c fun i hi ↦ ?_
  obtain ⟨hfor, hback⟩ := hc i hi
  rcases hfor with hfor | heq
  · exact ⟨hfor, fun hrel ↦ hback (Or.inl hrel)⟩
  · exact False.elim (hback (Or.inr heq.symm))

/-- Irreflexivization preserves a depth bound `DepthLe n` when `F` is antisymmetric. -/
theorem irrefl_depthLe {F : KripkeFrame.{u}} (hA : F.IsAntisymm) {n : ℕ} (h : F.DepthLe n) :
    F.irrefl.DepthLe n := by
  intro k c hc
  refine h k c fun i hi ↦ ?_
  obtain ⟨⟨hfor, hne⟩, _⟩ := hc i hi
  exact ⟨hfor, fun hrel ↦ hne (hA.antisymm hfor hrel)⟩

end KripkeFrame

namespace TwoFrame

/-- Reflexivization `F^r = (F.World, R^r, E)` of a 2-frame `F`. -/
def refl (F : TwoFrame.{u}) : TwoFrame.{u} :=
  ⟨F.World, F.toKripkeFrame.refl.rel, F.E, F.equiv_E⟩
/-- Definitional expansion of `TwoFrame.refl`. -/
lemma refl_def (F : TwoFrame.{u}) :
    F.refl = ⟨F.World, F.toKripkeFrame.refl.rel, F.E, F.equiv_E⟩ := rfl
/-- Modal accessibility `R` of `F.refl`. -/
@[simp] theorem refl_R (F : TwoFrame.{u}) (x y : F.World) :
    F.refl.R x y ↔ F.R x y ∨ x = y := Iff.rfl
/-- Equivalence relation `E` of `F.refl`. -/
@[simp] theorem refl_E (F : TwoFrame.{u}) (x y : F.World) : F.refl.E x y ↔ F.E x y := Iff.rfl
/-- Underlying Kripke frame of `F.refl` agrees with `F.toKripkeFrame.refl`. -/
@[simp] theorem refl_toKripkeFrame (F : TwoFrame.{u}) :
    F.refl.toKripkeFrame = F.toKripkeFrame.refl := rfl

/-- Irreflexivization `F^{ir} = (F.World, R^{ir}, E)` of a 2-frame `F`. -/
def irrefl (F : TwoFrame.{u}) : TwoFrame.{u} :=
  ⟨F.World, F.toKripkeFrame.irrefl.rel, F.E, F.equiv_E⟩
/-- Definitional expansion of `TwoFrame.irrefl`. -/
lemma irrefl_def (F : TwoFrame.{u}) :
    F.irrefl = ⟨F.World, F.toKripkeFrame.irrefl.rel, F.E, F.equiv_E⟩ := rfl
/-- Modal accessibility `R` of `F.irrefl`. -/
@[simp] theorem irrefl_R (F : TwoFrame.{u}) (x y : F.World) :
    F.irrefl.R x y ↔ F.R x y ∧ x ≠ y := Iff.rfl
/-- Equivalence relation `E` of `F.irrefl`. -/
@[simp] theorem irrefl_E (F : TwoFrame.{u}) (x y : F.World) : F.irrefl.E x y ↔ F.E x y := Iff.rfl
/-- Underlying Kripke frame of `F.irrefl` agrees with `F.toKripkeFrame.irrefl`. -/
@[simp] theorem irrefl_toKripkeFrame (F : TwoFrame.{u}) :
    F.irrefl.toKripkeFrame = F.toKripkeFrame.irrefl := rfl

/-- For a reflexive 2-frame `F`, `F.irrefl.refl = F`. -/
theorem irrefl_refl_eq {F : TwoFrame.{u}} (hR : F.toKripkeFrame.IsRefl) :
    F.irrefl.refl = F := by
  cases F with
  | mk W R E hE =>
    refine congrArg (fun R' ↦ TwoFrame.mk W R' E hE)
      (funext fun x ↦ funext fun y ↦ propext ⟨?_, ?_⟩)
    · rintro (⟨h, _⟩ | rfl); exacts [h, hR x]
    · intro h; rcases eq_or_ne x y with rfl | hne; exacts [Or.inr rfl, Or.inl ⟨h, hne⟩]

/-- For an irreflexive 2-frame `F`, `F.refl.irrefl = F`. -/
theorem refl_irrefl_eq {F : TwoFrame.{u}} (hI : F.toKripkeFrame.IsIrrefl) :
    F.refl.irrefl = F := by
  cases F with
  | mk W R E hE =>
    refine congrArg (fun R' ↦ TwoFrame.mk W R' E hE)
      (funext fun x ↦ funext fun y ↦ propext ⟨?_, ?_⟩)
    · rintro ⟨h | h, hne⟩; exacts [h, False.elim (hne h)]
    · intro h; exact ⟨Or.inl h, fun hxy ↦ hI x (hxy ▸ h)⟩

/-- Reflexivization preserves `IsMKFrame`. -/
theorem refl_isMKFrame {F : TwoFrame.{u}} (h : F.IsMKFrame) : F.refl.IsMKFrame := by
  rintro a b c hab (hbc | rfl)
  · obtain ⟨d, had, hdc⟩ := h a b c hab hbc
    exact ⟨d, Or.inl had, hdc⟩
  · exact ⟨a, Or.inr rfl, hab⟩

/-- Reflexivization preserves `RightComm`. -/
theorem refl_rightComm {F : TwoFrame.{u}} (h : F.RightComm) : F.refl.RightComm := by
  rintro a b c (hab | rfl) hbc
  · obtain ⟨d, had, hdc⟩ := h a b c hab hbc
    exact ⟨d, had, Or.inl hdc⟩
  · exact ⟨c, hbc, Or.inr rfl⟩

/-- Reflexivization preserves `IsMKBFrame`. -/
theorem refl_isMKBFrame {F : TwoFrame.{u}} (h : F.IsMKBFrame) : F.refl.IsMKBFrame :=
  ⟨refl_isMKFrame h.1, refl_rightComm h.2⟩

/-- Irreflexivization preserves `IsMKFrame` when `F` has clean clusters. -/
theorem irrefl_isMKFrame {F : TwoFrame.{u}} (h : F.IsMKFrame) (hClean : F.HasCleanClusters) :
    F.irrefl.IsMKFrame := by
  rintro a b c hab ⟨hbc, hne⟩
  obtain ⟨d, had, hdc⟩ := h a b c hab hbc
  refine ⟨d, ⟨had, fun hEq ↦ hne ?_⟩, hdc⟩
  subst hEq
  exact hClean b c (F.E_trans (F.E_symm hab) hdc) hbc

/-- Irreflexivization preserves `HasCleanClusters`. -/
theorem irrefl_hasCleanClusters {F : TwoFrame.{u}} (hClean : F.HasCleanClusters) :
    F.irrefl.HasCleanClusters :=
  fun u v huv ⟨hR, _⟩ ↦ hClean u v huv hR

/-- Irreflexivization preserves `RightComm` when `F` has clean clusters. -/
theorem irrefl_rightComm {F : TwoFrame.{u}} (h : F.RightComm) (hClean : F.HasCleanClusters) :
    F.irrefl.RightComm := by
  rintro a b c ⟨hab, hne⟩ hbc
  obtain ⟨d, had, hdc⟩ := h a b c hab hbc
  refine ⟨d, had, ⟨hdc, fun hEq ↦ hne ?_⟩⟩
  subst hEq
  exact hClean a b (F.E_trans had (F.E_symm hbc)) hab

/-- Irreflexivization preserves `IsMKBFrame` when `F` has clean clusters. -/
theorem irrefl_isMKBFrame {F : TwoFrame.{u}} (h : F.IsMKBFrame) (hClean : F.HasCleanClusters) :
    F.irrefl.IsMKBFrame :=
  ⟨irrefl_isMKFrame h.1 hClean, irrefl_rightComm h.2 hClean⟩

/-- Reflexivization of an `MGL`-frame is an `M+Grz`-frame. -/
theorem refl_isMPlusGrzFrame {F : TwoFrame.{u}} (h : F.IsMGLFrame) : F.refl.IsMPlusGrzFrame := by
  refine ⟨⟨refl_isMKFrame h.1, KripkeFrame.refl_isGrzFrame_of_isGLFrame h.2⟩, ?_⟩
  rintro u v hE (hR | rfl)
  · exact False.elim (not_R_of_E_of_isMGLFrame h u v hE hR)
  · rfl

/-- Reflexivization of an `MGLB`-frame is an `M+GrzB`-frame. -/
theorem refl_isMPlusGrzBFrame {F : TwoFrame.{u}} (h : F.IsMGLBFrame) : F.refl.IsMPlusGrzBFrame :=
  let hPlus := refl_isMPlusGrzFrame h.isMGLFrame
  ⟨⟨⟨hPlus.1.1, refl_rightComm h.1.2⟩, hPlus.1.2⟩, hPlus.2⟩

/-- Reflexivization of an `MGL`-frame of depth `≤ n` is an `M+Grz`-frame of depth `≤ n`. -/
theorem refl_isMPlusGrzFrame_depthLe {F : TwoFrame.{u}} (h : F.IsMGLFrame) {n : ℕ}
    (hd : F.DepthLe n) : F.refl.IsMPlusGrzFrame ∧ F.refl.DepthLe n :=
  ⟨refl_isMPlusGrzFrame h, KripkeFrame.refl_depthLe hd⟩

/-- Reflexivization of an `MGLB`-frame of depth `≤ n` is an `M+GrzB`-frame of depth `≤ n`. -/
theorem refl_isMPlusGrzBFrame_depthLe {F : TwoFrame.{u}} (h : F.IsMGLBFrame) {n : ℕ}
    (hd : F.DepthLe n) : F.refl.IsMPlusGrzBFrame ∧ F.refl.DepthLe n :=
  ⟨refl_isMPlusGrzBFrame h, KripkeFrame.refl_depthLe hd⟩

/-- Irreflexivization of an `M+Grz`-frame is an `MGL`-frame. -/
theorem irrefl_isMGLFrame {F : TwoFrame.{u}} (h : F.IsMPlusGrzFrame) : F.irrefl.IsMGLFrame :=
  ⟨irrefl_isMKFrame h.1.1 h.2, KripkeFrame.irrefl_isGLFrame_of_isGrzFrame h.1.2⟩

/-- Irreflexivization of an `M+GrzB`-frame is an `MGLB`-frame. -/
theorem irrefl_isMGLBFrame {F : TwoFrame.{u}} (h : F.IsMPlusGrzBFrame) : F.irrefl.IsMGLBFrame :=
  ⟨irrefl_isMKBFrame h.1.1 h.2, KripkeFrame.irrefl_isGLFrame_of_isGrzFrame h.1.2⟩

/-- Irreflexivization of an `M+Grz`-frame of depth `≤ n` is an `MGL`-frame of depth `≤ n`. -/
theorem irrefl_isMGLFrame_depthLe {F : TwoFrame.{u}} (h : F.IsMPlusGrzFrame) {n : ℕ}
    (hd : F.DepthLe n) : F.irrefl.IsMGLFrame ∧ F.irrefl.DepthLe n :=
  ⟨irrefl_isMGLFrame h, KripkeFrame.irrefl_depthLe h.1.2.2.2.1 hd⟩

/-- Irreflexivization of an `M+GrzB`-frame of depth `≤ n` is an `MGLB`-frame of depth `≤ n`. -/
theorem irrefl_isMGLBFrame_depthLe {F : TwoFrame.{u}} (h : F.IsMPlusGrzBFrame) {n : ℕ}
    (hd : F.DepthLe n) : F.irrefl.IsMGLBFrame ∧ F.irrefl.DepthLe n :=
  ⟨irrefl_isMGLBFrame h, KripkeFrame.irrefl_depthLe h.1.2.2.2.1 hd⟩

end TwoFrame

/-- Irreflexivizing `dirtyClusterExample` destroys left commutativity. -/
theorem dirtyClusterExample_irrefl_not_leftComm : ¬ dirtyClusterExample.irrefl.LeftComm := by
  intro h
  obtain ⟨d, ⟨hd1, hd2⟩, -⟩ :=
    h true false true trivial
      ⟨by dsimp [dirtyClusterExample, TwoFrame.toKripkeFrame]; decide, Bool.false_ne_true⟩
  dsimp [dirtyClusterExample, TwoFrame.toKripkeFrame] at hd1
  cases d
  · exact absurd hd1 (by decide)
  · exact hd2 rfl

namespace KripkeFrame

/-- Reflexivization commutes with product with an `S5`-frame:
`(F.prod G hE).refl = F.refl.prod G hE`. -/
theorem prod_refl_eq (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel) :
    (F.prod G hE).refl = F.refl.prod G hE := by
  refine congrArg (fun R' ↦ TwoFrame.mk (F.World × G.World) R' _ _) ?_
  funext p q
  change ((F.rel p.1 q.1 ∧ p.2 = q.2) ∨ p = q) = ((F.rel p.1 q.1 ∨ p.1 = q.1) ∧ p.2 = q.2)
  have hpq : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 := Prod.ext_iff
  exact propext (by tauto)

/-- Irreflexivization commutes with product with an `S5`-frame:
`(F.prod G hE).irrefl = F.irrefl.prod G hE`. -/
theorem prod_irrefl_eq (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (hE : Equivalence G.rel) :
    (F.prod G hE).irrefl = F.irrefl.prod G hE := by
  refine congrArg (fun R' ↦ TwoFrame.mk (F.World × G.World) R' _ _) ?_
  funext p q
  change ((F.rel p.1 q.1 ∧ p.2 = q.2) ∧ p ≠ q) = ((F.rel p.1 q.1 ∧ p.1 ≠ q.1) ∧ p.2 = q.2)
  have hpq : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 := Prod.ext_iff
  exact propext (by rw [ne_eq, ne_eq]; tauto)

end KripkeFrame

/-! ### p-Morphisms, E-skeletons, and Kripke bundles -/

namespace KripkeFrame

/-- A p-morphism from Kripke frame `F` to `G` satisfies forth and back for accessibility. -/
def IsPMorphism (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (f : F.World → G.World) : Prop :=
  (∀ x y : F.World, F.rel x y → G.rel (f x) (f y)) ∧
    (∀ (x : F.World) (y' : G.World), G.rel (f x) y' → ∃ y : F.World, F.rel x y ∧ f y = y')
/-- Definitional expansion of `KripkeFrame.IsPMorphism`. -/
lemma isPMorphism_def (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (f : F.World → G.World) :
    F.IsPMorphism G f =
      ((∀ x y : F.World, F.rel x y → G.rel (f x) (f y)) ∧
        (∀ (x : F.World) (y' : G.World), G.rel (f x) y' → ∃ y : F.World, F.rel x y ∧ f y = y')) :=
  rfl
/-- Unfolding characterization of `KripkeFrame.IsPMorphism`. -/
theorem isPMorphism_iff (F : KripkeFrame.{u}) (G : KripkeFrame.{v}) (f : F.World → G.World) :
    F.IsPMorphism G f ↔
      (∀ x y : F.World, F.rel x y → G.rel (f x) (f y)) ∧
        (∀ (x : F.World) (y' : G.World), G.rel (f x) y' → ∃ y : F.World, F.rel x y ∧ f y = y') :=
  Iff.rfl
/-- Forth condition of a Kripke-frame p-morphism. -/
lemma IsPMorphism.forth {F : KripkeFrame.{u}} {G : KripkeFrame.{v}} {f : F.World → G.World}
    (hf : F.IsPMorphism G f) {x y : F.World} (h : F.rel x y) : G.rel (f x) (f y) := hf.1 x y h
/-- Back condition of a Kripke-frame p-morphism. -/
lemma IsPMorphism.back {F : KripkeFrame.{u}} {G : KripkeFrame.{v}} {f : F.World → G.World}
    (hf : F.IsPMorphism G f) {x : F.World} {y' : G.World} (h : G.rel (f x) y') :
    ∃ y : F.World, F.rel x y ∧ f y = y' := hf.2 x y' h

/-- The identity map is a p-morphism on any Kripke frame. -/
theorem isPMorphism_id (F : KripkeFrame.{u}) : F.IsPMorphism F id :=
  ⟨fun _ _ h ↦ h, fun _ y' h ↦ ⟨y', h, rfl⟩⟩

/-- Composition of Kripke-frame p-morphisms is a p-morphism. -/
theorem IsPMorphism.comp {F : KripkeFrame.{u}} {G : KripkeFrame.{v}} {H : KripkeFrame.{w}}
    {f : F.World → G.World} {g : G.World → H.World}
    (hg : G.IsPMorphism H g) (hf : F.IsPMorphism G f) : F.IsPMorphism H (g ∘ f) := by
  refine ⟨fun x y h ↦ hg.forth (hf.forth h), fun x z' h ↦ ?_⟩
  obtain ⟨y', hy', rfl⟩ := hg.back h
  obtain ⟨y, hy, rfl⟩ := hf.back hy'
  exact ⟨y, hy, rfl⟩

/-- Surjective p-morphisms preserve reflexivity. -/
theorem IsPMorphism.isRefl_of_surjective {F : KripkeFrame.{u}} {G : KripkeFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (hsurj : Function.Surjective f)
    (hRefl : F.IsRefl) : G.IsRefl := fun y ↦
  let ⟨x, hx⟩ := hsurj y
  hx ▸ hf.forth (hRefl x)

/-- Surjective p-morphisms preserve transitivity. -/
theorem IsPMorphism.isTrans_of_surjective {F : KripkeFrame.{u}} {G : KripkeFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (hsurj : Function.Surjective f)
    (hTrans : F.IsTrans) : G.IsTrans := by
  intro x' y' z' hxy hyz
  obtain ⟨x, rfl⟩ := hsurj x'
  obtain ⟨y, hxy', rfl⟩ := hf.back hxy
  obtain ⟨z, hyz', rfl⟩ := hf.back hyz
  exact hf.forth (hTrans.trans hxy' hyz')

end KripkeFrame

namespace TwoFrame

/-- A p-morphism between 2-frames is a map that is a p-morphism for both `R` and `E`. -/
def IsPMorphism (F : TwoFrame.{u}) (G : TwoFrame.{v}) (f : F.World → G.World) : Prop :=
  F.toKripkeFrame.IsPMorphism G.toKripkeFrame f ∧
    (⟨F.World, F.E⟩ : KripkeFrame.{u}).IsPMorphism ⟨G.World, G.E⟩ f
/-- Definitional expansion of `TwoFrame.IsPMorphism`. -/
lemma isPMorphism_def (F : TwoFrame.{u}) (G : TwoFrame.{v}) (f : F.World → G.World) :
    F.IsPMorphism G f =
      (F.toKripkeFrame.IsPMorphism G.toKripkeFrame f ∧
        (⟨F.World, F.E⟩ : KripkeFrame.{u}).IsPMorphism ⟨G.World, G.E⟩ f) := rfl
/-- Unfolding characterization of `TwoFrame.IsPMorphism`. -/
theorem isPMorphism_iff (F : TwoFrame.{u}) (G : TwoFrame.{v}) (f : F.World → G.World) :
    F.IsPMorphism G f ↔
      (∀ x y : F.World, F.R x y → G.R (f x) (f y)) ∧
        (∀ (x : F.World) (y' : G.World), G.R (f x) y' → ∃ y : F.World, F.R x y ∧ f y = y') ∧
        (∀ x y : F.World, F.E x y → G.E (f x) (f y)) ∧
        (∀ (x : F.World) (y' : G.World), G.E (f x) y' → ∃ y : F.World, F.E x y ∧ f y = y') :=
  ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
/-- Underlying Kripke-frame p-morphism on `R` of a 2-frame p-morphism. -/
lemma IsPMorphism.toKripkeFrame {F : TwoFrame.{u}} {G : TwoFrame.{v}} {f : F.World → G.World}
    (hf : F.IsPMorphism G f) : F.toKripkeFrame.IsPMorphism G.toKripkeFrame f := hf.1
/-- Forth condition for `R` of a 2-frame p-morphism. -/
lemma IsPMorphism.forth_R {F : TwoFrame.{u}} {G : TwoFrame.{v}} {f : F.World → G.World}
    (hf : F.IsPMorphism G f) {x y : F.World} (h : F.R x y) : G.R (f x) (f y) := hf.1.forth h
/-- Back condition for `R` of a 2-frame p-morphism. -/
lemma IsPMorphism.back_R {F : TwoFrame.{u}} {G : TwoFrame.{v}} {f : F.World → G.World}
    (hf : F.IsPMorphism G f) {x : F.World} {y' : G.World} (h : G.R (f x) y') :
    ∃ y : F.World, F.R x y ∧ f y = y' := hf.1.back h
/-- Forth condition for `E` of a 2-frame p-morphism. -/
lemma IsPMorphism.forth_E {F : TwoFrame.{u}} {G : TwoFrame.{v}} {f : F.World → G.World}
    (hf : F.IsPMorphism G f) {x y : F.World} (h : F.E x y) : G.E (f x) (f y) := hf.2.forth h
/-- Back condition for `E` of a 2-frame p-morphism. -/
lemma IsPMorphism.back_E {F : TwoFrame.{u}} {G : TwoFrame.{v}} {f : F.World → G.World}
    (hf : F.IsPMorphism G f) {x : F.World} {y' : G.World} (h : G.E (f x) y') :
    ∃ y : F.World, F.E x y ∧ f y = y' := hf.2.back h

/-- The identity map is a 2-frame p-morphism. -/
theorem isPMorphism_id (F : TwoFrame.{u}) : F.IsPMorphism F id :=
  ⟨KripkeFrame.isPMorphism_id F.toKripkeFrame, KripkeFrame.isPMorphism_id ⟨F.World, F.E⟩⟩

/-- Composition of 2-frame p-morphisms is a 2-frame p-morphism. -/
theorem IsPMorphism.comp {F : TwoFrame.{u}} {G : TwoFrame.{v}} {H : TwoFrame.{w}}
    {f : F.World → G.World} {g : G.World → H.World}
    (hg : G.IsPMorphism H g) (hf : F.IsPMorphism G f) : F.IsPMorphism H (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- Surjective 2-frame p-morphisms preserve left commutativity. -/
theorem IsPMorphism.leftComm_of_surjective {F : TwoFrame.{u}} {G : TwoFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (hsurj : Function.Surjective f)
    (hLC : F.LeftComm) : G.LeftComm := by
  intro a' b' c' hab hbc
  obtain ⟨a, rfl⟩ := hsurj a'
  obtain ⟨b, hab', rfl⟩ := hf.back_E hab
  obtain ⟨c, hbc', rfl⟩ := hf.back_R hbc
  obtain ⟨d, had, hdc⟩ := hLC a b c hab' hbc'
  exact ⟨f d, hf.forth_R had, hf.forth_E hdc⟩

/-- Surjective 2-frame p-morphisms preserve right commutativity. -/
theorem IsPMorphism.rightComm_of_surjective {F : TwoFrame.{u}} {G : TwoFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (hsurj : Function.Surjective f)
    (hRC : F.RightComm) : G.RightComm := by
  intro a' b' c' hab hbc
  obtain ⟨a, rfl⟩ := hsurj a'
  obtain ⟨b, hab', rfl⟩ := hf.back_R hab
  obtain ⟨c, hbc', rfl⟩ := hf.back_E hbc
  obtain ⟨d, had, hdc⟩ := hRC a b c hab' hbc'
  exact ⟨f d, hf.forth_E had, hf.forth_R hdc⟩

/-- Surjective 2-frame p-morphisms preserve reflexivity of `R`. -/
theorem IsPMorphism.isRefl_of_surjective {F : TwoFrame.{u}} {G : TwoFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (hsurj : Function.Surjective f)
    (hRefl : F.toKripkeFrame.IsRefl) : G.toKripkeFrame.IsRefl :=
  hf.toKripkeFrame.isRefl_of_surjective hsurj hRefl

/-- Surjective 2-frame p-morphisms preserve transitivity of `R`. -/
theorem IsPMorphism.isTrans_of_surjective {F : TwoFrame.{u}} {G : TwoFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (hsurj : Function.Surjective f)
    (hTrans : F.toKripkeFrame.IsTrans) : G.toKripkeFrame.IsTrans :=
  hf.toKripkeFrame.isTrans_of_surjective hsurj hTrans

/-- The `E`-skeleton of an `MK`-frame `F`: quotient `Quotient F.setoid` equipped with `F.Q`. -/
def skeleton (F : TwoFrame.{u}) (hLC : F.LeftComm) : KripkeFrame.{u} where
  World := Quotient F.setoid
  rel := Quotient.lift₂ F.Q (fun _ _ _ _ hx hy ↦ Q_eq_of_E hLC hx hy)
/-- Definitional expansion of `TwoFrame.skeleton`. -/
lemma skeleton_def (F : TwoFrame.{u}) (hLC : F.LeftComm) :
    F.skeleton hLC =
      ⟨Quotient F.setoid, Quotient.lift₂ F.Q (fun _ _ _ _ hx hy ↦ Q_eq_of_E hLC hx hy)⟩ := rfl
/-- Characterization of the accessibility relation of `F.skeleton hLC` on quotient classes. -/
@[simp] theorem skeleton_rel_mk (F : TwoFrame.{u}) (hLC : F.LeftComm) (x y : F.World) :
    (F.skeleton hLC).rel (Quotient.mk F.setoid x) (Quotient.mk F.setoid y) ↔ F.Q x y := Iff.rfl

/-- Canonical quotient projection `F.World → Quotient F.setoid` onto the `E`-skeleton. -/
def skeletonProj (F : TwoFrame.{u}) : F.World → Quotient F.setoid := Quotient.mk F.setoid
/-- Definitional expansion of `TwoFrame.skeletonProj`. -/
lemma skeletonProj_def (F : TwoFrame.{u}) : F.skeletonProj = Quotient.mk F.setoid := rfl
/-- Characterization of the `E`-skeleton relation on `F.skeletonProj` images. -/
@[simp] theorem skeleton_rel_skeletonProj (F : TwoFrame.{u}) (hLC : F.LeftComm) (x y : F.World) :
    (F.skeleton hLC).rel (F.skeletonProj x) (F.skeletonProj y) ↔ F.Q x y := Iff.rfl

/-- `F.skeletonProj` is a p-morphism from `F.toKripkeFrame` onto `F.skeleton hLC`. -/
theorem skeletonProj_isPMorphism (F : TwoFrame.{u}) (hLC : F.LeftComm) :
    F.toKripkeFrame.IsPMorphism (F.skeleton hLC) F.skeletonProj := by
  refine ⟨fun x y h ↦ Q_of_R h, fun (x : F.World) q hq ↦ ?_⟩
  obtain ⟨y', rfl⟩ := Quotient.exists_rep q
  change (F.skeleton hLC).rel (Quotient.mk F.setoid x) (Quotient.mk F.setoid y') at hq
  rw [skeleton_rel_mk] at hq
  obtain ⟨z, hxz, hzy'⟩ := hq
  exact ⟨z, hxz, Quotient.sound hzy'⟩

/-- The quotient projection `F.skeletonProj` is surjective. -/
theorem skeletonProj_surjective (F : TwoFrame.{u}) : Function.Surjective F.skeletonProj :=
  Quotient.mk_surjective

/-- The `E`-skeleton of a reflexive `MK`-frame is reflexive. -/
theorem skeleton_isRefl {F : TwoFrame.{u}} (hLC : F.LeftComm) (hRefl : F.toKripkeFrame.IsRefl) :
    (F.skeleton hLC).IsRefl :=
  (F.skeletonProj_isPMorphism hLC).isRefl_of_surjective F.skeletonProj_surjective hRefl

/-- The `E`-skeleton of a transitive `MK`-frame is transitive. -/
theorem skeleton_isTrans {F : TwoFrame.{u}} (hLC : F.LeftComm) (hT : F.toKripkeFrame.IsTrans) :
    (F.skeleton hLC).IsTrans :=
  (F.skeletonProj_isPMorphism hLC).isTrans_of_surjective F.skeletonProj_surjective hT

end TwoFrame

/-- A Kripke bundle `(total, proj, base)` consists of total and base Kripke frames together with a
surjective p-morphism `proj : total → base`. -/
structure KripkeBundle : Type (max u v + 1) where
  /-- Total Kripke frame of the bundle. -/
  total : KripkeFrame.{u}
  /-- Base Kripke frame of the bundle. -/
  base : KripkeFrame.{v}
  /-- Projection map from `total.World` to `base.World`. -/
  proj : total.World → base.World
  /-- Proof that `proj` is a Kripke-frame p-morphism. -/
  isPMorphism : total.IsPMorphism base proj
  /-- Proof that `proj` is surjective. -/
  surjective : Function.Surjective proj

namespace TwoFrame

/-- Kripke bundle `((F.World, F.R), skeletonProj, F.skeleton hLC)` associated with `F`. -/
def toBundle (F : TwoFrame.{u}) (hLC : F.LeftComm) : KripkeBundle.{u, u} where
  total := F.toKripkeFrame
  base := F.skeleton hLC
  proj := F.skeletonProj
  isPMorphism := F.skeletonProj_isPMorphism hLC
  surjective := F.skeletonProj_surjective
/-- Definitional expansion of `TwoFrame.toBundle`. -/
lemma toBundle_def (F : TwoFrame.{u}) (hLC : F.LeftComm) :
    F.toBundle hLC =
      ⟨F.toKripkeFrame, F.skeleton hLC, F.skeletonProj,
        F.skeletonProj_isPMorphism hLC, F.skeletonProj_surjective⟩ := rfl
/-- Total frame of `F.toBundle hLC` is `F.toKripkeFrame`. -/
@[simp] theorem toBundle_total (F : TwoFrame.{u}) (hLC : F.LeftComm) :
    (F.toBundle hLC).total = F.toKripkeFrame := rfl
/-- Base frame of `F.toBundle hLC` is `F.skeleton hLC`. -/
@[simp] theorem toBundle_base (F : TwoFrame.{u}) (hLC : F.LeftComm) :
    (F.toBundle hLC).base = F.skeleton hLC := rfl
/-- Projection map of `F.toBundle hLC` is `F.skeletonProj`. -/
@[simp] theorem toBundle_proj (F : TwoFrame.{u}) (hLC : F.LeftComm) :
    (F.toBundle hLC).proj = F.skeletonProj := rfl

end TwoFrame

namespace KripkeFrame

/-- In a product with `totalS5 D`, `Q p q` holds iff `F.rel p.1 q.1`. -/
@[simp] theorem prod_totalS5_Q_iff (F : KripkeFrame.{u}) (D : Type v)
    (p q : (F.prod (totalS5 D) equivalence_totalS5).World) :
    (F.prod (totalS5 D) equivalence_totalS5).Q p q ↔ F.rel p.1 q.1 := by
  constructor
  · rintro ⟨r, ⟨hpr, _⟩, ⟨hrq, _⟩⟩
    exact hrq ▸ hpr
  · intro hpq
    exact ⟨(q.1, p.2), ⟨hpq, rfl⟩, ⟨rfl, trivial⟩⟩

/-- Canonical equivalence between the `E`-skeleton of `F × (D, D × D)` (for nonempty `D`) and
`F`. -/
noncomputable def prodTotalS5SkeletonEquiv (F : KripkeFrame.{u}) (D : Type v) [Nonempty D] :
    ((F.prod (totalS5 D) equivalence_totalS5).skeleton
      (F.prod_leftComm (totalS5 D) equivalence_totalS5)).World ≃ F.World where
  toFun := Quotient.lift (fun p ↦ p.1) (fun _ _ h ↦ h.1)
  invFun x := Quotient.mk (F.prod (totalS5 D) equivalence_totalS5).setoid (x, Classical.arbitrary D)
  left_inv q := Quotient.inductionOn q fun _ ↦ Quotient.sound ⟨rfl, trivial⟩
  right_inv _ := rfl

/-- Evaluation of `prodTotalS5SkeletonEquiv` on quotient representatives. -/
@[simp] theorem prodTotalS5SkeletonEquiv_apply_mk (F : KripkeFrame.{u}) (D : Type v)
    [Nonempty D] (p : (F.prod (totalS5 D) equivalence_totalS5).World) :
    F.prodTotalS5SkeletonEquiv D
        (Quotient.mk (F.prod (totalS5 D) equivalence_totalS5).setoid p) = p.1 := rfl

/-- Compatibility of `prodTotalS5SkeletonEquiv` with `TwoFrame.skeletonProj`. -/
@[simp] theorem prodTotalS5SkeletonEquiv_skeletonProj (F : KripkeFrame.{u}) (D : Type v)
    [Nonempty D] (p : (F.prod (totalS5 D) equivalence_totalS5).World) :
    F.prodTotalS5SkeletonEquiv D ((F.prod (totalS5 D) equivalence_totalS5).skeletonProj p) =
      p.1 := rfl

/-- Inverse evaluation of `prodTotalS5SkeletonEquiv` equals any `D`-representative `(x, d)`. -/
theorem prodTotalS5SkeletonEquiv_symm_apply_eq (F : KripkeFrame.{u}) (D : Type v)
    [Nonempty D] (x : F.World) (d : D) :
    (F.prodTotalS5SkeletonEquiv D).symm x =
      Quotient.mk (F.prod (totalS5 D) equivalence_totalS5).setoid (x, d) :=
  Quotient.sound ⟨rfl, trivial⟩

/-- `prodTotalS5SkeletonEquiv` preserves and reflects accessibility `rel`. -/
theorem prodTotalS5SkeletonEquiv_rel_iff (F : KripkeFrame.{u}) (D : Type v) [Nonempty D]
    (q₁ q₂ : ((F.prod (totalS5 D) equivalence_totalS5).skeleton
      (F.prod_leftComm (totalS5 D) equivalence_totalS5)).World) :
    ((F.prod (totalS5 D) equivalence_totalS5).skeleton
      (F.prod_leftComm (totalS5 D) equivalence_totalS5)).rel q₁ q₂ ↔
      F.rel (F.prodTotalS5SkeletonEquiv D q₁) (F.prodTotalS5SkeletonEquiv D q₂) := by
  obtain ⟨p₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨p₂, rfl⟩ := Quotient.exists_rep q₂
  simp

/-- The inverse of `prodTotalS5SkeletonEquiv` preserves and reflects accessibility `rel`. -/
theorem prodTotalS5SkeletonEquiv_symm_rel_iff (F : KripkeFrame.{u}) (D : Type v) [Nonempty D]
    (x y : F.World) :
    F.rel x y ↔
      ((F.prod (totalS5 D) equivalence_totalS5).skeleton
        (F.prod_leftComm (totalS5 D) equivalence_totalS5)).rel
          ((F.prodTotalS5SkeletonEquiv D).symm x)
          ((F.prodTotalS5SkeletonEquiv D).symm y) := by
  rw [prodTotalS5SkeletonEquiv_rel_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `prodTotalS5SkeletonEquiv` is a Kripke-frame p-morphism onto `F`. -/
theorem prodTotalS5SkeletonEquiv_isPMorphism (F : KripkeFrame.{u}) (D : Type v) [Nonempty D] :
    ((F.prod (totalS5 D) equivalence_totalS5).skeleton
      (F.prod_leftComm (totalS5 D) equivalence_totalS5)).IsPMorphism F
        (F.prodTotalS5SkeletonEquiv D) := by
  refine ⟨fun q₁ q₂ h ↦ (F.prodTotalS5SkeletonEquiv_rel_iff D q₁ q₂).mp h, fun q₁ y h ↦ ?_⟩
  refine ⟨(F.prodTotalS5SkeletonEquiv D).symm y, ?_, Equiv.apply_symm_apply _ y⟩
  rw [prodTotalS5SkeletonEquiv_rel_iff, Equiv.apply_symm_apply]
  exact h

end KripkeFrame

end Papers.arxiv_2512_09381
