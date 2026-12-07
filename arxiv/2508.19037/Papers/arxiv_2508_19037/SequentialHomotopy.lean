module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Miladinović,
   "$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits", arXiv:2508.19037,
   https://arxiv.org/abs/2508.19037. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19037.SequentialColimits

import Mathlib.Topology.CompactOpen
import TauCeti.Topology.Homotopy.Cube.Basic

/-!
# Sequential Colimits of Equivariant Homotopy Groups and Weak Homotopy Equivalences

This module formalizes the homotopy-group and weak-homotopy-equivalence sequential colimit
results of Section 3 of `arXiv:2508.19037`:

- **Lemma 3.9**: Bijection (and group isomorphism for `k ≥ 1`)
  `colim_{n ∈ ℕ} π_k^H(X_n, x_n) ≃ π_k^H(colim_{n ∈ ℕ} X_n, x_∞)` for every closed subgroup `H ≤ G`
  and sequential diagram of `u`-CGWH spaces along closed `G`-inclusions.
- **Corollary 3.12**: Preservation of weak homotopy equivalences by sequential
  colimits along closed embeddings (`[Swe, Prop. A.17]`) and proof that
  `τ^H : colim_{n ∈ ℕ} EquivariantMap H K X_n → EquivariantMap H K (colim_{n ∈ ℕ} X_n)` is a
  weak homotopy equivalence for every compact Hausdorff `G`-space `K` and subgroup `H ≤ G`
  (in particular, `τ : colim_{n ∈ ℕ} C(K, X_n) → C(K, colim_{n ∈ ℕ} X_n)` is a `G`-weak homotopy
  equivalence).

## Main declarations

- `Papers.arxiv_2508_19037.colimitToEquivariantHomotopyGroupEquiv`,
  `Papers.arxiv_2508_19037.colimitToEquivariantHomotopyGroup_ι_app_mul`: Lemma 3.9.
- `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_colimit_map`,
  `Papers.arxiv_2508_19037.corollary_3_12_isWeakHomotopyEquivalence`: preservation of weak
  homotopy equivalences under sequential colimits of closed embeddings and Corollary 3.12.

## Source correspondence

- `GCGWHspaces.tex`, Section 3 (`G-CGWH spaces`):
  - Lemma 3.9: `colimitToEquivariantHomotopyGroupEquiv`,
    `colimitToEquivariantHomotopyGroup_ι_app_mul`.
  - Corollary 3.12: `isWeakHomotopyEquivalence_colimit_map`,
    `corollary_3_12_isWeakHomotopyEquivalence`.

## Formalization Notes

None.
-/

public section

universe u v w

open CategoryTheory Limits TopologicalSpace Topology
open scoped unitInterval Topology Topology.Homotopy ContinuousMap

namespace Papers.arxiv_2508_19037

/-! ### 1. Equivariant Homotopy Groups and Sequential Colimits (Lemma 3.9) -/

section SequentialEquivariantHomotopyGroups

variable {G : Type*} [Group G]

/-- Pushforward of a `G`-fixed point `x₀ ∈ MulAction.fixedPoints G (X.obj 0)` to stage `n`. -/
@[expose]
def stageFixedBasepoint (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (x₀ : MulAction.fixedPoints G (X.obj 0)) (n : ℕ) :
    MulAction.fixedPoints G (X.obj n) :=
  ⟨X.map (homOfLE (Nat.zero_le n)) x₀.1, fun g ↦ by
    have h := congrArg (X.map (homOfLE (Nat.zero_le n))) (x₀.2 g)
    rwa [map_homOfLE_smul X hstepG (Nat.zero_le n)] at h⟩

/-- Pushforward of a `G`-fixed point `x₀ ∈ MulAction.fixedPoints G (X.obj 0)` to `c.pt`. -/
@[expose]
def colimitFixedBasepoint (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, MulAction G (X.obj n)]
    (c : Cocone X) [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (x₀ : MulAction.fixedPoints G (X.obj 0)) :
    MulAction.fixedPoints G c.pt :=
  ⟨(c.ι.app 0).hom x₀.1, fun g ↦ by
    have hcG0 := hcG 0 g x₀.1
    dsimp only at hcG0
    rw [← hcG0]
    exact congrArg (c.ι.app 0).hom (x₀.2 g)⟩

/-- Sequential diagram `n ↦ π_k^H(X.obj n, x_n)` in `Type u`. -/
@[expose]
noncomputable def equivariantHomotopyGroupDiagram (k : ℕ) (H : Subgroup G)
    (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (x₀ : MulAction.fixedPoints G (X.obj 0)) :
    ℕ ⥤ Type u where
  obj n := equivariantHomotopyGroup H (X.obj n) k (stageFixedBasepoint X hstepG x₀ n)
  map {m n} f := TypeCat.ofHom fun α ↦
    have hle : m ≤ n := leOfHom f
    HomotopyGroup.map
      (((fixedPointsDiagram H X hstepG).map f).hom)
      (Subtype.ext (by
        have heq : f = homOfLE hle := Subsingleton.elim _ _
        subst heq
        change X.map (homOfLE hle) (X.map (homOfLE (Nat.zero_le m)) x₀.1) =
          X.map (homOfLE (Nat.zero_le n)) x₀.1
        have hcomp : homOfLE (Nat.zero_le m) ≫ homOfLE hle = homOfLE (Nat.zero_le n) := rfl
        rw [← hcomp, X.map_comp]
        rfl)) α
  map_id n := by
    ext (α : equivariantHomotopyGroup H (X.obj n) k (stageFixedBasepoint X hstepG x₀ n))
    have hid : ((fixedPointsDiagram H X hstepG).map (𝟙 n)).hom =
        ContinuousMap.id ((fixedPointsDiagram H X hstepG).obj n) :=
      congrArg TopCat.Hom.hom ((fixedPointsDiagram H X hstepG).map_id n)
    change HomotopyGroup.map (((fixedPointsDiagram H X hstepG).map (𝟙 n)).hom) _ α = α
    simp only [hid]
    exact HomotopyGroup.map_id_apply α
  map_comp {m n r} f g := by
    ext (α : equivariantHomotopyGroup H (X.obj m) k (stageFixedBasepoint X hstepG x₀ m))
    have hcomp : ((fixedPointsDiagram H X hstepG).map (f ≫ g)).hom =
        (((fixedPointsDiagram H X hstepG).map g).hom).comp
          (((fixedPointsDiagram H X hstepG).map f).hom) :=
      congrArg TopCat.Hom.hom ((fixedPointsDiagram H X hstepG).map_comp f g)
    change HomotopyGroup.map (((fixedPointsDiagram H X hstepG).map (f ≫ g)).hom) _ α =
      HomotopyGroup.map (((fixedPointsDiagram H X hstepG).map g).hom) _
        (HomotopyGroup.map (((fixedPointsDiagram H X hstepG).map f).hom) _ α)
    simp only [hcomp]
    exact (congrFun (HomotopyGroup.map_comp_map _ _ _ _) α).symm

/-- Canonical map `colim_{n ∈ ℕ} π_k^H(X_n, x_n) → π_k^H(c.pt, x_∞)`. -/
@[expose]
noncomputable def colimitToEquivariantHomotopyGroup (k : ℕ) (H : Subgroup G)
    (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (x₀ : MulAction.fixedPoints G (X.obj 0))
    (pc : Cocone (equivariantHomotopyGroupDiagram k H X hstepG x₀)) (hpc : IsColimit pc) :
    pc.pt → equivariantHomotopyGroup H c.pt k (colimitFixedBasepoint X c hcG x₀) :=
  hpc.desc
    { pt := equivariantHomotopyGroup H c.pt k (colimitFixedBasepoint X c hcG x₀)
      ι :=
        { app := fun n ↦ TypeCat.ofHom
            fun (α : equivariantHomotopyGroup H (X.obj n) k (stageFixedBasepoint X hstepG x₀ n)) ↦
              have hbase :
                  ((fixedPointsCocone H X hstepG c hcG).ι.app n).hom
                      ⟨(stageFixedBasepoint X hstepG x₀ n).1,
                        fun h ↦ (stageFixedBasepoint X hstepG x₀ n).2 h⟩ =
                    ⟨(colimitFixedBasepoint X c hcG x₀).1,
                      fun h ↦ (colimitFixedBasepoint X c hcG x₀).2 h⟩ :=
                Subtype.ext (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.zero_le n))) x₀.1)
              HomotopyGroup.map (((fixedPointsCocone H X hstepG c hcG).ι.app n).hom) hbase α
          naturality := fun {m n} f ↦ by
            ext1
            ext α
            have hw :
                (((fixedPointsCocone H X hstepG c hcG).ι.app n).hom).comp
                  (((fixedPointsDiagram H X hstepG).map f).hom) =
                ((fixedPointsCocone H X hstepG c hcG).ι.app m).hom :=
              congrArg TopCat.Hom.hom ((fixedPointsCocone H X hstepG c hcG).w f)
            let bm : MulAction.fixedPoints H (X.obj m) :=
              ⟨(stageFixedBasepoint X hstepG x₀ m).1,
                fun h ↦ (stageFixedBasepoint X hstepG x₀ m).2 h⟩
            let bn : MulAction.fixedPoints H (X.obj n) :=
              ⟨(stageFixedBasepoint X hstepG x₀ n).1,
                fun h ↦ (stageFixedBasepoint X hstepG x₀ n).2 h⟩
            let bc : MulAction.fixedPoints H c.pt :=
              ⟨(colimitFixedBasepoint X c hcG x₀).1,
                fun h ↦ (colimitFixedBasepoint X c hcG x₀).2 h⟩
            have hbase_m : ((fixedPointsCocone H X hstepG c hcG).ι.app m).hom bm = bc :=
              Subtype.ext (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.zero_le m))) x₀.1)
            have hbase_n : ((fixedPointsCocone H X hstepG c hcG).ι.app n).hom bn = bc :=
              Subtype.ext (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.zero_le n))) x₀.1)
            have hbase_f : ((fixedPointsDiagram H X hstepG).map f).hom bm = bn :=
              Subtype.ext (by
                have hle : m ≤ n := leOfHom f
                have heq : f = homOfLE hle := Subsingleton.elim _ _
                subst heq
                change X.map (homOfLE hle) (X.map (homOfLE (Nat.zero_le m)) x₀.1) =
                  X.map (homOfLE (Nat.zero_le n)) x₀.1
                have hc : homOfLE (Nat.zero_le m) ≫ homOfLE hle = homOfLE (Nat.zero_le n) := rfl
                rw [← hc, X.map_comp]
                rfl)
            change HomotopyGroup.map (((fixedPointsCocone H X hstepG c hcG).ι.app n).hom) hbase_n
              (HomotopyGroup.map (((fixedPointsDiagram H X hstepG).map f).hom) hbase_f α) =
              HomotopyGroup.map (((fixedPointsCocone H X hstepG c hcG).ι.app m).hom) hbase_m α
            refine (congrFun (HomotopyGroup.map_comp_map
              (((fixedPointsCocone H X hstepG c hcG).ι.app n).hom) hbase_n
              (((fixedPointsDiagram H X hstepG).map f).hom) hbase_f) α).trans ?_
            simp only [hw] } }

/-- **Lemma 3.9**: For every closed subgroup `H ≤ G`, every sequence of `u`-CGWH
spaces along closed `G`-inclusions, every `G`-fixed point `x₀ ∈ X_0`, and every `k ≥ 0`, the
canonical map `colim_{n ∈ ℕ} π_k^H(X_n, x_n) → π_k^H(colim_{n ∈ ℕ} X_n, x_∞)` is a bijection. -/
@[expose]
noncomputable def colimitToEquivariantHomotopyGroupEquiv (k : ℕ) (H : Subgroup G)
    (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) (hc : IsColimit c)
    [∀ n : ℕ, UCGWHSpace.{u} (X.obj n)] [∀ n : ℕ, ContinuousConstSMul G (X.obj n)]
    [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n))))
    (x₀ : MulAction.fixedPoints G (X.obj 0))
    (pc : Cocone (equivariantHomotopyGroupDiagram k H X hstepG x₀)) (hpc : IsColimit pc) :
    pc.pt ≃ equivariantHomotopyGroup H c.pt k (colimitFixedBasepoint X c hcG x₀) := by
  let cH := fixedPointsCocone H X hstepG c hcG
  have hcH : IsColimit cH := isColimit_fixedPointsCocone H X hstepG c hc hcG hstep
  have hstepH : ∀ n : ℕ,
      Topology.IsClosedEmbedding
        ((fixedPointsDiagram H X hstepG).map (homOfLE (Nat.le_succ n))) :=
    isClosedEmbedding_fixedPointsDiagram_step H X hstepG hstep
  have hinjH : ∀ n : ℕ, Function.Injective (cH.ι.app n) :=
    injective_cocone_ι_app cH hcH fun n ↦ (hstepH n).injective
  have hT1H : ∀ n : ℕ, T1Space ((fixedPointsDiagram H X hstepG).obj n) := fun n ↦ by
    have hucg : UCGWHSpace.{u} (MulAction.fixedPoints H (X.obj n)) := uCGWHSpace_fixedPoints H
    exact @UWeakHausdorffSpace.instT1SpaceOfUWeakHausdorffSpace _ _ hucg.toUWeakHausdorffSpace
  have hbase : ∀ n : ℕ,
      ((fixedPointsCocone H X hstepG c hcG).ι.app n).hom
          ⟨(stageFixedBasepoint X hstepG x₀ n).1,
            fun h ↦ (stageFixedBasepoint X hstepG x₀ n).2 h⟩ =
        ⟨(colimitFixedBasepoint X c hcG x₀).1,
          fun h ↦ (colimitFixedBasepoint X c hcG x₀).2 h⟩ := fun n ↦
    Subtype.ext (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.zero_le n))) x₀.1)
  refine Equiv.ofBijective (colimitToEquivariantHomotopyGroup k H X hstepG c hcG x₀ pc hpc) ⟨?_, ?_⟩
  · intro z₁ z₂ hz
    obtain ⟨m, α₁, rfl⟩ := Types.jointly_surjective_of_isColimit hpc z₁
    obtain ⟨n, α₂, rfl⟩ := Types.jointly_surjective_of_isColimit hpc z₂
    induction α₁ using Quotient.inductionOn with | h γ₁ =>
    induction α₂ using Quotient.inductionOn with | h γ₂ =>
    have hfac1 : colimitToEquivariantHomotopyGroup k H X hstepG c hcG x₀ pc hpc
        (pc.ι.app m (⟦γ₁⟧ : equivariantHomotopyGroup H (X.obj m) k _)) =
        HomotopyGroup.map (((fixedPointsCocone H X hstepG c hcG).ι.app m).hom)
          (hbase m) ⟦γ₁⟧ := by
      dsimp [colimitToEquivariantHomotopyGroup]
      exact ConcreteCategory.congr_hom (hpc.fac _ m)
        (⟦γ₁⟧ : equivariantHomotopyGroup H (X.obj m) k _)
    have hfac2 : colimitToEquivariantHomotopyGroup k H X hstepG c hcG x₀ pc hpc
        (pc.ι.app n (⟦γ₂⟧ : equivariantHomotopyGroup H (X.obj n) k _)) =
        HomotopyGroup.map (((fixedPointsCocone H X hstepG c hcG).ι.app n).hom)
          (hbase n) ⟦γ₂⟧ := by
      dsimp [colimitToEquivariantHomotopyGroup]
      exact ConcreteCategory.congr_hom (hpc.fac _ n)
        (⟦γ₂⟧ : equivariantHomotopyGroup H (X.obj n) k _)
    rw [hfac1, hfac2] at hz
    obtain ⟨Hhom⟩ := Quotient.exact hz
    obtain ⟨s₀, H', hH'⟩ := exists_factor_through_stage cH hcH hstepH Hhom.toContinuousMap
    let r := max (max m n) s₀
    have hm : m ≤ r := le_trans (le_max_left m n) (le_max_left _ _)
    have hn : n ≤ r := le_trans (le_max_right m n) (le_max_left _ _)
    have hs : s₀ ≤ r := le_max_right _ _
    let stepR := (fixedPointsDiagram H X hstepG).map (homOfLE hs)
    let Hr : C(I × (I^(Fin k)), (fixedPointsDiagram H X hstepG).obj r) :=
      stepR.hom.comp H'
    have hHr_app : ∀ tp, cH.ι.app r (Hr tp) = Hhom tp := fun tp ↦ by
      have hw : cH.ι.app r (stepR (H' tp)) = cH.ι.app s₀ (H' tp) :=
        ConcreteCategory.congr_hom (cH.w (homOfLE hs)) (H' tp)
      exact hw.trans (DFunLike.congr_fun hH' tp)
    have hzero_aux : ∀ t : Fin k → I,
        Hr (0, t) = ((fixedPointsDiagram H X hstepG).map (homOfLE hm)).hom (γ₁ t) := fun t ↦ by
      apply hinjH r
      have hz0 : Hhom (0, t) = ((fixedPointsCocone H X hstepG c hcG).ι.app m).hom (γ₁ t) :=
        (Hhom.apply_zero t).trans (GenLoop.map_apply _ _ γ₁ t)
      rw [hHr_app (0, t), hz0]
      exact (ConcreteCategory.congr_hom (cH.w (homOfLE hm)) (γ₁ t)).symm
    have hone_aux : ∀ t : Fin k → I,
        Hr (1, t) = ((fixedPointsDiagram H X hstepG).map (homOfLE hn)).hom (γ₂ t) := fun t ↦ by
      apply hinjH r
      have ho1 : Hhom (1, t) = ((fixedPointsCocone H X hstepG c hcG).ι.app n).hom (γ₂ t) :=
        (Hhom.apply_one t).trans (GenLoop.map_apply _ _ γ₂ t)
      rw [hHr_app (1, t), ho1]
      exact (ConcreteCategory.congr_hom (cH.w (homOfLE hn)) (γ₂ t)).symm
    have hprop_aux : ∀ t (y : Fin k → I), y ∈ Cube.boundary (Fin k) →
        Hr (t, y) = ((fixedPointsDiagram H X hstepG).map (homOfLE hm)).hom (γ₁ y) := fun t y hy ↦ by
      apply hinjH r
      have hp : Hhom (t, y) = ((fixedPointsCocone H X hstepG c hcG).ι.app m).hom (γ₁ y) :=
        (Hhom.prop' t y hy).trans (GenLoop.map_apply _ _ γ₁ y)
      rw [hHr_app (t, y), hp]
      exact (ConcreteCategory.congr_hom (cH.w (homOfLE hm)) (γ₁ y)).symm
    let br : MulAction.fixedPoints H (X.obj r) :=
      ⟨(stageFixedBasepoint X hstepG x₀ r).1, fun h ↦ (stageFixedBasepoint X hstepG x₀ r).2 h⟩
    have hf1 : ((fixedPointsDiagram H X hstepG).map (homOfLE hm)).hom
        ⟨(stageFixedBasepoint X hstepG x₀ m).1,
          fun h ↦ (stageFixedBasepoint X hstepG x₀ m).2 h⟩ = br :=
      Subtype.ext (by
        change X.map (homOfLE hm) (X.map (homOfLE (Nat.zero_le m)) x₀.1) =
          X.map (homOfLE (Nat.zero_le r)) x₀.1
        have hc : homOfLE (Nat.zero_le m) ≫ homOfLE hm = homOfLE (Nat.zero_le r) := rfl
        rw [← hc, X.map_comp]; rfl)
    have hf2 : ((fixedPointsDiagram H X hstepG).map (homOfLE hn)).hom
        ⟨(stageFixedBasepoint X hstepG x₀ n).1,
          fun h ↦ (stageFixedBasepoint X hstepG x₀ n).2 h⟩ = br :=
      Subtype.ext (by
        change X.map (homOfLE hn) (X.map (homOfLE (Nat.zero_le n)) x₀.1) =
          X.map (homOfLE (Nat.zero_le r)) x₀.1
        have hc : homOfLE (Nat.zero_le n) ≫ homOfLE hn = homOfLE (Nat.zero_le r) := rfl
        rw [← hc, X.map_comp]; rfl)
    have hrel :
        GenLoop.Homotopic
          (GenLoop.map (((fixedPointsDiagram H X hstepG).map (homOfLE hm)).hom) hf1 γ₁)
          (GenLoop.map (((fixedPointsDiagram H X hstepG).map (homOfLE hn)).hom) hf2 γ₂) :=
      ⟨{ toContinuousMap := Hr
         map_zero_left := fun t ↦ (hzero_aux t).trans (GenLoop.map_apply _ _ γ₁ t).symm
         map_one_left := fun t ↦ (hone_aux t).trans (GenLoop.map_apply _ _ γ₂ t).symm
         prop' := fun t y hy ↦ (hprop_aux t y hy).trans (GenLoop.map_apply _ _ γ₁ y).symm }⟩
    have hstage_eq :
        (equivariantHomotopyGroupDiagram k H X hstepG x₀).map (homOfLE hm)
          (⟦γ₁⟧ : equivariantHomotopyGroup H (X.obj m) k _) =
        (equivariantHomotopyGroupDiagram k H X hstepG x₀).map (homOfLE hn)
          (⟦γ₂⟧ : equivariantHomotopyGroup H (X.obj n) k _) :=
      Quotient.sound hrel
    exact (Types.FilteredColimit.isColimit_eq_iff _ hpc).mpr
      ⟨r, homOfLE hm, homOfLE hn, hstage_eq⟩
  · intro α
    induction α using Quotient.inductionOn with | h γ =>
    let γ₀ : C(Fin k → I, MulAction.fixedPoints H c.pt) := γ.1
    obtain ⟨n, (γ' : C(Fin k → I, MulAction.fixedPoints H (X.obj n))), hγ'⟩ :=
      exists_factor_through_stage cH hcH hstepH γ₀
    let δ : Ω^ (Fin k) ((fixedPointsDiagram H X hstepG).obj n)
        ⟨(stageFixedBasepoint X hstepG x₀ n).1, fun h ↦ (stageFixedBasepoint X hstepG x₀ n).2 h⟩ :=
      ⟨γ', fun t ht ↦ by
        apply hinjH n
        have h1 : cH.ι.app n (γ' t) = γ t := DFunLike.congr_fun hγ' t
        exact h1.trans ((γ.2 t ht).trans (hbase n).symm)⟩
    refine ⟨pc.ι.app n (⟦δ⟧ : equivariantHomotopyGroup H (X.obj n) k _), ?_⟩
    have hfac : colimitToEquivariantHomotopyGroup k H X hstepG c hcG x₀ pc hpc
        (pc.ι.app n (⟦δ⟧ : equivariantHomotopyGroup H (X.obj n) k _)) =
        HomotopyGroup.map (((fixedPointsCocone H X hstepG c hcG).ι.app n).hom)
          (hbase n) ⟦δ⟧ := by
      dsimp [colimitToEquivariantHomotopyGroup]
      exact ConcreteCategory.congr_hom (hpc.fac _ n)
        (⟦δ⟧ : equivariantHomotopyGroup H (X.obj n) k _)
    rw [hfac]
    apply Quotient.sound
    exact ⟨{ toContinuousMap := ((cH.ι.app n).hom.comp γ').comp ContinuousMap.snd
             map_zero_left := fun t ↦
               (GenLoop.map_apply (cH.ι.app n).hom _ δ t).symm
             map_one_left := fun t ↦ DFunLike.congr_fun hγ' t
             prop' := fun _ y _ ↦
               (GenLoop.map_apply (cH.ι.app n).hom _ δ y).symm }⟩

/-- For `k = m + 1 ≥ 1`, each component map `π_{m+1}^H(X_n, x_n) → π_{m+1}^H(c.pt, x_∞)` is a
group homomorphism (`HomotopyGroup.map_mul`). -/
theorem colimitToEquivariantHomotopyGroup_ι_app_mul (m : ℕ) (H : Subgroup G)
    (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (x₀ : MulAction.fixedPoints G (X.obj 0))
    (pc : Cocone (equivariantHomotopyGroupDiagram (m + 1) H X hstepG x₀)) (hpc : IsColimit pc)
    (n : ℕ)
    (α β : equivariantHomotopyGroup H (X.obj n) (m + 1)
      (stageFixedBasepoint X hstepG x₀ n)) :
    let ιn : (equivariantHomotopyGroupDiagram (m + 1) H X hstepG x₀).obj n → pc.pt :=
      pc.ι.app n
    colimitToEquivariantHomotopyGroup (m + 1) H X hstepG c hcG x₀ pc hpc (ιn (α * β)) =
      colimitToEquivariantHomotopyGroup (m + 1) H X hstepG c hcG x₀ pc hpc (ιn α) *
        colimitToEquivariantHomotopyGroup (m + 1) H X hstepG c hcG x₀ pc hpc (ιn β) := by
  intro ιn
  have hbase :
      ((fixedPointsCocone H X hstepG c hcG).ι.app n).hom
          ⟨(stageFixedBasepoint X hstepG x₀ n).1,
            fun h ↦ (stageFixedBasepoint X hstepG x₀ n).2 h⟩ =
        ⟨(colimitFixedBasepoint X c hcG x₀).1,
          fun h ↦ (colimitFixedBasepoint X c hcG x₀).2 h⟩ :=
    Subtype.ext (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.zero_le n))) x₀.1)
  have hfac : ∀ ξ : equivariantHomotopyGroup H (X.obj n) (m + 1)
      (stageFixedBasepoint X hstepG x₀ n),
      colimitToEquivariantHomotopyGroup (m + 1) H X hstepG c hcG x₀ pc hpc (ιn ξ) =
      HomotopyGroup.map (((fixedPointsCocone H X hstepG c hcG).ι.app n).hom) hbase ξ :=
    fun ξ ↦ ConcreteCategory.congr_hom (hpc.fac _ n) ξ
  rw [hfac (α * β), hfac α, hfac β]
  exact HomotopyGroup.map_mul _ _ α β

end SequentialEquivariantHomotopyGroups

/-! ### 2. Weak Homotopy Equivalences and Corollary 3.12 -/

section SequentialWeakHomotopyEquivalences

/-- **Sequential colimit of weak homotopy equivalences (`[Swe, Prop. A.17]`)**: Given a levelwise
weak homotopy equivalence `f : X ⟶ Y` between sequential diagrams of `T₁` spaces whose step maps
are closed embeddings, the induced map `colim_{n ∈ ℕ} X_n ⟶ colim_{n ∈ ℕ} Y_n` is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_colimit_map {X Y : ℕ ⥤ TopCat.{u}}
    [∀ n : ℕ, T1Space (X.obj n)] [∀ n : ℕ, T1Space (Y.obj n)]
    (hstepX : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n))))
    (hstepY : ∀ n : ℕ, Topology.IsClosedEmbedding (Y.map (homOfLE (Nat.le_succ n))))
    (cX : Cocone X) (hcX : IsColimit cX)
    (cY : Cocone Y) (hcY : IsColimit cY)
    (f : X ⟶ Y) (hf : ∀ n : ℕ, (f.app n).hom.IsWeakHomotopyEquivalence) :
    (hcX.desc { pt := cY.pt, ι := f ≫ cY.ι }).hom.IsWeakHomotopyEquivalence := by
  let φ : cX.pt ⟶ cY.pt := hcX.desc { pt := cY.pt, ι := f ≫ cY.ι }
  have hφ_app : ∀ (n : ℕ) (x : X.obj n), φ (cX.ι.app n x) = cY.ι.app n (f.app n x) :=
    fun n x ↦ ConcreteCategory.congr_hom (hcX.fac { pt := cY.pt, ι := f ≫ cY.ι } n) x
  have hinjX : ∀ n : ℕ, Function.Injective (cX.ι.app n) :=
    injective_cocone_ι_app cX hcX fun k ↦ (hstepX k).injective
  have hinjY : ∀ n : ℕ, Function.Injective (cY.ι.app n) :=
    injective_cocone_ι_app cY hcY fun k ↦ (hstepY k).injective
  refine ⟨fun y ↦ ?_, fun k x ↦ ?_⟩
  · obtain ⟨n, yn, rfl⟩ := exists_cocone_ι_eq cY hcY y
    obtain ⟨xn, hjoin⟩ := (hf n).exists_joined yn
    refine ⟨cX.ι.app n xn, ?_⟩
    rw [hφ_app n xn]
    exact hjoin.map (cY.ι.app n).hom.continuous
  · obtain ⟨m, xm, rfl⟩ := exists_cocone_ι_eq cX hcX x
    refine ⟨fun α₁ α₂ hα ↦ ?_, fun β ↦ ?_⟩
    · induction α₁ using Quotient.inductionOn with | h γ₁ =>
      induction α₂ using Quotient.inductionOn with | h γ₂ =>
      obtain ⟨Hhom⟩ := Quotient.exact hα
      obtain ⟨r₁, δ₁, hδ₁⟩ := exists_factor_through_stage cX hcX hstepX γ₁.1
      obtain ⟨r₂, δ₂, hδ₂⟩ := exists_factor_through_stage cX hcX hstepX γ₂.1
      obtain ⟨r₃, HY, hHY⟩ := exists_factor_through_stage cY hcY hstepY Hhom.toContinuousMap
      let r := max (max (max m r₁) r₂) r₃
      have hm : m ≤ r :=
        le_trans (le_trans (le_max_left m r₁) (le_max_left _ _)) (le_max_left _ _)
      have hr₁ : r₁ ≤ r :=
        le_trans (le_trans (le_max_right m r₁) (le_max_left _ _)) (le_max_left _ _)
      have hr₂ : r₂ ≤ r := le_trans (le_max_right _ r₂) (le_max_left _ _)
      have hr₃ : r₃ ≤ r := le_max_right _ _
      let xr : X.obj r := X.map (homOfLE hm) xm
      let γ₁r : Ω^ (Fin k) (X.obj r) xr :=
        ⟨(X.map (homOfLE hr₁)).hom.comp δ₁, fun t ht ↦ by
          apply hinjX r
          have h1 : cX.ι.app r (X.map (homOfLE hr₁) (δ₁ t)) = γ₁ t :=
            (ConcreteCategory.congr_hom (cX.w (homOfLE hr₁)) (δ₁ t)).trans
              (DFunLike.congr_fun hδ₁ t)
          have h2 : cX.ι.app r xr = cX.ι.app m xm :=
            ConcreteCategory.congr_hom (cX.w (homOfLE hm)) xm
          rw [ContinuousMap.comp_apply, h1, h2]
          exact γ₁.2 t ht⟩
      let γ₂r : Ω^ (Fin k) (X.obj r) xr :=
        ⟨(X.map (homOfLE hr₂)).hom.comp δ₂, fun t ht ↦ by
          apply hinjX r
          have h1 : cX.ι.app r (X.map (homOfLE hr₂) (δ₂ t)) = γ₂ t :=
            (ConcreteCategory.congr_hom (cX.w (homOfLE hr₂)) (δ₂ t)).trans
              (DFunLike.congr_fun hδ₂ t)
          have h2 : cX.ι.app r xr = cX.ι.app m xm :=
            ConcreteCategory.congr_hom (cX.w (homOfLE hm)) xm
          rw [ContinuousMap.comp_apply, h1, h2]
          exact γ₂.2 t ht⟩
      have heqY : HomotopyGroup.map (f.app r).hom rfl ⟦γ₁r⟧ =
          HomotopyGroup.map (f.app r).hom rfl ⟦γ₂r⟧ := by
        apply Quotient.sound
        refine ⟨{ toContinuousMap := (Y.map (homOfLE hr₃)).hom.comp HY
                  map_zero_left := fun t ↦ by
                    apply hinjY r
                    change (cY.ι.app r).hom ((Y.map (homOfLE hr₃)).hom (HY (0, t))) =
                      (cY.ι.app r).hom ((GenLoop.map (f.app r).hom rfl γ₁r) t)
                    have hL : (cY.ι.app r).hom ((Y.map (homOfLE hr₃)).hom (HY (0, t))) =
                        Hhom (0, t) :=
                      (ConcreteCategory.congr_hom (cY.w (homOfLE hr₃)) (HY (0, t))).trans
                        (DFunLike.congr_fun hHY (0, t))
                    have hR : (cY.ι.app r).hom
                        ((GenLoop.map (f.app r).hom rfl γ₁r) t) = φ (γ₁ t) := by
                      rw [GenLoop.map_apply, ← hφ_app r (γ₁r t)]
                      congr 1
                      exact (ConcreteCategory.congr_hom (cX.w (homOfLE hr₁)) (δ₁ t)).trans
                        (DFunLike.congr_fun hδ₁ t)
                    rw [hL, Hhom.apply_zero, hR]
                    change (GenLoop.map φ.hom rfl γ₁) t = φ (γ₁ t)
                    exact GenLoop.map_apply φ.hom rfl γ₁ t
                  map_one_left := fun t ↦ by
                    apply hinjY r
                    change (cY.ι.app r).hom ((Y.map (homOfLE hr₃)).hom (HY (1, t))) =
                      (cY.ι.app r).hom ((GenLoop.map (f.app r).hom rfl γ₂r) t)
                    have hL : (cY.ι.app r).hom ((Y.map (homOfLE hr₃)).hom (HY (1, t))) =
                        Hhom (1, t) :=
                      (ConcreteCategory.congr_hom (cY.w (homOfLE hr₃)) (HY (1, t))).trans
                        (DFunLike.congr_fun hHY (1, t))
                    have hR : (cY.ι.app r).hom
                        ((GenLoop.map (f.app r).hom rfl γ₂r) t) = φ (γ₂ t) := by
                      rw [GenLoop.map_apply, ← hφ_app r (γ₂r t)]
                      congr 1
                      exact (ConcreteCategory.congr_hom (cX.w (homOfLE hr₂)) (δ₂ t)).trans
                        (DFunLike.congr_fun hδ₂ t)
                    rw [hL, Hhom.apply_one, hR]
                    change (GenLoop.map φ.hom rfl γ₂) t = φ (γ₂ t)
                    exact GenLoop.map_apply φ.hom rfl γ₂ t
                  prop' := fun t y hy ↦ by
                    apply hinjY r
                    have hp : Hhom (t, y) = _ := Hhom.prop' t y hy
                    change (cY.ι.app r).hom ((Y.map (homOfLE hr₃)).hom (HY (t, y))) =
                      (cY.ι.app r).hom ((GenLoop.map (f.app r).hom rfl γ₁r) y)
                    have hL : (cY.ι.app r).hom ((Y.map (homOfLE hr₃)).hom (HY (t, y))) =
                        Hhom (t, y) :=
                      (ConcreteCategory.congr_hom (cY.w (homOfLE hr₃)) (HY (t, y))).trans
                        (DFunLike.congr_fun hHY (t, y))
                    have hR : (cY.ι.app r).hom
                        ((GenLoop.map (f.app r).hom rfl γ₁r) y) =
                        φ (cX.ι.app m xm) := by
                      rw [GenLoop.map_apply, ← hφ_app r (γ₁r y)]
                      congr 1
                      exact (ConcreteCategory.congr_hom (cX.w (homOfLE hr₁)) (δ₁ y)).trans
                        ((DFunLike.congr_fun hδ₁ y).trans (γ₁.2 y hy))
                    rw [hL, hp, hR]
                    change (GenLoop.map φ.hom rfl γ₁) y = φ (cX.ι.app m xm)
                    rw [GenLoop.map_apply]
                    exact congrArg φ (γ₁.2 y hy) }⟩
      have hxr : (cX.ι.app r).hom xr = cX.ι.app m xm :=
        ConcreteCategory.congr_hom (cX.w (homOfLE hm)) xm
      have hγ₁ : HomotopyGroup.map (cX.ι.app r).hom hxr ⟦γ₁r⟧ = ⟦γ₁⟧ := by
        apply Quotient.sound
        refine ⟨{ toContinuousMap := ⟨fun p : I × (Fin k → I) ↦ (cX.ι.app r) (γ₁r p.2),
                    (cX.ι.app r).hom.continuous.comp (γ₁r.1.continuous.comp continuous_snd)⟩
                  map_zero_left := fun t ↦ (GenLoop.map_apply (cX.ι.app r).hom hxr γ₁r t).symm
                  map_one_left := fun t ↦
                    (ConcreteCategory.congr_hom (cX.w (homOfLE hr₁)) (δ₁ t)).trans
                      (DFunLike.congr_fun hδ₁ t)
                  prop' := fun _ y hy ↦ by
                    change (cX.ι.app r) (γ₁r y) = (GenLoop.map (cX.ι.app r).hom hxr γ₁r) y
                    exact (GenLoop.map_apply (cX.ι.app r).hom hxr γ₁r y).symm }⟩
      have hγ₂ : HomotopyGroup.map (cX.ι.app r).hom hxr ⟦γ₂r⟧ = ⟦γ₂⟧ := by
        apply Quotient.sound
        refine ⟨{ toContinuousMap := ⟨fun p : I × (Fin k → I) ↦ (cX.ι.app r) (γ₂r p.2),
                    (cX.ι.app r).hom.continuous.comp (γ₂r.1.continuous.comp continuous_snd)⟩
                  map_zero_left := fun t ↦ (GenLoop.map_apply (cX.ι.app r).hom hxr γ₂r t).symm
                  map_one_left := fun t ↦
                    (ConcreteCategory.congr_hom (cX.w (homOfLE hr₂)) (δ₂ t)).trans
                      (DFunLike.congr_fun hδ₂ t)
                  prop' := fun _ y hy ↦ by
                    change (cX.ι.app r) (γ₂r y) = (GenLoop.map (cX.ι.app r).hom hxr γ₂r) y
                    exact (GenLoop.map_apply (cX.ι.app r).hom hxr γ₂r y).symm }⟩
      rw [← hγ₁, ← hγ₂, ((hf r).bijective k xr).1 heqY]
    · induction β using Quotient.inductionOn with | h γ =>
      cases k with
      | zero =>
        obtain ⟨r₀, y₀, hy₀⟩ := exists_cocone_ι_eq cY hcY (γ default)
        let r := max m r₀
        have hm : m ≤ r := le_max_left m r₀
        have hr₀ : r₀ ≤ r := le_max_right m r₀
        let yr : Y.obj r := Y.map (homOfLE hr₀) y₀
        obtain ⟨η₀, hjoin⟩ := (hf r).exists_joined yr
        let η : Ω^ (Fin 0) cX.pt (cX.ι.app m xm) :=
          ⟨ContinuousMap.const (Fin 0 → I) ((cX.ι.app r).hom η₀), fun t ht ↦ by
            simp [Cube.boundary] at ht⟩
        obtain ⟨p, hp0, hp1⟩ := hjoin
        refine ⟨⟦η⟧, Quotient.sound ⟨({
          toContinuousMap := ⟨fun q : I × (Fin 0 → I) ↦ (cY.ι.app r).hom (p q.1),
            (cY.ι.app r).hom.continuous.comp (p.continuous.comp continuous_fst)⟩
          map_zero_left := fun t ↦ by
            change (cY.ι.app r).hom (p.toFun 0) = (GenLoop.map φ.hom rfl η) t
            rw [hp0, GenLoop.map_apply φ.hom rfl η t]
            exact (hφ_app r η₀).symm
          map_one_left := fun t ↦ by
            have ht0 : t = default := Subsingleton.elim t default
            subst ht0
            change (cY.ι.app r).hom (p.toFun 1) = γ default
            rw [hp1]
            exact (ConcreteCategory.congr_hom (cY.w (homOfLE hr₀)) y₀).trans hy₀
          prop' := fun _ y hy ↦ by simp [Cube.boundary] at hy } :
          (GenLoop.map φ.hom rfl η).1.HomotopyRel γ.1 (Cube.boundary (Fin 0)))⟩⟩
      | succ d =>
        obtain ⟨r₀, δ, hδ⟩ := exists_factor_through_stage cY hcY hstepY γ.1
        let r := max m r₀
        have hm : m ≤ r := le_max_left m r₀
        have hr₀ : r₀ ≤ r := le_max_right m r₀
        let xr : X.obj r := X.map (homOfLE hm) xm
        have hmem0 : (fun _ : Fin (d + 1) ↦ (0 : I)) ∈ Cube.boundary (Fin (d + 1)) :=
          Cube.boundary_fin_succ_iff.mpr (Or.inl (Or.inl rfl))
        have hfr_xr : (f.app r).hom xr =
            (Y.map (homOfLE hr₀)).hom (δ (fun _ ↦ 0)) := by
          apply hinjY r
          have h1 : cY.ι.app r ((f.app r).hom xr) = φ (cX.ι.app m xm) := by
            rw [← hφ_app r xr]
            exact congrArg φ (ConcreteCategory.congr_hom (cX.w (homOfLE hm)) xm)
          have h2 : cY.ι.app r ((Y.map (homOfLE hr₀)).hom (δ (fun _ ↦ 0))) = γ (fun _ ↦ 0) :=
            (ConcreteCategory.congr_hom (cY.w (homOfLE hr₀)) (δ (fun _ ↦ 0))).trans
              (DFunLike.congr_fun hδ (fun _ ↦ 0))
          rw [h1, h2]
          exact (γ.2 (fun _ ↦ 0) hmem0).symm
        let γr : Ω^ (Fin (d + 1)) (Y.obj r) ((f.app r).hom xr) :=
          ⟨(Y.map (homOfLE hr₀)).hom.comp δ, fun t ht ↦ by
            apply hinjY r
            have h1 : cY.ι.app r (Y.map (homOfLE hr₀) (δ t)) = γ t :=
              (ConcreteCategory.congr_hom (cY.w (homOfLE hr₀)) (δ t)).trans
                (DFunLike.congr_fun hδ t)
            have h2 : cY.ι.app r ((f.app r).hom xr) = φ (cX.ι.app m xm) := by
              rw [← hφ_app r xr]
              exact congrArg φ (ConcreteCategory.congr_hom (cX.w (homOfLE hm)) xm)
            rw [ContinuousMap.comp_apply, h1, h2]
            exact γ.2 t ht⟩
        obtain ⟨αr, hαr⟩ := ((hf r).bijective (d + 1) xr).2 ⟦γr⟧
        induction αr using Quotient.inductionOn with | h ηr =>
        obtain ⟨Hr⟩ := Quotient.exact hαr
        let η : Ω^ (Fin (d + 1)) cX.pt (cX.ι.app m xm) :=
          ⟨(cX.ι.app r).hom.comp ηr.1, fun t ht ↦ by
            rw [ContinuousMap.comp_apply, ηr.2 t ht]
            exact ConcreteCategory.congr_hom (cX.w (homOfLE hm)) xm⟩
        refine ⟨⟦η⟧, Quotient.sound ⟨({
          toContinuousMap := (cY.ι.app r).hom.comp Hr.toContinuousMap
          map_zero_left := fun t ↦ by
            have hmap :
                (GenLoop.map (f.app r).hom (rfl : (f.app r).hom xr = (f.app r).hom xr) ηr) t =
                  (f.app r).hom (ηr t) :=
              GenLoop.map_apply _ _ ηr t
            change (cY.ι.app r).hom (Hr (0, t)) = (GenLoop.map φ.hom rfl η) t
            rw [Hr.apply_zero]
            change
              (cY.ι.app r).hom
                ((GenLoop.map (f.app r).hom (rfl : (f.app r).hom xr = (f.app r).hom xr) ηr) t) =
                (GenLoop.map φ.hom rfl η) t
            rw [hmap, GenLoop.map_apply φ.hom rfl η t]
            exact (hφ_app r (ηr t)).symm
          map_one_left := fun t ↦ by
            change (cY.ι.app r).hom (Hr (1, t)) = γ t
            rw [Hr.apply_one]
            exact (ConcreteCategory.congr_hom (cY.w (homOfLE hr₀)) (δ t)).trans
              (DFunLike.congr_fun hδ t)
          prop' := fun t y hy ↦ by
            have hp : Hr (t, y) = _ := Hr.prop' t y hy
            have hmap :
                (GenLoop.map (f.app r).hom (rfl : (f.app r).hom xr = (f.app r).hom xr) ηr) y =
                  (f.app r).hom (ηr y) :=
              GenLoop.map_apply _ _ ηr y
            change (cY.ι.app r).hom (Hr (t, y)) = (GenLoop.map φ.hom rfl η) y
            rw [hp]
            change
              (cY.ι.app r).hom
                ((GenLoop.map (f.app r).hom (rfl : (f.app r).hom xr = (f.app r).hom xr) ηr) y) =
                (GenLoop.map φ.hom rfl η) y
            rw [hmap, GenLoop.map_apply φ.hom rfl η y]
            exact (hφ_app r (ηr y)).symm } :
          (GenLoop.map φ.hom rfl η).1.HomotopyRel γ.1
            (Cube.boundary (Fin (d + 1))))⟩⟩

/-- Sequential diagram `n ↦ TopCat.of (EquivariantMap H K (X.obj n))` in `TopCat.{u}` where each
mapping space carries the subspace topology induced from `C(K, X.obj n)`. -/
@[expose]
def equivariantMapTopDiagram {G : Type*} [Group G] (K : Type u) [TopologicalSpace K]
    [MulAction G K] (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (H : Subgroup G) : ℕ ⥤ TopCat.{u} where
  obj n := TopCat.of (EquivariantMap H K (X.obj n))
  map {m n} f :=
    TopCat.ofHom
      ⟨fun g : EquivariantMap H K (X.obj m) ↦
        ({ toContinuousMap := (X.map f).hom.comp g.toContinuousMap
           map_smul' := fun h k ↦ by
             have hle : m ≤ n := leOfHom f
             have heq : f = homOfLE hle := Subsingleton.elim _ _
             simp only [ContinuousMap.comp_apply, Subgroup.smul_def]
             rw [heq, ← map_homOfLE_smul X hstepG hle]
             exact congrArg (X.map (homOfLE hle)) (g.map_smul h k) } :
          EquivariantMap H K (X.obj n)), by
        rw [continuous_induced_rng]
        exact (ContinuousMap.continuous_postcomp (X.map f).hom).comp
          continuous_induced_dom⟩
  map_id n := by
    dsimp
    ext g k
    simp
  map_comp {m n r} f g := by
    dsimp
    ext h k
    simp

/-- Each transition map in `equivariantMapTopDiagram` is a closed embedding when `K` is compact
Hausdorff and the transition maps of `X` are closed embeddings. -/
theorem isClosedEmbedding_equivariantMapTopDiagram_step {G : Type*} [Group G]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] [MulAction G K]
    (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n))))
    (H : Subgroup G) (n : ℕ) :
    Topology.IsClosedEmbedding
      ((equivariantMapTopDiagram K X hstepG H).map (homOfLE (Nat.le_succ n))) := by
  let ι := X.map (homOfLE (Nat.le_succ n))
  have hι_emb : Topology.IsClosedEmbedding ι := hstep n
  let codEmb : Topology.IsEmbedding
      (fun x : X.obj n ↦ (⟨ι x, ⟨x, rfl⟩⟩ : Set.range ι)) :=
    hι_emb.isEmbedding.codRestrict (Set.range ι) (fun x ↦ ⟨x, rfl⟩)
  let e : X.obj n ≃ₜ Set.range ι :=
    codEmb.toHomeomorphOfSurjective fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩
  have hpost_emb : Topology.IsClosedEmbedding
      (fun f : C(K, X.obj n) ↦ ι.hom.comp f) := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (ContinuousMap.continuous_postcomp ι.hom)
      (fun f₁ f₂ h ↦ by
        ext k
        exact hι_emb.injective (DFunLike.congr_fun h k))
      fun F hF ↦ ?_
    let R : Set C(K, X.obj (n + 1)) := {g | ∀ k : K, g k ∈ Set.range ι}
    have hR_closed : IsClosed R := by
      have heq : R = ⋂ k : K, (fun g : C(K, X.obj (n + 1)) ↦ g k) ⁻¹' Set.range ι := by
        ext g
        simp [R]
      rw [heq]
      exact isClosed_iInter fun k ↦ hι_emb.isClosed_range.preimage (continuous_eval_const k)
    let Φ : R → C(K, X.obj n) := fun g ↦
      ⟨fun k ↦ e.symm ⟨g.1 k, g.2 k⟩,
        e.symm.continuous.comp (g.1.continuous.subtype_mk g.2)⟩
    have hΦ_cont : Continuous Φ := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have heval : Continuous (fun p : R × K ↦ p.1.1 p.2) :=
        continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)
      exact e.symm.continuous.comp (heval.subtype_mk fun p ↦ p.1.2 p.2)
    have himg : (fun f : C(K, X.obj n) ↦ ι.hom.comp f) '' F = Subtype.val '' (Φ ⁻¹' F) := by
      ext g
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨f, hfF, rfl⟩
        refine ⟨ι.hom.comp f, fun k ↦ ⟨f k, rfl⟩, ?_, rfl⟩
        convert hfF using 1
        ext k
        exact e.symm_apply_apply (f k)
      · rintro ⟨g', hgR, hgF, rfl⟩
        refine ⟨Φ ⟨g', hgR⟩, hgF, ?_⟩
        ext k
        exact congrArg Subtype.val (e.apply_symm_apply ⟨g' k, hgR k⟩)
    rw [himg]
    exact hR_closed.isClosedMap_subtype_val _ (hF.preimage hΦ_cont)
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (by
      change Continuous (fun g : EquivariantMap H K (X.obj n) ↦
        ({ toContinuousMap := ι.hom.comp g.toContinuousMap
           map_smul' := fun h k ↦ by
             change ι (g (h • k)) = (h : G) • ι (g k)
             rw [← hstepG n (h : G) (g k)]
             exact congrArg ι (g.map_smul h k) } : EquivariantMap H K (X.obj (n + 1))))
      rw [continuous_induced_rng]
      exact (ContinuousMap.continuous_postcomp ι.hom).comp continuous_induced_dom)
    (fun (f₁ f₂ : EquivariantMap H K (X.obj n)) h ↦ EquivariantMap.ext fun k ↦
      hι_emb.injective (DFunLike.congr_fun (congrArg EquivariantMap.toContinuousMap h) k))
    fun (F : Set (EquivariantMap H K (X.obj n))) (hF : IsClosed F) ↦ ?_
  rw [isClosed_induced_iff] at hF
  obtain ⟨U, hU, rfl⟩ := hF
  let F₀ : Set (EquivariantMap H K (X.obj n)) :=
    (fun f : EquivariantMap H K (X.obj n) ↦ f.toContinuousMap) ⁻¹' U
  change IsClosed (((equivariantMapTopDiagram K X hstepG H).map (homOfLE (Nat.le_succ n))) '' F₀)
  have himg_eq : ((equivariantMapTopDiagram K X hstepG H).map (homOfLE (Nat.le_succ n))) '' F₀ =
      (fun g : EquivariantMap H K (X.obj (n + 1)) ↦ g.toContinuousMap) ⁻¹'
        ((fun f : C(K, X.obj n) ↦ ι.hom.comp f) '' U) := by
    ext (g : EquivariantMap H K (X.obj (n + 1)))
    constructor
    · rintro ⟨f, hfU, rfl⟩
      exact ⟨f.toContinuousMap, hfU, rfl⟩
    · rintro ⟨f, hfU, hfg⟩
      refine ⟨⟨f, fun h k ↦ ?_⟩, hfU, EquivariantMap.ext fun k ↦ DFunLike.congr_fun hfg k⟩
      apply hι_emb.injective
      have h1 : ι (f (h • k)) = g (h • k) := DFunLike.congr_fun hfg (h • k)
      have h2 : ι (h • f k) = h • g k := by
        rw [Subgroup.smul_def, hstepG n (h : G) (f k), Subgroup.smul_def]
        exact congrArg ((h : G) • ·) (DFunLike.congr_fun hfg k)
      rw [h1, h2, g.map_smul]
  rw [himg_eq]
  exact isClosed_induced_iff.mpr
    ⟨(fun f : C(K, X.obj n) ↦ ι.hom.comp f) '' U, hpost_emb.isClosedMap U hU, rfl⟩

/-- **Corollary 3.12**: For a compact Hausdorff `G`-space `K`, a sequence
`X_0 → X_1 → ⋯` of `u`-CGWH spaces along closed `G`-inclusions, and a closed subgroup `H ≤ G`,
`τ^H : colim_{n ∈ ℕ} EquivariantMap H K X_n → EquivariantMap H K (colim_{n ∈ ℕ} X_n)` is a weak
homotopy equivalence (`ContinuousMap.IsWeakHomotopyEquivalence`). -/
theorem corollary_3_12_isWeakHomotopyEquivalence {G : Type*} [Group G]
    (K : CompHaus.{u}) [MulAction G K]
    (X : ℕ ⥤ TopCat.{u}) [∀ n : ℕ, UCGWHSpace.{u} (X.obj n)] [∀ n : ℕ, MulAction G (X.obj n)]
    (hstepG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      X.map (homOfLE (Nat.le_succ n)) (g • x) = g • X.map (homOfLE (Nat.le_succ n)) x)
    (c : Cocone X) (hc : IsColimit c) [MulAction G c.pt]
    (hcG : ∀ (n : ℕ) (g : G) (x : X.obj n),
      let ι : X.obj n → c.pt := (c.ι.app n).hom
      ι (g • x) = g • ι x)
    (hstep : ∀ n : ℕ, Topology.IsClosedEmbedding (X.map (homOfLE (Nat.le_succ n))))
    (H : Subgroup G)
    (mcH : Cocone (equivariantMapTopDiagram K X hstepG H)) (hmcH : IsColimit mcH) :
    let coc : Cocone (equivariantMapTopDiagram K X hstepG H) :=
      { pt := TopCat.of (EquivariantMap H K c.pt)
        ι :=
          { app := fun n ↦
              (TopCat.ofHom
                ⟨fun f : EquivariantMap H K (X.obj n) ↦
                  ({ toContinuousMap := (c.ι.app n).hom.comp f.toContinuousMap
                     map_smul' := fun h k ↦ by
                       have hcGn := hcG n (h : G) (f.toContinuousMap k)
                       dsimp only at hcGn
                       simp only [ContinuousMap.comp_apply, Subgroup.smul_def]
                       rw [← hcGn]
                       exact congrArg (c.ι.app n) (f.map_smul h k) } :
                    EquivariantMap H K c.pt), by
                  rw [continuous_induced_rng]
                  exact (ContinuousMap.continuous_postcomp (c.ι.app n).hom).comp
                    continuous_induced_dom⟩ :
                TopCat.of (EquivariantMap H K (X.obj n)) ⟶
                  TopCat.of (EquivariantMap H K c.pt))
            naturality := fun {m n} f ↦ by
              simp only [Functor.const_obj_map]
              dsimp [equivariantMapTopDiagram]
              ext g k
              exact ConcreteCategory.congr_hom (c.w f) (g k) } }
    let τH : mcH.pt ⟶ TopCat.of (EquivariantMap H K c.pt) := hmcH.desc coc
    τH.hom.IsWeakHomotopyEquivalence := by
  intro coc τH
  have hT1X : ∀ n : ℕ, T1Space (X.obj n) := fun _ ↦
    UWeakHausdorffSpace.instT1SpaceOfUWeakHausdorffSpace
  have hT1H : ∀ n : ℕ, T1Space ((equivariantMapTopDiagram K X hstepG H).obj n) := fun n ↦
    ⟨fun (f : EquivariantMap H K (X.obj n)) ↦ by
      have hsing : IsClosed ({f.toContinuousMap} : Set C(K, X.obj n)) := isClosed_singleton
      have hpre : (fun g : EquivariantMap H K (X.obj n) ↦ g.toContinuousMap) ⁻¹'
          {f.toContinuousMap} = ({f} : Set (EquivariantMap H K (X.obj n))) := by
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ EquivariantMap.ext fun k ↦ DFunLike.congr_fun h k,
          congrArg EquivariantMap.toContinuousMap⟩
      change IsClosed ({f} : Set (EquivariantMap H K (X.obj n)))
      rw [← hpre]
      exact hsing.preimage continuous_induced_dom⟩
  have hstepH : ∀ n : ℕ,
      Topology.IsClosedEmbedding
        ((equivariantMapTopDiagram K X hstepG H).map (homOfLE (Nat.le_succ n))) :=
    isClosedEmbedding_equivariantMapTopDiagram_step K X hstepG hstep H
  have hinj : ∀ n : ℕ, Function.Injective (c.ι.app n) :=
    injective_cocone_ι_app c hc fun k ↦ (hstep k).injective
  have hτ_app : ∀ (n : ℕ) (f : EquivariantMap H K (X.obj n)) (k : K),
      τH (mcH.ι.app n f) k = c.ι.app n (f k) := fun n f k ↦ by
    have hfac := ConcreteCategory.congr_hom (hmcH.fac coc n) f
    exact DFunLike.congr_fun hfac k
  have hτ_bij : Function.Bijective τH := by
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨m, f₁, rfl⟩ := exists_cocone_ι_eq _ hmcH z₁
      obtain ⟨n, f₂, rfl⟩ := exists_cocone_ι_eq _ hmcH z₂
      let f₁' : EquivariantMap H K (X.obj m) := f₁
      let f₂' : EquivariantMap H K (X.obj n) := f₂
      let r := max m n
      have hm : m ≤ r := le_max_left m n
      have hn : n ≤ r := le_max_right m n
      rw [cocone_ι_eq_iff _ hmcH]
      refine ⟨r, hm, hn, ?_⟩
      apply EquivariantMap.ext (G := H) (X := K) (Y := X.obj r)
      intro k
      apply hinj r
      have h1 : c.ι.app r (X.map (homOfLE hm) (f₁' k)) = τH (mcH.ι.app m f₁') k :=
        (ConcreteCategory.congr_hom (c.w (homOfLE hm)) (f₁' k)).trans (hτ_app m f₁' k).symm
      have h2 : c.ι.app r (X.map (homOfLE hn) (f₂' k)) = τH (mcH.ι.app n f₂') k :=
        (ConcreteCategory.congr_hom (c.w (homOfLE hn)) (f₂' k)).trans (hτ_app n f₂' k).symm
      change c.ι.app r (X.map (homOfLE hm) (f₁' k)) = c.ι.app r (X.map (homOfLE hn) (f₂' k))
      rw [h1, h2, hz]
    · obtain ⟨n, f', hf'⟩ := exists_factor_through_stage c hc hstep g.toContinuousMap
      let fH : EquivariantMap H K (X.obj n) :=
        { toContinuousMap := f'
          map_smul' := fun h k ↦ by
            apply hinj n
            have hcGn := hcG n (h : G) (f' k)
            dsimp only at hcGn
            have h1 : c.ι.app n (f' (h • k)) = g (h • k) := DFunLike.congr_fun hf' (h • k)
            have h2 : c.ι.app n (h • f' k) = h • g k := by
              rw [Subgroup.smul_def, hcGn, Subgroup.smul_def]
              exact congrArg ((h : G) • ·) (DFunLike.congr_fun hf' k)
            rw [h1, h2, g.map_smul] }
      refine ⟨mcH.ι.app n fH, ?_⟩
      ext k
      exact (hτ_app n fH k).trans (DFunLike.congr_fun hf' k)
  have hlift_compact : ∀ {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
      (γ : C(S, EquivariantMap H K c.pt)),
      ∃ δ : C(S, mcH.pt), ∀ s : S, τH (δ s) = γ s := by
    intro S _ _ _ γ
    have hγ_cont : Continuous (fun s : S ↦ (γ s).toContinuousMap) :=
      continuous_induced_dom.comp γ.continuous
    let γ_unc : C(S × K, c.pt) := ContinuousMap.uncurry ⟨fun s ↦ (γ s).toContinuousMap, hγ_cont⟩
    obtain ⟨n, Φ, hΦ⟩ := exists_factor_through_stage c hc hstep γ_unc
    let δn : C(S, EquivariantMap H K (X.obj n)) :=
      ⟨fun s ↦
        { toContinuousMap := Φ.curry s
          map_smul' := fun h k ↦ by
            apply hinj n
            have h1 : c.ι.app n (Φ (s, h • k)) = γ s (h • k) :=
              DFunLike.congr_fun hΦ (s, h • k)
            have h2 : c.ι.app n (h • Φ (s, k)) = h • γ s k := by
              rw [Subgroup.smul_def, hcG n (h : G) (Φ (s, k)), Subgroup.smul_def]
              exact congrArg ((h : G) • ·) (DFunLike.congr_fun hΦ (s, k))
            change c.ι.app n (Φ (s, h • k)) = c.ι.app n (h • Φ (s, k))
            rw [h1, h2, (γ s).map_smul] },
        by
          rw [continuous_induced_rng]
          exact Φ.curry.continuous⟩
    refine ⟨(mcH.ι.app n).hom.comp δn, fun s ↦ ?_⟩
    ext k
    exact (hτ_app n (δn s) k).trans (DFunLike.congr_fun hΦ (s, k))
  refine ⟨fun y ↦ ?_, fun d x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hτ_bij.2 y
    exact ⟨x, Joined.refl _⟩
  · refine ⟨fun α₁ α₂ hα ↦ ?_, fun β ↦ ?_⟩
    · induction α₁ using Quotient.inductionOn with | h γ₁ =>
      induction α₂ using Quotient.inductionOn with | h γ₂ =>
      obtain ⟨Hhom⟩ := Quotient.exact hα
      obtain ⟨Hmc, hHmc⟩ := hlift_compact Hhom.toContinuousMap
      apply Quotient.sound
      refine ⟨{ toContinuousMap := Hmc
                map_zero_left := fun t ↦ hτ_bij.1 ((hHmc (0, t)).trans
                  ((Hhom.apply_zero t).trans (GenLoop.map_apply τH.hom _ γ₁ t)))
                map_one_left := fun t ↦ hτ_bij.1 ((hHmc (1, t)).trans
                  ((Hhom.apply_one t).trans (GenLoop.map_apply τH.hom _ γ₂ t)))
                prop' := fun t y hy ↦ hτ_bij.1 ((hHmc (t, y)).trans
                  ((Hhom.prop' t y hy).trans (GenLoop.map_apply τH.hom _ γ₁ y))) }⟩
    · induction β using Quotient.inductionOn with | h γ =>
      obtain ⟨δ', hδ'⟩ := hlift_compact γ.1
      let δ : Ω^ (Fin d) mcH.pt x :=
        ⟨δ', fun t ht ↦ hτ_bij.1 ((hδ' t).trans (γ.2 t ht))⟩
      let Hδ : C(I × (Fin d → I), TopCat.of (EquivariantMap H K c.pt)) :=
        ⟨fun p : I × (Fin d → I) ↦ τH (δ' p.2),
          τH.hom.continuous.comp (δ'.continuous.comp continuous_snd)⟩
      refine ⟨⟦δ⟧, Quotient.sound ⟨{
        toContinuousMap := Hδ
        map_zero_left := fun t ↦ (GenLoop.map_apply τH.hom _ δ t).symm
        map_one_left := fun t ↦ hδ' t
        prop' := fun _ y hy ↦ (GenLoop.map_apply τH.hom _ δ y).symm }⟩⟩

end SequentialWeakHomotopyEquivalences

end Papers.arxiv_2508_19037
