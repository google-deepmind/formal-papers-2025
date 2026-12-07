module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. L. Kozlov, A. G. Leiderman, "On two
   methods of constructing compactifications of topological groups", arXiv:2507.10353,
   https://arxiv.org/abs/2507.10353v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.RoelckeUniformity
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactification.Equivariant
public import PaperLib.Topology.Compactification.Poset
public import PaperLib.Topology.Compactification.Samuel
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2507_10353.Defs

import Mathlib.Topology.Compactification.StoneCech

/-!
# Equivariant, Uniform, and Roelcke Hierarchy of Group Compactifications

Formalization of Section 3.1 of K. L. Kozlov and A. G. Leiderman, *"On two
methods of constructing compactifications of topological groups"* (`arXiv:2507.10353v2`), under
standard Lean axioms: the equivariant/uniform hierarchy,
maximality of the Roelcke compactification $b_r G$ in $\mathbb{G}^{\leftrightarrow}(G)$ and
$\mathbb{G}^*(G)$, SIN and commutative group behavior,
and closed-remainder Stone--Čech quotient separations on $\mathbb{Z}$ and `DihedralGroup 0`.

## Main declarations

- `isGCompactification_iff_equivariant`, `isGBiCompactification_iff_biEquivariant`,
  `isGStarCompactification_iff_involutive`, `IsGStarCompactification.isGBiCompactification`:
  equivalence with `PaperLib` equivariant compactification classes and inclusion
  $\mathbb{G}^*(G) \subseteq \mathbb{G}^{\leftrightarrow}(G) \subseteq \mathbb{G}(G)$.
- `subspaceUniformity`, `invSubspaceUniformity`, `supSubspaceUniformity`,
  `invUniformityCompactification`, `supUniformityCompactification`: induced totally bounded
  equiuniformities $\mathcal{U}$, $\mathcal{U}^{-1}$, and $\mathcal{U} \vee \mathcal{U}^{-1}$.
- `isGStarCompactification_roelcke`, `le_roelcke_of_isGBiCompactification`,
  `isGreatest_roelckeGBiPoset`, `isGreatest_roelckeGStarPoset`: $b_r G$ as greatest element of
  $\mathbb{G}^{\leftrightarrow}(G)$ and $\mathbb{G}^*(G)$.
- `le_roelcke_of_isGCompactification_of_isSINGroup`,
  `isGBiCompactification_iff_isGCompactification_of_commGroup`,
  `exists_gBiPoset_not_gStarClass_int`, `not_isGBiCompactification_dihedralCollapse`:
  SIN/commutative properties and strict class separations.

## Source correspondence

- `versionArchivKozLiedII.tex` (`arXiv:2507.10353v2`), §3.1:
  Proposition `\label{compinv}`, Proposition `\label{coinunif}`, Proposition `\label{blrlck}`,
  Remark `\label{examp36}`, and Example `\label{examp36}`.

## Formalization Notes

- **SIN-group remark (`\label{examp36}`, `versionArchivKozLiedII.tex` L501--505,
  `arXiv:2507.10353v2`)**: On SIN groups, $\forall bG \in \mathbb{G}(G),\ bG \le b_r G$ holds
  (`le_roelcke_of_isGCompactification_of_isSINGroup`), while $\mathbb{G}^{\leftrightarrow}(G) =
  \mathbb{G}(G)$ holds for commutative and precompact groups
  (`isGBiCompactification_iff_isGCompactification_of_commGroup`), but fails on discrete
  `DihedralGroup 0` (`not_isGBiCompactification_dihedralCollapse`).
-/

public section
namespace Papers.arxiv_2507_10353
open Filter Function Set TopologicalSpace Topology
open scoped Uniformity
universe u

/-! ### 1. Equivariant hierarchy, inverse uniformities, and Roelcke maximality -/
section EquivariantHierarchy
variable {G : Type u} [Group G] [TopologicalSpace G]
private lemma exists_action_iff {C : HausdorffCompactification G} (α : G → G → G) :
    (∃ θ : G → C → C, Continuous (uncurry θ) ∧ (∀ x, θ 1 x = x) ∧
      (∀ g h x, θ (g * h) x = θ g (θ h x)) ∧ ∀ g x, θ g (C.emb x) = C.emb (α g x)) ↔
    ∃ (act : MulAction G C), @ContinuousSMul G C act.toSMul _ _ ∧
      ∀ g x, C.emb (α g x) = @SMul.smul G C act.toSMul g (C.emb x) :=
  ⟨fun ⟨θ, hc, h1, hm, he⟩ ↦ ⟨{ smul := θ, one_smul := h1, mul_smul := hm },
      ⟨@ContinuousSMul.mk G C ⟨θ⟩ _ _ hc, fun g x ↦ (he g x).symm⟩⟩,
   fun ⟨a, hc, he⟩ ↦ ⟨@SMul.smul G C a.toSMul,
      @ContinuousSMul.continuous_smul G C a.toSMul _ _ hc, a.one_smul, a.mul_smul,
      fun g x ↦ (he g x).symm⟩⟩
/-- `IsGCompactification C` agrees with `TopologicalSpace.IsGCompactification G C.emb`. -/
theorem isGCompactification_iff_equivariant {C : HausdorffCompactification G} :
    IsGCompactification C ↔ TopologicalSpace.IsGCompactification G C.emb := by
  rw [isGCompactification_iff, TopologicalSpace.isGCompactification_def]
  exact ⟨fun h ↦ ⟨C.isHausdorffCompactification_emb, (exists_action_iff (· * ·)).mp h⟩,
    fun ⟨_, h⟩ ↦ (exists_action_iff (· * ·)).mpr h⟩
/-- `IsGBiCompactification C` agrees with `IsBiEquivariantCompactification C.emb`. -/
theorem isGBiCompactification_iff_biEquivariant {C : HausdorffCompactification G} :
    IsGBiCompactification C ↔ TopologicalSpace.IsBiEquivariantCompactification C.emb := by
  rw [isGBiCompactification_iff, isGCompactification_iff,
    TopologicalSpace.isBiEquivariantCompactification_def]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨C.isHausdorffCompactification_emb, (exists_action_iff (· * ·)).mp h₁,
      (exists_action_iff fun g h ↦ h * g⁻¹).mp h₂⟩,
    fun ⟨_, h₁, h₂⟩ ↦ ⟨(exists_action_iff (· * ·)).mpr h₁,
      (exists_action_iff fun g h ↦ h * g⁻¹).mpr h₂⟩⟩
/-- `IsGStarCompactification C` agrees with `IsInvolutiveGCompactification C.emb`. -/
theorem isGStarCompactification_iff_involutive {C : HausdorffCompactification G} :
    IsGStarCompactification C ↔ TopologicalSpace.IsInvolutiveGCompactification C.emb := by
  rw [isGStarCompactification_iff, isGCompactification_iff,
    TopologicalSpace.isInvolutiveGCompactification_def]
  exact ⟨fun ⟨h₁, s, hs, hinv, hse⟩ ↦ ⟨C.isHausdorffCompactification_emb,
      (exists_action_iff (· * ·)).mp h₁, s, hs, isSelfInverse_iff.mp hinv, hse⟩,
    fun ⟨_, h₁, s, hs, hinv, hse⟩ ↦ ⟨(exists_action_iff (· * ·)).mpr h₁,
      s, hs, isSelfInverse_iff.mpr hinv, hse⟩⟩
private lemma continuous_uncurry_invAction {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) :
    Continuous (Function.uncurry (invAction hC.selfInverse hC.isGCompactification.action)) := by
  rw [invAction_def]
  exact hC.continuous_selfInverse.comp <| hC.isGCompactification.continuous_uncurry_action.comp <|
    continuous_fst.prodMk (hC.continuous_selfInverse.comp continuous_snd)
/-- Every $G^*$-compactification of $G$ is a $G^{\leftrightarrow}$-compactification. -/
theorem IsGStarCompactification.isGBiCompactification {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) : IsGBiCompactification C :=
  IsGBiCompactification.of_continuous_ext hC.isGCompactification (continuous_uncurry_invAction hC)
    fun g h ↦ by simp [invAction_apply, mul_inv_rev]
/-- On a $G^*$-compactification, `biAction` equals `invAction selfInverse action`. -/
theorem IsGStarCompactification.biAction_eq_invAction {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) :
    hC.isGBiCompactification.biAction = invAction hC.selfInverse hC.isGCompactification.action :=
  eq_of_isGBiCompactification hC.isGBiCompactification.continuous_uncurry_biAction
    (continuous_uncurry_invAction hC) hC.isGBiCompactification.biAction_emb
    fun g h ↦ by simp [invAction_apply, mul_inv_rev]
/-- Class-level implication $\mathbb{G}^*(G) \subseteq \mathbb{G}^{\leftrightarrow}(G)$. -/
theorem IsGStarCompactificationClass.isGBiCompactificationClass {c : CompactificationClass G}
    (hc : IsGStarCompactificationClass c) : IsGBiCompactificationClass c :=
  (isGBiCompactificationClass_def c).mpr
    ((isGStarCompactificationClass_def c).mp hc).isGBiCompactification
/-- Class-level implication $\mathbb{G}^{\leftrightarrow}(G) \subseteq \mathbb{G}(G)$. -/
theorem IsGBiCompactificationClass.isGCompactificationClass {c : CompactificationClass G}
    (hc : IsGBiCompactificationClass c) : IsGCompactificationClass c :=
  (isGCompactificationClass_def c).mpr
    ((isGBiCompactificationClass_def c).mp hc).isGCompactification
/-- Class-level implication $\mathbb{G}^*(G) \subseteq \mathbb{G}(G)$. -/
theorem IsGStarCompactificationClass.isGCompactificationClass {c : CompactificationClass G}
    (hc : IsGStarCompactificationClass c) : IsGCompactificationClass c :=
  hc.isGBiCompactificationClass.isGCompactificationClass
end EquivariantHierarchy

section SubspaceUniformities
/-- The subspace uniformity $\mathcal{U}$ induced on $X$ by a Hausdorff compactification `C`. -/
@[instance_reducible] noncomputable def subspaceUniformity {X : Type u} [TopologicalSpace X]
    (C : HausdorffCompactification X) : UniformSpace X := .comap C.emb uniformSpaceOfCompactR1
theorem subspaceUniformity_def {X : Type u} [TopologicalSpace X]
    (C : HausdorffCompactification X) :
    subspaceUniformity C = UniformSpace.comap C.emb uniformSpaceOfCompactR1 := by rfl
/-- `subspaceUniformity C` induces the original topology of $X$. -/
theorem subspaceUniformity_toTopologicalSpace_eq {X : Type u} [TopologicalSpace X]
    (C : HausdorffCompactification X) :
    (subspaceUniformity C).toTopologicalSpace = ‹TopologicalSpace X› :=
  C.isDenseEmbedding_emb.isEmbedding.isInducing.eq_induced.symm
/-- `subspaceUniformity C` is totally bounded on $X$. -/
theorem totallyBounded_subspaceUniformity {X : Type u} [TopologicalSpace X]
    (C : HausdorffCompactification X) : @TotallyBounded X (subspaceUniformity C) Set.univ :=
  let _ : UniformSpace X := subspaceUniformity C
  let _ : UniformSpace C := uniformSpaceOfCompactR1
  totallyBounded_preimage ⟨rfl⟩ isCompact_univ.totallyBounded
private lemma totallyBounded_inf {X : Type*} {u₁ u₂ : UniformSpace X}
    (h₁ : @TotallyBounded X u₁ Set.univ) (h₂ : @TotallyBounded X u₂ Set.univ) :
    @TotallyBounded X (u₁ ⊓ u₂) Set.univ := by
  rw [← UniformSpace.precompactReplica_eq_self_iff_totallyBounded]
  exact le_antisymm (le_inf (UniformSpace.precompactReplica_le inf_le_left h₁)
    (UniformSpace.precompactReplica_le inf_le_right h₂)) (UniformSpace.le_precompactReplica _)

variable {G : Type u} [Group G] [TopologicalSpace G]
/-- The inverse uniformity $\mathcal{U}^{-1}$ pulled back from `subspaceUniformity C`. -/
@[expose, instance_reducible] noncomputable def invSubspaceUniformity
    (C : HausdorffCompactification G) : UniformSpace G :=
  UniformSpace.comap (Inv.inv : G → G) (subspaceUniformity C)
theorem invSubspaceUniformity_def (C : HausdorffCompactification G) :
    invSubspaceUniformity C = UniformSpace.comap (Inv.inv : G → G) (subspaceUniformity C) := rfl
/-- The least upper bound uniformity $\mathcal{U} \vee \mathcal{U}^{-1}$ (`⊓` in filter order). -/
@[instance_reducible] noncomputable def supSubspaceUniformity (C : HausdorffCompactification G) :
    UniformSpace G := subspaceUniformity C ⊓ invSubspaceUniformity C
theorem supSubspaceUniformity_def (C : HausdorffCompactification G) :
    supSubspaceUniformity C = subspaceUniformity C ⊓ invSubspaceUniformity C := by rfl
/-- `invSubspaceUniformity C` is totally bounded on $G$. -/
theorem totallyBounded_invSubspaceUniformity (C : HausdorffCompactification G) :
    @TotallyBounded G (invSubspaceUniformity C) Set.univ :=
  @totallyBounded_preimage G G (invSubspaceUniformity C) (subspaceUniformity C) Inv.inv Set.univ
    (@IsUniformInducing.mk G G (invSubspaceUniformity C) (subspaceUniformity C) Inv.inv rfl)
    (totallyBounded_subspaceUniformity C)
/-- `supSubspaceUniformity C` is totally bounded on $G$. -/
theorem totallyBounded_supSubspaceUniformity (C : HausdorffCompactification G) :
    @TotallyBounded G (supSubspaceUniformity C) Set.univ :=
  totallyBounded_inf (totallyBounded_subspaceUniformity C)
    (totallyBounded_invSubspaceUniformity C)
/-- Group inversion is uniformly continuous on `(G, supSubspaceUniformity C)`. -/
theorem uniformContinuous_inv_supSubspaceUniformity (C : HausdorffCompactification G) :
    UniformContinuous[supSubspaceUniformity C, supSubspaceUniformity C] (Inv.inv : G → G) := by
  rw [uniformContinuous_iff_le_comap, supSubspaceUniformity, UniformSpace.comap_inf]
  have hinv : UniformSpace.comap (Inv.inv : G → G) (invSubspaceUniformity C) =
      subspaceUniformity C := by
    rw [invSubspaceUniformity_def, ← UniformSpace.comap_comap,
      show (Inv.inv : G → G) ∘ Inv.inv = id from funext inv_inv, UniformSpace.comap_id]; rfl
  rw [← invSubspaceUniformity_def, hinv]; exact le_inf inf_le_right inf_le_left
/-- On a $G$-compactification `C`, `subspaceUniformity C` is a left equiuniformity. -/
theorem isEquiuniformity_subspaceUniformity {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : IsEquiuniformity G (subspaceUniformity C) :=
  let act : MulAction G C :=
    { smul := hC.action, one_smul := hC.action_one, mul_smul := hC.action_mul }
  @TopologicalSpace.IsEquiuniformity.comap G G _ _ _ C act.toSMul uniformSpaceOfCompactR1
    (@TopologicalSpace.isEquiuniformity_of_compactSpace G C _ _ act uniformSpaceOfCompactR1
      C.compactSpace ⟨hC.continuous_uncurry_action⟩) C.emb fun g x ↦ (hC.action_emb g x).symm
/-- On a $G^{\leftrightarrow}$-compactification, `subspaceUniformity C` is a bi-equiuniformity. -/
theorem isEquiuniformity_subspaceUniformity_both {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) : IsEquiuniformity G (subspaceUniformity C) ∧
      @IsEquiuniformity G G _ _ (TopologicalSpace.invActionSMul G (Inv.inv : G → G))
        (subspaceUniformity C) := by
  let act : MulAction G C :=
    { smul := hC.biAction, one_smul := hC.biAction_one, mul_smul := hC.biAction_mul }
  refine ⟨isEquiuniformity_subspaceUniformity hC.isGCompactification,
    @TopologicalSpace.IsEquiuniformity.comap G G _ _
      (TopologicalSpace.invActionSMul G (Inv.inv : G → G)) C act.toSMul uniformSpaceOfCompactR1
      (@TopologicalSpace.isEquiuniformity_of_compactSpace G C _ _ act uniformSpaceOfCompactR1
        C.compactSpace ⟨hC.continuous_uncurry_biAction⟩) C.emb fun g x ↦ ?_⟩
  change C.emb (@SMul.smul G G (TopologicalSpace.invActionSMul G (Inv.inv : G → G)) g x) =
    hC.biAction g (C.emb x)
  rw [TopologicalSpace.invActionSMul_smul]; simp [mul_inv_rev, hC.biAction_emb]
/-- `invSubspaceUniformity C` is a bi-equiuniformity when `C` is $G^{\leftrightarrow}$. -/
theorem isEquiuniformity_invSubspaceUniformity_both {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) : IsEquiuniformity G (invSubspaceUniformity C) ∧
      @IsEquiuniformity G G _ _ (TopologicalSpace.invActionSMul G (Inv.inv : G → G))
        (invSubspaceUniformity C) :=
  let ⟨hu, hu_inv⟩ := isEquiuniformity_subspaceUniformity_both hC
  TopologicalSpace.IsEquiuniformity.comap_involutive_both hu hu_inv inv_involutive
/-- `supSubspaceUniformity C` is a bi-equiuniformity when `C` is $G^{\leftrightarrow}$. -/
theorem isEquiuniformity_supSubspaceUniformity_both {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) : IsEquiuniformity G (supSubspaceUniformity C) ∧
      @IsEquiuniformity G G _ _ (TopologicalSpace.invActionSMul G (Inv.inv : G → G))
        (supSubspaceUniformity C) :=
  let ⟨hu, hu_inv⟩ := isEquiuniformity_subspaceUniformity_both hC
  let h := TopologicalSpace.IsEquiuniformity.inf_comap_involutive hu hu_inv inv_involutive
  ⟨h.1, h.2.1⟩

section TopologicalGroupUniformities
variable [IsTopologicalGroup G]
/-- In a topological group $G$, `invSubspaceUniformity C` induces the original topology of $G$. -/
theorem invSubspaceUniformity_toTopologicalSpace_eq (C : HausdorffCompactification G) :
    (invSubspaceUniformity C).toTopologicalSpace = ‹TopologicalSpace G› :=
  (TopologicalSpace.comap_involutive_toTopologicalSpace_eq inv_involutive (by
    rw [subspaceUniformity_toTopologicalSpace_eq]; exact continuous_inv)).trans
    (subspaceUniformity_toTopologicalSpace_eq C)
/-- In a topological group $G$, `supSubspaceUniformity C` induces the original topology of $G$. -/
theorem supSubspaceUniformity_toTopologicalSpace_eq (C : HausdorffCompactification G) :
    (supSubspaceUniformity C).toTopologicalSpace = ‹TopologicalSpace G› := by
  rw [supSubspaceUniformity, UniformSpace.toTopologicalSpace_inf,
    subspaceUniformity_toTopologicalSpace_eq, invSubspaceUniformity_toTopologicalSpace_eq,
    inf_idem]
omit [Group G] [IsTopologicalGroup G] in
private lemma isHausdorffCompactification_samuelUnit_of_eq (C : HausdorffCompactification G)
    (u : UniformSpace G) (hu : u.toTopologicalSpace = ‹TopologicalSpace G›) :
    IsHausdorffCompactification (UniformSpace.samuelUnit u) := by
  have haux : ∀ (v : UniformSpace G) (τ : TopologicalSpace G), @T0Space G τ →
      v.toTopologicalSpace = τ →
      @IsHausdorffCompactification G _ τ _ (UniformSpace.samuelUnit v) :=
    by rintro v _ h0 rfl; exact @UniformSpace.isHausdorffCompactification_samuelUnit G v h0
  have _ : T2Space G := C.isDenseEmbedding_emb.isEmbedding.t2Space
  exact haux u ‹TopologicalSpace G› inferInstance hu
/-- `samuelUnit (invSubspaceUniformity C)` is a Hausdorff compactification of $G$. -/
theorem isHausdorffCompactification_invSubspaceUniformity (C : HausdorffCompactification G) :
    IsHausdorffCompactification (UniformSpace.samuelUnit (invSubspaceUniformity C)) :=
  isHausdorffCompactification_samuelUnit_of_eq C _ (invSubspaceUniformity_toTopologicalSpace_eq C)
/-- `samuelUnit (supSubspaceUniformity C)` is a Hausdorff compactification of $G$. -/
theorem isHausdorffCompactification_supSubspaceUniformity (C : HausdorffCompactification G) :
    IsHausdorffCompactification (UniformSpace.samuelUnit (supSubspaceUniformity C)) :=
  isHausdorffCompactification_samuelUnit_of_eq C _ (supSubspaceUniformity_toTopologicalSpace_eq C)
/-- The Hausdorff compactification $b' G$ obtained as completion of $(G, \mathcal{U}^{-1})$. -/
@[expose] noncomputable def invUniformityCompactification (C : HausdorffCompactification G) :
    HausdorffCompactification G :=
  .ofIsHausdorffCompactification (isHausdorffCompactification_invSubspaceUniformity C)
theorem invUniformityCompactification_carrier (C : HausdorffCompactification G) :
    (invUniformityCompactification C).carrier =
      UniformSpace.SamuelCompactification (invSubspaceUniformity C) := by rfl
@[simp] theorem invUniformityCompactification_emb (C : HausdorffCompactification G) :
    (invUniformityCompactification C).emb = UniformSpace.samuelUnit (invSubspaceUniformity C) :=
  by rfl
/-- Uniform equivalence identifying `invUniformityCompactification C` with Cauchy completion. -/
noncomputable def invUniformityCompactificationEquivCompletion (C : HausdorffCompactification G) :
    UniformSpace.SamuelCompactification (invSubspaceUniformity C) ≃ᵤ
      @UniformSpace.Completion G (invSubspaceUniformity C) :=
  @UniformSpace.SamuelCompactification.equivCompletion G (invSubspaceUniformity C)
    (totallyBounded_invSubspaceUniformity C)
/-- The Hausdorff compactification $b^* G$ obtained from $(G, \mathcal{U} \vee \mathcal{U}^{-1})$.
-/
@[expose] noncomputable def supUniformityCompactification (C : HausdorffCompactification G) :
    HausdorffCompactification G :=
  .ofIsHausdorffCompactification (isHausdorffCompactification_supSubspaceUniformity C)
theorem supUniformityCompactification_carrier (C : HausdorffCompactification G) :
    (supUniformityCompactification C).carrier =
      UniformSpace.SamuelCompactification (supSubspaceUniformity C) := by rfl
@[simp] theorem supUniformityCompactification_emb (C : HausdorffCompactification G) :
    (supUniformityCompactification C).emb = UniformSpace.samuelUnit (supSubspaceUniformity C) :=
  by rfl
/-- Uniform equivalence identifying `supUniformityCompactification C` with Cauchy completion. -/
noncomputable def supUniformityCompactificationEquivCompletion (C : HausdorffCompactification G) :
    UniformSpace.SamuelCompactification (supSubspaceUniformity C) ≃ᵤ
      @UniformSpace.Completion G (supSubspaceUniformity C) :=
  @UniformSpace.SamuelCompactification.equivCompletion G (supSubspaceUniformity C)
    (totallyBounded_supSubspaceUniformity C)
private lemma isGCompactification_samuel {u : UniformSpace G}
    (hι : IsHausdorffCompactification (UniformSpace.samuelUnit u)) (hu : IsEquiuniformity G u) :
    IsGCompactification (HausdorffCompactification.ofIsHausdorffCompactification hι) :=
  IsGCompactification.of_continuous_ext
    (θ := @SMul.smul G (UniformSpace.SamuelCompactification u)
      (TopologicalSpace.instSMulSamuelCompactification u))
    (TopologicalSpace.continuousSMul_samuelCompactification hu).continuous_smul
    fun g h ↦ TopologicalSpace.smul_samuelUnit (hu.uniformContinuous_const_smul g) h
/-- If `C` is $G^{\leftrightarrow}$, then $b' G$ is a $G^{\leftrightarrow}$-compactification. -/
theorem isGBiCompactification_invUniformityCompactification {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) : IsGBiCompactification (invUniformityCompactification C) := by
  let u := invSubspaceUniformity C
  obtain ⟨hu, hu_inv⟩ := isEquiuniformity_invSubspaceUniformity_both hC
  have hsmul₂ (g x : G) :
      @SMul.smul G G (TopologicalSpace.invActionSMul G (Inv.inv : G → G)) g x = x * g⁻¹ := by
    rw [TopologicalSpace.invActionSMul_smul]; simp [mul_inv_rev]
  let mulAct₂ : MulAction G G :=
    { toSMul := TopologicalSpace.invActionSMul G (Inv.inv : G → G)
      one_smul := fun x ↦ (hsmul₂ 1 x).trans (by simp)
      mul_smul := fun g k x ↦ (hsmul₂ (g * k) x).trans <|
        (by simp [mul_inv_rev, mul_assoc] : x * (g * k)⁻¹ = (x * k⁻¹) * g⁻¹).trans <|
          (congrArg (· * g⁻¹) (hsmul₂ k x).symm).trans (hsmul₂ g _).symm }
  exact IsGBiCompactification.of_continuous_ext
    (θ' := @SMul.smul G _ (@TopologicalSpace.instSMulSamuelCompactification G G mulAct₂.toSMul u))
    (isGCompactification_samuel (isHausdorffCompactification_invSubspaceUniformity C) hu)
    (@TopologicalSpace.continuousSMul_samuelCompactification G G _ _ _ mulAct₂ u
      hu_inv).continuous_smul
    fun g h ↦ (@TopologicalSpace.smul_samuelUnit G G mulAct₂.toSMul u g
      (@TopologicalSpace.IsEquiuniformity.uniformContinuous_const_smul G G _ _ mulAct₂.toSMul u
        hu_inv g) h).trans (congrArg _ (hsmul₂ g h))
/-- If `C` is $G^{\leftrightarrow}$, then $b^* G$ is a $G^*$-compactification of $G$. -/
theorem isGStarCompactification_supUniformityCompactification {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) : IsGStarCompactification (supUniformityCompactification C) :=
  let u := supSubspaceUniformity C
  IsGStarCompactification.of_continuous_ext
    (isGCompactification_samuel (isHausdorffCompactification_supSubspaceUniformity C)
      (isEquiuniformity_supSubspaceUniformity_both hC).1)
    (UniformSpace.SamuelCompactification.continuous_map u u (Inv.inv : G → G))
    fun g ↦ UniformSpace.SamuelCompactification.map_samuelUnit
      (uniformContinuous_inv_supSubspaceUniformity C) g
end TopologicalGroupUniformities
end SubspaceUniformities

section RoelckeAndSIN
section RoelckeImplicit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
/-- On a separated topological group $G$, $b_r G$ is a $G^*$-compactification of $G$. -/
theorem isGStarCompactification_roelcke :
    IsGStarCompactification (RoelckeCompactification.hausdorffCompactification G) := by
  rw [isGStarCompactification_iff_involutive,
    RoelckeCompactification.emb_hausdorffCompactification]
  exact TopologicalSpace.isInvolutiveGCompactification_roelckeUnit G
/-- On a separated topological group $G$, $b_r G$ is a $G^{\leftrightarrow}$-compactification. -/
theorem isGBiCompactification_roelcke :
    IsGBiCompactification (RoelckeCompactification.hausdorffCompactification G) :=
  (isGStarCompactification_roelcke (G := G)).isGBiCompactification
/-- On a separated topological group $G$, $b_r G$ is a $G$-compactification of $G$. -/
theorem isGCompactification_roelcke :
    IsGCompactification (RoelckeCompactification.hausdorffCompactification G) :=
  (isGBiCompactification_roelcke (G := G)).isGCompactification
/-- Every $G^{\leftrightarrow}$-compactification of $G$ is dominated by $b_r G$. -/
theorem le_roelcke_of_isGBiCompactification {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) : C ≤ RoelckeCompactification.hausdorffCompactification G :=
  TopologicalSpace.le_roelckeCompactification_of_isBiEquivariantCompactification C
    (isGBiCompactification_iff_biEquivariant.mp hC)
/-- Every $G^*$-compactification of $G$ is dominated by $b_r G$. -/
theorem le_roelcke_of_isGStarCompactification {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) : C ≤ RoelckeCompactification.hausdorffCompactification G :=
  le_roelcke_of_isGBiCompactification hC.isGBiCompactification
end RoelckeImplicit
section RoelckeExplicit
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
/-- The Roelcke compactification $b_r G$ as an element of $\mathbb{G}^{\leftrightarrow}(G)$. -/
@[expose] noncomputable def roelckeGBiPoset : GBiCompactificationPoset G :=
  .mk (RoelckeCompactification.hausdorffCompactification G) isGBiCompactification_roelcke
theorem roelckeGBiPoset_def : roelckeGBiPoset G =
    .mk (RoelckeCompactification.hausdorffCompactification G) isGBiCompactification_roelcke := rfl
@[simp, grind =] theorem coe_roelckeGBiPoset :
    ((roelckeGBiPoset G : GBiCompactificationPoset G) : CompactificationClass G) =
      .mk (RoelckeCompactification.hausdorffCompactification G) := by
  rw [roelckeGBiPoset_def, GBiCompactificationPoset.coe_mk]
/-- The Roelcke compactification $b_r G$ as an element of $\mathbb{G}^*(G)$. -/
@[expose] noncomputable def roelckeGStarPoset : GStarCompactificationPoset G :=
  .mk (RoelckeCompactification.hausdorffCompactification G) isGStarCompactification_roelcke
theorem roelckeGStarPoset_def : roelckeGStarPoset G =
    .mk (RoelckeCompactification.hausdorffCompactification G)
      isGStarCompactification_roelcke := rfl
@[simp, grind =] theorem coe_roelckeGStarPoset :
    ((roelckeGStarPoset G : GStarCompactificationPoset G) : CompactificationClass G) =
      .mk (RoelckeCompactification.hausdorffCompactification G) := by
  rw [roelckeGStarPoset_def, GStarCompactificationPoset.coe_mk]
/-- $b_r G$ is the greatest element of $\mathbb{G}^{\leftrightarrow}(G)$. -/
theorem isGreatest_roelckeGBiPoset :
    IsGreatest (Set.univ : Set (GBiCompactificationPoset G)) (roelckeGBiPoset G) :=
  ⟨mem_univ _, fun x _ ↦ by
    rw [← GBiCompactificationPoset.mk_out x, GBiCompactificationPoset.le_iff,
      GBiCompactificationPoset.coe_mk, coe_roelckeGBiPoset]
    exact le_roelcke_of_isGBiCompactification x.isGBiCompactification_out⟩
/-- $b_r G$ is the greatest element of $\mathbb{G}^*(G)$. -/
theorem isGreatest_roelckeGStarPoset :
    IsGreatest (Set.univ : Set (GStarCompactificationPoset G)) (roelckeGStarPoset G) :=
  ⟨mem_univ _, fun x _ ↦ by
    rw [← GStarCompactificationPoset.mk_out x, GStarCompactificationPoset.le_iff,
      GStarCompactificationPoset.coe_mk, coe_roelckeGStarPoset]
    exact le_roelcke_of_isGStarCompactification x.isGStarCompactification_out⟩
end RoelckeExplicit
section SINAndComm
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
/-- Every $G$-compactification `C` of $G$ is dominated by $\beta_G G$. -/
theorem le_maximalG_of_isGCompactification [T2Space G] {C : HausdorffCompactification G}
    (hC : IsGCompactification C) :
    C ≤ MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G) := by
  let _ : MulAction G C :=
    { smul := hC.action, one_smul := hC.action_one, mul_smul := hC.action_mul }
  have _ : ContinuousSMul G C := ⟨hC.continuous_uncurry_action⟩
  exact HausdorffCompactification.le_iff_nonempty_hom.mpr
    ⟨⟨⟨MaximalGCompactification.extend G C.emb,
        MaximalGCompactification.continuous_extend G C.emb⟩,
      fun g ↦ MaximalGCompactification.extend_unit (isGTychonoffSpace_self G) C.continuous_emb
        (fun k h ↦ (hC.action_emb k h).symm) g⟩⟩
/-- On a SIN group $G$, $\beta_G G$ and $b_r G$ are canonically equivalent. -/
noncomputable def maximalGEquivRoelckeOfSIN [T2Space G] [TopologicalGroup.IsSINGroup G] :
    (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)).Equiv
      (RoelckeCompactification.hausdorffCompactification G) :=
  ⟨TopologicalSpace.maximalGCompactificationHomeomorphRoelckeOfSIN G,
    TopologicalSpace.maximalGCompactificationHomeomorphRoelckeOfSIN_unit G⟩
/-- On a SIN group $G$, every $bG \in \mathbb{G}(G)$ satisfies $bG \le b_r G$. -/
theorem le_roelcke_of_isGCompactification_of_isSINGroup [T2Space G]
    [TopologicalGroup.IsSINGroup G] {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : C ≤ RoelckeCompactification.hausdorffCompactification G :=
  (le_maximalG_of_isGCompactification hC).trans ⟨(maximalGEquivRoelckeOfSIN (G := G)).symm.toHom⟩
/-- Poset form of SIN-group Roelcke dominance: $\forall x \in \mathbb{G}(G),\ x \le b_r G$. -/
theorem poset_le_roelcke_of_isSINGroup [T2Space G] [TopologicalGroup.IsSINGroup G]
    (x : GCompactificationPoset G) :
    (x : CompactificationClass G) ≤
      .mk (RoelckeCompactification.hausdorffCompactification G) := by
  rw [← GCompactificationPoset.mk_out x, GCompactificationPoset.coe_mk]
  exact le_roelcke_of_isGCompactification_of_isSINGroup x.isGCompactification_out
end SINAndComm
/-- On a commutative topological group, every $G$-compactification is $G^{\leftrightarrow}$. -/
theorem isGBiCompactification_iff_isGCompactification_of_commGroup {A : Type u} [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] {C : HausdorffCompactification A} :
    IsGBiCompactification C ↔ IsGCompactification C :=
  ⟨IsGBiCompactification.isGCompactification, fun hC ↦
    IsGBiCompactification.of_continuous_ext (θ' := fun g x ↦ hC.action g⁻¹ x) hC
      (hC.continuous_uncurry_action.comp ((continuous_inv.comp continuous_fst).prodMk
        continuous_snd)) fun g h ↦ by rw [hC.action_emb, mul_comm]⟩
/-- Class-level equality $\mathbb{G}^{\leftrightarrow}(A) = \mathbb{G}(A)$ for commutative $A$. -/
theorem isGBiCompactificationClass_iff_isGCompactificationClass_of_commGroup {A : Type u}
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] {c : CompactificationClass A} :
    IsGBiCompactificationClass c ↔ IsGCompactificationClass c := by
  rw [isGBiCompactificationClass_def, isGCompactificationClass_def]
  exact isGBiCompactification_iff_isGCompactification_of_commGroup
end RoelckeAndSIN

/-! ### 2. Closed-remainder quotient compactifications and separating discrete examples -/
section ClosedRemainderQuotients
private def collapseRel {Y : Type u} (K : Set Y) (x y : Y) : Prop := x = y ∨ (x ∈ K ∧ y ∈ K)
private def collapseSetoid {Y : Type u} (K : Set Y) : Setoid Y where
  r := collapseRel K
  iseqv := { refl := fun _ ↦ Or.inl rfl
             symm := fun h ↦ h.elim (fun e ↦ Or.inl e.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩
             trans := fun h₁ h₂ ↦ h₁.elim (· ▸ h₂) fun ⟨hx, hy⟩ ↦
               h₂.elim (fun e ↦ Or.inr ⟨hx, e ▸ hy⟩) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩ }
private lemma isClosedMap_collapseQuotientMk {Y : Type u} [TopologicalSpace Y] {K : Set Y}
    (hK : IsClosed K) : IsClosedMap (Quotient.mk (collapseSetoid K)) := by
  classical
  let π := Quotient.mk (collapseSetoid K)
  intro F hF; rw [isQuotientMap_quotient_mk'.isClosed_preimage.symm]
  have hsat : π ⁻¹' (π '' F) = if (F ∩ K).Nonempty then F ∪ K else F := by
    ext y; simp only [π, mem_preimage, mem_image, Quotient.eq]
    change (∃ x ∈ F, collapseRel K x y) ↔ _; split_ifs with hne
    · refine ⟨fun ⟨x, hx, hr⟩ ↦ hr.elim (fun e ↦ Or.inl (e ▸ hx)) fun ⟨_, hy⟩ ↦ Or.inr hy,
        fun hy ↦ hy.elim (⟨y, ·, Or.inl rfl⟩) fun hyK ↦ ?_⟩
      rcases hne with ⟨x₀, hx₀F, hx₀K⟩; exact ⟨x₀, hx₀F, Or.inr ⟨hx₀K, hyK⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨fun ⟨x, hx, hr⟩ ↦ hr.elim (· ▸ hx) fun ⟨hxK, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hne x ⟨hx, hxK⟩), (⟨y, ·, Or.inl rfl⟩)⟩
  change IsClosed (π ⁻¹' (π '' F)); rw [hsat]; split_ifs; exacts [hF.union hK, hF]
private lemma t2Space_collapseQuotient {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] {K : Set Y} (hK : IsClosed K) : T2Space (Quotient (collapseSetoid K)) := by
  classical
  let π := Quotient.mk (collapseSetoid K); have hcm := isClosedMap_collapseQuotientMk hK
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  have hfib (q : Quotient (collapseSetoid K)) : IsClosed (π ⁻¹' {q}) := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have heq : π ⁻¹' {π x} = if x ∈ K then K else {x} := by
      ext y; simp only [π, mem_preimage, mem_singleton_iff, Quotient.eq]
      change collapseRel K y x ↔ _; split_ifs with hx
      · exact ⟨fun h ↦ h.elim (· ▸ hx) And.left, fun hy ↦ Or.inr ⟨hy, hx⟩⟩
      · simp [hx, collapseRel]
    rw [heq]; split_ifs; exacts [hK, isClosed_singleton]
  obtain ⟨U₁, U₂, hU₁, hU₂, hF₁, hF₂, hdisj⟩ := normal_separation (hfib q₁) (hfib q₂)
    (Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hne (hy₁.symm.trans hy₂))
  refine ⟨(π '' U₁ᶜ)ᶜ, (π '' U₂ᶜ)ᶜ, (hcm U₁ᶜ hU₁.isClosed_compl).isOpen_compl,
    (hcm U₂ᶜ hU₂.isClosed_compl).isOpen_compl, fun ⟨_, hy, hq⟩ ↦ hy (hF₁ hq),
    fun ⟨_, hy, hq⟩ ↦ hy (hF₂ hq), Set.disjoint_left.mpr fun q h₁ h₂ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  exact Set.disjoint_left.mp hdisj (by_contra fun hy ↦ h₁ ⟨y, hy, rfl⟩)
    (by_contra fun hy ↦ h₂ ⟨y, hy, rfl⟩)
private noncomputable def collapseRemainderCompactification {X : Type u} [TopologicalSpace X]
    (C : HausdorffCompactification X) {K : Set C} (hK : IsClosed K)
    (hrem : K ⊆ C.remainder) : HausdorffCompactification X := by
  let s := collapseSetoid K; let π : C → Quotient s := Quotient.mk s
  have hnotK (x : X) : C.emb x ∉ K := fun hx ↦ C.emb_notMem_remainder x (hrem hx)
  have hind : IsInducing (π ∘ C.emb) := by
    rw [isInducing_iff_nhds]; intro x
    refine le_antisymm (tendsto_iff_comap.mp
      (continuous_quotient_mk'.comp C.continuous_emb).continuousAt) fun U hU ↦ ?_
    rcases C.isDenseEmbedding_emb.isEmbedding.isInducing.nhds_eq_comap x ▸ hU with ⟨W, hW, hWsub⟩
    rcases mem_nhds_iff.mp hW with ⟨W₀, hW₀W, hW₀open, hxW₀⟩
    let W₁ : Set C := W₀ ∩ Kᶜ
    have hsat : π ⁻¹' (π '' W₁) = W₁ := by
      ext y; simp only [π, mem_preimage, mem_image, Quotient.eq]
      change (∃ z ∈ W₁, collapseRel K z y) ↔ y ∈ W₁
      exact ⟨fun ⟨z, hz, hr⟩ ↦ hr.elim (· ▸ hz) fun ⟨hzK, _⟩ ↦ False.elim (hz.2 hzK),
        (⟨y, ·, Or.inl rfl⟩)⟩
    have hopenQ : IsOpen (π '' W₁) := by
      rw [isOpen_coinduced]; change IsOpen (π ⁻¹' (π '' W₁)); rw [hsat]
      exact hW₀open.inter hK.isOpen_compl
    refine mem_comap.mpr ⟨π '' W₁, hopenQ.mem_nhds ⟨C.emb x, ⟨hxW₀, hnotK x⟩, rfl⟩, fun x' hx' ↦
      hWsub (hW₀W (by have h' : C.emb x' ∈ π ⁻¹' (π '' W₁) := hx'; rw [hsat] at h'; exact h'.1))⟩
  exact .ofIsHausdorffCompactification
    ⟨Quotient.mk_surjective.compactSpace continuous_quotient_mk', t2Space_collapseQuotient hK,
    { hind with
      dense := Quotient.mk_surjective.denseRange.comp C.denseRange_emb continuous_quotient_mk'
      injective := fun x₁ _ h ↦ (@Quotient.exact _ s _ _ h).elim (C.injective_emb ·)
        fun ⟨hx₁, _⟩ ↦ False.elim (hnotK x₁ hx₁) }⟩
private lemma isGCompactification_collapseRemainder_of_discrete {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {C : HausdorffCompactification G}
    (hC : IsGCompactification C) {K : Set C} (hK : IsClosed K) (hrem : K ⊆ C.remainder)
    (hinv : ∀ (g : G), ∀ x ∈ K, hC.action g x ∈ K) :
    IsGCompactification (collapseRemainderCompactification C hK hrem) := by
  let s := collapseSetoid K; let π : C → Quotient s := Quotient.mk s
  let θQ : G → Quotient s → Quotient s := fun g ↦
    Quotient.lift (fun x ↦ π (hC.action g x)) fun x y hxy ↦ @Quotient.sound _ s _ _ <|
      (hxy : collapseRel K x y).elim (· ▸ Or.inl rfl) fun ⟨hx, hy⟩ ↦
        Or.inr ⟨hinv g x hx, hinv g y hy⟩
  exact IsGCompactification.of_continuous_ext (θ := θQ)
    (continuous_prod_of_discrete_left.mpr fun g ↦ show Continuous (θQ g) from
      Continuous.quotient_lift (continuous_quotient_mk'.comp (hC.continuous_action g)) _)
    fun g h ↦ congrArg π (hC.action_emb g h)
private lemma mem_stoneCech_remainder_of_injective {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] {f : ℕ → D} (hf : Function.Injective f)
    {z : HausdorffCompactification.stoneCech D}
    (hz : MapClusterPt z atTop (fun n ↦ (HausdorffCompactification.stoneCech D).emb (f n))) :
    z ∈ (HausdorffCompactification.stoneCech D).remainder := by
  rw [HausdorffCompactification.mem_remainder_iff]; rintro ⟨d, rfl⟩
  have hopen : IsOpen ({(HausdorffCompactification.stoneCech D).emb d} :
      Set (HausdorffCompactification.stoneCech D)) := by
    simpa only [image_singleton] using ((HausdorffCompactification.stoneCech D)
      |>.isHausdorffCompactification_emb.isOpenEmbedding_iff_locallyCompactSpace.mpr
        inferInstance).isOpenMap {d} (isOpen_discrete {d})
  have hfreq := frequently_atTop.mp (hz.frequently (hopen.mem_nhds (mem_singleton _)))
  obtain ⟨n₁, -, h₁⟩ := hfreq 0; obtain ⟨n₂, _, h₂⟩ := hfreq (n₁ + 1)
  have := hf ((HausdorffCompactification.stoneCech D).injective_emb (h₁.trans h₂.symm)); omega
private lemma isGCompactification_stoneCech_of_discrete (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] :
    IsGCompactification (HausdorffCompactification.stoneCech G) := by
  let θ : G → StoneCech G → StoneCech G := fun g ↦ stoneCechExtend
    (continuous_stoneCechUnit.comp (continuous_of_discreteTopology (f := (g * ·))))
  exact IsGCompactification.of_continuous_ext
    (C := HausdorffCompactification.stoneCech G) (θ := θ)
    (continuous_prod_of_discrete_left.mpr fun g ↦
      show Continuous (θ g) from continuous_stoneCechExtend _)
    fun _ h ↦ stoneCechExtend_stoneCechUnit (β := StoneCech G) _ h
private lemma stoneCechExtend_bool_action_of_finite_diff {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {p : G → Bool} (g : G)
    (hfin : { x : G | p (g * x) ≠ p x }.Finite) {z : HausdorffCompactification.stoneCech G}
    (hz : z ∈ (HausdorffCompactification.stoneCech G).remainder) :
    stoneCechExtend (continuous_of_discreteTopology (f := p))
        ((isGCompactification_stoneCech_of_discrete G).action g z) =
      stoneCechExtend (continuous_of_discreteTopology (f := p)) z := by
  let βG := HausdorffCompactification.stoneCech G
  let bp : StoneCech G → Bool := stoneCechExtend (continuous_of_discreteTopology (f := p))
  have hbp : Continuous bp := continuous_stoneCechExtend _
  let hG := isGCompactification_stoneCech_of_discrete G; by_contra hne
  let W : Set βG := (βG.emb '' { x : G | p (g * x) ≠ p x })ᶜ ∩
    ((bp ∘ hG.action g) ⁻¹' {bp (hG.action g z)} ∩ bp ⁻¹' {bp z})
  have hW : IsOpen W := ((hfin.isCompact.image βG.continuous_emb).isClosed.isOpen_compl).inter
    (((isOpen_discrete _).preimage (hbp.comp (hG.continuous_action g))).inter
      ((isOpen_discrete _).preimage hbp))
  rcases βG.denseRange_emb.inter_open_nonempty W hW
    ⟨z, fun ⟨x, _, hxz⟩ ↦ hz ⟨x, hxz⟩, rfl, rfl⟩ with ⟨_, ⟨hxU, hx₁, hx₂⟩, x, rfl⟩
  have hp_eq : p (g * x) = p x := not_ne_iff.mp fun hx ↦ hxU ⟨x, hx, rfl⟩
  have hev₁ : bp (hG.action g (βG.emb x)) = p (g * x) := by
    rw [hG.action_emb]; exact stoneCechExtend_stoneCechUnit _ _
  exact hne (hx₁.symm.trans (hev₁.trans (hp_eq.trans
    ((stoneCechExtend_stoneCechUnit _ x).symm.trans hx₂))))
private noncomputable def boolCorona {D : Type u} [TopologicalSpace D] [DiscreteTopology D]
    (p : D → Bool) : Set (HausdorffCompactification.stoneCech D) :=
  (HausdorffCompactification.stoneCech D).remainder ∩
    stoneCechExtend (continuous_of_discreteTopology (f := p)) ⁻¹' {true}
private lemma isClosed_boolCorona {D : Type u} [TopologicalSpace D] [DiscreteTopology D]
    (p : D → Bool) : IsClosed (boolCorona p) :=
  ((HausdorffCompactification.stoneCech D).isHausdorffCompactification_emb
    |>.locallyCompactSpace_iff_isClosed_remainder.mp inferInstance).inter
    (isClosed_singleton.preimage (continuous_stoneCechExtend _))
private noncomputable abbrev collapseBoolCorona {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] (p : D → Bool) : HausdorffCompactification D :=
  collapseRemainderCompactification (.stoneCech D) (isClosed_boolCorona p) inter_subset_left
private lemma isGCompactification_collapseBoolCorona {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {p : G → Bool}
    (hfin : ∀ g : G, { x : G | p (g * x) ≠ p x }.Finite) :
    IsGCompactification (collapseBoolCorona p) := by
  let hβ := isGCompactification_stoneCech_of_discrete G
  refine isGCompactification_collapseRemainder_of_discrete hβ (isClosed_boolCorona p)
    inter_subset_left fun g z ⟨hz_rem, _⟩ ↦ ⟨?_, ?_⟩
  · rw [HausdorffCompactification.mem_remainder_iff] at hz_rem ⊢
    rintro ⟨k, hk⟩; refine hz_rem ⟨g⁻¹ * k, ?_⟩
    have h1 := congrArg (hβ.action g⁻¹) hk
    rwa [← hβ.action_mul, inv_mul_cancel, hβ.action_one, hβ.action_emb] at h1
  · change stoneCechExtend _ _ = true
    rwa [stoneCechExtend_bool_action_of_finite_diff g (hfin g) hz_rem]
private lemma not_exists_continuous_ext_collapseBoolCorona {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] {p : D → Bool} (f : D → D) (par : D → Bool) {u₀ u₁ : ℕ → D}
    (hu₀_inj : Function.Injective u₀) (hu₁_inj : Function.Injective u₁)
    (hu₀_p : ∀ n, p (u₀ n) = true) (hu₁_p : ∀ n, p (u₁ n) = true)
    (hfu₀_p : ∀ n, p (f (u₀ n)) = false)
    (hfu₀_par : ∀ n, par (f (u₀ n)) = true) (hfu₁_par : ∀ n, par (f (u₁ n)) = false)
    {φ : collapseBoolCorona p → collapseBoolCorona p} (hφ_cont : Continuous φ)
    (hφ_emb : ∀ x : D, φ ((collapseBoolCorona p).emb x) = (collapseBoolCorona p).emb (f x)) :
    False := by
  let βD := HausdorffCompactification.stoneCech D; let C := collapseBoolCorona p
  let sD := collapseSetoid (boolCorona p); let π : StoneCech D → C := @Quotient.mk _ sD
  have hπ_cont : Continuous π := @continuous_quotient_mk' _ _ sD
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_mapClusterPt (f := atTop)
    (u := fun n ↦ βD.emb (u₀ n)) (le_principal_iff.mpr univ_mem)
  obtain ⟨z₁, -, hz₁⟩ := isCompact_univ.exists_mapClusterPt (f := atTop)
    (u := fun n ↦ βD.emb (u₁ n)) (le_principal_iff.mpr univ_mem)
  have eval_cl {v : ℕ → D} {z : StoneCech D} {q : D → Bool} {b : Bool}
      (hv : MapClusterPt z atTop (fun n ↦ βD.emb (v n))) (hqb : ∀ n, q (v n) = b) :
      stoneCechExtend (continuous_of_discreteTopology (f := q)) z = b :=
    isClosed_singleton.mem_of_mapClusterPt
      (hv.continuousAt_comp (continuous_stoneCechExtend _).continuousAt) <|
      Filter.Eventually.of_forall fun n ↦ (stoneCechExtend_stoneCechUnit _ _).trans (hqb n)
  have hπ_eq : π z₀ = π z₁ := @Quotient.sound _ sD z₀ z₁ <| Or.inr
    ⟨⟨mem_stoneCech_remainder_of_injective hu₀_inj hz₀, eval_cl hz₀ hu₀_p⟩,
     ⟨mem_stoneCech_remainder_of_injective hu₁_inj hz₁, eval_cl hz₁ hu₁_p⟩⟩
  let hc_f : Continuous (stoneCechUnit ∘ f) :=
    continuous_stoneCechUnit.comp (continuous_of_discreteTopology (f := f))
  let fβ : StoneCech D → StoneCech D := stoneCechExtend hc_f
  have hfβ : Continuous fβ := continuous_stoneCechExtend hc_f
  have hcomm : φ ∘ π = π ∘ fβ :=
    (hφ_cont.comp hπ_cont).ext_on βD.denseRange_emb (hπ_cont.comp hfβ) fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]; change φ (C.emb x) = π (fβ (stoneCechUnit x))
      rw [hφ_emb x, show fβ (stoneCechUnit x) = _ from stoneCechExtend_stoneCechUnit hc_f x]; rfl
  have hπ_f_eq : π (fβ z₀) = π (fβ z₁) :=
    (congrFun hcomm z₀).symm.trans ((congrArg φ hπ_eq).trans (congrFun hcomm z₁))
  have hw₀ : MapClusterPt (fβ z₀) atTop (fun n ↦ βD.emb (f (u₀ n))) := by
    have hz₀' : MapClusterPt z₀ atTop (fun n ↦ stoneCechUnit (u₀ n)) := by
      rwa [HausdorffCompactification.emb_stoneCech] at hz₀
    rw [HausdorffCompactification.emb_stoneCech,
      show (fun n ↦ stoneCechUnit (f (u₀ n))) = fβ ∘ fun n ↦ stoneCechUnit (u₀ n) from
        funext fun n ↦ (stoneCechExtend_stoneCechUnit hc_f (u₀ n)).symm]
    exact hz₀'.continuousAt_comp hfβ.continuousAt
  have hw₁ : MapClusterPt (fβ z₁) atTop (fun n ↦ βD.emb (f (u₁ n))) := by
    have hz₁' : MapClusterPt z₁ atTop (fun n ↦ stoneCechUnit (u₁ n)) := by
      rwa [HausdorffCompactification.emb_stoneCech] at hz₁
    rw [HausdorffCompactification.emb_stoneCech,
      show (fun n ↦ stoneCechUnit (f (u₁ n))) = fβ ∘ fun n ↦ stoneCechUnit (u₁ n) from
        funext fun n ↦ (stoneCechExtend_stoneCechUnit hc_f (u₁ n)).symm]
    exact hz₁'.continuousAt_comp hfβ.continuousAt
  have hzf_eq : fβ z₀ = fβ z₁ :=
    (@Quotient.exact _ sD _ _ hπ_f_eq : collapseRel (boolCorona p) _ _).elim id fun ⟨⟨_, h⟩, _⟩ ↦
      Bool.noConfusion ((eval_cl hw₀ hfu₀_p).symm.trans h)
  exact Bool.noConfusion ((eval_cl hw₀ hfu₀_par).symm.trans
    ((congrArg (stoneCechExtend (continuous_of_discreteTopology (f := par))) hzf_eq).trans
      (eval_cl hw₁ hfu₁_par)))

private def intNegPred (x : Multiplicative ℤ) : Bool := decide (Multiplicative.toAdd x < 0)
private lemma intNegPred_finite_diff (g : Multiplicative ℤ) :
    { x : Multiplicative ℤ | intNegPred (g * x) ≠ intNegPred x }.Finite := by
  let a : ℤ := Multiplicative.toAdd g
  refine ((Set.finite_Icc (-|a|) |a|).image Multiplicative.ofAdd).subset fun x hx ↦
    ⟨Multiplicative.toAdd x, ?_, ofAdd_toAdd x⟩
  change decide (a + Multiplicative.toAdd x < 0) ≠ decide (Multiplicative.toAdd x < 0) at hx
  by_contra hnot; rw [Set.mem_Icc, not_and_or] at hnot; apply hx
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at hnot <;>
    rcases hnot with h | h <;> simp [decide_eq_decide] <;> omega
/-- Collapsed Stone--Čech compactification
$b_1 \mathbb{Z} = \{-\infty\} \cup \mathbb{Z} \cup \mathbb{N}^*$. -/
noncomputable def oneSidedIntCompactification : HausdorffCompactification (Multiplicative ℤ) :=
  collapseBoolCorona intNegPred
/-- `oneSidedIntCompactification` is a $G$-compactification of `Multiplicative ℤ`. -/
theorem isGCompactification_oneSidedIntCompactification :
    IsGCompactification oneSidedIntCompactification :=
  isGCompactification_collapseBoolCorona intNegPred_finite_diff
/-- `oneSidedIntCompactification` is a $G^{\leftrightarrow}$-compactification of
`Multiplicative ℤ`. -/
theorem isGBiCompactification_oneSidedIntCompactification :
    IsGBiCompactification oneSidedIntCompactification :=
  isGBiCompactification_iff_isGCompactification_of_commGroup.mpr
    isGCompactification_oneSidedIntCompactification
/-- `oneSidedIntCompactification` is **not** a $G^*$-compactification of `Multiplicative ℤ`. -/
theorem not_isGStarCompactification_oneSidedIntCompactification :
    ¬ IsGStarCompactification oneSidedIntCompactification := fun hStar ↦
  not_exists_continuous_ext_collapseBoolCorona (p := intNegPred)
    (Inv.inv : Multiplicative ℤ → Multiplicative ℤ)
    (fun x ↦ decide (Even (Multiplicative.toAdd x)))
    (u₀ := fun n ↦ Multiplicative.ofAdd (-(2 * (n : ℤ) + 2)))
    (u₁ := fun n ↦ Multiplicative.ofAdd (-(2 * (n : ℤ) + 1)))
    (fun _ _ h ↦ by have h' := congrArg Multiplicative.toAdd h; dsimp at h'; omega)
    (fun _ _ h ↦ by have h' := congrArg Multiplicative.toAdd h; dsimp at h'; omega)
    (fun _ ↦ decide_eq_true (by simp only [toAdd_ofAdd]; omega))
    (fun _ ↦ decide_eq_true (by simp only [toAdd_ofAdd]; omega))
    (fun _ ↦ decide_eq_false (by simp only [toAdd_inv, toAdd_ofAdd, neg_neg]; omega))
    (fun n ↦ decide_eq_true ⟨n + 1, by simp only [toAdd_inv, toAdd_ofAdd, neg_neg]; ring⟩)
    (fun _ ↦ decide_eq_false
      (by simp only [toAdd_inv, toAdd_ofAdd, neg_neg]; rintro ⟨_, _⟩; omega))
    hStar.continuous_selfInverse hStar.selfInverse_emb
/-- Strict separation $\mathbb{G}^*(G) \subsetneq \mathbb{G}^{\leftrightarrow}(G)$
on $\mathbb{Z}$. -/
theorem exists_gBiPoset_not_gStarClass_int :
    ∃ x : GBiCompactificationPoset (Multiplicative ℤ),
      ¬ IsGStarCompactificationClass (x : CompactificationClass (Multiplicative ℤ)) :=
  ⟨GBiCompactificationPoset.mk oneSidedIntCompactification
      isGBiCompactification_oneSidedIntCompactification, fun h ↦ by
    rw [GBiCompactificationPoset.coe_mk, isGStarCompactificationClass_mk] at h
    exact not_isGStarCompactification_oneSidedIntCompactification h⟩

/-- Discrete topology on the infinite dihedral group `DihedralGroup 0`. -/
scoped instance instTopologicalSpaceDihedralZero : TopologicalSpace (DihedralGroup 0) := ⊥
/-- `DihedralGroup 0` carries the discrete topology. -/
scoped instance instDiscreteTopologyDihedralZero : DiscreteTopology (DihedralGroup 0) := ⟨rfl⟩
/-- `DihedralGroup 0` with the discrete topology is a topological group. -/
scoped instance instIsTopologicalGroupDihedralZero : IsTopologicalGroup (DihedralGroup 0) :=
  { toContinuousMul := ⟨continuous_of_discreteTopology⟩
    toContinuousInv := ⟨continuous_of_discreteTopology⟩ }
private def zmodZeroToInt (x : ZMod 0) : ℤ := x
private def intToZModZero (x : ℤ) : ZMod 0 := x
private lemma zmodZeroToInt_sub (x y : ZMod 0) :
    zmodZeroToInt (x - y) = -zmodZeroToInt y + zmodZeroToInt x := sub_eq_neg_add x y
private def dihedralIdx : DihedralGroup 0 → ℤ | .r n => zmodZeroToInt n | .sr n => zmodZeroToInt n
private def dihedralPosPred (x : DihedralGroup 0) : Bool := decide (0 ≤ dihedralIdx x)
private lemma dihedralPosPred_finite_diff (g : DihedralGroup 0) :
    { x : DihedralGroup 0 | dihedralPosPred (g * x) ≠ dihedralPosPred x }.Finite := by
  let i : ℤ := dihedralIdx g; let B : Set ℤ := Set.Icc (-|i|) |i|
  have hF : (((DihedralGroup.r ∘ intToZModZero) '' B) ∪
      ((DihedralGroup.sr ∘ intToZModZero) '' B)).Finite :=
    ((Set.finite_Icc (-|i|) |i|).image _).union ((Set.finite_Icc (-|i|) |i|).image _)
  have hbd (k j : ℤ) (hk : |k| = |i|) (hj : decide (0 ≤ k + j) ≠ decide (0 ≤ j)) : j ∈ B := by
    by_contra h; rw [Set.mem_Icc, ← hk, not_and_or] at h; apply hj
    rcases abs_cases k with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at h <;>
      rcases h with h | h <;> simp [decide_eq_decide] <;> omega
  refine hF.subset fun x hx ↦ ?_
  rcases g with a | a <;> rcases x with j | j
  exacts [Or.inl ⟨zmodZeroToInt j, hbd (zmodZeroToInt a) (zmodZeroToInt j) rfl hx, rfl⟩,
    Or.inr ⟨zmodZeroToInt j, hbd (-zmodZeroToInt a) (zmodZeroToInt j) (abs_neg (zmodZeroToInt a))
      (by
        have h : dihedralPosPred (.r a * .sr j) =
            decide (0 ≤ -zmodZeroToInt a + zmodZeroToInt j) :=
          by simp [dihedralPosPred, dihedralIdx, zmodZeroToInt_sub]
        exact fun heq ↦ hx (h.trans heq)), rfl⟩,
    Or.inl ⟨zmodZeroToInt j, hbd (zmodZeroToInt a) (zmodZeroToInt j) rfl hx, rfl⟩,
    Or.inr ⟨zmodZeroToInt j, hbd (-zmodZeroToInt a) (zmodZeroToInt j) (abs_neg (zmodZeroToInt a))
      (by
        have h : dihedralPosPred (.sr a * .sr j) =
            decide (0 ≤ -zmodZeroToInt a + zmodZeroToInt j) :=
          by simp [dihedralPosPred, dihedralIdx, zmodZeroToInt_sub]
        exact fun heq ↦ hx (h.trans heq)), rfl⟩]
/-- Collapsed Stone--Čech compactification of discrete `DihedralGroup 0`. -/
noncomputable def dihedralCollapseCompactification :
    HausdorffCompactification (DihedralGroup 0) :=
  collapseBoolCorona dihedralPosPred
/-- `dihedralCollapseCompactification` is a $G$-compactification of `DihedralGroup 0`,
but **not** a $G^{\leftrightarrow}$-compactification. -/
theorem not_isGBiCompactification_dihedralCollapse :
    TopologicalGroup.IsSINGroup (DihedralGroup 0) ∧
      IsGCompactification dihedralCollapseCompactification ∧
      ¬ IsGBiCompactification dihedralCollapseCompactification := by
  refine ⟨inferInstance, isGCompactification_collapseBoolCorona dihedralPosPred_finite_diff,
    fun hBi ↦ ?_⟩
  have hrsr (k : ℤ) : DihedralGroup.r (intToZModZero k) * (DihedralGroup.sr 0)⁻¹ =
      DihedralGroup.sr (intToZModZero (-k)) := by
    change DihedralGroup.r _ * DihedralGroup.sr 0 = _; rw [DihedralGroup.r_mul_sr, zero_sub]; rfl
  exact not_exists_continuous_ext_collapseBoolCorona (p := dihedralPosPred)
    (· * (DihedralGroup.sr 0)⁻¹) (fun x ↦ decide (Even (dihedralIdx x)))
    (u₀ := fun n ↦ .r (intToZModZero (2 * (n : ℤ) + 2)))
    (u₁ := fun n ↦ .r (intToZModZero (2 * (n : ℤ) + 1)))
    (fun m n h ↦ by injection h with h'; have _ : 2 * (m : ℤ) + 2 = 2 * (n : ℤ) + 2 := h'; omega)
    (fun m n h ↦ by injection h with h'; have _ : 2 * (m : ℤ) + 1 = 2 * (n : ℤ) + 1 := h'; omega)
    (fun _ ↦ decide_eq_true (by change 0 ≤ 2 * (_ : ℤ) + 2; omega))
    (fun _ ↦ decide_eq_true (by change 0 ≤ 2 * (_ : ℤ) + 1; omega))
    (fun _ ↦ by rw [hrsr]; exact decide_eq_false (by change ¬ (0 ≤ -(2 * (_ : ℤ) + 2)); omega))
    (fun n ↦ by rw [hrsr]; exact decide_eq_true ⟨-(n + 1 : ℤ), by change -_ = _; ring⟩)
    (fun _ ↦ by rw [hrsr]; exact decide_eq_false (by change ¬ Even (-_); rintro ⟨_, _⟩; omega))
    (hBi.continuous_biAction (.sr 0)) (hBi.biAction_emb (.sr 0))
end ClosedRemainderQuotients

end Papers.arxiv_2507_10353
