module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Bardyla, L. Elliott, J. D. Mitchell, Y.
   Péresse, "A note on intrinsic topologies of groups", arXiv:2506.11500,
   https://arxiv.org/abs/2506.11500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.IntrinsicTopology.NoAlgebraicity
public import PaperLib.Topology.Algebra.IntrinsicTopology.Zariski
public import TauCeti.Topology.Algebra.Group.Perm
public import Mathlib.Topology.Separation.CompletelyRegular

import PaperLib.GroupTheory.Perm.FinitaryTopology
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Pointwise Topology and Theorem 1.9 on Permutation Groups (Sections 1 & 3)

This module formalizes the pointwise-convergence characterization of $\mathfrak{Z}_4^{\pm}(G)$
and $\mathfrak{Z}^{\pm}(G)$ for permutation groups containing the finitary symmetric group
(Theorem 1.9 / Banakh–Guran–Protasov, `\label{citeB}`), together with the partial-bijection
evaluation infrastructure used in Section 3 of S. Bardyla, L. Elliott, J. D. Mitchell, and
Y. Péresse, *A note on intrinsic topologies of groups* (`arXiv:2506.11500`):

1. **Pointwise convergence topology (`pointwisePermTopology`, `pointwiseSubgroupTopology`)**:
   properties of the pointwise topology on `Equiv.Perm X` and its subgroups (Hausdorff group
   topology, Tychonoff / `T35Space`, and totally disconnected).
2. **Theorem 1.9 (`boundedGroupZariskiTopology_four_eq_groupZariskiTopology`,
   `t35Space_groupZariskiTopology_of_finitary_le`,
   `totallyDisconnectedSpace_groupZariskiTopology_of_finitary_le`)**: for any infinite set $X$ and
   any subgroup $G$ with $\mathrm{Sym}_\omega(X) \le G \le \mathrm{Sym}(X)$,
   $\mathfrak{Z}_4^{\pm}(G) = \mathfrak{Z}^{\pm}(G)$ coincides with the topology of pointwise
   convergence, and in particular is Tychonoff (`T35Space`) and totally disconnected.
3. **Partial-bijection evaluation (`monoidPolyCoeffs`, `evalCoeffsRight`)**: right-to-left
   evaluation of monoid polynomial coefficient lists along a partial bijection `b : X ≃. X` and
   its single-point extension lemma (`evalCoeffsRight_insert_step`).

## Main declarations

* `Papers.arxiv_2506_11500.pointwisePermTopology`: topology of pointwise convergence on
  `Equiv.Perm X`.
* `Papers.arxiv_2506_11500.pointwiseSubgroupTopology`: subspace topology of pointwise convergence
  inherited by a subgroup `G ≤ Equiv.Perm X`.
* `Papers.arxiv_2506_11500.boundedGroupZariskiTopology_four_eq_groupZariskiTopology`: Theorem 1.9.
* `Papers.arxiv_2506_11500.t35Space_groupZariskiTopology_of_finitary_le`: Tychonoffness of
  $\mathfrak{Z}^{\pm}(G)$ when $\mathrm{Sym}_\omega(X) \le G$.
* `Papers.arxiv_2506_11500.totallyDisconnectedSpace_groupZariskiTopology_of_finitary_le`:
  total disconnectedness of $\mathfrak{Z}^{\pm}(G)$ when $\mathrm{Sym}_\omega(X) \le G$.
* `Papers.arxiv_2506_11500.monoidPolyCoeffs` and `Papers.arxiv_2506_11500.evalCoeffsRight`:
  partial evaluation of monoid polynomials along finite partial bijections.

## Source correspondence

* `Group_paper__Serhii_version___1_.tex`:
  Section 1 (`\label{citeB}` at line 248) and Section 3 (lines 565–660).

## Formalization notes

None.
-/

@[expose] public section

open PaperLib Set Topology

namespace Papers.arxiv_2506_11500

/-! ### Pointwise convergence topology on subgroups of `Equiv.Perm X` -/

section Pointwise

/-- The topology of pointwise convergence on `Equiv.Perm X`, viewing `X` as a discrete space. -/
@[instance_reducible]
def pointwisePermTopology (X : Type*) : TopologicalSpace (Equiv.Perm X) :=
  @Equiv.Perm.instTopologicalSpace X ⊥

/-- The subspace topology of pointwise convergence inherited by a subgroup `G ≤ Equiv.Perm X`. -/
@[instance_reducible]
def pointwiseSubgroupTopology {X : Type*} (G : Subgroup (Equiv.Perm X)) : TopologicalSpace G :=
  TopologicalSpace.induced (Subtype.val : G → Equiv.Perm X) (pointwisePermTopology X)

/-- When `X` already carries a discrete topology, `@Equiv.Perm.instTopologicalSpace X _` agrees
with `pointwisePermTopology X`. -/
theorem perm_instTopologicalSpace_eq_pointwisePermTopology (X : Type*)
    [tX : TopologicalSpace X] [DiscreteTopology X] :
    @Equiv.Perm.instTopologicalSpace X tX = pointwisePermTopology X := by
  have hbot : tX = ⊥ := DiscreteTopology.eq_bot
  subst hbot
  rfl

/-- `pointwiseSubgroupTopology G` is a Hausdorff group topology on `G`. -/
theorem isTopologicalGroup_and_t2Space_pointwiseSubgroupTopology {X : Type*}
    (G : Subgroup (Equiv.Perm X)) :
    @IsTopologicalGroup G (pointwiseSubgroupTopology G) _ ∧
      @T2Space G (pointwiseSubgroupTopology G) := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  let : TopologicalSpace (Equiv.Perm X) := pointwisePermTopology X
  have : IsTopologicalGroup (Equiv.Perm X) := Equiv.Perm.instIsTopologicalGroup
  have : T2Space (Equiv.Perm X) := Equiv.Perm.instT2Space
  let : TopologicalSpace G := pointwiseSubgroupTopology G
  exact ⟨inferInstance, inferInstance⟩

/-- `pointwiseSubgroupTopology G` is Tychonoff (`T35Space`). -/
theorem t35Space_pointwiseSubgroupTopology {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    @T35Space G (pointwiseSubgroupTopology G) := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  let : UniformSpace X := ⊥
  have : DiscreteUniformity X := ⟨rfl⟩
  let : TopologicalSpace (Equiv.Perm X) := pointwisePermTopology X
  have hemb1 : IsEmbedding (fun f : Equiv.Perm X => ((f : X → X), (f.symm : X → X))) :=
    { eq_induced := rfl
      injective := fun _ _ h => DFunLike.ext' (congrArg Prod.fst h) }
  have : T35Space (Equiv.Perm X) := hemb1.t35Space
  let : TopologicalSpace G := pointwiseSubgroupTopology G
  have hemb2 : IsEmbedding (Subtype.val : G → Equiv.Perm X) :=
    { eq_induced := rfl
      injective := Subtype.val_injective }
  exact hemb2.t35Space

/-- `pointwiseSubgroupTopology G` is totally disconnected. -/
theorem totallyDisconnectedSpace_pointwiseSubgroupTopology {X : Type*}
    (G : Subgroup (Equiv.Perm X)) :
    @TotallyDisconnectedSpace G (pointwiseSubgroupTopology G) := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have : TotallyDisconnectedSpace ((X → X) × (X → X)) :=
    @Prod.totallyDisconnectedSpace (X → X) (X → X) _ _
      Pi.totallyDisconnectedSpace Pi.totallyDisconnectedSpace
  let : TopologicalSpace (Equiv.Perm X) := pointwisePermTopology X
  have hemb1 : IsEmbedding (fun f : Equiv.Perm X => ((f : X → X), (f.symm : X → X))) :=
    { eq_induced := rfl
      injective := fun _ _ h => DFunLike.ext' (congrArg Prod.fst h) }
  have : TotallyDisconnectedSpace (Equiv.Perm X) := by
    rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
    intro f
    ext g
    simp only [mem_singleton_iff]
    refine ⟨fun hg => ?_, fun h => h ▸ mem_connectedComponent⟩
    have himg : ((g : X → X), (g.symm : X → X)) ∈
        connectedComponent ((f : X → X), (f.symm : X → X)) :=
      (isConnected_connectedComponent.image _
        hemb1.continuous.continuousOn).subset_connectedComponent
        ⟨f, mem_connectedComponent, rfl⟩ ⟨g, hg, rfl⟩
    rw [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance,
      mem_singleton_iff] at himg
    exact hemb1.injective himg
  let : TopologicalSpace G := pointwiseSubgroupTopology G
  have hemb2 : IsEmbedding (Subtype.val : G → Equiv.Perm X) :=
    { eq_induced := rfl
      injective := Subtype.val_injective }
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro g
  ext h
  simp only [mem_singleton_iff]
  refine ⟨fun hh => ?_, fun h' => h' ▸ mem_connectedComponent⟩
  have himg : (h : Equiv.Perm X) ∈ connectedComponent (g : Equiv.Perm X) :=
    (isConnected_connectedComponent.image _
      hemb2.continuous.continuousOn).subset_connectedComponent
      ⟨g, mem_connectedComponent, rfl⟩ ⟨h, hh, rfl⟩
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance,
    mem_singleton_iff] at himg
  exact hemb2.injective himg

end Pointwise

/-! ### Theorem 1.9 (Banakh–Guran–Protasov): $\mathfrak{Z}_4^{\pm}(G) = \mathfrak{Z}^{\pm}(G)$ -/

section BanakhGuranProtasov

private lemma swap_comm_swap_eq_one_iff {X : Type*} [DecidableEq X]
    {a b u z : X} (hab : a ≠ b) (huz : u ≠ z) :
    Equiv.swap a b * Equiv.swap u z * (Equiv.swap a b)⁻¹ * (Equiv.swap u z)⁻¹ = 1 ↔
      ({a, b} : Set X) ∩ {u, z} = ∅ ∨ ({a, b} : Set X) = {u, z} := by
  rw [Equiv.swap_inv, Equiv.swap_inv]
  have hcomm : Equiv.swap a b * Equiv.swap u z * Equiv.swap a b * Equiv.swap u z = 1 ↔
      Equiv.swap a b * Equiv.swap u z = Equiv.swap u z * Equiv.swap a b := by
    constructor
    · intro h
      calc Equiv.swap a b * Equiv.swap u z
          = (Equiv.swap a b * Equiv.swap u z * Equiv.swap a b * Equiv.swap u z) *
              (Equiv.swap u z * Equiv.swap a b) := by
            simp [mul_assoc]
        _ = 1 * (Equiv.swap u z * Equiv.swap a b) := by rw [h]
        _ = Equiv.swap u z * Equiv.swap a b := one_mul _
    · intro h
      calc Equiv.swap a b * Equiv.swap u z * Equiv.swap a b * Equiv.swap u z
          = (Equiv.swap u z * Equiv.swap a b) * Equiv.swap a b * Equiv.swap u z := by rw [h]
        _ = 1 := by simp [mul_assoc]
  rw [hcomm]
  constructor
  · intro heq
    by_cases hdisj : ({a, b} : Set X) ∩ {u, z} = ∅
    · exact Or.inl hdisj
    · right
      obtain ⟨w, hw1, hw2⟩ := Set.nonempty_iff_ne_empty.mpr hdisj
      have hpair_eq : ∀ {x₁ y₁ x₂ y₂ : X}, x₁ ≠ y₁ → x₂ ≠ y₂ →
          Equiv.swap x₁ y₁ * Equiv.swap x₂ y₂ = Equiv.swap x₂ y₂ * Equiv.swap x₁ y₁ →
          x₁ = x₂ → ({x₁, y₁} : Set X) = {x₂, y₂} := by
        intro x₁ y₁ x₂ y₂ h1 h2 hc hx
        subst hx
        have hval := congrArg (fun σ : Equiv.Perm X => σ x₁) hc
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at hval
        have hy : y₁ = y₂ := by
          by_contra hne
          rw [Equiv.swap_apply_of_ne_of_ne h1.symm hne,
            Equiv.swap_apply_of_ne_of_ne h2.symm (Ne.symm hne)] at hval
          exact hne hval.symm
        subst hy
        rfl
      rcases mem_insert_iff.mp hw1 with hwa | hwb
      · rcases mem_insert_iff.mp hw2 with hwu | hwz
        · exact hpair_eq hab huz heq (hwa.symm.trans hwu)
        · rw [mem_singleton_iff] at hwz
          rw [Set.pair_comm u z]
          exact hpair_eq hab huz.symm (by simpa [Equiv.swap_comm] using heq)
            (hwa.symm.trans hwz)
      · rw [mem_singleton_iff] at hwb
        rcases mem_insert_iff.mp hw2 with hwu | hwz
        · rw [Set.pair_comm a b]
          exact hpair_eq hab.symm huz (by simpa [Equiv.swap_comm] using heq)
            (hwb.symm.trans hwu)
        · rw [mem_singleton_iff] at hwz
          rw [Set.pair_comm a b, Set.pair_comm u z]
          exact hpair_eq hab.symm huz.symm (by simpa [Equiv.swap_comm] using heq)
            (hwb.symm.trans hwz)
  · rintro (hdisj | heqset)
    · ext t
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases ht1 : t ∈ ({a, b} : Set X)
      · have ht2 : t ∉ ({u, z} : Set X) := fun h => by
          have : t ∈ ({a, b} : Set X) ∩ {u, z} := ⟨ht1, h⟩
          rw [hdisj] at this
          exact this
        have hswap1 : Equiv.swap a b t ∈ ({a, b} : Set X) := by
          rcases mem_insert_iff.mp ht1 with rfl | rfl <;> simp
        have hswap1_not : Equiv.swap a b t ∉ ({u, z} : Set X) := fun h => by
          have : Equiv.swap a b t ∈ ({a, b} : Set X) ∩ {u, z} := ⟨hswap1, h⟩
          rw [hdisj] at this
          exact this
        have hu1 : Equiv.swap u z t = t :=
          Equiv.swap_apply_of_ne_of_ne (fun h => ht2 (h ▸ mem_insert _ _))
            (fun h => ht2 (h ▸ mem_insert_of_mem _ (mem_singleton _)))
        have hu2 : Equiv.swap u z (Equiv.swap a b t) = Equiv.swap a b t :=
          Equiv.swap_apply_of_ne_of_ne (fun h => hswap1_not (h ▸ mem_insert _ _))
            (fun h => hswap1_not (h ▸ mem_insert_of_mem _ (mem_singleton _)))
        rw [hu1, hu2]
      · have hab_t : Equiv.swap a b t = t :=
          Equiv.swap_apply_of_ne_of_ne (fun h => ht1 (h ▸ mem_insert _ _))
            (fun h => ht1 (h ▸ mem_insert_of_mem _ (mem_singleton _)))
        by_cases ht2 : t ∈ ({u, z} : Set X)
        · have hswap2 : Equiv.swap u z t ∈ ({u, z} : Set X) := by
            rcases mem_insert_iff.mp ht2 with rfl | rfl <;> simp
          have hswap2_not : Equiv.swap u z t ∉ ({a, b} : Set X) := fun h => by
            have : Equiv.swap u z t ∈ ({a, b} : Set X) ∩ {u, z} := ⟨h, hswap2⟩
            rw [hdisj] at this
            exact this
          have hab_t2 : Equiv.swap a b (Equiv.swap u z t) = Equiv.swap u z t :=
            Equiv.swap_apply_of_ne_of_ne (fun h => hswap2_not (h ▸ mem_insert _ _))
              (fun h => hswap2_not (h ▸ mem_insert_of_mem _ (mem_singleton _)))
          rw [hab_t, hab_t2]
        · have hu_t : Equiv.swap u z t = t :=
            Equiv.swap_apply_of_ne_of_ne (fun h => ht2 (h ▸ mem_insert _ _))
              (fun h => ht2 (h ▸ mem_insert_of_mem _ (mem_singleton _)))
          rw [hab_t, hu_t, hab_t]
    · have hswap_eq : Equiv.swap a b = Equiv.swap u z := by
        have ha : a ∈ ({u, z} : Set X) := heqset ▸ mem_insert _ _
        have hb : b ∈ ({u, z} : Set X) := heqset ▸ mem_insert_of_mem _ (mem_singleton _)
        rcases mem_insert_iff.mp ha with rfl | rfl
        · rcases mem_insert_iff.mp hb with rfl | rfl
          · exact False.elim (hab rfl)
          · rfl
        · rcases mem_insert_iff.mp hb with rfl | rfl
          · exact (Equiv.swap_comm b a).symm
          · exact False.elim (hab rfl)
      rw [hswap_eq]

private noncomputable def degreeFourCommPoly {G : Type*} [Group G] (s₁ s₂ : G) :
    GroupPolynomial G :=
  ⟨[(1, true), (s₁, false), (s₂, true), (s₁⁻¹, false)], s₂⁻¹⟩

private lemma degree_degreeFourCommPoly {G : Type*} [Group G] (s₁ s₂ : G) :
    (degreeFourCommPoly s₁ s₂).degree = 4 :=
  rfl

private lemma eval_degreeFourCommPoly {G : Type*} [Group G] (s₁ s₂ g : G) :
    (degreeFourCommPoly s₁ s₂).eval g =
      (g * s₁ * g⁻¹) * s₂ * (g * s₁ * g⁻¹)⁻¹ * s₂⁻¹ := by
  simp only [degreeFourCommPoly, GroupPolynomial.eval_def, GroupPolynomial.evalFactors_cons_true,
    GroupPolynomial.evalFactors_cons_false, GroupPolynomial.evalFactors_nil]
  group

private lemma mem_pair_of_three_swaps_ne_one {X : Type*} [DecidableEq X]
    {x a b z₁ z₂ z₃ : X} (hab : a ≠ b)
    (hz1 : z₁ ≠ x) (hz2 : z₂ ≠ x) (hz3 : z₃ ≠ x)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (h1 : Equiv.swap a b * Equiv.swap x z₁ * (Equiv.swap a b)⁻¹ * (Equiv.swap x z₁)⁻¹ ≠ 1)
    (h2 : Equiv.swap a b * Equiv.swap x z₂ * (Equiv.swap a b)⁻¹ * (Equiv.swap x z₂)⁻¹ ≠ 1)
    (h3 : Equiv.swap a b * Equiv.swap x z₃ * (Equiv.swap a b)⁻¹ * (Equiv.swap x z₃)⁻¹ ≠ 1) :
    x ∈ ({a, b} : Set X) := by
  by_contra hx
  have hmem : ∀ z : X, z ≠ x →
      Equiv.swap a b * Equiv.swap x z * (Equiv.swap a b)⁻¹ * (Equiv.swap x z)⁻¹ ≠ 1 →
      z ∈ ({a, b} : Set X) := by
    intro z hzx hne
    by_contra hzab
    apply hne
    rw [swap_comm_swap_eq_one_iff hab hzx.symm]
    left
    ext w
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and]
    rintro hw1 (rfl | rfl)
    · exact hx hw1
    · exact hzab hw1
  have mz1 : z₁ ∈ ({a, b} : Set X) := hmem z₁ hz1 h1
  have mz2 : z₂ ∈ ({a, b} : Set X) := hmem z₂ hz2 h2
  have mz3 : z₃ ∈ ({a, b} : Set X) := hmem z₃ hz3 h3
  simp only [mem_insert_iff, mem_singleton_iff] at mz1 mz2 mz3
  rcases mz1 with rfl | rfl <;> rcases mz2 with rfl | rfl <;> rcases mz3 with rfl | rfl <;>
    tauto

/-- **Theorem 1.9** (`\label{citeB}`, Banakh–Guran–Protasov): For every infinite set $X$ and
every subgroup $G$ with $\mathrm{Sym}_\omega(X) \le G \le \mathrm{Sym}(X)$, the bounded group
Zariski topology $\mathfrak{Z}_4^{\pm}(G)$ coincides with the full group Zariski topology
$\mathfrak{Z}^{\pm}(G)$ and with the topology of pointwise convergence. -/
theorem boundedGroupZariskiTopology_four_eq_groupZariskiTopology {X : Type*} [Infinite X]
    {G : Subgroup (Equiv.Perm X)} (hfin : Equiv.Perm.finitary X ≤ G) :
    boundedGroupZariskiTopology G 4 = groupZariskiTopology G ∧
      groupZariskiTopology G = pointwiseSubgroupTopology G := by
  classical
  have h1 : pointwiseSubgroupTopology G ≤ groupZariskiTopology G := by
    obtain ⟨hgrp, ht2⟩ := isTopologicalGroup_and_t2Space_pointwiseSubgroupTopology G
    exact @groupZariskiTopology_le_of_isTopologicalGroup_t2Space G _
      (pointwiseSubgroupTopology G) hgrp ht2
  have h2 : groupZariskiTopology G ≤ boundedGroupZariskiTopology G 4 :=
    groupZariskiTopology_le_bounded 4
  have h3 : boundedGroupZariskiTopology G 4 ≤ pointwiseSubgroupTopology G := by
    let : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    let : TopologicalSpace (Equiv.Perm X) := pointwisePermTopology X
    have heq_pw : pointwiseSubgroupTopology G =
        TopologicalSpace.generateFrom
          {U : Set G | ∃ x y : X, U = {g : G | (g : Equiv.Perm X) x = y}} := by
      apply le_antisymm
      · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
        rintro U ⟨x, y, rfl⟩
        let : TopologicalSpace G := pointwiseSubgroupTopology G
        have hcoe_cont : @Continuous (Equiv.Perm X) (X → X)
            (pointwisePermTopology X) Pi.topologicalSpace DFunLike.coe :=
          continuous_fst.comp (continuous_induced_dom (f := fun f : Equiv.Perm X =>
            ((f : X → X), (f.symm : X → X))))
        have hsub_cont : @Continuous G (Equiv.Perm X)
            (pointwiseSubgroupTopology G) (pointwisePermTopology X) Subtype.val :=
          continuous_induced_dom (f := (Subtype.val : G → Equiv.Perm X))
        have hcont : Continuous (fun g : G => (g : Equiv.Perm X) x) :=
          (continuous_apply x).comp (hcoe_cont.comp hsub_cont)
        exact (isOpen_discrete ({y} : Set X)).preimage hcont
      · have h1 : @TopologicalSpace.induced (Equiv.Perm X) (X → X)
            DFunLike.coe Pi.topologicalSpace ≤ pointwisePermTopology X := by
          rw [pointwisePermTopology, Equiv.Perm.instTopologicalSpace,
            ← continuous_iff_le_induced]
          let : TopologicalSpace (Equiv.Perm X) :=
            @TopologicalSpace.induced (Equiv.Perm X) (X → X) DFunLike.coe Pi.topologicalSpace
          have hfwd : Continuous (fun f : Equiv.Perm X => (f : X → X)) :=
            continuous_induced_dom (f := (DFunLike.coe : Equiv.Perm X → (X → X)))
          have hsymm : Continuous (fun f : Equiv.Perm X => (f.symm : X → X)) := by
            rw [continuous_pi_iff]
            intro y
            rw [continuous_discrete_rng]
            intro z
            have heq_set : (fun f : Equiv.Perm X => f.symm y) ⁻¹' {z} =
                (fun f : Equiv.Perm X => (f : X → X) z) ⁻¹' {y} := by
              ext f
              simp only [mem_preimage, mem_singleton_iff]
              exact (Equiv.symm_apply_eq f).trans eq_comm
            rw [heq_set]
            exact (isOpen_discrete ({y} : Set X)).preimage ((continuous_apply z).comp hfwd)
          exact hfwd.prodMk hsymm
        have hfst : TopologicalSpace.induced (fun g : G => (g : X → X))
            Pi.topologicalSpace ≤ pointwiseSubgroupTopology G := by
          calc TopologicalSpace.induced (fun g : G => (g : X → X)) Pi.topologicalSpace
              = TopologicalSpace.induced (Subtype.val : G → Equiv.Perm X)
                  (@TopologicalSpace.induced (Equiv.Perm X) (X → X)
                    DFunLike.coe Pi.topologicalSpace) := by
                rw [induced_compose]
                rfl
            _ ≤ TopologicalSpace.induced (Subtype.val : G → Equiv.Perm X)
                  (pointwisePermTopology X) := induced_mono h1
            _ = pointwiseSubgroupTopology G := rfl
        refine le_trans ?_ hfst
        rw [← continuous_iff_le_induced]
        let : TopologicalSpace G := TopologicalSpace.generateFrom
          {U : Set G | ∃ x y : X, U = {g : G | (g : Equiv.Perm X) x = y}}
        rw [continuous_pi_iff]
        intro x
        rw [continuous_discrete_rng]
        intro y
        exact TopologicalSpace.GenerateOpen.basic _ ⟨x, y, rfl⟩
    rw [heq_pw]
    refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro U ⟨x, y, rfl⟩
    change @IsOpen G (boundedGroupZariskiTopology G 4) {g : G | (g : Equiv.Perm X) x = y}
    by_cases hemp : {g : G | (g : Equiv.Perm X) x = y} = ∅
    · rw [hemp]
      exact @isOpen_empty G (boundedGroupZariskiTopology G 4)
    · obtain ⟨g_shift, hg_shift⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hshift_eq : {g : G | (g : Equiv.Perm X) x = y} =
          (fun g : G => g_shift⁻¹ * g) ⁻¹' {g : G | (g : Equiv.Perm X) x = x} := by
        ext g
        simp only [mem_ofPred_eq, mem_preimage, Subgroup.coe_mul, InvMemClass.coe_inv,
          Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
        constructor
        · intro h
          rw [h, ← hg_shift, Equiv.symm_apply_apply]
        · intro h
          calc (g : Equiv.Perm X) x
              = (g_shift : Equiv.Perm X) ((g_shift : Equiv.Perm X).symm ((g : Equiv.Perm X) x)) :=
                (Equiv.apply_symm_apply _ _).symm
            _ = (g_shift : Equiv.Perm X) x := by rw [h]
            _ = y := hg_shift
      rw [hshift_eq]
      have hopen_stab : @IsOpen G (boundedGroupZariskiTopology G 4)
          {g : G | (g : Equiv.Perm X) x = x} := by
        rw [@isOpen_iff_mem_nhds G (boundedGroupZariskiTopology G 4)]
        intro g₀ hg₀
        rw [mem_ofPred_eq] at hg₀
        rw [@mem_nhds_iff G (boundedGroupZariskiTopology G 4)]
        have hinfX : ({x}ᶜ : Set X).Infinite := (Set.finite_singleton x).infinite_compl
        obtain ⟨y₁, hy₁x⟩ := hinfX.nonempty
        rw [mem_compl_iff, mem_singleton_iff] at hy₁x
        obtain ⟨y₂, hy₂⟩ := (hinfX.sdiff (Set.finite_singleton y₁)).nonempty
        rw [mem_sdiff, mem_compl_iff, mem_singleton_iff, mem_singleton_iff] at hy₂
        let u₁ : X := (g₀ : Equiv.Perm X) y₁
        let u₂ : X := (g₀ : Equiv.Perm X) y₂
        have hu₁x : u₁ ≠ x := fun h => hy₁x ((g₀ : Equiv.Perm X).injective (h.trans hg₀.symm))
        have hu₂x : u₂ ≠ x := fun h => hy₂.1 ((g₀ : Equiv.Perm X).injective (h.trans hg₀.symm))
        let F₁ : Set X := {x, u₁}
        obtain ⟨z₁, hz₁⟩ := (F₁.toFinite.infinite_compl).nonempty
        obtain ⟨z₂, hz₂⟩ := ((F₁ ∪ {z₁}).toFinite.infinite_compl).nonempty
        obtain ⟨z₃, hz₃⟩ := ((F₁ ∪ {z₁, z₂}).toFinite.infinite_compl).nonempty
        let F₂ : Set X := {x, u₂}
        obtain ⟨w₁, hw₁⟩ := (F₂.toFinite.infinite_compl).nonempty
        obtain ⟨w₂, hw₂⟩ := ((F₂ ∪ {w₁}).toFinite.infinite_compl).nonempty
        obtain ⟨w₃, hw₃⟩ := ((F₂ ∪ {w₁, w₂}).toFinite.infinite_compl).nonempty
        have hz1x : z₁ ≠ x := fun h => hz₁ (by simp [F₁, h])
        have hz1u : z₁ ≠ u₁ := fun h => hz₁ (by simp [F₁, h])
        have hz2x : z₂ ≠ x := fun h => hz₂ (by simp [F₁, h])
        have hz2u : z₂ ≠ u₁ := fun h => hz₂ (by simp [F₁, h])
        have hz12 : z₁ ≠ z₂ := fun h => hz₂ (by simp [F₁, h])
        have hz3x : z₃ ≠ x := fun h => hz₃ (by simp [F₁, h])
        have hz3u : z₃ ≠ u₁ := fun h => hz₃ (by simp [F₁, h])
        have hz13 : z₁ ≠ z₃ := fun h => hz₃ (by simp [F₁, h])
        have hz23 : z₂ ≠ z₃ := fun h => hz₃ (by simp [F₁, h])
        have hw1x : w₁ ≠ x := fun h => hw₁ (by simp [F₂, h])
        have hw1u : w₁ ≠ u₂ := fun h => hw₁ (by simp [F₂, h])
        have hw2x : w₂ ≠ x := fun h => hw₂ (by simp [F₂, h])
        have hw2u : w₂ ≠ u₂ := fun h => hw₂ (by simp [F₂, h])
        have hw12 : w₁ ≠ w₂ := fun h => hw₂ (by simp [F₂, h])
        have hw3x : w₃ ≠ x := fun h => hw₃ (by simp [F₂, h])
        have hw3u : w₃ ≠ u₂ := fun h => hw₃ (by simp [F₂, h])
        have hw13 : w₁ ≠ w₃ := fun h => hw₃ (by simp [F₂, h])
        have hw23 : w₂ ≠ w₃ := fun h => hw₃ (by simp [F₂, h])
        let s₁ : G := ⟨Equiv.swap x y₁, hfin (Equiv.Perm.swap_mem_finitary x y₁)⟩
        let s₂ : G := ⟨Equiv.swap x y₂, hfin (Equiv.Perm.swap_mem_finitary x y₂)⟩
        let tz₁ : G := ⟨Equiv.swap x z₁, hfin (Equiv.Perm.swap_mem_finitary x z₁)⟩
        let tz₂ : G := ⟨Equiv.swap x z₂, hfin (Equiv.Perm.swap_mem_finitary x z₂)⟩
        let tz₃ : G := ⟨Equiv.swap x z₃, hfin (Equiv.Perm.swap_mem_finitary x z₃)⟩
        let tw₁ : G := ⟨Equiv.swap x w₁, hfin (Equiv.Perm.swap_mem_finitary x w₁)⟩
        let tw₂ : G := ⟨Equiv.swap x w₂, hfin (Equiv.Perm.swap_mem_finitary x w₂)⟩
        let tw₃ : G := ⟨Equiv.swap x w₃, hfin (Equiv.Perm.swap_mem_finitary x w₃)⟩
        let U₁ := {g : G | (degreeFourCommPoly s₁ tz₁).eval g ≠ 1}
        let U₂ := {g : G | (degreeFourCommPoly s₁ tz₂).eval g ≠ 1}
        let U₃ := {g : G | (degreeFourCommPoly s₁ tz₃).eval g ≠ 1}
        let V₁ := {g : G | (degreeFourCommPoly s₂ tw₁).eval g ≠ 1}
        let V₂ := {g : G | (degreeFourCommPoly s₂ tw₂).eval g ≠ 1}
        let V₃ := {g : G | (degreeFourCommPoly s₂ tw₃).eval g ≠ 1}
        let W := (U₁ ∩ U₂ ∩ U₃) ∩ (V₁ ∩ V₂ ∩ V₃)
        have hconj_swap : ∀ (g : G) (y : X),
            (g : Equiv.Perm X) * Equiv.swap x y * (g : Equiv.Perm X)⁻¹ =
              Equiv.swap ((g : Equiv.Perm X) x) ((g : Equiv.Perm X) y) := by
          intro g y
          ext t
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
          by_cases htx : t = (g : Equiv.Perm X) x
          · subst htx
            simp
          · by_cases hty : t = (g : Equiv.Perm X) y
            · subst hty
              simp
            · have h1 : (g : Equiv.Perm X).symm t ≠ x := fun h =>
                htx ((Equiv.symm_apply_eq (g : Equiv.Perm X)).mp h)
              have h2 : (g : Equiv.Perm X).symm t ≠ y := fun h =>
                hty ((Equiv.symm_apply_eq (g : Equiv.Perm X)).mp h)
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.apply_symm_apply,
                Equiv.swap_apply_of_ne_of_ne htx hty]
        have heval_comm : ∀ (g : G) (y z : X),
            (((degreeFourCommPoly
              ⟨Equiv.swap x y, hfin (Equiv.Perm.swap_mem_finitary x y)⟩
              ⟨Equiv.swap x z, hfin (Equiv.Perm.swap_mem_finitary x z)⟩).eval g : G) :
              Equiv.Perm X) =
            Equiv.swap ((g : Equiv.Perm X) x) ((g : Equiv.Perm X) y) * Equiv.swap x z *
              (Equiv.swap ((g : Equiv.Perm X) x) ((g : Equiv.Perm X) y))⁻¹ *
              (Equiv.swap x z)⁻¹ := by
          intro g y z
          rw [eval_degreeFourCommPoly]
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
          rw [hconj_swap g y]
        have hg₀_mem : ∀ (y z : X) (hy : y ≠ x) (hzx : z ≠ x) (hzu : z ≠ (g₀ : Equiv.Perm X) y),
            g₀ ∈ {g : G | (degreeFourCommPoly
              ⟨Equiv.swap x y, hfin (Equiv.Perm.swap_mem_finitary x y)⟩
              ⟨Equiv.swap x z, hfin (Equiv.Perm.swap_mem_finitary x z)⟩).eval g ≠ 1} := by
          intro y z hy hzx hzu
          rw [mem_ofPred_eq, ne_eq]
          intro heq1
          have hval1 : (((degreeFourCommPoly
              ⟨Equiv.swap x y, hfin (Equiv.Perm.swap_mem_finitary x y)⟩
              ⟨Equiv.swap x z, hfin (Equiv.Perm.swap_mem_finitary x z)⟩).eval g₀ : G) :
              Equiv.Perm X) = 1 := congrArg Subtype.val heq1
          rw [heval_comm g₀ y z, hg₀] at hval1
          have huy : x ≠ (g₀ : Equiv.Perm X) y := fun h =>
            hy ((g₀ : Equiv.Perm X).injective (h.symm.trans hg₀.symm))
          rw [swap_comm_swap_eq_one_iff huy hzx.symm] at hval1
          rcases hval1 with hdisj | heqset
          · have hx_in : x ∈ ({x, (g₀ : Equiv.Perm X) y} : Set X) ∩ {x, z} :=
              ⟨mem_insert _ _, mem_insert _ _⟩
            rw [hdisj] at hx_in
            exact hx_in
          · have hz_in : z ∈ ({x, (g₀ : Equiv.Perm X) y} : Set X) :=
              heqset ▸ mem_insert_of_mem _ (mem_singleton _)
            simp only [mem_insert_iff, mem_singleton_iff] at hz_in
            rcases hz_in with rfl | rfl
            · exact hzx rfl
            · exact hzu rfl
        refine ⟨W, ?_, ?_, ?_⟩
        · intro g hgW
          rcases hgW with ⟨⟨⟨hgU1, hgU2⟩, hgU3⟩, ⟨⟨hgV1, hgV2⟩, hgV3⟩⟩
          have hgx1 : x ∈ ({(g : Equiv.Perm X) x, (g : Equiv.Perm X) y₁} : Set X) := by
            apply mem_pair_of_three_swaps_ne_one
              (fun h => hy₁x ((g : Equiv.Perm X).injective h.symm))
              hz1x hz2x hz3x hz12 hz13 hz23
            · intro h; apply hgU1; ext t; rw [heval_comm]; exact congrArg (fun σ => σ t) h
            · intro h; apply hgU2; ext t; rw [heval_comm]; exact congrArg (fun σ => σ t) h
            · intro h; apply hgU3; ext t; rw [heval_comm]; exact congrArg (fun σ => σ t) h
          have hgx2 : x ∈ ({(g : Equiv.Perm X) x, (g : Equiv.Perm X) y₂} : Set X) := by
            apply mem_pair_of_three_swaps_ne_one
              (fun h => hy₂.1 ((g : Equiv.Perm X).injective h.symm))
              hw1x hw2x hw3x hw12 hw13 hw23
            · intro h; apply hgV1; ext t; rw [heval_comm]; exact congrArg (fun σ => σ t) h
            · intro h; apply hgV2; ext t; rw [heval_comm]; exact congrArg (fun σ => σ t) h
            · intro h; apply hgV3; ext t; rw [heval_comm]; exact congrArg (fun σ => σ t) h
          simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hgx1 hgx2 ⊢
          rcases hgx1 with h1 | h1
          · exact h1.symm
          · rcases hgx2 with h2 | h2
            · exact h2.symm
            · exfalso
              exact hy₂.2 ((g : Equiv.Perm X).injective (h2.symm.trans h1))
        · let : TopologicalSpace G := boundedGroupZariskiTopology G 4
          refine (((isOpen_ne_one_boundedGroupZariski
              (le_of_eq (degree_degreeFourCommPoly s₁ tz₁))).inter
            (isOpen_ne_one_boundedGroupZariski
              (le_of_eq (degree_degreeFourCommPoly s₁ tz₂)))).inter
            (isOpen_ne_one_boundedGroupZariski
              (le_of_eq (degree_degreeFourCommPoly s₁ tz₃)))).inter
            (((isOpen_ne_one_boundedGroupZariski
              (le_of_eq (degree_degreeFourCommPoly s₂ tw₁))).inter
            (isOpen_ne_one_boundedGroupZariski
              (le_of_eq (degree_degreeFourCommPoly s₂ tw₂)))).inter
            (isOpen_ne_one_boundedGroupZariski
              (le_of_eq (degree_degreeFourCommPoly s₂ tw₃))))
        · exact ⟨⟨⟨hg₀_mem y₁ z₁ hy₁x hz1x hz1u, hg₀_mem y₁ z₂ hy₁x hz2x hz2u⟩,
            hg₀_mem y₁ z₃ hy₁x hz3x hz3u⟩,
            ⟨⟨hg₀_mem y₂ w₁ hy₂.1 hw1x hw1u, hg₀_mem y₂ w₂ hy₂.1 hw2x hw2u⟩,
            hg₀_mem y₂ w₃ hy₂.1 hw3x hw3u⟩⟩
      let : TopologicalSpace G := boundedGroupZariskiTopology G 4
      exact hopen_stab.preimage (continuous_mul_left_boundedGroupZariski 4 g_shift⁻¹)
  exact ⟨le_antisymm (h3.trans h1) h2, le_antisymm (h2.trans h3) h1⟩

/-- Corollary of Theorem 1.9: $\mathfrak{Z}^{\pm}(G)$ is Tychonoff (`T35Space`) whenever
$\mathrm{Sym}_\omega(X) \le G \le \mathrm{Sym}(X)$ for an infinite set $X$. -/
theorem t35Space_groupZariskiTopology_of_finitary_le {X : Type*} [Infinite X]
    {G : Subgroup (Equiv.Perm X)} (hfin : Equiv.Perm.finitary X ≤ G) :
    @T35Space G (groupZariskiTopology G) := by
  rw [(boundedGroupZariskiTopology_four_eq_groupZariskiTopology hfin).2]
  exact t35Space_pointwiseSubgroupTopology G

/-- Corollary of Theorem 1.9: $\mathfrak{Z}^{\pm}(G)$ is totally disconnected whenever
$\mathrm{Sym}_\omega(X) \le G \le \mathrm{Sym}(X)$ for an infinite set $X$. -/
theorem totallyDisconnectedSpace_groupZariskiTopology_of_finitary_le {X : Type*} [Infinite X]
    {G : Subgroup (Equiv.Perm X)} (hfin : Equiv.Perm.finitary X ≤ G) :
    @TotallyDisconnectedSpace G (groupZariskiTopology G) := by
  rw [(boundedGroupZariskiTopology_four_eq_groupZariskiTopology hfin).2]
  exact totallyDisconnectedSpace_pointwiseSubgroupTopology G

end BanakhGuranProtasov

/-! ### Partial-bijection evaluation of monoid polynomials (Section 3) -/

section PartialEval

/-- Nonempty coefficient list `[a_0, a_1, ..., a_d]` of a `MonoidPolynomial M`. -/
def monoidPolyCoeffs {M : Type*} (p : MonoidPolynomial M) : List M :=
  p.factors ++ [p.last]

/-- Right-to-left partial evaluation of a nonempty coefficient list `[a_0, a_1, ..., a_d]`
along a partial bijection `b : X ≃. X`, computing `a_0 (b (a_1 (... (b (a_d x)))))`. -/
def evalCoeffsRight {X : Type*} {G : Subgroup (Equiv.Perm X)}
    (b : X ≃. X) : List G → X → Option X
  | [], _ => none
  | [a], x => some ((a : Equiv.Perm X) x)
  | a :: c :: rest, x =>
    (evalCoeffsRight b (c :: rest) x).bind fun u =>
      (b u).map fun v => (a : Equiv.Perm X) v

/-- Soundness of `evalCoeffsRight` when a group element `g : G` extends `b`. -/
theorem evalCoeffsRight_sound {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {b : X ≃. X} {g : G} (hg : Equiv.Perm.ExtendsPEquiv (g : Equiv.Perm X) b)
    (tail : G) : ∀ (l : List G) (x y : X),
    evalCoeffsRight b (l ++ [tail]) x = some y →
    ((MonoidPolynomial.evalFactors g l * tail : G) : Equiv.Perm X) x = y
  | [], x, y, h => by
    simp only [List.nil_append, evalCoeffsRight, Option.some.injEq] at h
    simpa using h
  | a :: rest, x, y, h => by
    have hcons : ∃ c rest', rest ++ [tail] = c :: rest' := by
      cases rest with
      | nil => exact ⟨tail, [], rfl⟩
      | cons a' rest'' => exact ⟨a', rest'' ++ [tail], rfl⟩
    obtain ⟨c, rest', hcr⟩ := hcons
    simp only [List.cons_append, hcr, evalCoeffsRight, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    rcases h with ⟨u, hrest, v, hbu, rfl⟩
    rw [← hcr] at hrest
    have ih := evalCoeffsRight_sound hg tail rest x u hrest
    have hmul : ((MonoidPolynomial.evalFactors g (a :: rest) * tail : G) : Equiv.Perm X) x =
        (a : Equiv.Perm X) ((g : Equiv.Perm X)
          (((MonoidPolynomial.evalFactors g rest * tail : G) : Equiv.Perm X) x)) := by
      simp [MonoidPolynomial.evalFactors_cons, mul_assoc]
    rw [hmul, ih, hg u v hbu]

/-- Monotonicity of `evalCoeffsRight` under partial-bijection extension. -/
theorem evalCoeffsRight_mono {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {b b' : X ≃. X} (hsub : ∀ u v : X, b u = some v → b' u = some v) :
    ∀ (cs : List G) (x y : X),
      evalCoeffsRight b cs x = some y → evalCoeffsRight b' cs x = some y
  | [], _, _, h => h
  | [_], _, _, h => h
  | a :: c :: rest, x, y, h => by
    simp only [evalCoeffsRight, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨u, hrest, v, hbu, rfl⟩
    exact ⟨u, evalCoeffsRight_mono hsub (c :: rest) x u hrest, v, hsub u v hbu, rfl⟩

/-- If `evalCoeffsRight b cs x = none` for a nonempty list `cs`, some suffix
`a :: c :: tl <:+ cs` evaluates `c :: tl` at `x` to a point `q` outside `pEquivDom b`. -/
theorem exists_unextended_suffix {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {b : X ≃. X} : ∀ (cs : List G) (x : X),
    cs ≠ [] → evalCoeffsRight b cs x = none →
    ∃ (a c : G) (tl : List G) (q : X),
      (a :: c :: tl) <:+ cs ∧
      evalCoeffsRight b (c :: tl) x = some q ∧
      q ∉ Equiv.Perm.pEquivDom b
  | [], _, hne, _ => False.elim (hne rfl)
  | [a], x, _, h => by simp [evalCoeffsRight] at h
  | a :: c :: rest, x, _, h => by
    simp only [evalCoeffsRight, Option.bind_eq_none_iff] at h
    cases hrest : evalCoeffsRight b (c :: rest) x with
    | none =>
      obtain ⟨a', c', tl, q, hsuf, hq, hqdom⟩ :=
        exists_unextended_suffix (c :: rest) x (List.cons_ne_nil c rest) hrest
      exact ⟨a', c', tl, q, hsuf.trans (List.suffix_cons a (c :: rest)), hq, hqdom⟩
    | some q =>
      have hnone : ((b q).map fun v => (a : Equiv.Perm X) v) = none := h q hrest
      simp only [Option.map_eq_none_iff] at hnone
      refine ⟨a, c, rest, q, List.suffix_refl _, hrest, ?_⟩
      simp [Equiv.Perm.mem_pEquivDom_iff, hnone]

/-- Characterization of `evalCoeffsRight` after inserting a single pair `(q, q')` into `b`
when `(c : Perm X) q'` does not re-enter `pEquivDom b'`. -/
theorem evalCoeffsRight_insert_step {X : Type*} {G : Subgroup (Equiv.Perm X)}
    (b : X ≃. X) (q q' : X) (hq : q ∉ Equiv.Perm.pEquivDom b)
    (hq' : q' ∉ Equiv.Perm.pEquivImg b) :
    ∀ (cs : List G) (x y : X),
      (∀ c ∈ cs, (c : Equiv.Perm X) q' ∉ Equiv.Perm.pEquivDom
        (Equiv.Perm.pEquivInsert b q q' hq hq')) →
      evalCoeffsRight (Equiv.Perm.pEquivInsert b q q' hq hq') cs x = some y →
      evalCoeffsRight b cs x = some y ∨
        ∃ (a : G) (rest : List G),
          cs = a :: rest ∧ rest ≠ [] ∧ evalCoeffsRight b rest x = some q ∧
            y = (a : Equiv.Perm X) q'
  | [], _, _, _, h => Or.inl h
  | [a], _, _, _, h => Or.inl h
  | a :: c :: rest, x, y, hq'_not_dom, h => by
    let b' := Equiv.Perm.pEquivInsert b q q' hq hq'
    have hq'_tail : ∀ d ∈ c :: rest, (d : Equiv.Perm X) q' ∉ Equiv.Perm.pEquivDom b' :=
      fun d hd => hq'_not_dom d (List.mem_cons_of_mem a hd)
    change (evalCoeffsRight b' (c :: rest) x).bind
      (fun u => (b' u).map fun v => (a : Equiv.Perm X) v) = some y at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨u, hrest', v, hb'u, rfl⟩
    by_cases huq : u = q
    · subst u
      have hvq' : v = q' := by
        have : b' q = some q' := Equiv.Perm.pEquivInsert_apply_self b q q' hq hq'
        rw [this] at hb'u
        exact Option.some.inj hb'u.symm
      subst v
      rcases evalCoeffsRight_insert_step b q q' hq hq' (c :: rest) x q hq'_tail hrest' with
        hrest | ⟨c', rest', hcr, _, _, hu_eq⟩
      · exact Or.inr ⟨a, c :: rest, rfl, List.cons_ne_nil c rest, hrest, rfl⟩
      · exfalso
        rw [hu_eq] at hb'u
        have hdom : (c' : Equiv.Perm X) q' ∈ Equiv.Perm.pEquivDom b' :=
          Equiv.Perm.mem_pEquivDom_of_eq_some hb'u
        have hc'_mem : c' ∈ c :: rest := by
          rw [hcr]
          exact List.mem_cons_self
        exact hq'_tail c' hc'_mem hdom
    · have hbu : b u = some v := by
        have : b' u = b u := Equiv.Perm.pEquivInsert_apply_of_ne b hq hq' huq
        rw [this] at hb'u
        exact hb'u
      rcases evalCoeffsRight_insert_step b q q' hq hq' (c :: rest) x u hq'_tail hrest' with
        hrest | ⟨c', rest', hcr, _, _, hu_eq⟩
      · left
        simp [evalCoeffsRight, hrest, hbu]
      · exfalso
        rw [hu_eq] at hb'u
        have hdom : (c' : Equiv.Perm X) q' ∈ Equiv.Perm.pEquivDom b' :=
          Equiv.Perm.mem_pEquivDom_of_eq_some hb'u
        have hc'_mem : c' ∈ c :: rest := by
          rw [hcr]
          exact List.mem_cons_self
        exact hq'_tail c' hc'_mem hdom

end PartialEval

end Papers.arxiv_2506_11500
