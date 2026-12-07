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

public import PaperLib.Topology.Algebra.LawsonJointContinuity
public import PaperLib.Topology.Algebra.RoelckeUniformity
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactification.Equivariant
public import PaperLib.Topology.Compactification.Poset
public import PaperLib.Topology.Compactification.Samuel
public import PaperLib.Topology.Hyperspace.ClosedRelations
public import Papers.arxiv_2507_10353.Defs
public import Papers.arxiv_2507_10353.EllisCompactifications
public import Papers.arxiv_2507_10353.TopologicalGroups

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Closed-Relation Hyperspaces and $G^*$-Compactifications of Topological Groups

Formalization of Sections 5.1--5.4 of K. L. Kozlov and A. G. Leiderman, *"On two methods of
constructing compactifications of topological groups"* (`arXiv:2507.10353v2`), under standard
Lean axioms: the hyperspace of closed binary relations $2^{X \times X}$, pushforward maps
$H_\Phi$, the graph embedding $\imath_\Gamma : G \to 2^{X \times X}$, the poset morphism
$\mathfrak{G} : \mathbb{G}(G) \to \mathbb{G}^*(G)$, and Condition `(F)`.

## Main declarations

- `smulProdRight_and_smulProdLeft_properties`, `relSmul_and_relSwap_properties`,
  `compactsProd_monoid_with_involution`, `not_continuousAt_relComp_unitIntervalDiscont`: coordinate
  and hyperspace $G$-actions, swap involution, compact monoid, and Vietoris discontinuity.
- `relProdMap`, `relProdMap_properties`, `relProdMap_relComp_of_injective`,
  `relProdMap_not_mul_counterexample`, `relProdMap_biEquivariant`: pushforward $H_\Phi$,
  submultiplicativity, multiplicativity for injective maps, `Fin 3 → Fin 2` counterexample, and
  bi-equivariance.
- `GraphRelRange`, `graphRelRangeContinuousMulEquiv`, `graphRel_embedding_properties`,
  `hasBasis_comap_graphRel_graphDiagEntourage`: equivariance, topological group isomorphism onto
  $\imath_\Gamma(G)$, Roelcke uniform continuity, and basis $\mathrm{U}_X$.
- `graphEnvelope`, `graphPosetMap`, `graphPosetMap_properties`, `IsGraphUniformSubspace`,
  `graphPosetMap_eq_self_iff_conditionF`, `isGStarCompactification_of_conditionF`: graph
  compactification $\mathfrak{G}(bG)$ and Condition `(F)`.

## Source correspondence & errata

- `versionArchivKozLiedII.tex` (`arXiv:2507.10353v2`), §5.1--§5.4:
  `\label{actionXX}`, and Remark 5.8.
- **Erratum (`\label{mapshyper}`(A), lines 956--970)**: For compact Hausdorff $X, Y$ and continuous
  surjective $\varphi : X \to Y$, $H_\Phi(R) = (\varphi \times \varphi)(R)$ is surjective, perfect,
  commutes with `relSwap`, preserves $\Delta$, and satisfies $H_\Phi(R S) \subseteq H_\Phi(R)
  H_\Phi(S)$ (`relProdMap_properties`), with equality when $\varphi$ is injective
  (`relProdMap_relComp_of_injective`), but is not multiplicative in general (line 969 conflates
  distinct $z_1, z_2 \in X$ with $\varphi(z_1) = \varphi(z_2)$): for $\varphi : \mathrm{Fin}\ 3
  \to \mathrm{Fin}\ 2$ (`0, 1 ↦ 0; 2 ↦ 1`), $R = \{(1, 2)\}$, and $S = \{(2, 0)\}$, $R S =
  \emptyset = H_\Phi(R S)$ while $H_\Phi(R) H_\Phi(S) = \{(1, 1)\}$
  (`relProdMap_not_mul_counterexample`). No downstream result uses multiplicativity of $H_\Phi$.
-/

public section

namespace Papers.arxiv_2507_10353
open Filter Function Set Topology
open scoped Uniformity SetRel
open TopologicalSpace (Compacts HausdorffCompactification CompactificationClass
  RoelckeCompactification MaximalGCompactification roelckeUnit roelckeInv isGTychonoffSpace_self)
universe u v

/-! ### 1. Hyperspace $2^{X \times X}$ as a space of closed binary relations -/
section ClosedBinaryRelations

/-- Coordinate symmetry $(x, y) \mapsto (y, x)$ on $X \times X$ is a self-inverse map. -/
theorem isSelfInverse_prodSwap (X : Type*) : IsSelfInverse (Prod.swap : X × X → X × X) :=
  isSelfInverse_iff.mpr Prod.swap_swap
/-- Conjugating $\theta_\uparrow$ by `Prod.swap` yields $\theta_\rightarrow$ on $X \times X$. -/
@[simp, grind =] theorem invAction_prodSwap_smulProdRight {G X : Type*} [SMul G X] :
    invAction (Prod.swap : X × X → X × X) (Compacts.smulProdRight (G := G) (X := X) (Y := X)) =
      Compacts.smulProdLeft (G := G) (X := X) (Y := X) := by ext g ⟨x, y⟩ <;> simp
/-- Dual identity $(\theta_\rightarrow)^* = \theta_\uparrow$ on $X \times X$. -/
@[simp, grind =] theorem invAction_prodSwap_smulProdLeft {G X : Type*} [SMul G X] :
    invAction (Prod.swap : X × X → X × X) (Compacts.smulProdLeft (G := G) (X := X) (Y := X)) =
      Compacts.smulProdRight (G := G) (X := X) (Y := X) := by ext g ⟨x, y⟩ <;> simp

/-- Both coordinate actions $\theta_\uparrow$ and $\theta_\rightarrow$ are continuous left
$G$-actions on $X \times X$ satisfying $\theta_\rightarrow = (\theta_\uparrow)^*$. -/
theorem smulProdRight_and_smulProdLeft_properties {G X : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    (∀ p : X × X, Compacts.smulProdRight (1 : G) p = p) ∧
      (∀ (g h : G) (p : X × X), Compacts.smulProdRight (g * h) p =
        Compacts.smulProdRight g (Compacts.smulProdRight h p)) ∧
      Continuous (Function.uncurry (Compacts.smulProdRight (G := G) (X := X) (Y := X))) ∧
      (∀ p : X × X, Compacts.smulProdLeft (1 : G) p = p) ∧
      (∀ (g h : G) (p : X × X), Compacts.smulProdLeft (g * h) p =
        Compacts.smulProdLeft g (Compacts.smulProdLeft h p)) ∧
      Continuous (Function.uncurry (Compacts.smulProdLeft (G := G) (X := X) (Y := X))) ∧
      invAction (Prod.swap : X × X → X × X) (Compacts.smulProdRight (G := G) (X := X) (Y := X)) =
        Compacts.smulProdLeft (G := G) (X := X) (Y := X) :=
  ⟨Compacts.one_smulProdRight, Compacts.mul_smulProdRight, Compacts.continuous_smulProdRight,
    Compacts.one_smulProdLeft, Compacts.mul_smulProdLeft, Compacts.continuous_smulProdLeft,
    invAction_prodSwap_smulProdRight⟩

/-- Converse $H_{s_X} = \mathrm{Compacts.relSwap}$ on `Compacts (X × X)` is self-inverse. -/
theorem isSelfInverse_relSwap (X : Type*) [TopologicalSpace X] :
    IsSelfInverse (Compacts.relSwap : Compacts (X × X) → Compacts (X × X)) :=
  isSelfInverse_iff.mpr Compacts.relSwap_relSwap
/-- Conjugating $\theta_\uparrow^H$ by `Compacts.relSwap` yields $\theta_\rightarrow^H$. -/
@[simp, grind =] theorem invAction_relSwap_relSmulRight {G X : Type*} [TopologicalSpace X]
    [SMul G X] [ContinuousConstSMul G X] :
    invAction (Compacts.relSwap : Compacts (X × X) → Compacts (X × X))
      (Compacts.relSmulRight (G := G) (X := X) (Y := X)) =
      Compacts.relSmulLeft (G := G) (X := X) (Y := X) := by
  ext g R : 2; rw [invAction_apply, Compacts.relSwap_relSmulRight_relSwap]
/-- Dual identity $(\theta_\rightarrow^H)^* = \theta_\uparrow^H$ on `Compacts (X × X)`. -/
@[simp, grind =] theorem invAction_relSwap_relSmulLeft {G X : Type*} [TopologicalSpace X]
    [SMul G X] [ContinuousConstSMul G X] :
    invAction (Compacts.relSwap : Compacts (X × X) → Compacts (X × X))
      (Compacts.relSmulLeft (G := G) (X := X) (Y := X)) =
      Compacts.relSmulRight (G := G) (X := X) (Y := X) := by
  ext g R : 2; rw [invAction_apply, Compacts.relSwap_relSmulLeft_relSwap]

/-- For a compact Hausdorff $G$-space $X$, $\theta_\uparrow^H$, $\theta_\rightarrow^H$, and
`Compacts.relSwap` on `Compacts (X × X)` are continuous and $(\theta_\uparrow^H)^* =
\theta_\rightarrow^H$. -/
theorem relSmul_and_relSwap_properties {G X : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] :
    CompactSpace (Compacts (X × X)) ∧ T2Space (Compacts (X × X)) ∧
      IsSelfInverse (Compacts.relSwap : Compacts (X × X) → Compacts (X × X)) ∧
      Continuous (Compacts.relSwap : Compacts (X × X) → Compacts (X × X)) ∧
      (∀ R : Compacts (X × X), Compacts.relSmulRight (1 : G) R = R) ∧
      (∀ (g h : G) (R : Compacts (X × X)), Compacts.relSmulRight (g * h) R =
        Compacts.relSmulRight g (Compacts.relSmulRight h R)) ∧
      Continuous (Function.uncurry (Compacts.relSmulRight (G := G) (X := X) (Y := X))) ∧
      (∀ R : Compacts (X × X), Compacts.relSmulLeft (1 : G) R = R) ∧
      (∀ (g h : G) (R : Compacts (X × X)), Compacts.relSmulLeft (g * h) R =
        Compacts.relSmulLeft g (Compacts.relSmulLeft h R)) ∧
      Continuous (Function.uncurry (Compacts.relSmulLeft (G := G) (X := X) (Y := X))) ∧
      invAction (Compacts.relSwap : Compacts (X × X) → Compacts (X × X))
        (Compacts.relSmulRight (G := G) (X := X) (Y := X)) =
        Compacts.relSmulLeft (G := G) (X := X) (Y := X) :=
  ⟨inferInstance, inferInstance, isSelfInverse_relSwap X, Compacts.continuous_relSwap,
    Compacts.one_relSmulRight, Compacts.mul_relSmulRight, Compacts.continuous_relSmulRight,
    Compacts.one_relSmulLeft, Compacts.mul_relSmulLeft, Compacts.continuous_relSmulLeft,
    invAction_relSwap_relSmulRight⟩

open scoped ClosedRelations in
/-- Converse `Compacts.relSwap` is a semigroup anti-involution on `Compacts (X × X)`. -/
theorem isSemigroupInvolution_relSwap (X : Type*) [TopologicalSpace X] [T2Space X] :
    IsSemigroupInvolution (Compacts.relSwap : Compacts (X × X) → Compacts (X × X)) :=
  isSemigroupInvolution_iff.mpr ⟨isSelfInverse_relSwap X, fun R S ↦ by
    rw [Compacts.mul_eq_relComp, Compacts.mul_eq_relComp, Compacts.relSwap_relComp]⟩

open scoped ClosedRelations in
/-- `Compacts (X × X)` under `relComp` and `relDiag X` is a compact Hausdorff monoid with
continuous involution `Compacts.relSwap`. -/
theorem compactsProd_monoid_with_involution (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : CompactSpace (Compacts (X × X)) ∧ T2Space (Compacts (X × X)) ∧
      (1 : Compacts (X × X)) = Compacts.relDiag X ∧
      (∀ R S : Compacts (X × X), R * S = R.relComp S) ∧
      IsSemigroupInvolution (Compacts.relSwap : Compacts (X × X) → Compacts (X × X)) ∧
      Continuous (Compacts.relSwap : Compacts (X × X) → Compacts (X × X)) :=
  ⟨inferInstance, inferInstance, Compacts.one_eq_relDiag, Compacts.mul_eq_relComp,
    isSemigroupInvolution_relSwap X, Compacts.continuous_relSwap⟩

/-- Closed lower half $[0, 1/2] \subseteq [0, 1]$ as an element of `Compacts unitInterval`. -/
def closedIccZeroHalf : Compacts unitInterval :=
  ⟨{t | (t : ℝ) ≤ 1 / 2}, (isClosed_le continuous_subtype_val continuous_const).isCompact⟩
@[simp, grind =] theorem mem_closedIccZeroHalf_iff {t : unitInterval} :
    t ∈ closedIccZeroHalf ↔ (t : ℝ) ≤ 1 / 2 := by rfl
/-- Closed upper half $[1/2, 1] \subseteq [0, 1]$ as an element of `Compacts unitInterval`. -/
def closedIccHalfOne : Compacts unitInterval :=
  ⟨{t | 1 / 2 ≤ (t : ℝ)}, (isClosed_le continuous_const continuous_subtype_val).isCompact⟩
@[simp, grind =] theorem mem_closedIccHalfOne_iff {t : unitInterval} :
    t ∈ closedIccHalfOne ↔ 1 / 2 ≤ (t : ℝ) := by rfl
/-- The closed relation $R = ([0, 1/2] \times \{0\}) \cup ([1/2, 1] \times \{1\})$ on $[0, 1]$. -/
noncomputable def unitIntervalDiscontR : Compacts (unitInterval × unitInterval) :=
  (closedIccZeroHalf ×ˢ ({0} : Compacts unitInterval)) ⊔
    (closedIccHalfOne ×ˢ ({1} : Compacts unitInterval))
theorem unitIntervalDiscontR_def : unitIntervalDiscontR =
    (closedIccZeroHalf ×ˢ ({0} : Compacts unitInterval)) ⊔
      (closedIccHalfOne ×ˢ ({1} : Compacts unitInterval)) := by rfl
/-- The closed binary relation $S = \{0\} \times [0, 1/2]$ on `unitInterval`. -/
noncomputable def unitIntervalDiscontS : Compacts (unitInterval × unitInterval) :=
  ({0} : Compacts unitInterval) ×ˢ closedIccZeroHalf
theorem unitIntervalDiscontS_def :
    unitIntervalDiscontS = ({0} : Compacts unitInterval) ×ˢ closedIccZeroHalf := by rfl

/-- Explicit computation $R S = \{(0, 0), (0, 1)\}$ for `unitIntervalDiscontR` and
`unitIntervalDiscontS`. -/
theorem coe_relComp_unitIntervalDiscont :
    ((unitIntervalDiscontR.relComp unitIntervalDiscontS :
        Compacts (unitInterval × unitInterval)) : Set (unitInterval × unitInterval)) =
      {(0, 0), (0, 1)} := by
  rw [unitIntervalDiscontR_def, unitIntervalDiscontS_def]; ext ⟨x, y⟩
  simp only [SetLike.mem_coe, Compacts.mem_relComp_iff, mem_insert_iff, mem_singleton_iff,
    Prod.mk.injEq]
  refine ⟨fun ⟨z, hxzS, hzyR⟩ ↦ ?_, ?_⟩
  · have hx0 : x = 0 := (Compacts.mem_singleton _ _).mp
      (Set.mem_prod.mp (by rwa [← SetLike.mem_coe, Compacts.coe_prod] at hxzS)).1
    rw [← SetLike.mem_coe, Compacts.coe_sup] at hzyR
    rcases hzyR with h1 | h2 <;> rw [Compacts.coe_prod] at *
    · exact Or.inl ⟨hx0, (Compacts.mem_singleton _ _).mp h1.2⟩
    · exact Or.inr ⟨hx0, (Compacts.mem_singleton _ _).mp h2.2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by rw [← SetLike.mem_coe, Compacts.coe_prod]; exact
        ⟨(Compacts.mem_singleton _ _).mpr rfl, mem_closedIccZeroHalf_iff.mpr (by norm_num)⟩,
        by rw [← SetLike.mem_coe, Compacts.coe_sup, mem_union]; exact Or.inl (by
          rw [Compacts.coe_prod]; exact ⟨mem_closedIccZeroHalf_iff.mpr (by norm_num),
            (Compacts.mem_singleton _ _).mpr rfl⟩)⟩
    · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_, ?_⟩
      · rw [← SetLike.mem_coe, Compacts.coe_prod]
        exact ⟨(Compacts.mem_singleton _ _).mpr rfl,
          mem_closedIccZeroHalf_iff.mpr (le_refl (1 / 2 : ℝ))⟩
      · rw [← SetLike.mem_coe, Compacts.coe_sup, mem_union]
        exact Or.inr (by rw [Compacts.coe_prod]; exact
          ⟨mem_closedIccHalfOne_iff.mpr (le_refl (1 / 2 : ℝ)),
            (Compacts.mem_singleton _ _).mpr rfl⟩)

/-- Left-multiplication $S' \mapsto R S'$ is discontinuous at $S$ in the Vietoris topology on
$[0, 1]$, and symmetrically right-multiplication by $R^*$ is discontinuous at $S^*$. -/
theorem not_continuousAt_relComp_unitIntervalDiscont :
    ¬ ContinuousAt (fun S' ↦ unitIntervalDiscontR.relComp S') unitIntervalDiscontS ∧
      ¬ ContinuousAt (fun R' ↦ R'.relComp (Compacts.relSwap unitIntervalDiscontR))
        (Compacts.relSwap unitIntervalDiscontS) := by
  have hleft : ¬ ContinuousAt (fun S' ↦ unitIntervalDiscontR.relComp S') unitIntervalDiscontS := by
    intro hcont
    let V₂ : Set (unitInterval × unitInterval) :=
      Set.univ ×ˢ {y : unitInterval | (1 / 2 : ℝ) < (y : ℝ)}
    let W : Set (Compacts (unitInterval × unitInterval)) :=
      {K | ((K : Set (unitInterval × unitInterval)) ∩ V₂).Nonempty}
    have hW_open : IsOpen W := Compacts.isOpen_inter_nonempty_of_isOpen
      (isOpen_univ.prod (isOpen_lt continuous_const continuous_subtype_val))
    have hRS_W : unitIntervalDiscontR.relComp unitIntervalDiscontS ∈ W :=
      ⟨(0, 1), by rw [coe_relComp_unitIntervalDiscont]; exact Or.inr rfl,
        trivial, by change (1 / 2 : ℝ) < 1; norm_num⟩
    rcases (nhds_basis_uniformity (Metric.uniformity_basis_dist.uniformity_compacts)).mem_iff.mp
      (hcont (hW_open.mem_nhds hRS_W)) with ⟨ε, hε, hball⟩
    let a : ℝ := max 0 (1 / 2 - ε / 2)
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
    have ha_lt : a < 1 / 2 := max_lt (by norm_num) (by linarith)
    let Sa : Compacts (unitInterval × unitInterval) := ({0} : Compacts unitInterval) ×ˢ
      ⟨{t | (t : ℝ) ≤ a}, (isClosed_le continuous_subtype_val continuous_const).isCompact⟩
    have hSa_ball : Sa ∈ SetRel.ball
        (Prod.map (SetLike.coe : Compacts (unitInterval × unitInterval) → _) SetLike.coe ⁻¹'
          hausdorffEntourage {p | dist p.1 p.2 < ε}) unitIntervalDiscontS := by
      rw [SetRel.mem_ball, Set.mem_preimage, Prod.map_apply, mem_hausdorffEntourage]
      refine ⟨fun ⟨x, t⟩ hxt ↦ ⟨(x, t), ?_, by simpa using hε⟩, fun ⟨x, t⟩ hxt ↦ ?_⟩
      · rw [Compacts.coe_prod] at hxt; rw [unitIntervalDiscontS_def, Compacts.coe_prod]
        exact ⟨hxt.1, mem_closedIccZeroHalf_iff.mpr (hxt.2.trans ha_lt.le)⟩
      · rw [unitIntervalDiscontS_def, Compacts.coe_prod] at hxt
        have ht_half : (t : ℝ) ≤ 1 / 2 := mem_closedIccZeroHalf_iff.mp hxt.2
        refine ⟨(x, min t ⟨a, ha_mem⟩), by rw [Compacts.coe_prod]; exact
          ⟨hxt.1, min_le_right (t : ℝ) a⟩, ?_⟩
        change dist (x, min t ⟨a, ha_mem⟩) (x, t) < ε
        rw [dist_comm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq,
          Real.dist_eq]
        by_cases hle : (t : ℝ) ≤ a
        · rw [show ((min t ⟨a, ha_mem⟩ : unitInterval) : ℝ) = t from min_eq_left hle,
            sub_self, abs_zero]; exact hε
        · push Not at hle; have hsub : 1 / 2 - ε / 2 ≤ a := le_max_right _ _
          rw [show ((min t ⟨a, ha_mem⟩ : unitInterval) : ℝ) = a from min_eq_right hle.le,
            abs_of_pos (sub_pos.mpr hle)]; linarith
    rcases hball hSa_ball with ⟨⟨x, y⟩, hxy, ⟨-, hy_gt⟩⟩
    change (1 / 2 : ℝ) < (y : ℝ) at hy_gt
    rcases Compacts.mem_relComp_iff.mp hxy with ⟨z, hxzS, hzyR⟩
    have hz_lt : (z : ℝ) < 1 / 2 := lt_of_le_of_lt
      (by rw [← SetLike.mem_coe, Compacts.coe_prod] at hxzS; exact hxzS.2) ha_lt
    rw [unitIntervalDiscontR_def, ← SetLike.mem_coe, Compacts.coe_sup] at hzyR
    rcases hzyR with h1 | h2 <;> rw [Compacts.coe_prod] at *
    · have hy0 : y = 0 := (Compacts.mem_singleton _ _).mp h1.2; subst hy0; norm_num at hy_gt
    · linarith [mem_closedIccHalfOne_iff.mp h2.1]
  refine ⟨hleft, fun hright ↦ hleft ?_⟩
  convert Compacts.continuous_relSwap.continuousAt.comp
    (hright.comp Compacts.continuous_relSwap.continuousAt) using 1
  ext S'; rw [Function.comp_apply, Function.comp_apply, ← Compacts.relSwap_relComp,
    Compacts.relSwap_relSwap]

end ClosedBinaryRelations

/-! ### 2. Maps of hyperspaces $2^{X \times X}$ and submultiplicativity -/
section HyperspaceRelationMaps

/-- Induced hyperspace map $H_\Phi = \mathrm{Compacts.map}(\varphi \times \varphi)$. -/
def relProdMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : X → Y)
    (hφ : Continuous φ) (R : Compacts (X × X)) : Compacts (Y × Y) :=
  R.map (Prod.map φ φ) (hφ.prodMap hφ)
theorem relProdMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : X → Y)
    (hφ : Continuous φ) : relProdMap φ hφ = Compacts.map (Prod.map φ φ) (hφ.prodMap hφ) := by rfl
@[simp, grind =] theorem coe_relProdMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X → Y) (hφ : Continuous φ) (R : Compacts (X × X)) :
    ((relProdMap φ hφ R : Compacts (Y × Y)) : Set (Y × Y)) =
      Prod.map φ φ '' (R : Set (X × X)) := by rfl
@[simp, grind =] theorem mem_relProdMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → Y} {hφ : Continuous φ} {R : Compacts (X × X)} {q : Y × Y} :
    q ∈ relProdMap φ hφ R ↔ ∃ p ∈ R, Prod.map φ φ p = q := by
  rw [← SetLike.mem_coe, coe_relProdMap, Set.mem_image]; rfl
/-- Continuity of `relProdMap φ hφ` in the Vietoris topology. -/
@[continuity] theorem continuous_relProdMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → Y} (hφ : Continuous φ) : Continuous (relProdMap φ hφ) := (hφ.prodMap hφ).compacts_map

/-- Surjectivity, properness, involution compatibility, identity preservation, and
submultiplicativity of $H_\Phi$ for a continuous surjection $\varphi : X \to Y$. -/
theorem relProdMap_properties {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {φ : X → Y} (hφ : Continuous φ)
    (hsurj : Surjective φ) :
    Surjective (relProdMap φ hφ) ∧ IsProperMap (relProdMap φ hφ) ∧
      CommutesWithSelfInverse (Compacts.relSwap : Compacts (X × X) → Compacts (X × X))
        (Compacts.relSwap : Compacts (Y × Y) → Compacts (Y × Y)) (relProdMap φ hφ) ∧
      relProdMap φ hφ (Compacts.relDiag X) = Compacts.relDiag Y ∧
      ∀ R S : Compacts (X × X),
        relProdMap φ hφ (R.relComp S) ≤ (relProdMap φ hφ R).relComp (relProdMap φ hφ S) :=
  ⟨Compacts.surjective_map_prodMap_of_surjective hφ hsurj,
    Compacts.isProperMap_map_prodMap_of_compact hφ,
    commutesWithSelfInverse_iff.mpr (Compacts.map_prodMap_relSwap hφ),
    Compacts.map_prodMap_relDiag_of_surjective hφ hsurj, Compacts.map_prodMap_relComp_le hφ⟩

/-- When $\varphi : X \to Y$ is also injective, $H_\Phi(R S) = H_\Phi(R) H_\Phi(S)$. -/
theorem relProdMap_relComp_of_injective {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {φ : X → Y} (hφ : Continuous φ) (hinj : Injective φ)
    (R S : Compacts (X × X)) :
    relProdMap φ hφ (R.relComp S) = (relProdMap φ hφ R).relComp (relProdMap φ hφ S) :=
  Compacts.map_prodMap_relComp_of_injective hφ hinj R S

/-- Continuous surjection `Fin 3 → Fin 2` (`0, 1 ↦ 0; 2 ↦ 1`) witnessing non-multiplicativity. -/
def relProdMapCounterexamplePhi (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0
theorem relProdMapCounterexamplePhi_def :
    relProdMapCounterexamplePhi = fun i : Fin 3 ↦ if i = 2 then (1 : Fin 2) else 0 := by rfl
@[simp, grind =] theorem relProdMapCounterexamplePhi_apply (i : Fin 3) :
    relProdMapCounterexamplePhi i = if i = 2 then 1 else 0 := by rfl

/-- Counterexample on compact Hausdorff spaces `Fin 3` and `Fin 2`: for $R = \{(1, 2)\}$ and
$S = \{(2, 0)\}$, $R S = \emptyset = H_\Phi(R S)$ while $H_\Phi(R) H_\Phi(S) = \{(1, 1)\}$. -/
theorem relProdMap_not_mul_counterexample :
    let H := relProdMap relProdMapCounterexamplePhi continuous_of_discreteTopology
    let R : Compacts (Fin 3 × Fin 3) := {(1, 2)}; let S : Compacts (Fin 3 × Fin 3) := {(2, 0)}
    CompactSpace (Fin 3) ∧ T2Space (Fin 3) ∧ CompactSpace (Fin 2) ∧ T2Space (Fin 2) ∧
      Continuous relProdMapCounterexamplePhi ∧ Surjective relProdMapCounterexamplePhi ∧
      R.relComp S = ⊥ ∧ H (R.relComp S) = ⊥ ∧ (H R).relComp (H S) = {(1, 1)} ∧
      H (R.relComp S) ≠ (H R).relComp (H S) := by
  intro H R S
  have hsurj : Surjective relProdMapCounterexamplePhi := fun j ↦ by
    fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]
  have hRS : R.relComp S = ⊥ := SetLike.ext fun ⟨a, b⟩ ↦ by
    simp only [R, S, Compacts.mem_relComp_iff, Compacts.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨_, ⟨_, hz0⟩, hz1, _⟩ ↦ absurd (hz0.symm.trans hz1) (by decide),
      fun h ↦ False.elim (Set.notMem_empty (a, b) h)⟩
  have hmap_bot : H ⊥ = ⊥ := SetLike.coe_injective (by simp [H])
  have hRHS : (H R).relComp (H S) = ({(1, 1)} : Compacts (Fin 2 × Fin 2)) := by
    dsimp only [H, R, S]; rw [relProdMap_def, Compacts.map_singleton, Compacts.map_singleton]
    change (({(0, 1)} : Compacts (Fin 2 × Fin 2)).relComp {(1, 0)}) = {(1, 1)}
    refine SetLike.ext fun ⟨u, v⟩ ↦ ?_
    simp only [Compacts.mem_relComp_iff, Compacts.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨_, ⟨hu, _⟩, _, hv⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨0, ⟨hu, rfl⟩, rfl, hv⟩⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    continuous_of_discreteTopology, hsurj, hRS, by rw [hRS, hmap_bot], hRHS, fun hEq ↦ ?_⟩
  rw [hRS, hmap_bot, hRHS] at hEq
  have hmem : ((1 : Fin 2), (1 : Fin 2)) ∈ ({(1, 1)} : Compacts (Fin 2 × Fin 2)) :=
    (Compacts.mem_singleton _ _).mpr rfl
  rw [← hEq] at hmem; exact Set.notMem_empty _ hmem

/-- Two-sided $G$-equivariance of $H_\Phi$ for a continuous surjective $G$-map $\varphi : X \to Y$.
-/
theorem relProdMap_biEquivariant {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {φ : X → Y} (hφ : Continuous φ)
    (heq : ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    (∀ (g : G) (R : Compacts (X × X)),
      relProdMap φ hφ (Compacts.relSmulRight g R) = Compacts.relSmulRight g (relProdMap φ hφ R)) ∧
      ∀ (g : G) (R : Compacts (X × X)),
        relProdMap φ hφ (Compacts.relSmulLeft g R) = Compacts.relSmulLeft g (relProdMap φ hφ R) :=
  ⟨Compacts.map_prodMap_relSmulRight hφ heq, Compacts.map_prodMap_relSmulLeft hφ heq⟩
end HyperspaceRelationMaps

/-! ### 3. Embedding of a group in the hyperspace $2^{X \times X}$ -/
section GroupGraphEmbedding

/-- Equivariance of `Compacts.graphRel` from `leftAction G` to `Compacts.relSmulRight`. -/
theorem graphRel_leftAction_equivariant {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Monoid G] [MulAction G X] [ContinuousConstSMul G X] (h g : G) :
    Compacts.graphRel (X := X) (leftAction G h g) =
      Compacts.relSmulRight h (Compacts.graphRel (X := X) g) := by
  rw [leftAction_apply, Compacts.relSmulRight_graphRel]
/-- `Compacts.graphRel` commutes with group inversion on $G$ and `Compacts.relSwap`. -/
theorem commutesWithSelfInverse_graphRel {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X] :
    CommutesWithSelfInverse (Inv.inv : G → G)
      (Compacts.relSwap : Compacts (X × X) → Compacts (X × X))
      (Compacts.graphRel (G := G) (X := X)) :=
  commutesWithSelfInverse_iff.mpr Compacts.graphRel_inv
/-- Equivariance of `Compacts.graphRel` from `rightInvAction G` to `Compacts.relSmulLeft`. -/
theorem graphRel_rightInvAction_equivariant {G X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X] (h g : G) :
    Compacts.graphRel (X := X) (rightInvAction G h g) =
      Compacts.relSmulLeft h (Compacts.graphRel (X := X) g) := by
  rw [rightInvAction_apply, Compacts.relSmulLeft_graphRel]

/-- Image $\imath_\Gamma(G) \subseteq \mathrm{Compacts}(X \times X)$ of `Compacts.graphRel`. -/
abbrev GraphRelRange (G X : Type*) [TopologicalSpace X] [CompactSpace X] [SMul G X]
    [ContinuousConstSMul G X] : Type _ := Set.range (Compacts.graphRel (G := G) (X := X))
namespace GraphRelRange
section Instances
variable {G X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [Group G] [MulAction G X] [ContinuousConstSMul G X]
/-- Group structure on `GraphRelRange G X` induced by `relComp`, `relDiag X`, and `relSwap`. -/
noncomputable instance instGroup : Group (GraphRelRange G X) where
  mul R S := ⟨R.1.relComp S.1, by rcases R.2 with ⟨h, hh⟩; rcases S.2 with ⟨g, hg⟩; exact
    ⟨h * g, by rw [← hh, ← hg, ← Compacts.graphRel_mul]⟩⟩
  one := ⟨Compacts.relDiag X, ⟨1, Compacts.graphRel_one⟩⟩
  inv R := ⟨Compacts.relSwap R.1, by rcases R.2 with ⟨g, hg⟩; exact
    ⟨g⁻¹, by rw [← hg, ← Compacts.graphRel_inv]⟩⟩
  mul_assoc a b c := Subtype.ext (Compacts.relComp_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Compacts.relDiag_relComp a.1)
  mul_one a := Subtype.ext (Compacts.relComp_relDiag a.1)
  inv_mul_cancel a := Subtype.ext <| by
    change (Compacts.relSwap a.1).relComp a.1 = Compacts.relDiag X; rcases a.2 with ⟨g, hga⟩
    rw [← hga, ← Compacts.graphRel_inv, ← Compacts.graphRel_mul, inv_mul_cancel,
      Compacts.graphRel_one]
theorem coe_mul (R S : GraphRelRange G X) :
    ((R * S : GraphRelRange G X) : Compacts (X × X)) = R.1.relComp S.1 := by rfl
theorem coe_one : ((1 : GraphRelRange G X) : Compacts (X × X)) = Compacts.relDiag X := by rfl
theorem coe_inv (R : GraphRelRange G X) :
    ((R⁻¹ : GraphRelRange G X) : Compacts (X × X)) = Compacts.relSwap R.1 := by rfl
end Instances
end GraphRelRange

/-- Multiplicative group isomorphism $G \simeq_* \imath_\Gamma(G)$ onto `GraphRelRange G X`. -/
noncomputable def graphRelRangeMulEquiv (G X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Group G] [MulAction G X] [ContinuousConstSMul G X] [FaithfulSMul G X] :
    G ≃* GraphRelRange G X :=
  MulEquiv.ofBijective
    ({ toFun := fun g : G ↦ (⟨Compacts.graphRel g, ⟨g, rfl⟩⟩ : GraphRelRange G X)
       map_one' := Subtype.ext Compacts.graphRel_one
       map_mul' := fun h g ↦ Subtype.ext (Compacts.graphRel_mul h g) } : G →* GraphRelRange G X)
    ⟨fun _ _ h ↦ Compacts.graphRel_injective (congrArg Subtype.val h),
      fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
@[simp, grind =] theorem coe_graphRelRangeMulEquiv_apply {G X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [FaithfulSMul G X] (g : G) :
    ((graphRelRangeMulEquiv G X g : GraphRelRange G X) : Compacts (X × X)) =
      Compacts.graphRel g := by rfl

/-- Topological embedding of $(G, \tau_{co})$ into `Compacts (X × X)` along `Compacts.graphRel`. -/
theorem isEmbedding_graphRel_of_actionCompactOpenTopology {G X : Type*} [Group G]
    [tG : TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X] [FaithfulSMul G X]
    (htop : tG = actionCompactOpenTopology (· • · : G → X → X) continuous_const_smul) :
    Topology.IsEmbedding (Compacts.graphRel (G := G) (X := X)) := by
  rw [actionCompactOpenTopology_def, show (fun g : G ↦ (⟨(g • ·), continuous_const_smul g⟩ :
      C(X, X))) = Compacts.actionToContinuousMap (G := G) X from
    funext fun g ↦ (Compacts.actionToContinuousMap_def X g).symm] at htop
  exact Compacts.isEmbedding_graphRel_of_eq_induced_compactOpen htop

/-- Topological group isomorphism between $(G, \tau_{co})$ and `GraphRelRange G X`. -/
noncomputable def graphRelRangeContinuousMulEquiv {G X : Type*} [Group G]
    [tG : TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X] [FaithfulSMul G X]
    (htop : tG = actionCompactOpenTopology (· • · : G → X → X) continuous_const_smul) :
    G ≃ₜ* GraphRelRange G X :=
  let hemb := isEmbedding_graphRel_of_actionCompactOpenTopology htop
  let e := graphRelRangeMulEquiv G X
  { e with
    continuous_toFun := by
      change Continuous (e : G → GraphRelRange G X)
      rw [show (e : G → GraphRelRange G X) = fun g ↦ ⟨Compacts.graphRel g, ⟨g, rfl⟩⟩ from
        funext fun g ↦ Subtype.ext (coe_graphRelRangeMulEquiv_apply g)]
      exact hemb.continuous.subtype_mk fun g ↦ ⟨g, rfl⟩
    continuous_invFun := by
      change Continuous (e.symm : GraphRelRange G X → G)
      rw [hemb.isInducing.continuous_iff, show Compacts.graphRel (G := G) (X := X) ∘ e.symm =
          Subtype.val from funext fun y ↦ by
        change Compacts.graphRel (e.symm y) = y.1
        rw [← coe_graphRelRangeMulEquiv_apply (e.symm y), e.apply_symm_apply]]
      exact continuous_subtype_val }
@[simp, grind =] theorem coe_graphRelRangeContinuousMulEquiv_apply {G X : Type*} [Group G]
    [tG : TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X] [FaithfulSMul G X]
    (htop : tG = actionCompactOpenTopology (· • · : G → X → X) continuous_const_smul) (g : G) :
    ((graphRelRangeContinuousMulEquiv htop g : GraphRelRange G X) : Compacts (X × X)) =
      Compacts.graphRel g := coe_graphRelRangeMulEquiv_apply g

/-- Equivariance, involution compatibility, topological group embedding onto $\imath_\Gamma(G)$,
and Roelcke uniform continuity of $\imath_\Gamma : G \to \mathrm{Compacts}(X \times X)$. -/
theorem graphRel_embedding_properties {G X : Type*} [Group G] [tG : TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X]
    (htop : tG = actionCompactOpenTopology (· • · : G → X → X) continuous_const_smul) :
    (∀ h g : G, Compacts.graphRel (X := X) (leftAction G h g) =
      Compacts.relSmulRight h (Compacts.graphRel (X := X) g)) ∧
      CommutesWithSelfInverse (Inv.inv : G → G)
        (Compacts.relSwap : Compacts (X × X) → Compacts (X × X))
        (Compacts.graphRel (G := G) (X := X)) ∧
      Topology.IsEmbedding (Compacts.graphRel (G := G) (X := X)) ∧
      IsTopologicalGroup (GraphRelRange G X) ∧
      @UniformContinuous G (Compacts (X × X))
        (IsTopologicalGroup.roelckeUniformSpace G) uniformSpaceOfCompactR1
        (Compacts.graphRel (G := G) (X := X)) := by
  let e := graphRelRangeContinuousMulEquiv htop
  refine ⟨graphRel_leftAction_equivariant, commutesWithSelfInverse_graphRel,
    isEmbedding_graphRel_of_actionCompactOpenTopology htop,
    { continuous_mul := ?_, continuous_inv := ?_ },
    Compacts.uniformContinuous_graphRel_roelcke_of_compactT2⟩
  · convert e.continuous.comp
      ((e.continuous_symm.comp continuous_fst).mul (e.continuous_symm.comp continuous_snd)) using 1
    funext ⟨a, b⟩; exact ((e.map_mul (e.symm a) (e.symm b)).trans
      (congrArg₂ (· * ·) (e.apply_symm_apply a) (e.apply_symm_apply b))).symm
  · convert e.continuous.comp (continuous_inv.comp e.continuous_symm) using 1
    funext a; exact ((e.map_inv (e.symm a)).trans (congrArg Inv.inv (e.apply_symm_apply a))).symm

/-- Entourage $\mathrm{U}_X(u)$ of the diagonal in $G \times G$ defined via `SetRel.ball u`. -/
def graphDiagEntourage {G : Type*} (X : Type*) [SMul G X] (u : SetRel X X) : SetRel G G :=
  {hg : G × G |
    (∀ y : X, ∃ x : X, y ∈ SetRel.ball u x ∧ hg.1 • y ∈ SetRel.ball u (hg.2 • x)) ∧
      (∀ x : X, ∃ y : X, x ∈ SetRel.ball u y ∧ hg.2 • x ∈ SetRel.ball u (hg.1 • y))}
theorem graphDiagEntourage_def {G : Type*} (X : Type*) [SMul G X] (u : SetRel X X) :
    graphDiagEntourage (G := G) X u = {hg : G × G |
      (∀ y : X, ∃ x : X, y ∈ SetRel.ball u x ∧ hg.1 • y ∈ SetRel.ball u (hg.2 • x)) ∧
        (∀ x : X, ∃ y : X, x ∈ SetRel.ball u y ∧ hg.2 • x ∈ SetRel.ball u (hg.1 • y))} := by rfl
@[simp, grind =] theorem mem_graphDiagEntourage_iff {G X : Type*} [SMul G X] {u : SetRel X X}
    {hg : G × G} : hg ∈ graphDiagEntourage X u ↔
      (∀ y : X, ∃ x : X, y ∈ SetRel.ball u x ∧ hg.1 • y ∈ SetRel.ball u (hg.2 • x)) ∧
        (∀ x : X, ∃ y : X, x ∈ SetRel.ball u y ∧ hg.2 • x ∈ SetRel.ball u (hg.1 • y)) := by rfl

/-- `graphDiagEntourage X u` ($u \in \mathcal{U}_X$) forms a basis of the subspace uniformity on
$G$ pulled back from `Compacts (X × X)` along `Compacts.graphRel`. -/
theorem hasBasis_comap_graphRel_graphDiagEntourage {G X : Type*} [UniformSpace X] [CompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] :
    (𝓤[UniformSpace.comap (Compacts.graphRel (G := G) (X := X)) inferInstance]).HasBasis
      (fun u : SetRel X X ↦ u ∈ 𝓤 X) (graphDiagEntourage X) := by
  refine ⟨fun E ↦ (Compacts.hasBasis_comap_graphRel_uniformity (G := G) (X := X)).mem_iff.trans
    ⟨?_, ?_⟩⟩ <;> rintro ⟨u, hu, hsub⟩ <;>
    refine ⟨u ∩ SetRel.inv u, inter_mem hu (symm_le_uniformity hu), fun ⟨h, g⟩ hmem ↦ hsub ?_⟩
  · rcases mem_graphDiagEntourage_iff.mp hmem with ⟨h1, h2⟩
    refine Compacts.mem_graphEntourage_iff.mpr
      ⟨fun x ↦ let ⟨x', hx', hhx⟩ := h1 x
        ⟨x', (SetRel.mem_ball.mp hx').1, (SetRel.mem_ball.mp hhx).1⟩,
       fun y ↦ let ⟨y', hy', hgy⟩ := h2 y
        ⟨y', SetRel.mem_inv.mp (SetRel.mem_ball.mp hy').2,
          SetRel.mem_inv.mp (SetRel.mem_ball.mp hgy).2⟩⟩
  · rcases Compacts.mem_graphEntourage_iff.mp hmem with ⟨h1, h2⟩
    refine mem_graphDiagEntourage_iff.mpr
      ⟨fun y ↦ let ⟨x, hxy, hhx⟩ := h1 y
        ⟨x, SetRel.mem_ball.mpr hxy.1, SetRel.mem_ball.mpr hhx.1⟩,
       fun x ↦ let ⟨y, hyx, hgy⟩ := h2 x
        ⟨y, SetRel.mem_ball.mpr (SetRel.mem_inv.mp hyx.2),
          SetRel.mem_ball.mpr (SetRel.mem_inv.mp hgy.2)⟩⟩
end GroupGraphEmbedding

/-! ### 4. $G^*$-compactifications as subsets of $2^{bG \times bG}$ and Condition (F) -/
section GraphCompactifications

private lemma le_iff_uniformContinuous_comap_emb {X : Type u} [tX : TopologicalSpace X]
    {C₁ C₂ : HausdorffCompactification X} : C₂ ≤ C₁ ↔ @UniformContinuous X C₂
      (UniformSpace.comap C₁.emb uniformSpaceOfCompactR1) uniformSpaceOfCompactR1 C₂.emb := by
  let u₁ : UniformSpace C₁ := uniformSpaceOfCompactR1
  let u₂ : UniformSpace C₂ := uniformSpaceOfCompactR1
  let uX₀ : UniformSpace X := UniformSpace.comap C₁.emb u₁
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hf ↦ ?_⟩
  · rw [← (φ.comp_emb : (φ : C₁ → C₂) ∘ C₁.emb = C₂.emb)]
    exact @UniformContinuous.comp X C₁ C₂ uX₀ u₁ u₂ _ _
      (@CompactSpace.uniformContinuous_of_continuous C₁ C₂ u₁ u₂ C₁.compactSpace _ φ.continuous)
      (@uniformContinuous_comap X C₁ C₁.emb u₁)
  · let uX := uX₀.replaceTopology C₁.isDenseEmbedding_emb.isInducing.eq_induced
    have he_ui : @IsUniformInducing X C₁ uX u₁ C₁.emb := ⟨rfl⟩
    have hdi_u : @IsDenseInducing X C₁ tX u₁.toTopologicalSpace C₁.emb :=
      @IsUniformInducing.isDenseInducing X C₁ uX u₁ C₁.emb he_ui C₁.denseRange_emb
    exact ⟨⟨⟨hdi_u.extend C₂.emb, (@uniformContinuous_uniformly_extend C₁ X C₂ u₁ uX u₂ C₁.emb
      he_ui C₁.denseRange_emb C₂.emb hf inferInstance).continuous⟩,
      hdi_u.extend_eq C₂.continuous_emb⟩⟩

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Graph map $\imath^C_\Gamma : G \to \mathrm{Compacts}(C \times C)$ associated with `(C, hC)`. -/
@[expose] noncomputable def IsGCompactification.graphRel {C : HausdorffCompactification G}
    (hC : IsGCompactification C) (g : G) : Compacts (C × C) :=
  @Compacts.graphRel G C _ C.compactSpace hC.mulAction.toSMul hC.continuousConstSMul g
theorem IsGCompactification.graphRel_def {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : hC.graphRel =
      @Compacts.graphRel G C _ C.compactSpace hC.mulAction.toSMul hC.continuousConstSMul := by rfl
@[simp, grind =] theorem IsGCompactification.mem_graphRel_iff {C : HausdorffCompactification G}
    (hC : IsGCompactification C) {g : G} {p : C × C} :
    p ∈ hC.graphRel g ↔ p.2 = hC.action g p.1 := by
  let _ : MulAction G C := hC.mulAction; let _ : ContinuousConstSMul G C := hC.continuousConstSMul
  exact Compacts.mem_graphRel_iff

/-- On any $G$-compactification `C` of $G$, `hC.graphRel` is a topological embedding. -/
theorem IsGCompactification.isEmbedding_graphRel {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : Topology.IsEmbedding hC.graphRel := by
  let _ : MulAction G C := hC.mulAction; let _ : ContinuousSMul G C := hC.continuousSMul
  let _ : FaithfulSMul G C := hC.faithfulSMul
  refine ⟨⟨le_antisymm Compacts.continuous_graphRel.le_induced fun V hV ↦ ?_⟩,
    Compacts.graphRel_injective⟩
  rcases isOpen_induced_iff.mp (C.isDenseEmbedding_emb.isInducing.eq_induced ▸ hV) with ⟨U, hU, rfl⟩
  refine ⟨Compacts.vietorisBasicOpen (({C.emb 1}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ U)) Fin.elim0,
    Compacts.isOpen_vietorisBasicOpen
      ((isClosed_singleton.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hU))
      fun i ↦ i.elim0, ?_⟩
  ext g; simp only [mem_preimage, Compacts.mem_vietorisBasicOpen_iff]
  refine ⟨fun ⟨hsub, _⟩ ↦ ?_, fun hgU ↦ ⟨fun ⟨x, y⟩ hxy ↦ ?_, fun i ↦ i.elim0⟩⟩
  · have hmem : (C.emb 1, C.emb g) ∈ (hC.graphRel g : Set (C × C)) := by
      rw [SetLike.mem_coe, hC.mem_graphRel_iff, hC.action_apply_emb_one]
    exact (hsub hmem).elim (fun ⟨hne, _⟩ ↦ False.elim (hne rfl)) And.right
  · rw [SetLike.mem_coe, hC.mem_graphRel_iff] at hxy; by_cases hx : x = C.emb 1
    · exact Or.inr ⟨trivial, by dsimp only at hxy; rw [hxy, hx, hC.action_apply_emb_one]; exact hgU⟩
    · exact Or.inl ⟨hx, trivial⟩

/-- Closed subset $\mathrm{cl}(\imath^C_\Gamma(G)) \subseteq \mathrm{Compacts}(C \times C)$. -/
@[expose] noncomputable def IsGCompactification.graphEnvelopeSet {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : Set (Compacts (C × C)) := closure (Set.range hC.graphRel)
theorem IsGCompactification.graphEnvelopeSet_def {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : hC.graphEnvelopeSet = closure (Set.range hC.graphRel) := by rfl
/-- Carrier subtype of `hC.graphEnvelopeSet`. -/
abbrev IsGCompactification.GraphCarrier {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : Type u := hC.graphEnvelopeSet
instance IsGCompactification.instCompactSpaceGraphCarrier {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : CompactSpace hC.GraphCarrier :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- `hC.graphEnvelopeSet` is invariant under `relSmulRight`, `relSwap`, and `relSmulLeft`. -/
theorem IsGCompactification.graphEnvelopeSet_invariance {C : HausdorffCompactification G}
    (hC : IsGCompactification C) :
    (∀ (g : G), ∀ R ∈ hC.graphEnvelopeSet,
      @Compacts.relSmulRight G C C _ _ hC.mulAction.toSMul hC.continuousConstSMul g R ∈
        hC.graphEnvelopeSet) ∧
      (∀ R ∈ hC.graphEnvelopeSet, Compacts.relSwap R ∈ hC.graphEnvelopeSet) ∧
      ∀ (g : G), ∀ R ∈ hC.graphEnvelopeSet,
        @Compacts.relSmulLeft G C C _ _ hC.mulAction.toSMul hC.continuousConstSMul g R ∈
          hC.graphEnvelopeSet := by
  let _ : MulAction G C := hC.mulAction; let _ : ContinuousSMul G C := hC.continuousSMul
  have h1 : ∀ (g : G), ∀ R ∈ hC.graphEnvelopeSet, Compacts.relSmulRight g R ∈ hC.graphEnvelopeSet :=
    fun g R hR ↦ closure_minimal
      (by rintro _ ⟨k, rfl⟩
          exact subset_closure ⟨g * k, (Compacts.relSmulRight_graphRel g k).symm⟩)
      (isClosed_closure.preimage
        (Compacts.continuous_relSmulRight.comp (continuous_const.prodMk continuous_id))) hR
  have h2 : ∀ R ∈ hC.graphEnvelopeSet, Compacts.relSwap R ∈ hC.graphEnvelopeSet := fun R hR ↦
    closure_minimal (by rintro _ ⟨k, rfl⟩; exact subset_closure ⟨k⁻¹, Compacts.graphRel_inv k⟩)
      (isClosed_closure.preimage Compacts.continuous_relSwap) hR
  exact ⟨h1, h2, fun g R hR ↦ Compacts.relSwap_relSmulRight_relSwap g R ▸ h2 _ (h1 g _ (h2 R hR))⟩

/-- Bundled graph compactification $\mathfrak{G}(C) = \mathrm{cl}(\imath^C_\Gamma(G))$. -/
@[expose] noncomputable def graphEnvelope (C : HausdorffCompactification G)
    (hC : IsGCompactification C) : HausdorffCompactification G :=
  let embS : G → hC.GraphCarrier := fun g ↦ ⟨hC.graphRel g, subset_closure ⟨g, rfl⟩⟩
  { carrier := hC.GraphCarrier, emb := embS,
    isDenseEmbedding_emb :=
      { toIsInducing := Topology.IsInducing.of_comp
          (hC.isEmbedding_graphRel.continuous.subtype_mk _) continuous_subtype_val
          hC.isEmbedding_graphRel.isInducing
        injective := fun _ _ h ↦ hC.isEmbedding_graphRel.injective (congrArg Subtype.val h)
        dense := fun ⟨R, hR⟩ ↦ by
          rw [closure_subtype, show Subtype.val '' Set.range embS = Set.range hC.graphRel by
            ext; simp [embS]]; exact hR } }
theorem graphEnvelope_carrier (C : HausdorffCompactification G) (hC : IsGCompactification C) :
    (graphEnvelope C hC).carrier = hC.GraphCarrier := by rfl
/-- `graphEnvelope C hC` is a $G^*$-compactification of $G$. -/
theorem isGStarCompactification_graphEnvelope (C : HausdorffCompactification G)
    (hC : IsGCompactification C) : IsGStarCompactification (graphEnvelope C hC) := by
  let _ : MulAction G C := hC.mulAction; let _ : ContinuousSMul G C := hC.continuousSMul
  obtain ⟨hinvR, hinvS, -⟩ := hC.graphEnvelopeSet_invariance
  have hG : IsGCompactification (graphEnvelope C hC) := IsGCompactification.of_continuous_ext
    (θ := fun g R ↦ (⟨Compacts.relSmulRight g R.1, hinvR g R.1 R.2⟩ : hC.GraphCarrier))
    ((Compacts.continuous_relSmulRight.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    fun g k ↦ Subtype.ext (Compacts.relSmulRight_graphRel g k)
  exact IsGStarCompactification.of_continuous_ext hG
    (s := fun R ↦ (⟨Compacts.relSwap R.1, hinvS R.1 R.2⟩ : hC.GraphCarrier))
    ((Compacts.continuous_relSwap.comp continuous_subtype_val).subtype_mk _)
    fun g ↦ Subtype.ext (Compacts.graphRel_inv g).symm

/-- Graph pushforward identity $H_\Phi(\imath^{C'}_\Gamma(g)) = \imath^C_\Gamma(g)$. -/
theorem relProdMap_graphRel_eq {C' C : HausdorffCompactification G} (hC' : IsGCompactification C')
    (hC : IsGCompactification C) (φ : C'.Hom C) (g : G) :
    relProdMap φ φ.continuous (hC'.graphRel g) = hC.graphRel g :=
  SetLike.ext fun ⟨y₁, y₂⟩ ↦ by
    rw [mem_relProdMap_iff, hC.mem_graphRel_iff]; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨⟨x₁, x₂⟩, hx, hmap⟩; rw [hC'.mem_graphRel_iff] at hx
      rcases Prod.mk.inj hmap with ⟨rfl, rfl⟩; dsimp only at hx ⊢; rw [hx, hom_action_eq hC' hC φ]
    · dsimp only at hy; rcases φ.surjective y₁ with ⟨x₁, rfl⟩
      exact ⟨(x₁, hC'.action g x₁), hC'.mem_graphRel_iff.mpr rfl,
        by rw [Prod.map_apply, hom_action_eq hC' hC φ, ← hy]⟩
/-- Functoriality of `graphEnvelope` along a morphism $\varphi : C'.\mathrm{Hom}\ C$. -/
noncomputable def graphEnvelopeHom {C' C : HausdorffCompactification G}
    (hC' : IsGCompactification C') (hC : IsGCompactification C) (φ : C'.Hom C) :
    (graphEnvelope C' hC').Hom (graphEnvelope C hC) :=
  have hmem : ∀ R : hC'.GraphCarrier, relProdMap φ φ.continuous R.1 ∈ hC.graphEnvelopeSet :=
    fun ⟨R, hR⟩ ↦ closure_minimal
      (by rintro _ ⟨g, rfl⟩; exact subset_closure ⟨g, (relProdMap_graphRel_eq hC' hC φ g).symm⟩)
      (isClosed_closure.preimage (continuous_relProdMap φ.continuous)) hR
  { toContinuousMap := ⟨fun R ↦ ⟨relProdMap φ φ.continuous R.1, hmem R⟩,
      ((continuous_relProdMap φ.continuous).comp continuous_subtype_val).subtype_mk _⟩
    map_emb' := fun g ↦ Subtype.ext (relProdMap_graphRel_eq hC' hC φ g) }
/-- Equivalence of $G$-compactifications induces an equivalence of their graph compactifications. -/
noncomputable def graphEnvelopeEquiv {C₁ C₂ : HausdorffCompactification G}
    (h₁ : IsGCompactification C₁) (h₂ : IsGCompactification C₂) (e : C₁.Equiv C₂) :
    (graphEnvelope C₁ h₁).Equiv (graphEnvelope C₂ h₂) :=
  HausdorffCompactification.equivOfHomOfHom
    (graphEnvelopeHom h₁ h₂ e.toHom) (graphEnvelopeHom h₂ h₁ e.symm.toHom)

/-- Forgetful inclusion $\mathbb{G}^{\leftrightarrow}(G) \to \mathbb{G}(G)$ of posets. -/
def GBiCompactificationPoset.toGCompactificationPoset (bG : GBiCompactificationPoset G) :
    GCompactificationPoset G := ⟨bG.1, by rw [isGCompactificationClass_def]; exact
      (isGBiCompactificationClass_def bG.1 ▸ bG.2).isGCompactification⟩
@[simp, grind =] theorem GBiCompactificationPoset.coe_toGCompactificationPoset
    (bG : GBiCompactificationPoset G) :
    (bG.toGCompactificationPoset : CompactificationClass G) = bG := by rfl
@[simp, grind =] theorem GBiCompactificationPoset.toGCompactificationPoset_mk
    (C : HausdorffCompactification G) (hC : IsGBiCompactification C) :
    (GBiCompactificationPoset.mk C hC).toGCompactificationPoset =
      GCompactificationPoset.mk C hC.isGCompactification := GCompactificationPoset.ext (by simp)
/-- Forgetful inclusion $\mathbb{G}^*(G) \to \mathbb{G}(G)$ of posets. -/
def GStarCompactificationPoset.toGCompactificationPoset (bG : GStarCompactificationPoset G) :
    GCompactificationPoset G := ⟨bG.1, by rw [isGCompactificationClass_def]; exact
      (isGStarCompactificationClass_def bG.1 ▸ bG.2).isGCompactification⟩
@[simp, grind =] theorem GStarCompactificationPoset.coe_toGCompactificationPoset
    (bG : GStarCompactificationPoset G) :
    (bG.toGCompactificationPoset : CompactificationClass G) = bG := by rfl
@[simp, grind =] theorem GStarCompactificationPoset.toGCompactificationPoset_mk
    (C : HausdorffCompactification G) (hC : IsGStarCompactification C) :
    (GStarCompactificationPoset.mk C hC).toGCompactificationPoset =
      GCompactificationPoset.mk C hC.isGCompactification := GCompactificationPoset.ext (by simp)

/-- The **graph compactification map** $\mathfrak{G} : \mathbb{G}(G) \to \mathbb{G}^*(G)$. -/
noncomputable def graphPosetMap (bG : GCompactificationPoset G) : GStarCompactificationPoset G :=
  GStarCompactificationPoset.mk (graphEnvelope bG.out bG.isGCompactification_out)
    (isGStarCompactification_graphEnvelope bG.out bG.isGCompactification_out)
theorem graphPosetMap_def (bG : GCompactificationPoset G) : graphPosetMap bG =
    GStarCompactificationPoset.mk (graphEnvelope bG.out bG.isGCompactification_out)
      (isGStarCompactification_graphEnvelope bG.out bG.isGCompactification_out) := by rfl
@[simp, grind =] theorem graphPosetMap_mk (C : HausdorffCompactification G)
    (hC : IsGCompactification C) : graphPosetMap (GCompactificationPoset.mk C hC) =
      GStarCompactificationPoset.mk (graphEnvelope C hC)
        (isGStarCompactification_graphEnvelope C hC) := by
  rw [graphPosetMap_def, GStarCompactificationPoset.mk_eq_mk_iff]
  obtain ⟨e⟩ := GCompactificationPoset.mk_eq_mk_iff.mp
    (GCompactificationPoset.mk_out (GCompactificationPoset.mk C hC))
  exact ⟨graphEnvelopeEquiv _ hC e⟩
/-- **Monotonicity of $\mathfrak{G}$**: `graphPosetMap` is a morphism of posets. -/
theorem graphPosetMap_mono : Monotone (graphPosetMap (G := G)) := fun b₁ b₂ hle ↦ by
  rw [graphPosetMap_def, graphPosetMap_def, GStarCompactificationPoset.mk_le_mk_iff]
  rw [← GCompactificationPoset.mk_out b₁, ← GCompactificationPoset.mk_out b₂,
    GCompactificationPoset.mk_le_mk_iff] at hle
  exact let ⟨φ⟩ := hle; ⟨graphEnvelopeHom b₂.isGCompactification_out b₁.isGCompactification_out φ⟩
variable (G) in
/-- Bundled monotone poset morphism $\mathfrak{G} : \mathbb{G}(G) \to_o \mathbb{G}^*(G)$. -/
noncomputable def graphOrderHom : GCompactificationPoset G →o GStarCompactificationPoset G :=
  ⟨graphPosetMap, graphPosetMap_mono⟩
@[simp, grind =] theorem graphOrderHom_apply (bG : GCompactificationPoset G) :
    graphOrderHom G bG = graphPosetMap bG := by rfl

private lemma graphEnvelope_subspace_uniformity_eq {C : HausdorffCompactification G}
    (hG : IsGCompactification C) :
    let uC : UniformSpace C := uniformSpaceOfCompactR1
    UniformSpace.comap (Subtype.val : hG.GraphCarrier → Compacts (C × C))
      (@Compacts.uniformSpace (C × C) (@instUniformSpaceProd C C uC uC)) =
      (uniformSpaceOfCompactR1 : UniformSpace hG.GraphCarrier) := by
  intro uC; let uH := @Compacts.uniformSpace (C × C) (@instUniformSpaceProd C C uC uC)
  have huH_eq : uH = uniformSpaceOfCompactR1 := unique_uniformity_of_compact rfl rfl
  refine @unique_uniformity_of_compact hG.GraphCarrier _ inferInstance _ _ ?_ rfl
  change TopologicalSpace.induced Subtype.val uH.toTopologicalSpace = _; rw [huH_eq]; rfl

/-- **Dominance $C \le \mathfrak{G}(C)$ for $G^{\leftrightarrow}$-compactifications**. -/
theorem le_graphEnvelope_of_isGBiCompactification [IsTopologicalGroup G]
    {C : HausdorffCompactification G} (hC : IsGBiCompactification C) :
    C ≤ graphEnvelope C hC.isGCompactification := by
  let hG := hC.isGCompactification
  let _ : MulAction G C := hG.mulAction; let _ : ContinuousSMul G C := hG.continuousSMul
  let uC : UniformSpace C := uniformSpaceOfCompactR1
  let uH := @Compacts.uniformSpace (C × C) (@instUniformSpaceProd C C uC uC)
  rw [le_iff_uniformContinuous_comap_emb]
  change @UniformContinuous G C
    (UniformSpace.comap (fun g : G ↦ (⟨hG.graphRel g, subset_closure ⟨g, rfl⟩⟩ : hG.GraphCarrier))
      (uniformSpaceOfCompactR1 : UniformSpace hG.GraphCarrier)) uC C.emb
  rw [← graphEnvelope_subspace_uniformity_eq hG, ← UniformSpace.comap_comap]
  change Tendsto (Prod.map C.emb C.emb) (𝓤[UniformSpace.comap hG.graphRel uH]) 𝓤[uC]
  rw [hG.graphRel_def,
    (@Compacts.hasBasis_comap_graphRel_uniformity G C uC C.compactSpace _ _).tendsto_left_iff]
  intro U hU; obtain ⟨V, hV_mem, hV_open, _, hVV_U⟩ := @comp_open_symm_mem_uniformity_sets C uC U hU
  obtain ⟨O₀, _, hO₀_open, -, h1O₀, hUniv, hOV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hV_open.preimage (continuous_snd.prodMk hC.continuous_uncurry_biAction))
    (show ({(1 : G)} : Set G) ×ˢ (Set.univ : Set C) ⊆
        (fun q : G × C ↦ (q.2, hC.biAction q.1 q.2)) ⁻¹' V by
      rintro ⟨g, z⟩ ⟨hg, -⟩; rw [mem_singleton_iff] at hg; subst hg
      change (z, hC.biAction 1 z) ∈ V; rw [hC.biAction_one]; exact refl_mem_uniformity hV_mem)
  have hO_nhds : Inv.inv ⁻¹' O₀ ∈ 𝓝 (1 : G) := continuous_inv.continuousAt.preimage_mem_nhds
    (by simpa using hO₀_open.mem_nhds (h1O₀ (mem_singleton 1)))
  rw [C.isDenseEmbedding_emb.isInducing.nhds_eq_comap, mem_comap] at hO_nhds
  rcases hO_nhds with ⟨WC, hWC_nhds, hWC_sub⟩
  rcases (nhds_basis_uniformity (𝓤[uC]).basis_sets).mem_iff.mp hWC_nhds with ⟨W₀, hW₀, hW₀_WC⟩
  obtain ⟨W, hW_mem, _, _, hWW⟩ := @comp_open_symm_mem_uniformity_sets C uC _
    (inter_mem (inter_mem hW₀ (symm_le_uniformity hW₀)) hV_mem)
  refine ⟨W, hW_mem, fun ⟨f, h⟩ hfh ↦ ?_⟩
  rcases (Compacts.mem_graphEntourage_iff.mp hfh).1 (C.emb 1) with ⟨z, h1z, hfhz⟩
  rw [show f • C.emb 1 = C.emb f from hG.action_apply_emb_one f] at hfhz
  rcases mem_closure_iff_nhds.mp (C.denseRange_emb z) _
    (inter_mem (@SetRel.ball_mem_nhds C uC z W hW_mem)
      ((hG.continuous_action h).continuousAt.preimage_mem_nhds
        (@SetRel.ball_mem_nhds C uC (hG.action h z) W hW_mem))) with ⟨_, ⟨hzx, hhzhx⟩, x, rfl⟩
  rw [SetRel.mem_ball] at hzx; rw [mem_preimage, SetRel.mem_ball] at hhzhx
  have hx_inv : x⁻¹ ∈ O₀ := hWC_sub (hW₀_WC
    (SetRel.mem_ball.mpr (SetRel.mem_inv.mp ((hWW ⟨z, h1z, SetRel.symm W hzx⟩).1).2)))
  have hfhx_V : (C.emb f, hC.biAction x⁻¹ (C.emb h)) ∈ V := by
    rw [← (by rw [hG.action_emb, hC.biAction_emb, inv_inv] :
      hG.action h (C.emb x) = hC.biAction x⁻¹ (C.emb h))]
    exact (hWW ⟨hG.action h z, hfhz, SetRel.symm W hhzhx⟩).2
  exact hVV_U ⟨hC.biAction x⁻¹ (C.emb h), hfhx_V,
    SetRel.symm V (hOV (⟨hx_inv, hUniv (mem_univ (C.emb h))⟩ : (x⁻¹, C.emb h) ∈ O₀ ×ˢ _))⟩

/-- **Inflationarity on $\mathbb{G}^{\leftrightarrow}(G)$**: $bG \le \mathfrak{G}(bG)$. -/
theorem le_graphPosetMap_of_isGBiCompactification [IsTopologicalGroup G]
    (bG : GBiCompactificationPoset G) : (bG : CompactificationClass G) ≤
      (graphPosetMap bG.toGCompactificationPoset : CompactificationClass G) := by
  rw [← GBiCompactificationPoset.mk_out bG, GBiCompactificationPoset.coe_mk,
    GBiCompactificationPoset.toGCompactificationPoset_mk, graphPosetMap_mk,
    GStarCompactificationPoset.coe_mk]
  exact CompactificationClass.mk_mono
    (le_graphEnvelope_of_isGBiCompactification bG.isGBiCompactification_out)

private lemma isGStar_to_isGBi {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) : IsGBiCompactification C :=
  IsGBiCompactification.of_continuous_ext hC.isGCompactification
    (continuous_uncurry_invAction hC.isGCompactification.continuous_uncurry_action
      hC.continuous_selfInverse) fun g h ↦ by
    rw [invAction_apply, hC.selfInverse_emb, hC.isGCompactification.action_emb, hC.selfInverse_emb,
      mul_inv_rev, inv_inv]
private lemma isGStar_to_involutive {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) : TopologicalSpace.IsInvolutiveGCompactification C.emb := by
  rw [TopologicalSpace.isInvolutiveGCompactification_def]
  exact ⟨C.isHausdorffCompactification_emb, ⟨hC.isGCompactification.mulAction,
    hC.isGCompactification.continuousSMul, fun g h ↦ (hC.isGCompactification.action_emb g h).symm⟩,
    hC.selfInverse, hC.continuous_selfInverse, hC.isSelfInverse_selfInverse.involutive,
    hC.selfInverse_emb⟩

/-- On any separated topological group $G$, $b_r G$ is a $G^*$-compactification of $G$. -/
theorem isGStarCompactification_roelckeCompactification [IsTopologicalGroup G] [T0Space G] :
    IsGStarCompactification (RoelckeCompactification.hausdorffCompactification G) :=
  IsGStarCompactification.of_continuous_ext
    (IsGCompactification.of_continuous_ext
      (θ := (· • · : G → RoelckeCompactification G → RoelckeCompactification G))
      (continuous_smul (M := G) (X := RoelckeCompactification G)) fun g h ↦ by
        rw [RoelckeCompactification.emb_hausdorffCompactification,
          TopologicalSpace.smul_roelckeUnit])
    (s := (roelckeInv : RoelckeCompactification G → RoelckeCompactification G))
    (TopologicalSpace.continuous_roelckeInv (G := G)) fun g ↦ by
      rw [RoelckeCompactification.emb_hausdorffCompactification,
        TopologicalSpace.roelckeInv_roelckeUnit]
variable (G) in
/-- Element $[b_r G] \in \mathbb{G}(G)$ represented by the Roelcke compactification. -/
noncomputable def roelckeCompactificationGPoset [IsTopologicalGroup G] [T0Space G] :
    GCompactificationPoset G :=
  GCompactificationPoset.mk (RoelckeCompactification.hausdorffCompactification G)
    isGStarCompactification_roelckeCompactification.isGCompactification
@[simp, grind =] theorem coe_roelckeCompactificationGPoset [IsTopologicalGroup G] [T0Space G] :
    (roelckeCompactificationGPoset G : CompactificationClass G) =
      CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) :=
  GCompactificationPoset.coe_mk _ _

/-- **Roelcke upper bound**: for every $bG \in \mathbb{G}(G)$, $\mathfrak{G}(bG) \le b_r G$. -/
theorem graphPosetMap_le_roelcke [IsTopologicalGroup G] [T0Space G]
    (bG : GCompactificationPoset G) : (graphPosetMap bG : CompactificationClass G) ≤
      CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) := by
  rw [graphPosetMap_def, GStarCompactificationPoset.coe_mk]
  exact CompactificationClass.mk_mono
    (TopologicalSpace.le_roelckeCompactification_of_isInvolutiveGCompactification _
      (isGStar_to_involutive
        (isGStarCompactification_graphEnvelope bG.out bG.isGCompactification_out)))
/-- Fixed-point property $\mathfrak{G}(b_r G) = b_r G$ on the Roelcke compactification. -/
@[simp, grind =] theorem graphPosetMap_roelckeCompactification [IsTopologicalGroup G] [T0Space G] :
    (graphPosetMap (roelckeCompactificationGPoset G) : CompactificationClass G) =
      CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) := by
  apply le_antisymm (graphPosetMap_le_roelcke _)
  let brBi := GBiCompactificationPoset.mk (RoelckeCompactification.hausdorffCompactification G)
    (isGStar_to_isGBi isGStarCompactification_roelckeCompactification)
  have heq : brBi.toGCompactificationPoset = roelckeCompactificationGPoset G :=
    GCompactificationPoset.ext (by simp [brBi])
  have hle := le_graphPosetMap_of_isGBiCompactification brBi
  rwa [heq, GBiCompactificationPoset.coe_mk] at hle
/-- **Equality $\mathfrak{G}(bG) = b_r G$ whenever $b_r G \le bG$**. -/
theorem graphPosetMap_eq_roelcke_of_roelcke_le [IsTopologicalGroup G] [T0Space G]
    {bG : GCompactificationPoset G}
    (h : CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) ≤
      (bG : CompactificationClass G)) :
    (graphPosetMap bG : CompactificationClass G) =
      CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) :=
  le_antisymm (graphPosetMap_le_roelcke bG) <| graphPosetMap_roelckeCompactification (G := G) ▸
    graphPosetMap_mono (by rwa [GCompactificationPoset.le_iff, coe_roelckeCompactificationGPoset])
/-- Combined properties of $\mathfrak{G} : \mathbb{G}(G) \to \mathbb{G}^*(G)$. -/
theorem graphPosetMap_properties [IsTopologicalGroup G] [T0Space G] :
    Monotone (graphPosetMap (G := G)) ∧
      (∀ bG : GBiCompactificationPoset G, (bG : CompactificationClass G) ≤
        (graphPosetMap bG.toGCompactificationPoset : CompactificationClass G)) ∧
      (∀ bG : GCompactificationPoset G, (graphPosetMap bG : CompactificationClass G) ≤
        CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G)) ∧
      ∀ bG : GCompactificationPoset G,
        CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) ≤
          (bG : CompactificationClass G) →
        (graphPosetMap bG : CompactificationClass G) =
          CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) :=
  ⟨graphPosetMap_mono, le_graphPosetMap_of_isGBiCompactification, graphPosetMap_le_roelcke,
    fun _ ↦ graphPosetMap_eq_roelcke_of_roelcke_le⟩

/-- **Condition (F)** on the subspace uniformity $\mathcal{U}$ induced on $G$ by `C`. -/
def IsGraphUniformSubspace (C : HausdorffCompactification G) : Prop :=
  let uG : UniformSpace G := UniformSpace.comap C.emb uniformSpaceOfCompactR1
  ∀ u ∈ 𝓤[uG], ∃ v ∈ 𝓤[uG], ∀ h g : G, g ∈ SetRel.ball v h →
    (∀ y : G, ∃ x : G, y ∈ SetRel.ball u x ∧ h * y ∈ SetRel.ball u (g * x)) ∧
      (∀ x : G, ∃ y : G, x ∈ SetRel.ball u y ∧ g * x ∈ SetRel.ball u (h * y))
theorem isGraphUniformSubspace_def (C : HausdorffCompactification G) : IsGraphUniformSubspace C =
    (let uG : UniformSpace G := UniformSpace.comap C.emb uniformSpaceOfCompactR1
     ∀ u ∈ 𝓤[uG], ∃ v ∈ 𝓤[uG], ∀ h g : G, g ∈ SetRel.ball v h →
       (∀ y : G, ∃ x : G, y ∈ SetRel.ball u x ∧ h * y ∈ SetRel.ball u (g * x)) ∧
         (∀ x : G, ∃ y : G, x ∈ SetRel.ball u y ∧ g * x ∈ SetRel.ball u (h * y))) := by rfl
@[simp, grind =] theorem isGraphUniformSubspace_iff {C : HausdorffCompactification G} :
    IsGraphUniformSubspace C ↔ ∀ u ∈ 𝓤[UniformSpace.comap C.emb uniformSpaceOfCompactR1],
      ∃ v ∈ 𝓤[UniformSpace.comap C.emb uniformSpaceOfCompactR1], ∀ h g : G, g ∈ SetRel.ball v h →
        (∀ y : G, ∃ x : G, y ∈ SetRel.ball u x ∧ h * y ∈ SetRel.ball u (g * x)) ∧
          (∀ x : G, ∃ y : G, x ∈ SetRel.ball u y ∧ g * x ∈ SetRel.ball u (h * y)) := by rfl

/-- **Characterization of $\mathfrak{G}(bG) = bG$ via Condition (F)**. -/
theorem graphPosetMap_eq_self_iff_conditionF [IsTopologicalGroup G]
    {C : HausdorffCompactification G} (hC : IsGBiCompactification C) :
    (graphPosetMap (GCompactificationPoset.mk C hC.isGCompactification) :
        CompactificationClass G) = CompactificationClass.mk C ↔
      ∀ u ∈ 𝓤[UniformSpace.comap C.emb uniformSpaceOfCompactR1],
        ∃ v ∈ 𝓤[UniformSpace.comap C.emb uniformSpaceOfCompactR1], ∀ h g : G, g ∈ SetRel.ball v h →
          (∀ y : G, ∃ x : G, y ∈ SetRel.ball u x ∧ h * y ∈ SetRel.ball u (g * x)) ∧
            (∀ x : G, ∃ y : G, x ∈ SetRel.ball u y ∧ g * x ∈ SetRel.ball u (h * y)) := by
  let hG := hC.isGCompactification
  let _ : MulAction G C := hG.mulAction; let _ : ContinuousSMul G C := hG.continuousSMul
  let uC : UniformSpace C := uniformSpaceOfCompactR1; let uG := UniformSpace.comap C.emb uC
  let uH := @Compacts.uniformSpace (C × C) (@instUniformSpaceProd C C uC uC)
  let GE := graphEnvelope C hG
  rw [graphPosetMap_mk, GStarCompactificationPoset.coe_mk,
    show (CompactificationClass.mk GE = CompactificationClass.mk C ↔ GE ≤ C) from
      ⟨fun h ↦ CompactificationClass.mk_le_mk_iff.mp h.le, fun h ↦ le_antisymm
        (CompactificationClass.mk_mono h)
        (CompactificationClass.mk_mono (le_graphEnvelope_of_isGBiCompactification hC))⟩,
    le_iff_uniformContinuous_comap_emb]
  have huc_iff : @UniformContinuous G GE uG uniformSpaceOfCompactR1 GE.emb ↔
      @UniformContinuous G (Compacts (C × C)) uG uH hG.graphRel := by
    change @UniformContinuous G hG.GraphCarrier uG uniformSpaceOfCompactR1 GE.emb ↔ _
    rw [← graphEnvelope_subspace_uniformity_eq hG]
    change Tendsto _ 𝓤[uG] (Filter.comap _ 𝓤[uH]) ↔ Tendsto _ 𝓤[uG] 𝓤[uH]
    rw [Filter.tendsto_comap_iff]; rfl
  rw [huc_iff]; change Tendsto (Prod.map hG.graphRel hG.graphRel) 𝓤[uG] 𝓤[uH] ↔ _
  have hbasis := @hasBasis_comap_graphRel_graphDiagEntourage G C uC C.compactSpace _ _
  refine ⟨fun huc u hu ↦ ?_, fun hF ↦ ?_⟩
  · rcases Filter.mem_comap.mp (hu : u ∈ Filter.comap (Prod.map C.emb C.emb) 𝓤[uC]) with
      ⟨u_tilde, hu_tilde, hpre_u⟩
    obtain ⟨u₁, hu₁_mem, _, _, hu₁u₁⟩ := @comp_open_symm_mem_uniformity_sets C uC u_tilde hu_tilde
    refine ⟨SetRel.inv (graphDiagEntourage C u₁),
      symm_le_uniformity (huc.le_comap (hbasis.mem_of_mem hu₁_mem)), fun h g hgh ↦ ?_⟩
    rcases mem_graphDiagEntourage_iff.mp (SetRel.mem_inv.mp (SetRel.mem_ball.mp hgh)) with ⟨h1, h2⟩
    have happrox : ∀ (k₁ k₂ w : G),
        (∃ z : C, C.emb w ∈ SetRel.ball u₁ z ∧ k₁ • C.emb w ∈ SetRel.ball u₁ (k₂ • z)) →
        ∃ t : G, w ∈ SetRel.ball u t ∧ k₁ * w ∈ SetRel.ball u (k₂ * t) := by
      rintro k₁ k₂ w ⟨z, hwz, hkwz⟩; rw [SetRel.mem_ball] at hwz hkwz
      rcases mem_closure_iff_nhds.mp (C.denseRange_emb z) _
        (inter_mem (@SetRel.ball_mem_nhds C uC z u₁ hu₁_mem)
          ((hG.continuous_action k₂).continuousAt.preimage_mem_nhds
            (@SetRel.ball_mem_nhds C uC (k₂ • z) u₁ hu₁_mem))) with ⟨_, ⟨hzt, hkzt⟩, t, rfl⟩
      rw [SetRel.mem_ball] at hzt; rw [mem_preimage, SetRel.mem_ball] at hkzt
      refine ⟨t, SetRel.mem_ball.mpr (hpre_u (hu₁u₁ ⟨z, hwz, SetRel.symm u₁ hzt⟩)),
        SetRel.mem_ball.mpr (hpre_u ?_)⟩
      change (C.emb (k₁ * w), C.emb (k₂ * t)) ∈ u_tilde
      rw [← hG.action_emb, ← hG.action_emb, ← hG.mulAction_smul]
      exact hu₁u₁ ⟨k₂ • z, hkwz, SetRel.symm u₁ hkzt⟩
    exact ⟨fun y ↦ happrox h g y (h1 (C.emb y)), fun x ↦ happrox g h x (h2 (C.emb x))⟩
  · rw [Filter.tendsto_iff_comap]; intro E hE
    rcases hbasis.mem_iff.mp hE with ⟨u_tilde₀, hu_tilde₀, hE_sub⟩
    let u_tilde : SetRel C C := u_tilde₀ ∩ SetRel.inv u_tilde₀
    obtain ⟨u₁, hu₁_mem, _, _, hu₁u₁⟩ := @comp_open_symm_mem_uniformity_sets C uC u_tilde
      (inter_mem hu_tilde₀ (symm_le_uniformity hu_tilde₀))
    rcases hF (Prod.map C.emb C.emb ⁻¹' u₁) (Filter.preimage_mem_comap hu₁_mem) with ⟨v, hv, hvF⟩
    refine Filter.mem_of_superset (@symm_le_uniformity G uG v hv) fun ⟨h, g⟩ hhg ↦ hE_sub ?_
    rcases hvF h g (SetRel.mem_ball.mpr (SetRel.mem_inv.mp hhg)) with ⟨h1, h2⟩
    let uP := entourageProd u₁ u₁; let uT := entourageProd u_tilde u_tilde
    have huPuP : uP ○ uP ⊆ uT := fun _ ⟨⟨b₁, b₂⟩, hab, hbc⟩ ↦
      mem_entourageProd.mpr ⟨hu₁u₁ ⟨b₁, (mem_entourageProd.mp hab).1, (mem_entourageProd.mp hbc).1⟩,
        hu₁u₁ ⟨b₂, (mem_entourageProd.mp hab).2, (mem_entourageProd.mp hbc).2⟩⟩
    have hdense_graph : ∀ k : G, (hG.graphRel k : Set (C × C)) ⊆
        closure ((fun t : G ↦ (C.emb t, C.emb (k * t))) '' Set.univ) := fun k ⟨z, w⟩ hzw ↦ by
      rw [SetLike.mem_coe, hG.mem_graphRel_iff] at hzw; dsimp only at hzw; subst hzw
      let fk : C → C × C := fun z' ↦ (z', hG.action k z')
      rw [← (show fk '' Set.range C.emb = (fun t : G ↦ (C.emb t, C.emb (k * t))) '' Set.univ by
        ext p; simp [fk, hG.action_emb])]
      exact image_closure_subset_closure_image (continuous_id.prodMk (hG.continuous_action k))
        (mem_image_of_mem fk (C.denseRange_emb z))
    have hdir : ∀ (k₁ k₂ : G),
        (∀ w : G, ∃ t : G, w ∈ SetRel.ball (Prod.map C.emb C.emb ⁻¹' u₁) t ∧
          k₁ * w ∈ SetRel.ball (Prod.map C.emb C.emb ⁻¹' u₁) (k₂ * t)) →
        ∀ z : C, ∃ t' : C, z ∈ SetRel.ball u_tilde₀ t' ∧ k₁ • z ∈ SetRel.ball u_tilde₀ (k₂ • t') :=
      fun k₁ k₂ hstep z ↦ by
        have hinc : (hG.graphRel k₁ : Set (C × C)) ⊆ uT.image (hG.graphRel k₂ : Set (C × C)) := by
          refine @subset_entourage_image_of_subset_closure (C × C)
            (@instUniformSpaceProd C C uC uC) _ _ _ uT uP
            (entourageProd_mem_uniformity hu₁_mem hu₁_mem) huPuP (hdense_graph k₁) ?_
          rintro _ ⟨w, -, rfl⟩; rcases hstep w with ⟨t, hwt, hkwt⟩; rw [SetRel.mem_ball] at hwt hkwt
          exact SetRel.mem_image.mpr ⟨(C.emb t, C.emb (k₂ * t)),
            by rw [SetLike.mem_coe, hG.mem_graphRel_iff, hG.action_emb],
            mem_entourageProd.mpr ⟨SetRel.symm u₁ hwt, SetRel.symm u₁ hkwt⟩⟩
        rcases SetRel.mem_image.mp (hinc (hG.mem_graphRel_iff.mpr rfl :
            (z, k₁ • z) ∈ (hG.graphRel k₁ : Set (C × C)))) with ⟨⟨t', w⟩, htw, hpair⟩
        rw [SetLike.mem_coe, hG.mem_graphRel_iff] at htw; dsimp only at htw; subst htw
        exact ⟨t', SetRel.mem_ball.mpr (SetRel.mem_inv.mp (mem_entourageProd.mp hpair).1.2),
          SetRel.mem_ball.mpr (SetRel.mem_inv.mp (mem_entourageProd.mp hpair).2.2)⟩
    exact mem_graphDiagEntourage_iff.mpr ⟨hdir h g h1, hdir g h h2⟩

/-- If `C` satisfies Condition `(F)` (`IsGraphUniformSubspace C`), then `C` is a
$G^*$-compactification. -/
theorem isGStarCompactification_of_conditionF [IsTopologicalGroup G]
    {C : HausdorffCompactification G} (hC : IsGBiCompactification C)
    (hF : IsGraphUniformSubspace C) : IsGStarCompactification C :=
  isGStarCompactificationClass_mk.mp
    (((graphPosetMap_eq_self_iff_conditionF hC).mpr (isGraphUniformSubspace_iff.mp hF)) ▸
      (graphPosetMap _).2)
end GraphCompactifications


end Papers.arxiv_2507_10353
