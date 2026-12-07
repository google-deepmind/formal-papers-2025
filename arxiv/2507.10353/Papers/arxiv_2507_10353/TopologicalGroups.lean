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
public import PaperLib.Topology.Compactification.Equivariant
public import PaperLib.Topology.Compactification.Samuel
public import PaperLib.Topology.Hyperspace.ClosedRelations
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2507_10353.Defs

/-!
# Preliminaries on Uniformities, G-Spaces, Function Topologies, and Hyperspaces

This module formalizes the uniform-space, equivariant-topology, function-space topology, and
Vietoris hyperspace results from K. L. Kozlov and A. G. Leiderman, *"On two methods of
constructing compactifications of topological groups"* (`arXiv:2507.10353v2`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2507_10353.continuousAt_iff_image_ball`,
  `Papers.arxiv_2507_10353.subset_entourage_image_of_subset_closure`,
  `Papers.arxiv_2507_10353.subset_entourage_image_of_dense_subtype`: pointwise continuity in
  uniform spaces via entourage stars and star-refinement inclusion from dense subsets.
- `Papers.arxiv_2507_10353.invAction_smul_properties`,
  `Papers.arxiv_2507_10353.map_invAction_of_commutesWithSelfInverse`,
  `Papers.arxiv_2507_10353.continuousSMul_of_isEquiuniformity`,
  `Papers.arxiv_2507_10353.mulAction_and_invariant_of_denseRange`,
  `Papers.arxiv_2507_10353.isGTychonoffSpace_and_isEquiuniformity_comap`,
  `Papers.arxiv_2507_10353.isEquiuniformity_both_of_eq_comap`,
  `Papers.arxiv_2507_10353.isEquiuniformity_comap_both_of_isSelfInverse`: inverse $G$-actions,
  equivariance of non-continuous maps commuting with self-inverse maps, joint continuity of
  saturated bounded actions, dense $G$-extensions, and dual equiuniformities $\mathcal{U}^*_X$.
- `Papers.arxiv_2507_10353.uniformContinuous_and_continuous_roelcke_of_two_actions`,
  `Papers.arxiv_2507_10353.map_rightInvAction_of_commutesWithSelfInverse`,
  `Papers.arxiv_2507_10353.uniformContinuous_and_continuous_roelcke_of_commutesWithSelfInverse`:
  Roelcke uniform continuity and continuity of bi-equivariant maps out of a topological group $G$.
- `Papers.arxiv_2507_10353.actionPointwiseTopology`,
  `Papers.arxiv_2507_10353.actionCompactOpenTopology`,
  `Papers.arxiv_2507_10353.eq_actionCompactOpen_and_pointwise_self`,
  `Papers.arxiv_2507_10353.IsGCompactification.eq_actionCompactOpen_and_pointwise`,
  `Papers.arxiv_2507_10353.IsGCompactification.eq_actionCompactOpen_and_pointwise_of_invariant`:
  coincidence $\tau = \tau_{co} = \tau_p$ of the group topology, compact-open topology, and
  pointwise convergence topology on any $G$-invariant subset $G \subseteq X \subseteq bG$ of a
  $G$-compactification $bG$.
- `Papers.arxiv_2507_10353.isSelfInverse_compactsMap`,
  `Papers.arxiv_2507_10353.compacts_smulMap_isCompactGSpace`,
  `Papers.arxiv_2507_10353.invAction_compacts_smulMap_eq`,
  `Papers.arxiv_2507_10353.compactsMap_surjective_and_isProperMap`,
  `Papers.arxiv_2507_10353.compactsMap_smulMap_equivariant`,
  `Papers.arxiv_2507_10353.commutesWithSelfInverse_compactsMap`,
  `Papers.arxiv_2507_10353.compactsMap_invAction_smulMap_equivariant`: induced actions,
  self-inverse maps, $(\theta^H)^* = (\theta^*)^H$, and proper equivariant surjections on the
  Vietoris hyperspace `TopologicalSpace.Compacts X`.

## Source correspondence

- `versionArchivKozLiedII.tex` (`arXiv:2507.10353v2`):
  - Introduction: `continuousAt_iff_image_ball`,
    `continuous_iff_forall_image_ball`, `subset_entourage_image_of_subset_closure`,
    `subset_entourage_image_of_dense_subtype`.
  - Section 2.1 (`\label{invaction}`, and Corollary): `invAction_one_of_isSelfInverse`,
    `invAction_mul_of_isSelfInverse`, `invAction_invAction_of_isSelfInverse`,
    `continuous_uncurry_invAction`, `invAction_smul_properties`,
    `map_invAction_of_commutesWithSelfInverse`, `smul_invAction_of_commutesWithSelfInverse`,
    `continuousSMul_of_isEquiuniformity`, `continuousSMul_of_compatible_isEquiuniformity`,
    `mulAction_and_invariant_of_denseRange`, `mulAction_of_dense_subset`,
    `comap_comap_of_isSelfInverse`, `isGTychonoffSpace_and_isEquiuniformity_comap`,
    `isEquiuniformity_both_of_eq_comap`, `isEquiuniformity_comap_both_of_isSelfInverse`.
  - Section 2.2:
    `uniformContinuous_roelcke_of_two_actions`,
    `uniformContinuous_and_continuous_roelcke_of_two_actions`,
    `map_rightInvAction_of_commutesWithSelfInverse`,
    `uniformContinuous_and_continuous_roelcke_of_commutesWithSelfInverse`.
  - Section 2.3: `actionPointwiseTopology`,
    `actionCompactOpenTopology`, `eq_actionCompactOpen_and_pointwise_self`,
    `IsGCompactification.eq_actionCompactOpen_and_pointwise`,
    `IsGCompactification.eq_actionCompactOpen_and_pointwise_of_invariant`.
  - Section 2.4 (`\label{hyper}`, Remark on $H_s$): `isSelfInverse_compactsMap`,
    `compacts_smulMap_isCompactGSpace`, `invAction_compacts_smulMap_eq`,
    `compactsMap_surjective_and_isProperMap`, `compactsMap_smulMap_equivariant`,
    `commutesWithSelfInverse_compactsMap`, `compactsMap_invAction_smulMap_equivariant`.

## Formalization Notes

- In Proposition `\label{maphyperF}` (`arXiv:2507.10353v2`, lines 409–424), the preamble writes
  $\varphi : Y \to X$ while parts (A)–(D) and their proofs (lines 427–435) evaluate $\varphi$ on
  elements of $A \subseteq X$ with values in $Y$, commute $\varphi \circ s_X = s_Y \circ \varphi$,
  and form the forward hyperspace map $H_\varphi : 2^X \to 2^Y$, $A \mapsto \varphi(A)$; moreover,
  part (D) writes $(G, 2^Y, (\theta_X^H)^*)$ for the target action where $(G, 2^Y, (\theta_Y^H)^*)$
  is intended. These minor notation slips are formalized cleanly with $\varphi : X \to Y$ inducing
  `Compacts.map φ hφ : Compacts X → Compacts Y` and target action
  `invAction (Compacts.map sY hsY) Compacts.smulMap`.
-/

public section

namespace Papers.arxiv_2507_10353

open Filter Function Set Topology
open scoped Uniformity SetRel
open TopologicalSpace (Compacts HausdorffCompactification IsEquiuniformity IsGTychonoffSpace)

universe u

/-! ### 1. Pointwise continuity and dense-subset entourage stars -/

section UniformPreliminaries

/-- A map $f : X \to Y$ between uniform spaces is continuous at $x \in X$ in the induced topologies
if and only if for every entourage $V \in \mathcal{U}_Y$ there exists $U \in \mathcal{U}_X$ such
that $f(\mathrm{st}(x, U)) \subseteq \mathrm{st}(f(x), V)$. -/
theorem continuousAt_iff_image_ball {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {f : X → Y} {x : X} :
    ContinuousAt f x ↔ ∀ V ∈ 𝓤 Y, ∃ U ∈ 𝓤 X, f '' SetRel.ball U x ⊆ SetRel.ball V (f x) := by
  refine ⟨fun hf V hV ↦ ?_, fun h O hO ↦ ?_⟩
  · have hOy : interior (SetRel.ball V (f x)) ∈ 𝓝 (f x) :=
      interior_mem_nhds.mpr (SetRel.ball_mem_nhds (f x) hV)
    rcases mem_nhds_iff.mp (hf hOy) with ⟨Ox, hOx_sub, hOx_open, hxOx⟩
    rcases (nhds_basis_uniformity (𝓤 X).basis_sets).mem_iff.mp (hOx_open.mem_nhds hxOx) with
      ⟨U, hU, hUOx⟩
    refine ⟨U, hU, ?_⟩
    exact (image_mono hUOx).trans ((image_subset_iff.mpr hOx_sub).trans interior_subset)
  · rcases (nhds_basis_uniformity (𝓤 Y).basis_sets).mem_iff.mp hO with ⟨V, hV, hVO⟩
    rcases h V hV with ⟨U, hU, hUV⟩
    have hUx : interior (SetRel.ball U x) ∈ 𝓝 x :=
      interior_mem_nhds.mpr (SetRel.ball_mem_nhds x hU)
    exact Filter.mem_map.mpr (Filter.mem_of_superset hUx
      (image_subset_iff.mp ((image_mono interior_subset).trans (hUV.trans hVO))))

/-- Global continuity between uniform spaces characterized via images of entourage balls. -/
theorem continuous_iff_forall_image_ball {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {f : X → Y} :
    Continuous f ↔
      ∀ (x : X), ∀ V ∈ 𝓤 Y, ∃ U ∈ 𝓤 X, f '' SetRel.ball U x ⊆ SetRel.ball V (f x) := by
  simp_rw [continuous_iff_continuousAt, continuousAt_iff_image_ball]

/-- Star-refinement propagation along closures: if $v \in \mathcal{U}_X$ satisfies
$v \circ v \subseteq u$, $A \subseteq \mathrm{cl}(A')$, and $A' \subseteq \mathrm{st}(B, v)$, then
$A \subseteq \mathrm{st}(B, u)$. -/
theorem subset_entourage_image_of_subset_closure {X : Type*} [UniformSpace X]
    {A A' B : Set X} {u v : SetRel X X} (hv : v ∈ 𝓤 X) (hvu : v ○ v ⊆ u)
    (hA : A ⊆ closure A') (hB : A' ⊆ v.image B) : A ⊆ u.image B := by
  intro x hx
  rcases UniformSpace.subset_image_of_dense_subset hA hv hx with ⟨a, haA', hax⟩
  rcases hB haA' with ⟨b, hbB, hba⟩
  exact ⟨b, hbB, hvu ⟨a, hba, hax⟩⟩

/-- Subspace-density formulation of star-refinement propagation: if $S$ is a dense subset of the
subspace $A$ and its ambient image lies in $\mathrm{st}(B, v)$ with $v \circ v \subseteq u$, then
$A \subseteq \mathrm{st}(B, u)$. -/
theorem subset_entourage_image_of_dense_subtype {X : Type*} [UniformSpace X]
    {A B : Set X} {S : Set A} {u v : SetRel X X} (hv : v ∈ 𝓤 X) (hvu : v ○ v ⊆ u)
    (hS : Dense S) (hB : ((↑) : A → X) '' S ⊆ v.image B) : A ⊆ u.image B := by
  refine subset_entourage_image_of_subset_closure hv hvu (fun x hx ↦ ?_) hB
  have hxS : (⟨x, hx⟩ : A) ∈ closure S := hS ⟨x, hx⟩
  rwa [closure_subtype] at hxS

end UniformPreliminaries

/-! ### 2. G-spaces, self-inverse maps, G-extensions, and inverse equiuniformities -/

section GSpacesAndSelfInverse

/-- Extract `Function.Involutive s` from `IsSelfInverse s`. -/
theorem IsSelfInverse.involutive {X : Type*} {s : X → X} (hs : IsSelfInverse s) :
    Involutive s :=
  isSelfInverse_iff.mp hs

/-- Compatibility between `invAction s (· • ·)` and `TopologicalSpace.invAction s`. -/
@[simp] theorem invAction_smul_eq {G X : Type*} [SMul G X] (s : X → X) :
    invAction s (· • · : G → X → X) = TopologicalSpace.invAction s := by
  ext g x
  rw [invAction_apply, TopologicalSpace.invAction_apply]

private theorem smul_invAction_eq_invActionSMul {G X : Type*} [SMul G X] (s : X → X) :
    (⟨invAction s (· • ·)⟩ : SMul G X) = TopologicalSpace.invActionSMul G s := by
  have h : (⟨invAction s (· • ·)⟩ : SMul G X).smul =
      (TopologicalSpace.invActionSMul G s).smul := by
    ext g x
    change invAction s (· • ·) g x = @SMul.smul G X (TopologicalSpace.invActionSMul G s) g x
    rw [invAction_apply, TopologicalSpace.invActionSMul_smul]
  cases inst : TopologicalSpace.invActionSMul G s
  rw [inst] at h
  exact congrArg SMul.mk h

/-- Identity law $\theta^*(1, x) = x$ for the inverse action associated with a self-inverse map. -/
theorem invAction_one_of_isSelfInverse {G X : Type*} [One G] {s : X → X} {θ : G → X → X}
    (hs : IsSelfInverse s) (hone : ∀ x : X, θ 1 x = x) (x : X) :
    invAction s θ 1 x = x := by
  rw [invAction_apply, hone, hs.apply_apply]

/-- Associativity law $\theta^*(h g, x) = \theta^*(h, \theta^*(g, x))$ for the inverse action
associated with a self-inverse map. -/
theorem invAction_mul_of_isSelfInverse {G X : Type*} [Mul G] {s : X → X} {θ : G → X → X}
    (hs : IsSelfInverse s) (hmul : ∀ (h g : G) (x : X), θ (h * g) x = θ h (θ g x))
    (h g : G) (x : X) :
    invAction s θ (h * g) x = invAction s θ h (invAction s θ g x) := by
  rw [invAction_apply, hmul, invAction_apply, invAction_apply, hs.apply_apply]

/-- Double inverse-action involution $(\theta^*)^* = \theta$ for a self-inverse map $s$. -/
theorem invAction_invAction_of_isSelfInverse {G X : Type*} {s : X → X}
    (hs : IsSelfInverse s) (θ : G → X → X) :
    invAction s (invAction s θ) = θ := by
  ext g x
  rw [invAction_apply, invAction_apply, hs.apply_apply, hs.apply_apply]

/-- Joint continuity of the inverse action $\theta^*$ when $\theta$ is jointly continuous and $s$
is continuous. -/
theorem continuous_uncurry_invAction {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    {s : X → X} {θ : G → X → X} (hθ : Continuous (Function.uncurry θ)) (hs : Continuous s) :
    Continuous (Function.uncurry (invAction s θ)) := by
  have hfn : Function.uncurry (invAction s θ) =
      fun p : G × X ↦ s (Function.uncurry θ (p.1, s p.2)) := by
    ext ⟨g, x⟩; simp [invAction_apply]
  rw [hfn]
  exact hs.comp (hθ.comp (continuous_fst.prodMk (hs.comp continuous_snd)))

/-- For any continuous left $G$-action on $X$ and continuous self-inverse map $s : X \to X$, the
inverse action $\theta^*(g, x) = s(g \cdot s(x))$ is a continuous left $G$-action satisfying
$(\theta^*)^* = \theta$. -/
theorem invAction_smul_properties {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {s : X → X}
    (hs : IsSelfInverse s) (hs_cont : Continuous s) :
    (∀ x : X, invAction s (· • · : G → X → X) 1 x = x) ∧
      (∀ (h g : G) (x : X),
        invAction s (· • · : G → X → X) (h * g) x =
          invAction s (· • ·) h (invAction s (· • ·) g x)) ∧
      Continuous (Function.uncurry (invAction s (· • · : G → X → X))) ∧
      invAction s (invAction s (· • · : G → X → X)) = (· • ·) := by
  refine ⟨invAction_one_of_isSelfInverse hs (one_smul G),
    invAction_mul_of_isSelfInverse hs mul_smul,
    continuous_uncurry_invAction continuous_smul hs_cont,
    invAction_invAction_of_isSelfInverse hs (· • ·)⟩

/-- Any (not necessarily continuous) $G$-equivariant map $f : X \to Y$ commuting with self-maps
$s_X$ and $s_Y$ is also $G$-equivariant with respect to the inverse actions $\theta^*_X$ and
$\theta^*_Y$. -/
theorem map_invAction_of_commutesWithSelfInverse {G X Y : Type*} {sX : X → X} {sY : Y → Y}
    {θX : G → X → X} {θY : G → Y → Y} {f : X → Y}
    (hf_eq : ∀ (g : G) (x : X), f (θX g x) = θY g (f x))
    (hf_comm : CommutesWithSelfInverse sX sY f) (g : G) (x : X) :
    f (invAction sX θX g x) = invAction sY θY g (f x) := by
  rw [invAction_apply, hf_comm.apply, hf_eq, hf_comm.apply, invAction_apply]

/-- Scalar-action specialization: a (not necessarily continuous) $G$-equivariant map $f : X \to Y$
commuting with $s_X$ and $s_Y$ intertwines the inverse scalar actions on $X$ and $Y$. -/
theorem smul_invAction_of_commutesWithSelfInverse {G X Y : Type*} [SMul G X] [SMul G Y]
    {sX : X → X} {sY : Y → Y} {f : X → Y}
    (hf_eq : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hf_comm : CommutesWithSelfInverse sX sY f) (g : G) (x : X) :
    f (invAction sX (· • ·) g x) = invAction sY (· • ·) g (f x) :=
  map_invAction_of_commutesWithSelfInverse hf_eq hf_comm g x

/-- If a (not assumed continuous a priori) action of a topological group $G$ on a uniform space
$(X, u)$ is saturated and bounded (`IsEquiuniformity G u`), then the action $G \times X \to X$ is
jointly continuous with respect to `u.toTopologicalSpace`. -/
theorem continuousSMul_of_isEquiuniformity {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] {u : UniformSpace X} (hu : IsEquiuniformity G u) :
    @ContinuousSMul G X _ _ u.toTopologicalSpace :=
  hu.continuousSMul

/-- Compatible-topology version: if an equiuniformity $u$ induces the topology on $X$, then any
`MulAction G X` of a topological group $G$ on $X$ is jointly continuous. -/
theorem continuousSMul_of_compatible_isEquiuniformity {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X]
    {u : UniformSpace X} (htop : u.toTopologicalSpace = ‹TopologicalSpace X›)
    (hu : IsEquiuniformity G u) : ContinuousSMul G X := by
  have hc := hu.continuousSMul
  rwa [htop] at hc

/-- Dense $G$-extension theorem: if $X$ is a $G$-space, $j : X \to Y$ has dense range in a
Hausdorff space $Y$, and $\tilde\theta : G \times Y \to Y$ is continuous and extends the action
along $j$, then $\tilde\theta$ satisfies the left $G$-action laws on $Y$ and leaves $j(X)$
$G$-invariant. -/
theorem mulAction_and_invariant_of_denseRange {G X Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [T2Space Y] [MulAction G X] {j : X → Y} (hj : DenseRange j)
    {θ_tilde : G × Y → Y} (hcont : Continuous θ_tilde)
    (hext : ∀ (g : G) (x : X), θ_tilde (g, j x) = j (g • x)) :
    (∀ y : Y, θ_tilde (1, y) = y) ∧
      (∀ (g h : G) (y : Y), θ_tilde (g * h, y) = θ_tilde (g, θ_tilde (h, y))) ∧
      Dense (Set.range j) ∧
      ∀ (g : G), ∀ y ∈ Set.range j, θ_tilde (g, y) ∈ Set.range j := by
  rcases TopologicalSpace.continuousMulAction_of_denseRange hj hcont hext with ⟨hone, hmul⟩
  refine ⟨hone, hmul, hj, ?_⟩
  rintro g _ ⟨x, rfl⟩
  exact ⟨g • x, (hext g x).symm⟩

/-- Dense-subspace formulation of the $G$-extension theorem for a dense subset $S \subseteq Y$ of a
Hausdorff space $Y$. -/
theorem mulAction_of_dense_subset {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [T2Space Y] {S : Set Y} (hS : Dense S) [MulAction G S]
    {θ_tilde : G × Y → Y} (hcont : Continuous θ_tilde)
    (hext : ∀ (g : G) (x : S), θ_tilde (g, x.1) = (g • x).1) :
    (∀ y : Y, θ_tilde (1, y) = y) ∧
      (∀ (g h : G) (y : Y), θ_tilde (g * h, y) = θ_tilde (g, θ_tilde (h, y))) ∧
      ∀ (g : G), ∀ y ∈ S, θ_tilde (g, y) ∈ S := by
  rcases mulAction_and_invariant_of_denseRange hS.denseRange_val hcont hext with
    ⟨hone, hmul, _, hinv⟩
  refine ⟨hone, hmul, fun g y hy ↦ ?_⟩
  rcases hinv g y ⟨⟨y, hy⟩, rfl⟩ with ⟨z, hz⟩
  exact hz ▸ z.2

/-- For a self-inverse map $s : X \to X$, entourages of the pullback uniformity
$\mathcal{U}^*_X = \mathrm{comap}(s, \mathcal{U}_X)$ are precisely images $(s \times s)(U)$ of
entourages $U \in \mathcal{U}_X$. -/
theorem mem_uniformity_comap_isSelfInverse_iff {X : Type*} {u : UniformSpace X} {s : X → X}
    (hs : IsSelfInverse s) {E : Set (X × X)} :
    E ∈ 𝓤[UniformSpace.comap s u] ↔ ∃ U ∈ 𝓤[u], Prod.map s s '' U = E := by
  have himg : ∀ U : Set (X × X), Prod.map s s '' U = Prod.map s s ⁻¹' U := fun U ↦ by
    ext ⟨x, y⟩
    simp only [mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq, mem_preimage]
    refine ⟨?_, fun hxy ↦ ⟨s x, s y, hxy, hs.apply_apply x, hs.apply_apply y⟩⟩
    rintro ⟨a, b, hab, rfl, rfl⟩
    rwa [hs.apply_apply a, hs.apply_apply b]
  change E ∈ Filter.comap (Prod.map s s) 𝓤[u] ↔ ∃ U ∈ 𝓤[u], Prod.map s s '' U = E
  rw [Filter.mem_comap]
  refine ⟨fun ⟨U, hU, hsub⟩ ↦ ?_, fun ⟨U, hU, hEq⟩ ↦ ⟨U, hU, ?_⟩⟩
  · refine ⟨U ∪ Prod.map s s '' E, Filter.mem_of_superset hU subset_union_left, ?_⟩
    rw [himg]
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_union, mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
    refine ⟨fun h ↦ h.elim (fun hUxy ↦ hsub hUxy) ?_, fun hE ↦ Or.inr ⟨x, y, hE, rfl, rfl⟩⟩
    rintro ⟨a, b, hab, hax, hby⟩
    exact (hs.injective hax) ▸ (hs.injective hby) ▸ hab
  · rw [← hEq, himg]

/-- Double pullback involution $(\mathcal{U}^*_X)^* = \mathcal{U}_X$ for a self-inverse map $s$. -/
theorem comap_comap_of_isSelfInverse {X : Type*} {s : X → X} (hs : IsSelfInverse s)
    (u : UniformSpace X) :
    UniformSpace.comap s (UniformSpace.comap s u) = u := by
  rw [← UniformSpace.comap_comap, hs.comp_self, UniformSpace.comap_id]
  rfl

/-- Topological compatibility of $\mathcal{U}^*_X = \mathrm{comap}(s, \mathcal{U}_X)$ when $s$ is a
continuous self-inverse map. -/
theorem toTopologicalSpace_comap_of_isSelfInverse {X : Type*} [TopologicalSpace X]
    {u : UniformSpace X} {s : X → X} (htop : u.toTopologicalSpace = ‹TopologicalSpace X›)
    (hs : IsSelfInverse s) (hs_cont : Continuous s) :
    (UniformSpace.comap s u).toTopologicalSpace = ‹TopologicalSpace X› := by
  have hs_u : @Continuous X X u.toTopologicalSpace u.toTopologicalSpace s := by rwa [htop]
  rw [TopologicalSpace.comap_involutive_toTopologicalSpace_eq hs.involutive hs_u, htop]

/-- If $u$ is an equiuniformity for an action of $G$ on $X$ and $s : X \to X$ is self-inverse, then
$u^* = \mathrm{comap}(s, u)$ is an equiuniformity for the inverse action $\theta^*$. -/
theorem isEquiuniformity_comap_of_isSelfInverse {G X : Type*} [One G] [TopologicalSpace G]
    [SMul G X] {u : UniformSpace X} {s : X → X} (hu : IsEquiuniformity G u)
    (hs : IsSelfInverse s) :
    @IsEquiuniformity G X _ _ ⟨invAction s (· • ·)⟩ (UniformSpace.comap s u) := by
  rw [smul_invAction_eq_invActionSMul]
  exact hu.comap_involutive hs.involutive

/-- If $(G, X, \theta)$ is a $G$-Tychonoff space with continuous self-inverse map $s : X \to X$,
then $(G, X, \theta^*)$ is also a $G$-Tychonoff space. -/
theorem isGTychonoffSpace_invAction_of_isSelfInverse {G X : Type*} [One G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] (hX : IsGTychonoffSpace G X) {s : X → X}
    (hs : IsSelfInverse s) (hs_cont : Continuous s) :
    @IsGTychonoffSpace G X _ _ _ ⟨invAction s (· • ·)⟩ := by
  rw [smul_invAction_eq_invActionSMul]
  exact hX.invAction hs.involutive hs_cont

/-- Combined statement for inverse equiuniformities: on a $G$-space $X$ with continuous
self-inverse map $s : X \to X$ and compatible equiuniformity $u$, $(G, X, \theta^*)$ is
$G$-Tychonoff and $u^* = \mathrm{comap}(s, u)$ is a compatible equiuniformity for $\theta^*$
satisfying $(u^*)^* = u$. -/
theorem isGTychonoffSpace_and_isEquiuniformity_comap {G X : Type*} [One G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] {u : UniformSpace X} {s : X → X}
    (htop : u.toTopologicalSpace = ‹TopologicalSpace X›) (hu : IsEquiuniformity G u)
    (hs : IsSelfInverse s) (hs_cont : Continuous s) :
    @IsGTychonoffSpace G X _ _ _ ⟨invAction s (· • ·)⟩ ∧
      (UniformSpace.comap s u).toTopologicalSpace = ‹TopologicalSpace X› ∧
      @IsEquiuniformity G X _ _ ⟨invAction s (· • ·)⟩ (UniformSpace.comap s u) ∧
      UniformSpace.comap s (UniformSpace.comap s u) = u := by
  have htop_inv := toTopologicalSpace_comap_of_isSelfInverse htop hs hs_cont
  have hu_inv := isEquiuniformity_comap_of_isSelfInverse hu hs
  exact ⟨(@TopologicalSpace.isGTychonoffSpace_iff G X _ _ _ ⟨invAction s (· • ·)⟩).mpr
    ⟨UniformSpace.comap s u, htop_inv, hu_inv⟩,
    htop_inv, hu_inv, comap_comap_of_isSelfInverse hs u⟩

/-- If $u = u^*$ for an equiuniformity $u$ and self-inverse map $s$, then $u$ is an equiuniformity
for both $\theta$ and $\theta^*$. -/
theorem isEquiuniformity_both_of_eq_comap {G X : Type*} [One G] [TopologicalSpace G] [SMul G X]
    {u : UniformSpace X} {s : X → X} (hs : IsSelfInverse s) (hu : IsEquiuniformity G u)
    (heq : u = UniformSpace.comap s u) :
    IsEquiuniformity G u ∧ @IsEquiuniformity G X _ _ ⟨invAction s (· • ·)⟩ u := by
  refine ⟨hu, ?_⟩
  rw [smul_invAction_eq_invActionSMul]
  exact hu.invAction_of_comap_eq hs.involutive heq.symm

/-- If $u$ is an equiuniformity on $X$ for both $\theta$ and $\theta^*$, then $u^*$ is also an
equiuniformity on $X$ for both $\theta$ and $\theta^*$. -/
theorem isEquiuniformity_comap_both_of_isSelfInverse {G X : Type*} [One G] [TopologicalSpace G]
    [SMul G X] {u : UniformSpace X} {s : X → X} (hs : IsSelfInverse s)
    (hu : IsEquiuniformity G u)
    (hu_inv : @IsEquiuniformity G X _ _ ⟨invAction s (· • ·)⟩ u) :
    IsEquiuniformity G (UniformSpace.comap s u) ∧
      @IsEquiuniformity G X _ _ ⟨invAction s (· • ·)⟩ (UniformSpace.comap s u) := by
  rw [smul_invAction_eq_invActionSMul] at hu_inv ⊢
  exact hu.comap_involutive_both hu_inv hs.involutive

end GSpacesAndSelfInverse

/-! ### 3. Roelcke uniform continuity of bi-equivariant maps -/

section RoelckeUniformContinuity

/-- If $u$ is an equiuniformity on $X$ for two actions $\theta$ and $\theta'$ of a topological
group $G$, and a (not assumed continuous) map $f : G \to X$ intertwines left multiplication with
$\theta$ and right-inverse multiplication $(g, h) \mapsto h g^{-1}$ with $\theta'$, then $f$ is
uniformly continuous from `(G, IsTopologicalGroup.roelckeUniformSpace G)` to `(X, u)`. -/
theorem uniformContinuous_roelcke_of_two_actions {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {u : UniformSpace X} {θ θ' : G → X → X}
    (hu : @IsEquiuniformity G X _ _ ⟨θ⟩ u) (hu' : @IsEquiuniformity G X _ _ ⟨θ'⟩ u)
    {f : G → X} (hf : ∀ g h : G, f (g * h) = θ g (f h))
    (hf' : ∀ g h : G, f (h * g⁻¹) = θ' g (f h)) :
    UniformContinuous[IsTopologicalGroup.roelckeUniformSpace G, u] f :=
  @TopologicalSpace.uniformContinuous_roelcke_of_biEquivariant G X _ _ _ ⟨θ⟩ ⟨θ'⟩ u hu hu' f hf hf'

/-- Compatible-topology formulation: if $u$ induces the topology of $X$ and is an equiuniformity
for both $\theta$ and $\theta'$, then any bi-equivariant map $f : G \to X$ (not assumed continuous
a priori) is Roelcke-uniformly continuous and therefore continuous. -/
theorem uniformContinuous_and_continuous_roelcke_of_two_actions {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] {u : UniformSpace X}
    {θ θ' : G → X → X} (htop : u.toTopologicalSpace = ‹TopologicalSpace X›)
    (hu : @IsEquiuniformity G X _ _ ⟨θ⟩ u) (hu' : @IsEquiuniformity G X _ _ ⟨θ'⟩ u)
    {f : G → X} (hf : ∀ g h : G, f (g * h) = θ g (f h))
    (hf' : ∀ g h : G, f (h * g⁻¹) = θ' g (f h)) :
    UniformContinuous[IsTopologicalGroup.roelckeUniformSpace G, u] f ∧ Continuous f := by
  have huc := uniformContinuous_roelcke_of_two_actions hu hu' hf hf'
  have hc : @Continuous G X (IsTopologicalGroup.roelckeUniformSpace G).toTopologicalSpace
      u.toTopologicalSpace f :=
    @UniformContinuous.continuous G X (IsTopologicalGroup.roelckeUniformSpace G) u f huc
  rw [IsTopologicalGroup.roelckeUniformSpace_toTopologicalSpace_eq G, htop] at hc
  exact ⟨huc, hc⟩

/-- First part of the involution corollary: if a (not necessarily continuous) map $f : G \to X$
intertwines left multiplication with `•` and commutes with group inversion on $G$ and $s$ on $X$,
then $f$ intertwines right-inverse multiplication $(g, h) \mapsto h g^{-1}$ with the inverse action
$\theta^* = \mathrm{invAction}(s, \cdot \bullet \cdot)$. -/
theorem map_rightInvAction_of_commutesWithSelfInverse {G X : Type*} [Group G] [SMul G X]
    {s : X → X} {f : G → X} (hf_eq : ∀ g h : G, f (g * h) = g • f h)
    (hf_comm : CommutesWithSelfInverse (Inv.inv : G → G) s f) (g h : G) :
    f (h * g⁻¹) = invAction s (· • ·) g (f h) := by
  have hstep := map_invAction_of_commutesWithSelfInverse (θX := leftAction G) (θY := (· • ·))
    (fun a b ↦ by rw [leftAction_apply]; exact hf_eq a b) hf_comm g h
  rwa [invAction_inv_leftAction G, rightInvAction_apply] at hstep

/-- Full involution corollary: if $f : G \to X$ (not assumed continuous) is left-equivariant and
commutes with group inversion and $s : X \to X$, and $u$ is a compatible equiuniformity on $X$ for
both `•` and `invAction s (· • ·)`, then $f$ is equivariant for the inverse actions, uniformly
continuous with respect to the Roelcke uniformity on $G$, and continuous. -/
theorem uniformContinuous_and_continuous_roelcke_of_commutesWithSelfInverse {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [SMul G X]
    {s : X → X} {u : UniformSpace X} (htop : u.toTopologicalSpace = ‹TopologicalSpace X›)
    (hu : IsEquiuniformity G u)
    (hu_inv : @IsEquiuniformity G X _ _ ⟨invAction s (· • ·)⟩ u)
    {f : G → X} (hf_eq : ∀ g h : G, f (g * h) = g • f h)
    (hf_comm : CommutesWithSelfInverse (Inv.inv : G → G) s f) :
    (∀ g h : G, f (h * g⁻¹) = invAction s (· • ·) g (f h)) ∧
      UniformContinuous[IsTopologicalGroup.roelckeUniformSpace G, u] f ∧
      Continuous f := by
  have hf_inv := map_rightInvAction_of_commutesWithSelfInverse hf_eq hf_comm
  exact ⟨hf_inv, uniformContinuous_and_continuous_roelcke_of_two_actions htop hu hu_inv hf_eq
    hf_inv⟩

end RoelckeUniformContinuity

/-! ### 4. Coincidence of group, compact-open, and pointwise topologies -/

section FunctionSpaceTopologies

/-- Topology of pointwise convergence $\tau_p$ on $G$ induced by an action map
$\alpha : G \to Y \to Y$ into `Y → Y` equipped with the Tychonoff product topology. -/
@[instance_reducible]
def actionPointwiseTopology {G Y : Type*} [TopologicalSpace Y] (α : G → Y → Y) :
    TopologicalSpace G :=
  TopologicalSpace.induced (fun g : G ↦ fun y : Y ↦ α g y) Pi.topologicalSpace

theorem actionPointwiseTopology_def {G Y : Type*} [TopologicalSpace Y] (α : G → Y → Y) :
    actionPointwiseTopology α =
      TopologicalSpace.induced (fun g : G ↦ fun y : Y ↦ α g y) Pi.topologicalSpace := by
  rfl

/-- Compact-open topology $\tau_{co}$ on $G$ induced by a slicewise continuous action map
$\alpha : G \to Y \to Y$ into `C(Y, Y)` equipped with `ContinuousMap.compactOpen`. -/
@[instance_reducible]
def actionCompactOpenTopology {G Y : Type*} [TopologicalSpace Y] (α : G → Y → Y)
    (hα : ∀ g : G, Continuous (α g)) : TopologicalSpace G :=
  TopologicalSpace.induced (fun g : G ↦ (⟨α g, hα g⟩ : C(Y, Y))) ContinuousMap.compactOpen

theorem actionCompactOpenTopology_def {G Y : Type*} [TopologicalSpace Y] (α : G → Y → Y)
    (hα : ∀ g : G, Continuous (α g)) :
    actionCompactOpenTopology α hα =
      TopologicalSpace.induced (fun g : G ↦ (⟨α g, hα g⟩ : C(Y, Y))) ContinuousMap.compactOpen := by
  rfl

/-- Subbasis characterization of `actionCompactOpenTopology` via sets
$[K, O] = \{g \in G \mid \alpha(g, K) \subseteq O\}$ for compact $K \subseteq Y$ and open
$O \subseteq Y$. -/
theorem actionCompactOpenTopology_eq_generateFrom {G Y : Type*} [TopologicalSpace Y]
    (α : G → Y → Y) (hα : ∀ g : G, Continuous (α g)) :
    actionCompactOpenTopology α hα =
      TopologicalSpace.generateFrom
        {S : Set G | ∃ (K O : Set Y), IsCompact K ∧ IsOpen O ∧ S = {g : G | MapsTo (α g) K O}} := by
  rw [actionCompactOpenTopology_def, ContinuousMap.compactOpen_eq, induced_generateFrom_eq]
  congr 1
  ext S
  simp only [mem_image, mem_image2]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨K, hK, O, hO, rfl⟩, rfl⟩
    exact ⟨K, O, hK, hO, rfl⟩
  · rintro ⟨K, O, hK, hO, rfl⟩
    exact ⟨{f : C(Y, Y) | MapsTo f K O}, ⟨K, hK, O, hO, rfl⟩, rfl⟩

/-- Subbasis characterization of `actionPointwiseTopology` via sets
$[y, O] = \{g \in G \mid \alpha(g, y) \in O\}$ for $y \in Y$ and open $O \subseteq Y$. -/
theorem actionPointwiseTopology_eq_generateFrom {G Y : Type*} [TopologicalSpace Y]
    (α : G → Y → Y) :
    actionPointwiseTopology α =
      TopologicalSpace.generateFrom
        {S : Set G | ∃ (y : Y) (O : Set Y), IsOpen O ∧ S = {g : G | α g y ∈ O}} := by
  rw [actionPointwiseTopology_def, induced_to_pi]
  apply le_antisymm
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro S ⟨y, O, hO, rfl⟩
    let F : Y → TopologicalSpace G := fun z ↦
      TopologicalSpace.induced (fun g : G ↦ α g z) inferInstance
    exact @Continuous.isOpen_preimage G G (⨅ z, F z) (F y) id
      (continuous_id_iff_le.mpr (iInf_le F y)) ((fun g : G ↦ α g y) ⁻¹' O) (isOpen_induced hO)
  · refine le_iInf fun y ↦ ?_
    rintro S ⟨O, hO, rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨y, O, hO, rfl⟩

/-- Every $\tau_p$-open set is $\tau_{co}$-open ($\tau_p \subseteq \tau_{co}$, i.e.
`actionCompactOpenTopology α hα ≤ actionPointwiseTopology α` in the topological lattice). -/
theorem actionCompactOpenTopology_le_actionPointwiseTopology {G Y : Type*} [TopologicalSpace Y]
    (α : G → Y → Y) (hα : ∀ g : G, Continuous (α g)) :
    actionCompactOpenTopology α hα ≤ actionPointwiseTopology α := by
  rw [actionPointwiseTopology_eq_generateFrom, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  rintro S ⟨y, O, hO, rfl⟩
  rw [actionCompactOpenTopology_eq_generateFrom]
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨{y}, O, isCompact_singleton, hO, ?_⟩
  ext g
  simp [MapsTo]

/-- Any jointly continuous action $\alpha : (G, \tau) \times Y \to Y$ induces a continuous curry map
into `C(Y, Y)`, so every $\tau_{co}$-open set is $\tau$-open ($\tau \le \tau_{co}$). -/
theorem le_actionCompactOpenTopology_of_continuous_uncurry {G Y : Type*} [τ : TopologicalSpace G]
    [TopologicalSpace Y] {α : G → Y → Y} (hcont : Continuous (Function.uncurry α))
    (hα : ∀ g : G, Continuous (α g)) :
    τ ≤ actionCompactOpenTopology α hα := by
  rw [actionCompactOpenTopology_def, ← continuous_iff_le_induced]
  exact ContinuousMap.continuous_of_continuous_uncurry _ hcont

/-- Continuity of left multiplication `leftAction G g : G → G` for each $g \in G$. -/
theorem continuous_leftAction (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) : Continuous (leftAction G g) := by
  rw [leftAction_def]
  exact continuous_const_mul g

/-- Joint continuity of `leftAction G` on $G \times G$. -/
theorem continuous_uncurry_leftAction (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Continuous (Function.uncurry (leftAction G)) := by
  rw [leftAction_def]
  exact continuous_mul

/-- Step (i): for a topological group $(G, \tau)$ acting on itself by left multiplication, the
original topology $\tau$, the compact-open topology $\tau^G_{co}$, and the pointwise convergence
topology $\tau^G_p$ all coincide. -/
theorem eq_actionCompactOpen_and_pointwise_self (G : Type*) [Group G] [τ : TopologicalSpace G]
    [IsTopologicalGroup G] :
    τ = actionCompactOpenTopology (leftAction G) (continuous_leftAction G) ∧
      τ = actionPointwiseTopology (leftAction G) := by
  have h1 : τ ≤ actionCompactOpenTopology (leftAction G) (continuous_leftAction G) :=
    le_actionCompactOpenTopology_of_continuous_uncurry (continuous_uncurry_leftAction G) _
  have h2 : actionCompactOpenTopology (leftAction G) (continuous_leftAction G) ≤
      actionPointwiseTopology (leftAction G) :=
    actionCompactOpenTopology_le_actionPointwiseTopology _ _
  have h3 : actionPointwiseTopology (leftAction G) ≤ τ := by
    rw [actionPointwiseTopology_def, induced_to_pi]
    refine (iInf_le _ (1 : G)).trans ?_
    have hid : (fun g : G ↦ leftAction G g 1) = id := by ext g; simp
    rw [hid, induced_id]
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm (h1.trans h2) h3⟩

/-- Step (ii): for any $G$-compactification $C$ of a topological group $(G, \tau)$, the group
topology $\tau$ coincides with both the compact-open topology $\tau^{bG}_{co}$ and the pointwise
convergence topology $\tau^{bG}_p$ of the extended action `hC.action` on $C$. -/
theorem IsGCompactification.eq_actionCompactOpen_and_pointwise {G : Type u} [Group G]
    [τ : TopologicalSpace G] [IsTopologicalGroup G] {C : HausdorffCompactification G}
    (hC : IsGCompactification C) :
    τ = actionCompactOpenTopology hC.action hC.continuous_action ∧
      τ = actionPointwiseTopology hC.action := by
  have h1 : τ ≤ actionCompactOpenTopology hC.action hC.continuous_action :=
    le_actionCompactOpenTopology_of_continuous_uncurry hC.continuous_uncurry_action _
  have h2 : actionCompactOpenTopology hC.action hC.continuous_action ≤
      actionPointwiseTopology hC.action :=
    actionCompactOpenTopology_le_actionPointwiseTopology _ _
  have h3 : actionPointwiseTopology hC.action ≤ τ := by
    refine le_trans ?_ (eq_actionCompactOpen_and_pointwise_self G).2.ge
    rw [actionPointwiseTopology_def, actionPointwiseTopology_def, induced_to_pi, induced_to_pi]
    refine le_iInf fun x : G ↦ (iInf_le _ (C.emb x)).trans ?_
    have heq : (fun g : G ↦ hC.action g (C.emb x)) =
        C.emb ∘ (fun g : G ↦ leftAction G g x) := by
      ext g; rw [Function.comp_apply, leftAction_apply, hC.action_emb]
    rw [heq, ← induced_compose, ← C.isDenseEmbedding_emb.isInducing.eq_induced]
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm (h1.trans h2) h3⟩

/-- Restriction $\tilde\alpha_X : G \to X \to X$ of the extended action on a $G$-compactification
`C` to a $G$-invariant subset $X \subseteq C$. -/
noncomputable def IsGCompactification.restrictAction {G : Type u} [Group G] [TopologicalSpace G]
    {C : HausdorffCompactification G} (hC : IsGCompactification C) {X : Set C}
    (hinv : ∀ (g : G), ∀ x ∈ X, hC.action g x ∈ X) (g : G) (x : X) : X :=
  ⟨hC.action g x.1, hinv g x.1 x.2⟩

theorem IsGCompactification.restrictAction_def {G : Type u} [Group G] [TopologicalSpace G]
    {C : HausdorffCompactification G} (hC : IsGCompactification C) {X : Set C}
    (hinv : ∀ (g : G), ∀ x ∈ X, hC.action g x ∈ X) :
    hC.restrictAction hinv = fun g x ↦ ⟨hC.action g x.1, hinv g x.1 x.2⟩ := by
  rfl

@[simp, grind =] theorem IsGCompactification.coe_restrictAction {G : Type u} [Group G]
    [TopologicalSpace G] {C : HausdorffCompactification G} (hC : IsGCompactification C)
    {X : Set C} (hinv : ∀ (g : G), ∀ x ∈ X, hC.action g x ∈ X) (g : G) (x : X) :
    ((hC.restrictAction hinv g x : X) : C) = hC.action g x.1 := by
  rfl

/-- Joint continuity of `hC.restrictAction hinv` on $G \times X$. -/
theorem IsGCompactification.continuous_uncurry_restrictAction {G : Type u} [Group G]
    [TopologicalSpace G] {C : HausdorffCompactification G} (hC : IsGCompactification C)
    {X : Set C} (hinv : ∀ (g : G), ∀ x ∈ X, hC.action g x ∈ X) :
    Continuous (Function.uncurry (hC.restrictAction hinv)) :=
  (hC.continuous_uncurry_action.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Slicewise continuity of `hC.restrictAction hinv g : X → X`. -/
theorem IsGCompactification.continuous_restrictAction {G : Type u} [Group G] [TopologicalSpace G]
    {C : HausdorffCompactification G} (hC : IsGCompactification C) {X : Set C}
    (hinv : ∀ (g : G), ∀ x ∈ X, hC.action g x ∈ X) (g : G) :
    Continuous (hC.restrictAction hinv g) :=
  ((hC.continuous_action g).comp continuous_subtype_val).subtype_mk _

@[simp] theorem IsGCompactification.restrictAction_one {G : Type u} [Group G] [TopologicalSpace G]
    {C : HausdorffCompactification G} (hC : IsGCompactification C) {X : Set C}
    (hinv : ∀ (g : G), ∀ x ∈ X, hC.action g x ∈ X) (x : X) :
    hC.restrictAction hinv 1 x = x :=
  Subtype.ext (hC.action_one x.1)

@[simp] theorem IsGCompactification.restrictAction_mul {G : Type u} [Group G] [TopologicalSpace G]
    {C : HausdorffCompactification G} (hC : IsGCompactification C) {X : Set C}
    (hinv : ∀ (g : G), ∀ x ∈ X, hC.action g x ∈ X) (g h : G) (x : X) :
    hC.restrictAction hinv (g * h) x = hC.restrictAction hinv g (hC.restrictAction hinv h x) :=
  Subtype.ext (hC.action_mul g h x.1)

/-- Step (iii): for any topological group $(G, \tau)$, $G$-compactification $C$ of $G$, and
$G$-invariant subset $X \subseteq C$ containing `Set.range C.emb`, the group topology $\tau$
coincides with both the compact-open topology $\tau^X_{co}$ and the pointwise convergence topology
$\tau^X_p$ of the restricted action on $X$; consequently $(G, \tau^X_{co})$ and $(G, \tau^X_p)$ are
topological groups acting continuously on $X$. -/
theorem IsGCompactification.eq_actionCompactOpen_and_pointwise_of_invariant {G : Type u} [Group G]
    [τ : TopologicalSpace G] [IsTopologicalGroup G] {C : HausdorffCompactification G}
    (hC : IsGCompactification C) {X : Set C} (hGX : Set.range C.emb ⊆ X)
    (hinv : ∀ (g : G), ∀ x ∈ X, hC.action g x ∈ X) :
    τ = actionCompactOpenTopology (hC.restrictAction hinv) (hC.continuous_restrictAction hinv) ∧
      τ = actionPointwiseTopology (hC.restrictAction hinv) ∧
      @IsTopologicalGroup G
        (actionCompactOpenTopology (hC.restrictAction hinv)
          (hC.continuous_restrictAction hinv)) _ ∧
      @Continuous (G × X) X
        (@instTopologicalSpaceProd G X
          (actionCompactOpenTopology (hC.restrictAction hinv)
            (hC.continuous_restrictAction hinv)) _) _
        (Function.uncurry (hC.restrictAction hinv)) ∧
      @IsTopologicalGroup G (actionPointwiseTopology (hC.restrictAction hinv)) _ ∧
      @Continuous (G × X) X
        (@instTopologicalSpaceProd G X (actionPointwiseTopology (hC.restrictAction hinv)) _) _
        (Function.uncurry (hC.restrictAction hinv)) := by
  -- Subbase comparison [K, O] = [K̃, Õ] showing τ^X_{co} ⊆ τ^{bG}_{co} = τ (τ ≤ τ_co)
  have h1 : τ ≤
      actionCompactOpenTopology (hC.restrictAction hinv) (hC.continuous_restrictAction hinv) := by
    refine hC.eq_actionCompactOpen_and_pointwise.1.le.trans ?_
    rw [actionCompactOpenTopology_eq_generateFrom (hC.restrictAction hinv),
      TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro S ⟨K, O, hK, hO, rfl⟩
    rcases isOpen_induced_iff.mp hO with ⟨O_tilde, hO_tilde, rfl⟩
    rw [actionCompactOpenTopology_eq_generateFrom hC.action]
    refine TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨(Subtype.val : X → C) '' K, O_tilde, hK.image continuous_subtype_val, hO_tilde, ?_⟩
    ext g
    simp [MapsTo]
  have h2 :
      actionCompactOpenTopology (hC.restrictAction hinv) (hC.continuous_restrictAction hinv) ≤
        actionPointwiseTopology (hC.restrictAction hinv) :=
    actionCompactOpenTopology_le_actionPointwiseTopology _ _
  -- Pointwise restriction τ = τ^G_p ⊆ τ^X_p (τ_p ≤ τ)
  have h3 : actionPointwiseTopology (hC.restrictAction hinv) ≤ τ := by
    refine le_trans ?_ (eq_actionCompactOpen_and_pointwise_self G).2.ge
    rw [actionPointwiseTopology_def, actionPointwiseTopology_def, induced_to_pi, induced_to_pi]
    refine le_iInf fun x : G ↦ ?_
    let xX : X := ⟨C.emb x, hGX ⟨x, rfl⟩⟩
    refine (iInf_le _ xX).trans ?_
    have heq : Subtype.val ∘ (fun g : G ↦ hC.restrictAction hinv g xX) =
        C.emb ∘ (fun g : G ↦ leftAction G g x) := by
      ext g
      rw [Function.comp_apply, Function.comp_apply, leftAction_apply, hC.coe_restrictAction,
        hC.action_emb]
    change TopologicalSpace.induced (fun g : G ↦ hC.restrictAction hinv g xX)
        (TopologicalSpace.induced Subtype.val inferInstance) ≤
      TopologicalSpace.induced (fun g : G ↦ leftAction G g x) τ
    rw [induced_compose, heq, ← induced_compose, ← C.isDenseEmbedding_emb.isInducing.eq_induced]
  have hco : τ =
      actionCompactOpenTopology (hC.restrictAction hinv) (hC.continuous_restrictAction hinv) :=
    le_antisymm h1 (h2.trans h3)
  have hp : τ = actionPointwiseTopology (hC.restrictAction hinv) :=
    le_antisymm (h1.trans h2) h3
  have hcont := hC.continuous_uncurry_restrictAction hinv
  refine ⟨hco, hp, ?_, ?_, ?_, ?_⟩
  · rwa [← hco]
  · rwa [← hco]
  · rwa [← hp]
  · rwa [← hp]

end FunctionSpaceTopologies

/-! ### 5. Vietoris hyperspace actions, self-inverse maps, and proper surjections -/

section Hyperspace

/-- For any continuous self-inverse map $s : X \to X$, the induced hyperspace map
$H_s = \mathrm{Compacts.map}(s) : \mathrm{Compacts}(X) \to \mathrm{Compacts}(X)$ is self-inverse. -/
theorem isSelfInverse_compactsMap {X : Type*} [TopologicalSpace X] {s : X → X}
    (hs : Continuous s) (hinv : IsSelfInverse s) :
    IsSelfInverse (Compacts.map s hs) :=
  isSelfInverse_iff.mpr (Compacts.involutive_map hs hinv.involutive)

/-- If $(G, X, \theta)$ is a compact Hausdorff $G$-space, then the induced action
$\theta^H = \mathrm{Compacts.smulMap}$ on the Vietoris hyperspace `Compacts X` is a continuous left
$G$-action on the compact Hausdorff space `Compacts X`. -/
theorem compacts_smulMap_isCompactGSpace {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] :
    CompactSpace (Compacts X) ∧ T2Space (Compacts X) ∧
      (∀ K : Compacts X, Compacts.smulMap (1 : G) K = K) ∧
      (∀ (g h : G) (K : Compacts X),
        Compacts.smulMap (g * h) K = Compacts.smulMap g (Compacts.smulMap h K)) ∧
      Continuous (fun p : G × Compacts X ↦ Compacts.smulMap p.1 p.2) :=
  ⟨inferInstance, inferInstance, Compacts.one_smulMap, Compacts.mul_smulMap,
    Compacts.continuous_smulMap⟩

/-- Commutation of hyperspace lifting and inverse actions: $(\theta^H)^* = (\theta^*)^H$, i.e.
conjugating `Compacts.smulMap` by `Compacts.map s` coincides with the hyperspace action
`Compacts.involutiveConjSmulMap s hs` induced by $\theta^*$. -/
theorem invAction_compacts_smulMap_eq {G X : Type*} [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] {s : X → X} (hs : Continuous s) :
    invAction (Compacts.map s hs) (Compacts.smulMap (G := G) (X := X)) =
      Compacts.involutiveConjSmulMap s hs := by
  ext g A : 2
  rw [invAction_apply, Compacts.map_smulMap_map_eq_involutiveConjSmulMap]

/-- Underlying-set formula for $(\theta^H)^*(g, A)$ on `Compacts X`. -/
theorem coe_invAction_compacts_smulMap {G X : Type*} [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] {s : X → X} (hs : Continuous s) (g : G) (A : Compacts X) :
    ((invAction (Compacts.map s hs) (Compacts.smulMap (G := G) (X := X)) g A : Compacts X) :
      Set X) = invAction s (· • ·) g '' (A : Set X) := by
  rw [invAction_compacts_smulMap_eq, Compacts.coe_involutiveConjSmulMap]
  congr 1
  ext x
  rw [Compacts.involutiveConjSMul_apply, invAction_apply]

/-- Slicewise continuity of the inverse scalar action `TopologicalSpace.invActionSMul G s`. -/
theorem continuousConstSMul_invActionSMul {G X : Type*} [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] {s : X → X} (hs : Continuous s) :
    @ContinuousConstSMul G X _ (TopologicalSpace.invActionSMul G s) :=
  @ContinuousConstSMul.mk G X _ (TopologicalSpace.invActionSMul G s) fun g ↦ by
    change Continuous (fun x : X ↦ @SMul.smul G X (TopologicalSpace.invActionSMul G s) g x)
    have h : (fun x : X ↦ @SMul.smul G X (TopologicalSpace.invActionSMul G s) g x) =
        s ∘ (g • ·) ∘ s := funext fun x ↦ TopologicalSpace.invActionSMul_smul s g x
    rw [h]
    exact hs.comp ((continuous_const_smul g).comp hs)

/-- Direct `Compacts.smulMap` formulation of $(\theta^H)^* = (\theta^*)^H$ for a $G$-space $X$
with continuous self-map $s$. -/
theorem invAction_compacts_smulMap_eq_smulMap {G X : Type*} [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] {s : X → X} (hs : Continuous s) :
    invAction (Compacts.map s hs) (Compacts.smulMap (G := G) (X := X)) =
      @Compacts.smulMap G X _ (TopologicalSpace.invActionSMul G s)
        (continuousConstSMul_invActionSMul hs) := by
  ext g A : 2
  apply SetLike.coe_injective
  rw [coe_invAction_compacts_smulMap,
    @Compacts.coe_smulMap G X _ (TopologicalSpace.invActionSMul G s)
      (continuousConstSMul_invActionSMul hs)]
  congr 1
  ext y
  change invAction s (· • ·) g y = @SMul.smul G X (TopologicalSpace.invActionSMul G s) g y
  rw [invAction_apply, TopologicalSpace.invActionSMul_smul]

/-- Part (A) of the hyperspace map theorem: if $\varphi : X \to Y$ is a continuous surjection from a
compact space $X$ onto a Hausdorff space $Y$, then the induced map
$H_\varphi = \mathrm{Compacts.map}(\varphi) : \mathrm{Compacts}(X) \to \mathrm{Compacts}(Y)$ is
surjective and proper (perfect). -/
theorem compactsMap_surjective_and_isProperMap {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {φ : X → Y} (hφ : Continuous φ) (hsurj : Surjective φ) :
    Surjective (Compacts.map φ hφ) ∧ IsProperMap (Compacts.map φ hφ) :=
  ⟨Compacts.surjective_map_of_surjective hφ hsurj, Compacts.isProperMap_map_of_compact hφ⟩

/-- Part (B) of the hyperspace map theorem: if $\varphi : X \to Y$ is a continuous $G$-equivariant
map, then $H_\varphi = \mathrm{Compacts.map}(\varphi)$ is $G$-equivariant for the induced actions
$\theta_X^H$ and $\theta_Y^H$. -/
theorem compactsMap_smulMap_equivariant {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [ContinuousConstSMul G X] [SMul G Y] [ContinuousConstSMul G Y]
    {φ : X → Y} (hφ : Continuous φ) (heq : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (g : G) (A : Compacts X) :
    Compacts.map φ hφ (Compacts.smulMap g A) = Compacts.smulMap g (Compacts.map φ hφ A) :=
  Compacts.map_smulMap hφ heq g A

/-- Part (C) of the hyperspace map theorem: if $\varphi : X \to Y$ is continuous and commutes with
continuous self-maps $s_X$ and $s_Y$, then $H_\varphi = \mathrm{Compacts.map}(\varphi)$ commutes
with $H_{s_X}$ and $H_{s_Y}$. -/
theorem commutesWithSelfInverse_compactsMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {sX : X → X} {sY : Y → Y} (hsX : Continuous sX) (hsY : Continuous sY)
    {φ : X → Y} (hφ : Continuous φ) (hcomm : CommutesWithSelfInverse sX sY φ) :
    CommutesWithSelfInverse (Compacts.map sX hsX) (Compacts.map sY hsY) (Compacts.map φ hφ) :=
  commutesWithSelfInverse_iff.mpr (Compacts.map_involutive_comm hsX hsY hφ hcomm.comp_eq)

/-- Part (D) of the hyperspace map theorem: if a continuous $G$-equivariant map $\varphi : X \to Y$
commutes with continuous self-maps $s_X$ and $s_Y$, then $H_\varphi$ (`Compacts.map φ hφ`) is
$G$-equivariant with respect to the inverse hyperspace actions $(\theta_X^H)^*$ and
$(\theta_Y^H)^*$. -/
theorem compactsMap_invAction_smulMap_equivariant {G X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SMul G X] [ContinuousConstSMul G X] [SMul G Y] [ContinuousConstSMul G Y]
    {sX : X → X} {sY : Y → Y} (hsX : Continuous sX) (hsY : Continuous sY)
    {φ : X → Y} (hφ : Continuous φ) (heq : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (hcomm : CommutesWithSelfInverse sX sY φ) (g : G) (A : Compacts X) :
    Compacts.map φ hφ (invAction (Compacts.map sX hsX) Compacts.smulMap g A) =
      invAction (Compacts.map sY hsY) Compacts.smulMap g (Compacts.map φ hφ A) :=
  map_invAction_of_commutesWithSelfInverse (compactsMap_smulMap_equivariant hφ heq)
    (commutesWithSelfInverse_compactsMap hsX hsY hφ hcomm) g A

end Hyperspace

end Papers.arxiv_2507_10353
