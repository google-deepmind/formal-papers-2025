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

public import PaperLib.Dynamics.Minimal.EllisSemigroup.Basic
public import PaperLib.Topology.Algebra.RightTopologicalSemigroup
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactification.Equivariant
public import PaperLib.Topology.Compactification.Poset
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Papers.arxiv_2507_10353.Defs

import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.Pi

/-!
# Ellis Compactifications and the Ellis Poset Epimorphism

This module formalizes the construction and order-theoretic properties of Ellis compactifications
of a topological group $G$ from K. L. Kozlov and A. G. Leiderman, *"On two methods of constructing
compactifications of topological groups"* (`arXiv:2507.10353v2`), under standard Lean axioms.

Given a $G$-space $(G, X, \theta)$, the Tychonoff product $X^X$ (`X → X` / `Function.End X`) is a
right topological monoid under composition and carries the continuous diagonal $G$-action
$\theta_{\Delta X}(g, f)(x) = \theta(g, f(x))$. Every morphism of $G$-compactifications
$\varphi : b'X \to bX$ induces a continuous $G$-equivariant map
$\Phi : (b'X)^{b'X} \to (bX)^{bX}$ via any right-inverse section $\sigma : bX \to b'X$ selecting
one representative per $\varphi$-fiber. For a $G$-compactification $bG$ of $G$, the action map
$\imath_{bG} : G \to (bG)^{bG}$ is automatically a topological embedding and monoid homomorphism,
and its closure $\mathfrak{E}(bG) = \mathrm{cl}(\imath_{bG}(G))$ (`MulAction.EllisSemigroup G bG`)
is an Ellis compactification of $G$. Passing to equivalence classes yields an idempotent,
inflationary, monotone poset epimorphism
$\mathfrak{E} : \mathbb{G}(G) \to \mathbb{E}(G)$ (`ellisPosetMap`) whose fixed points are
precisely the Ellis compactifications, and identifies the maximal $G$-compactification
$\beta_G G$ (`MaximalGCompactification`) as the greatest element of both $\mathbb{G}(G)$ and
$\mathbb{E}(G)$.

## Main declarations

- `Papers.arxiv_2507_10353.postcompSelfMap`,
  `Papers.arxiv_2507_10353.precompSectionMap`,
  `Papers.arxiv_2507_10353.inducedSelfMap`: the Tychonoff product maps
  $\varphi^{X'} : (X')^{X'} \to X^{X'}$, $\varphi_\sigma : X^{X'} \to X^X$, and
  $\Phi = \varphi_\sigma \circ \varphi^{X'} : (X')^{X'} \to X^X$, with continuity and
  $G$-equivariance.
- `Papers.arxiv_2507_10353.diagAction`,
  `Papers.arxiv_2507_10353.continuous_uncurry_diagAction`,
  `Papers.arxiv_2507_10353.continuousSMul_pi`: diagonal action $\theta_{\Delta X}$ on $X^X$ and
  joint continuity.
- `Papers.arxiv_2507_10353.actionToSelfMap`,
  `Papers.arxiv_2507_10353.actionEndMonoidHom`,
  `Papers.arxiv_2507_10353.isEmbedding_actionToSelfMap`,
  `Papers.arxiv_2507_10353.actionEndRangeMulEquiv`,
  `Papers.arxiv_2507_10353.actionEndRangeHomeomorph`: topological and algebraic properties of
  $\imath_X : G \to X^X$ under the pointwise convergence topology $\tau_p$.
- `Papers.arxiv_2507_10353.IsGCompactification.isEmbedding_action`,
  `Papers.arxiv_2507_10353.IsGCompactification.topologicalSpace_eq_induced_action`,
  `Papers.arxiv_2507_10353.ellisEnvelope`,
  `Papers.arxiv_2507_10353.isEllisCompactification_ellisEnvelope`: automatic $\tau = \tau_p$
  embedding on any $G$-compactification of $G$ and bundled Ellis envelope $\mathfrak{E}(bG)$.
- `Papers.arxiv_2507_10353.ellisPosetMap`,
  `Papers.arxiv_2507_10353.ellisOrderHom`,
  `Papers.arxiv_2507_10353.ellisPosetMap_mono`,
  `Papers.arxiv_2507_10353.le_ellisPosetMap`,
  `Papers.arxiv_2507_10353.ellisPosetMap_idem`,
  `Papers.arxiv_2507_10353.ellisPosetMap_surjective`,
  `Papers.arxiv_2507_10353.ellisPosetMap_properties`,
  `Papers.arxiv_2507_10353.isEllisCompactificationClass_iff_ellisPosetMap_eq`: the Ellis poset
  epimorphism $\mathfrak{E} : \mathbb{G}(G) \to \mathbb{E}(G)$ and its fixed-point criterion.
- `Papers.arxiv_2507_10353.isGCompactification_maximalGCompactification`,
  `Papers.arxiv_2507_10353.isEllisCompactification_maximalGCompactification`,
  `Papers.arxiv_2507_10353.GCompactificationPoset.instOrderTop`,
  `Papers.arxiv_2507_10353.EllisCompactificationPoset.instOrderTop`,
  `Papers.arxiv_2507_10353.ellisPosetMap_top`: maximality of $\beta_G G$ in $\mathbb{G}(G)$ and
  $\mathbb{E}(G)$.

## Source correspondence

- `versionArchivKozLiedII.tex` (`arXiv:2507.10353v2`):
  - Section 2.3: `IsGCompactification.isEmbedding_action`,
    `IsGCompactification.topologicalSpace_eq_induced_action`.
  - Section 3.2 (Remark on $\beta_G G$) and Section 3.3 (Proposition on maps of
    $G$-compactifications): `hom_action_eq`, `isGCompactification_maximalGCompactification`,
    `isEllisCompactification_maximalGCompactification`, `GCompactificationPoset.instOrderTop`,
    `EllisCompactificationPoset.instOrderTop`.
  - Section 4 (Ellis compactifications):
    - Right topological monoid $X^X$ and induced product map $\Phi$:
      `isRightTopologicalSemigroup_end`, `continuous_comp_right`, `postcompSelfMap`,
      `precompSectionMap`, `inducedSelfMap`, `continuous_inducedSelfMap`, `inducedSelfMap_smul`,
      `inducedSelfMap_action_eq`.
    - Proposition (de Vries diagonal action $\theta_{\Delta X}$): `diagAction`,
      `continuous_uncurry_diagAction`, `continuousSMul_pi`.
    - Proposition ($\imath_X : G \to X^X$ under $\tau_p$): `actionToSelfMap`,
      `actionEndMonoidHom`, `isEmbedding_actionToSelfMap`, `actionEndRangeMulEquiv`,
      `actionEndRangeHomeomorph`, `smul_pi_eq_comp_actionToSelfMap`, `actionToSelfMap_equivariant`.
    - Theorem `\label{thm1}`: `ellisEnvelope`, `isEllisCompactification_ellisEnvelope`,
      `ellisPosetMap`, `ellisPosetMap_mono`, `le_ellisPosetMap`,
      `le_toGCompactificationPoset_ellisPosetMap`, `ellisPosetMap_toGCompactificationPoset`,
      `ellisPosetMap_idem`, `ellisPosetMap_surjective`, `ellisPosetMap_properties`.
    - Corollary `\label{idemcoin}`: `isEllisCompactificationClass_iff_ellisPosetMap_eq`,
      `mem_range_ellisCompactificationPoset_coe_iff`, `mem_range_toGCompactificationPoset_iff`,
      `isEllisCompactification_iff_nonempty_equiv_ellisEnvelope`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_10353

open TopologicalSpace

universe u v

/-! ### 1. Right topological monoid `X → X`, diagonal action, and induced map of self-maps -/

section InducedSelfMapAndDiagAction

/-- For any topological space $X$, `Function.End X` ($X^X$ under composition) is a right
topological monoid in the Tychonoff product topology. -/
theorem isRightTopologicalSemigroup_end (X : Type*) [TopologicalSpace X] :
    IsRightTopologicalSemigroup (Function.End X) := by
  exact inferInstance

/-- Right composition $f \mapsto f \circ g$ on $Y \to Z$ is continuous for the Tychonoff product
topology. -/
@[continuity]
theorem continuous_comp_right {X Y Z : Type*} [TopologicalSpace Z] (g : X → Y) :
    Continuous (fun f : Y → Z ↦ f ∘ g) := by
  exact continuous_pi fun x ↦ continuous_apply (g x)

/-- The postcomposition map $\varphi^{X'} : (X' \to X') \to (X' \to X)$ sending $f \mapsto
\varphi \circ f$. -/
def postcompSelfMap {X' X : Type*} (φ : X' → X) (f : X' → X') : X' → X := φ ∘ f

theorem postcompSelfMap_def {X' X : Type*} (φ : X' → X) :
    postcompSelfMap φ = fun f ↦ φ ∘ f := by rfl

@[simp, grind =]
theorem postcompSelfMap_apply {X' X : Type*} (φ : X' → X) (f : X' → X') (x' : X') :
    postcompSelfMap φ f x' = φ (f x') := by rfl

/-- Continuity of $\varphi^{X'} : (X' \to X') \to (X' \to X)$ when $\varphi$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_postcompSelfMap {X' X : Type*} [TopologicalSpace X'] [TopologicalSpace X]
    {φ : X' → X} (hφ : Continuous φ) : Continuous (postcompSelfMap φ) := by
  exact continuous_pi fun x' ↦ hφ.comp (continuous_apply x')

/-- The coordinate-identification / section-precomposition map
$\varphi_\sigma : (X' \to X) \to (X \to X)$ associated with a section $\sigma : X \to X'$ choosing
one representative per fiber, sending $h \mapsto h \circ \sigma$. -/
def precompSectionMap {X' X : Type*} (σ : X → X') (h : X' → X) : X → X := h ∘ σ

theorem precompSectionMap_def {X' X : Type*} (σ : X → X') :
    precompSectionMap (X := X) σ = fun h ↦ h ∘ σ := by rfl

@[simp, grind =]
theorem precompSectionMap_apply {X' X : Type*} (σ : X → X') (h : X' → X) (x : X) :
    precompSectionMap σ h x = h (σ x) := by rfl

/-- Continuity of $\varphi_\sigma : (X' \to X) \to (X \to X)$ in the Tychonoff product topology
for an arbitrary (not necessarily continuous) section $\sigma : X \to X'$. -/
@[continuity, fun_prop]
theorem continuous_precompSectionMap {X' X : Type*} [TopologicalSpace X] (σ : X → X') :
    Continuous (precompSectionMap (X := X) σ) := by
  exact continuous_pi fun x ↦ continuous_apply (σ x)

/-- If $\sigma : X \to X'$ is a right inverse to $\varphi : X' \to X$ (selecting one representative
from each equivalence class of $\ker \varphi$), then $\varphi$ restricts to a bijection from the
transversal $Y = \mathrm{range}(\sigma)$ onto $X$. -/
theorem bijOn_range_of_rightInverse {X' X : Type*} {φ : X' → X} {σ : X → X'}
    (hσ : Function.RightInverse σ φ) : Set.BijOn φ (Set.range σ) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, fun x _ ↦ ⟨σ x, ⟨x, rfl⟩, hσ x⟩⟩
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hEq
  rw [(hσ x₁).symm.trans (hEq.trans (hσ x₂))]

/-- The induced map of self-map products $\Phi = \varphi_\sigma \circ \varphi^{X'} :
(X' \to X') \to (X \to X)$ associated with $\varphi : X' \to X$ and a fiber section
$\sigma : X \to X'$, defined by $\Phi(f)(x) = \varphi(f(\sigma(x)))$. -/
def inducedSelfMap {X' X : Type*} (φ : X' → X) (σ : X → X') (f : X' → X') : X → X :=
  fun x ↦ φ (f (σ x))

theorem inducedSelfMap_def {X' X : Type*} (φ : X' → X) (σ : X → X') :
    inducedSelfMap φ σ = fun f x ↦ φ (f (σ x)) := by rfl

@[simp, grind =]
theorem inducedSelfMap_apply {X' X : Type*} (φ : X' → X) (σ : X → X') (f : X' → X') (x : X) :
    inducedSelfMap φ σ f x = φ (f (σ x)) := by rfl

/-- Factorization $\Phi = \varphi_\sigma \circ \varphi^{X'}$ of `inducedSelfMap`. -/
theorem inducedSelfMap_eq_comp {X' X : Type*} (φ : X' → X) (σ : X → X') :
    inducedSelfMap φ σ = precompSectionMap σ ∘ postcompSelfMap φ := by rfl

/-- Continuity of $\Phi : (X' \to X') \to (X \to X)$ in the Tychonoff product topology whenever
$\varphi : X' \to X$ is continuous, for any section $\sigma : X \to X'$. -/
@[continuity, fun_prop]
theorem continuous_inducedSelfMap {X' X : Type*} [TopologicalSpace X'] [TopologicalSpace X]
    {φ : X' → X} (hφ : Continuous φ) (σ : X → X') :
    Continuous (inducedSelfMap φ σ) := by
  exact continuous_pi fun x ↦ hφ.comp (continuous_apply (σ x))

/-- The diagonal left action $\theta_{\Delta X}(g, f)(x) = \theta(g, f(x))$ of $G$ on $X \to X$
induced by an action map $\theta : G \to X \to X$. -/
def diagAction {G X : Type*} (θ : G → X → X) (g : G) (f : X → X) (x : X) : X := θ g (f x)

theorem diagAction_def {G X : Type*} (θ : G → X → X) :
    diagAction θ = fun g f x ↦ θ g (f x) := by rfl

@[simp, grind =]
theorem diagAction_apply {G X : Type*} (θ : G → X → X) (g : G) (f : X → X) (x : X) :
    diagAction θ g f x = θ g (f x) := by rfl

/-- When $X$ carries `SMul G X`, `diagAction (· • ·)` coincides with the pointwise `SMul G (X → X)`
instance. -/
@[simp]
theorem diagAction_smul {G X : Type*} [SMul G X] (g : G) (f : X → X) :
    diagAction (· • · : G → X → X) g f = g • f := by rfl

/-- If $\theta : G \times X \to X$ is jointly continuous, then the diagonal action
$\theta_{\Delta X} : G \times (X \to X) \to (X \to X)$ is jointly continuous in the Tychonoff
product topology (de Vries). -/
theorem continuous_uncurry_diagAction {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    {θ : G → X → X} (hθ : Continuous (Function.uncurry θ)) :
    Continuous (Function.uncurry (diagAction θ)) := by
  exact continuous_pi fun x ↦
    hθ.comp (continuous_fst.prodMk ((continuous_apply x).comp continuous_snd))

/-- Typeclass form of de Vries's diagonal-action continuity: if $(G, X)$ has `ContinuousSMul G X`,
then $(G, X \to X)$ has `ContinuousSMul G (X → X)`. -/
theorem continuousSMul_pi (G X : Type*) [TopologicalSpace G] [TopologicalSpace X] [SMul G X]
    [ContinuousSMul G X] : ContinuousSMul G (X → X) := by
  exact ⟨continuous_uncurry_diagAction continuous_smul⟩

/-- Identity-element law for `diagAction`. -/
theorem diagAction_one {G X : Type*} [One G] {θ : G → X → X} (hone : ∀ x : X, θ 1 x = x)
    (f : X → X) : diagAction θ 1 f = f := by
  exact funext fun x ↦ hone (f x)

/-- Associativity law for `diagAction`. -/
theorem diagAction_mul {G X : Type*} [Mul G] {θ : G → X → X}
    (hmul : ∀ g h : G, ∀ x : X, θ (g * h) x = θ g (θ h x)) (g h : G) (f : X → X) :
    diagAction θ (g * h) f = diagAction θ g (diagAction θ h f) := by
  exact funext fun x ↦ hmul g h (f x)

/-- If $\varphi : X' \to X$ is $G$-equivariant, then $\varphi^{X'}$ is $G$-equivariant. -/
theorem postcompSelfMap_diagAction {G X' X : Type*} {θ' : G → X' → X'} {θ : G → X → X}
    {φ : X' → X} (hφ : ∀ (g : G) (x' : X'), φ (θ' g x') = θ g (φ x')) (g : G) (f : X' → X') :
    postcompSelfMap φ (diagAction θ' g f) = fun x' ↦ θ g (postcompSelfMap φ f x') := by
  exact funext fun x' ↦ hφ g (f x')

/-- Typeclass form of $G$-equivariance of $\varphi^{X'}$. -/
theorem postcompSelfMap_smul {G X' X : Type*} [SMul G X'] [SMul G X] {φ : X' → X}
    (hφ : ∀ (g : G) (x' : X'), φ (g • x') = g • φ x') (g : G) (f : X' → X') :
    postcompSelfMap φ (g • f) = g • postcompSelfMap φ f := by
  exact funext fun x' ↦ hφ g (f x')

/-- For any map $\sigma : X \to X'$, $\varphi_\sigma : (X' \to X) \to (X \to X)$ is
$G$-equivariant for the pointwise action on values in $X$. -/
theorem precompSectionMap_smul {G X' X : Type*} [SMul G X] (σ : X → X') (g : G) (h : X' → X) :
    precompSectionMap σ (g • h) = g • precompSectionMap σ h := by rfl

/-- If $\varphi : X' \to X$ is $G$-equivariant, then the induced map $\Phi =
\mathrm{inducedSelfMap}\ \varphi\ \sigma$ is $G$-equivariant for any map $\sigma : X \to X'$. -/
theorem inducedSelfMap_diagAction {G X' X : Type*} {θ' : G → X' → X'} {θ : G → X → X}
    {φ : X' → X} (hφ : ∀ (g : G) (x' : X'), φ (θ' g x') = θ g (φ x')) (σ : X → X') (g : G)
    (f : X' → X') :
    inducedSelfMap φ σ (diagAction θ' g f) = diagAction θ g (inducedSelfMap φ σ f) := by
  exact funext fun x ↦ hφ g (f (σ x))

/-- Typeclass form of $G$-equivariance of `inducedSelfMap`. -/
theorem inducedSelfMap_smul {G X' X : Type*} [SMul G X'] [SMul G X] {φ : X' → X}
    (hφ : ∀ (g : G) (x' : X'), φ (g • x') = g • φ x') (σ : X → X') (g : G) (f : X' → X') :
    inducedSelfMap φ σ (g • f) = g • inducedSelfMap φ σ f := by
  exact funext fun x ↦ hφ g (f (σ x))

end InducedSelfMapAndDiagAction

/-! ### 2. Embedding a group into `X → X` under the pointwise convergence topology -/

section PointwiseActionEmbedding

/-- The orbit-evaluation map $\imath_X : G \to (X \to X)$ sending
$g \mapsto (x \mapsto g \cdot x)$. -/
def actionToSelfMap (G X : Type*) [SMul G X] (g : G) (x : X) : X := g • x

theorem actionToSelfMap_def (G X : Type*) [SMul G X] :
    actionToSelfMap G X = fun g x ↦ g • x := by rfl

@[simp, grind =]
theorem actionToSelfMap_apply {G X : Type*} [SMul G X] (g : G) (x : X) :
    actionToSelfMap G X g x = g • x := by rfl

/-- When $(G, X)$ is a `MulAction`, $\imath_X$ sends $1 \in G$ to $\mathrm{id}_X$. -/
@[simp]
theorem actionToSelfMap_one (G X : Type*) [Monoid G] [MulAction G X] :
    actionToSelfMap G X 1 = id := by
  exact funext (one_smul G)

/-- When $(G, X)$ is a `MulAction`, $\imath_X(g h) = \imath_X(g) \circ \imath_X(h)$. -/
theorem actionToSelfMap_mul {G X : Type*} [Monoid G] [MulAction G X] (g h : G) :
    actionToSelfMap G X (g * h) = actionToSelfMap G X g ∘ actionToSelfMap G X h := by
  exact funext (mul_smul g h)

/-- Bundled monoid homomorphism $\imath_X : G \to^* \mathrm{End}(X)$ sending $g$ to
$x \mapsto g \cdot x$. -/
def actionEndMonoidHom (G X : Type*) [Monoid G] [MulAction G X] : G →* Function.End X where
  toFun := actionToSelfMap G X
  map_one' := actionToSelfMap_one G X
  map_mul' := actionToSelfMap_mul

theorem actionEndMonoidHom_def (G X : Type*) [Monoid G] [MulAction G X] :
    (actionEndMonoidHom G X : G → Function.End X) = actionToSelfMap G X := by rfl

@[simp, grind =]
theorem actionEndMonoidHom_apply {G X : Type*} [Monoid G] [MulAction G X] (g : G) (x : X) :
    actionEndMonoidHom G X g x = g • x := by rfl

/-- If the action of $G$ on $X$ is effective (`FaithfulSMul G X`), then
$\imath_X : G \to (X \to X)$ is injective. -/
theorem injective_actionToSelfMap (G X : Type*) [SMul G X] [FaithfulSMul G X] :
    Function.Injective (actionToSelfMap G X) := by
  exact fun _ _ h ↦ eq_of_smul_eq_smul fun x ↦ congrFun h x

/-- If the action of $G$ on $X$ is effective, then `actionEndMonoidHom G X` is injective. -/
theorem injective_actionEndMonoidHom (G X : Type*) [Monoid G] [MulAction G X] [FaithfulSMul G X] :
    Function.Injective (actionEndMonoidHom G X) := by
  exact injective_actionToSelfMap G X

/-- If the topology on $G$ coincides with the pointwise convergence topology $\tau_p$ on $X$, then
$\imath_X : G \to (X \to X)$ is a topological inducing map. -/
theorem isInducing_actionToSelfMap {G X : Type*} [tG : TopologicalSpace G] [TopologicalSpace X]
    [SMul G X] (htop : tG = TopologicalSpace.induced (actionToSelfMap G X) Pi.topologicalSpace) :
    Topology.IsInducing (actionToSelfMap G X) := by
  exact ⟨htop⟩

/-- If $(G, X)$ is an effective $G$-space whose topology on $G$ coincides with the pointwise
convergence topology $\tau_p$, then $\imath_X : G \to (X \to X)$ is a topological embedding. -/
theorem isEmbedding_actionToSelfMap {G X : Type*} [tG : TopologicalSpace G] [TopologicalSpace X]
    [SMul G X] [FaithfulSMul G X]
    (htop : tG = TopologicalSpace.induced (actionToSelfMap G X) Pi.topologicalSpace) :
    Topology.IsEmbedding (actionToSelfMap G X) := by
  exact
    { toIsInducing := isInducing_actionToSelfMap htop
      injective := injective_actionToSelfMap G X }

/-- Under the pointwise convergence topology $\tau_p$ of an effective action, `actionEndMonoidHom`
is a topological embedding into `Function.End X`. -/
theorem isEmbedding_actionEndMonoidHom {G X : Type*} [Monoid G] [tG : TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [FaithfulSMul G X]
    (htop : tG = TopologicalSpace.induced (actionToSelfMap G X) Pi.topologicalSpace) :
    Topology.IsEmbedding (actionEndMonoidHom G X) := by
  exact
    { toIsInducing := ⟨htop⟩
      injective := injective_actionEndMonoidHom G X }

/-- Multiplicative isomorphism of an effective acting monoid/group $G$ onto the image submonoid
`MonoidHom.mrange (actionEndMonoidHom G X)` inside `Function.End X`. -/
noncomputable def actionEndRangeMulEquiv (G X : Type*) [Monoid G] [MulAction G X]
    [FaithfulSMul G X] : G ≃* MonoidHom.mrange (actionEndMonoidHom G X) :=
  MulEquiv.ofBijective (MonoidHom.mrangeRestrict (actionEndMonoidHom G X))
    ⟨fun _ _ h ↦ injective_actionEndMonoidHom G X (congrArg Subtype.val h),
      MonoidHom.mrangeRestrict_surjective (actionEndMonoidHom G X)⟩

@[simp, grind =]
theorem coe_actionEndRangeMulEquiv_apply {G X : Type*} [Monoid G] [MulAction G X]
    [FaithfulSMul G X] (g : G) :
    ((actionEndRangeMulEquiv G X g : MonoidHom.mrange (actionEndMonoidHom G X)) :
      Function.End X) = actionEndMonoidHom G X g := by rfl

/-- Homeomorphism of an effective $(G, \tau_p)$ onto its submonoid
`MonoidHom.mrange (actionEndMonoidHom G X)` inside `Function.End X`, witnessing that $\imath_X$ is
a topological and algebraic isomorphism onto its image subsemigroup. -/
noncomputable def actionEndRangeHomeomorph {G X : Type*} [Monoid G] [tG : TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [FaithfulSMul G X]
    (htop : tG = TopologicalSpace.induced (actionToSelfMap G X) Pi.topologicalSpace) :
    G ≃ₜ MonoidHom.mrange (actionEndMonoidHom G X) where
  toEquiv := (actionEndRangeMulEquiv G X).toEquiv
  continuous_toFun := (isEmbedding_actionEndMonoidHom htop).continuous.subtype_mk
    fun g ↦ ⟨g, rfl⟩
  continuous_invFun := by
    rw [(isEmbedding_actionEndMonoidHom htop).isInducing.continuous_iff]
    have hcomp : actionEndMonoidHom G X ∘
        (actionEndRangeMulEquiv G X).toEquiv.invFun = Subtype.val := by
      ext y
      exact congrArg Subtype.val ((actionEndRangeMulEquiv G X).apply_symm_apply y)
    rw [hcomp]
    exact continuous_subtype_val

@[simp, grind =]
theorem actionEndRangeHomeomorph_apply {G X : Type*} [Monoid G] [tG : TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [FaithfulSMul G X]
    (htop : tG = TopologicalSpace.induced (actionToSelfMap G X) Pi.topologicalSpace) (g : G) :
    actionEndRangeHomeomorph htop g = actionEndRangeMulEquiv G X g := by rfl

/-- `actionEndRangeHomeomorph` preserves the identity element. -/
theorem actionEndRangeHomeomorph_one {G X : Type*} [Monoid G] [tG : TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [FaithfulSMul G X]
    (htop : tG = TopologicalSpace.induced (actionToSelfMap G X) Pi.topologicalSpace) :
    actionEndRangeHomeomorph htop 1 = 1 := by
  exact map_one (actionEndRangeMulEquiv G X)

/-- `actionEndRangeHomeomorph` preserves multiplication. -/
theorem actionEndRangeHomeomorph_mul {G X : Type*} [Monoid G] [tG : TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [FaithfulSMul G X]
    (htop : tG = TopologicalSpace.induced (actionToSelfMap G X) Pi.topologicalSpace) (g h : G) :
    actionEndRangeHomeomorph htop (g * h) =
      actionEndRangeHomeomorph htop g * actionEndRangeHomeomorph htop h := by
  exact map_mul (actionEndRangeMulEquiv G X) g h

/-- Composition formula $\theta_{\Delta X}(g, f) = \theta(g) \circ f$ for `diagAction`. -/
theorem diagAction_eq_comp {G X : Type*} (θ : G → X → X) (g : G) (f : X → X) :
    diagAction θ g f = θ g ∘ f := by rfl

/-- Composition formula $g \cdot f = \imath_X(g) \circ f$ for the diagonal action on $X \to X$. -/
theorem smul_pi_eq_comp_actionToSelfMap {G X : Type*} [SMul G X] (g : G) (f : X → X) :
    g • f = actionToSelfMap G X g ∘ f := by rfl

/-- Equivariance of $\imath_X : G \to (X \to X)$ from $(G, G, \alpha)$ to
$(G, X \to X, \theta_{\Delta X})$: $\imath_X(g h) = g \cdot \imath_X(h)$. -/
theorem actionToSelfMap_equivariant {G X : Type*} [Monoid G] [MulAction G X] (g h : G) :
    actionToSelfMap G X (leftAction G g h) = g • actionToSelfMap G X h := by
  rw [leftAction_apply, actionToSelfMap_mul, smul_pi_eq_comp_actionToSelfMap]

/-- Commutative diagram $\imath_X \circ \alpha = \theta_{\Delta X} \circ (\mathrm{id} \times
\imath_X)$ for $\imath_X : G \to (X \to X)$. -/
theorem actionToSelfMap_comp_uncurry_leftAction (G X : Type*) [Monoid G] [MulAction G X] :
    actionToSelfMap G X ∘ Function.uncurry (leftAction G) =
      Function.uncurry (· • · : G → (X → X) → (X → X)) ∘ Prod.map id (actionToSelfMap G X) := by
  ext ⟨g, h⟩ x
  exact congrFun (actionToSelfMap_equivariant g h) x

/-- The range $\imath_X(G)$ is $G$-invariant in $(X \to X, \theta_{\Delta X})$. -/
theorem smul_mem_range_actionToSelfMap {G X : Type*} [Monoid G] [MulAction G X] (g : G)
    {f : X → X} (hf : f ∈ Set.range (actionToSelfMap G X)) :
    g • f ∈ Set.range (actionToSelfMap G X) := by
  rcases hf with ⟨h, rfl⟩
  refine ⟨g * h, ?_⟩
  rw [← leftAction_apply, actionToSelfMap_equivariant]

/-- The closure $\mathrm{cl}(\imath_X(G)) = \mathrm{ellisSemigroupSet}\ G\ X$ is $G$-invariant
under the diagonal action whenever $(G, X)$ has pointwise continuous scalar multiplication. -/
theorem smul_mem_ellisSemigroupSet_of_mem {G X : Type*} [Monoid G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) {f : X → X}
    (hf : f ∈ MulAction.ellisSemigroupSet G X) :
    g • f ∈ MulAction.ellisSemigroupSet G X := by
  change (g • ·) ∘ f ∈ MulAction.ellisSemigroupSet G X
  exact MulAction.EllisSemigroup.comp_mem_ellisSemigroupSet
    (MulAction.smul_mem_ellisSemigroupSet g) hf

end PointwiseActionEmbedding

/-! ### 3. Automatic $\tau_p$ embedding and the bundled Ellis envelope $\mathfrak{E}(bG)$ -/

section EllisEnvelope

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Every morphism $\varphi : C' \to C$ between $G$-compactifications of $G$ is $G$-equivariant
with respect to their extended left actions. -/
theorem hom_action_eq {C' C : HausdorffCompactification G} (hC' : IsGCompactification C')
    (hC : IsGCompactification C) (φ : C'.Hom C) (g : G) (x' : C') :
    φ (hC'.action g x') = hC.action g (φ x') := by
  refine congrFun (Continuous.ext_on C'.denseRange_emb
    (φ.continuous.comp (hC'.continuous_action g))
    ((hC.continuous_action g).comp φ.continuous) fun _ ⟨h, hh⟩ ↦ ?_) x'
  rw [← hh, Function.comp_apply, Function.comp_apply, hC'.action_emb, φ.map_emb, φ.map_emb,
    hC.action_emb]

/-- Any right inverse $\sigma : C \to C'$ of a morphism of Hausdorff compactifications
$\varphi : C'.\mathrm{Hom}\ C$ sends `C.emb x` to `C'.emb x` by interior fiber singleton
rigidity. -/
theorem section_apply_emb_eq {X : Type*} [TopologicalSpace X] {C' C : HausdorffCompactification X}
    (φ : C'.Hom C) {σ : C → C'} (hσ : Function.RightInverse σ φ) (x : X) :
    σ (C.emb x) = C'.emb x := by
  exact C'.isHausdorffCompactification_emb.eq_apply_of_map_eq C.isHausdorffCompactification_emb
    φ.continuous φ.comp_emb (hσ (C.emb x))

/-- Commutative triangle $\Phi \circ \imath_{C'} = \imath_C$: for any morphism
$\varphi : C'.\mathrm{Hom}\ C$ of $G$-compactifications of $G$ and any right inverse
$\sigma : C \to C'$ of $\varphi$, `inducedSelfMap φ σ (hC'.action g) = hC.action g` for every
$g \in G$ (independent of the choice of section $\sigma$). -/
theorem inducedSelfMap_action_eq {C' C : HausdorffCompactification G}
    (hC' : IsGCompactification C') (hC : IsGCompactification C) (φ : C'.Hom C) {σ : C → C'}
    (hσ : Function.RightInverse σ φ) (g : G) :
    inducedSelfMap φ σ (hC'.action g) = hC.action g := by
  ext x
  rw [inducedSelfMap_apply, hom_action_eq hC' hC φ, hσ x]

/-- Canonical `MulAction G C` induced by the extended left action on a $G$-compactification `C`. -/
@[expose, instance_reducible]
noncomputable def IsGCompactification.mulAction {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : MulAction G C where
  smul := hC.action
  one_smul := hC.action_one
  mul_smul := hC.action_mul

theorem IsGCompactification.mulAction_smul {C : HausdorffCompactification G}
    (hC : IsGCompactification C) (g : G) (x : C) :
    @SMul.smul G C hC.mulAction.toSMul g x = hC.action g x := by rfl

/-- Joint continuity `ContinuousSMul G C` for `hC.mulAction`. -/
theorem IsGCompactification.continuousSMul {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : @ContinuousSMul G C hC.mulAction.toSMul _ _ := by
  let _ : MulAction G C := hC.mulAction
  exact ⟨hC.continuous_uncurry_action⟩

/-- Slicewise continuity `ContinuousConstSMul G C` for `hC.mulAction`. -/
theorem IsGCompactification.continuousConstSMul {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : @ContinuousConstSMul G C _ hC.mulAction.toSMul := by
  let _ : MulAction G C := hC.mulAction
  exact ⟨hC.continuous_action⟩

/-- On any $G$-compactification `C` of $G$, the extended action `hC.action : G → (C → C)` is
injective (`FaithfulSMul`). -/
theorem IsGCompactification.injective_action {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : Function.Injective hC.action := by
  intro g₁ g₂ h
  have h1 : hC.action g₁ (C.emb 1) = hC.action g₂ (C.emb 1) := congrFun h (C.emb 1)
  rw [hC.action_emb, hC.action_emb, mul_one, mul_one] at h1
  exact C.injective_emb h1

/-- `FaithfulSMul G C` for the extended action on any $G$-compactification `C` of $G$. -/
theorem IsGCompactification.faithfulSMul {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : @FaithfulSMul G C hC.mulAction.toSMul := by
  let _ : MulAction G C := hC.mulAction
  exact ⟨fun h ↦ hC.injective_action (funext h)⟩

/-- Continuity of `hC.action : G → (C → C)` into the Tychonoff product topology. -/
@[continuity]
theorem IsGCompactification.continuous_action_pi {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : Continuous hC.action := by
  exact continuous_pi fun y ↦
    hC.continuous_uncurry_action.comp (continuous_id.prodMk continuous_const)

/-- Evaluating `hC.action g` at `C.emb 1` recovers `C.emb g`. -/
theorem IsGCompactification.action_apply_emb_one {C : HausdorffCompactification G}
    (hC : IsGCompactification C) (g : G) : hC.action g (C.emb 1) = C.emb g := by
  rw [hC.action_emb, mul_one]

/-- On any $G$-compactification `C` of $G$, the action map $\imath_C : G \to (C \to C)$ is
automatically a topological embedding. -/
theorem IsGCompactification.isEmbedding_action {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : Topology.IsEmbedding hC.action := by
  have hcomp : (fun f : C → C ↦ f (C.emb 1)) ∘ hC.action = C.emb :=
    funext hC.action_apply_emb_one
  exact Topology.IsEmbedding.of_comp hC.continuous_action_pi (continuous_apply (C.emb 1))
    (hcomp.symm ▸ C.isDenseEmbedding_emb.isEmbedding)

/-- On any $G$-compactification `C` of $G$, the group topology on $G$ automatically coincides with
the pointwise convergence topology $\tau_p$ of the extended action on `C`. -/
theorem IsGCompactification.topologicalSpace_eq_induced_action {C : HausdorffCompactification G}
    (hC : IsGCompactification C) :
    ‹TopologicalSpace G› = TopologicalSpace.induced hC.action Pi.topologicalSpace := by
  exact hC.isEmbedding_action.eq_induced

/-- The underlying compact Hausdorff carrier $\mathrm{cl}(\imath_C(G)) \subseteq C^C$ of the Ellis
envelope of `(C, hC)`, realized canonically as `MulAction.EllisSemigroup G C`. -/
abbrev IsGCompactification.EllisCarrier {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : Type u :=
  @MulAction.EllisSemigroup G C _ hC.mulAction.toSMul

/-- Canonical dense topological embedding of $G$ into `hC.EllisCarrier`. -/
theorem IsGCompactification.isDenseEmbedding_toEllisSemigroup {C : HausdorffCompactification G}
    (hC : IsGCompactification C) :
    IsDenseEmbedding
      (@MulAction.EllisSemigroup.toEllisSemigroup G C _ hC.mulAction.toSMul) := by
  let _ : MulAction G C := hC.mulAction
  have hcomp : (fun p : MulAction.EllisSemigroup G C ↦ (p : C → C)) ∘
      MulAction.EllisSemigroup.toEllisSemigroup = hC.action := by
    ext g x
    exact MulAction.EllisSemigroup.toEllisSemigroup_apply g x
  have hemb : Topology.IsEmbedding
      (MulAction.EllisSemigroup.toEllisSemigroup : G → MulAction.EllisSemigroup G C) :=
    MulAction.EllisSemigroup.isClosedEmbedding_coe.isEmbedding.of_comp_iff.mp
      (hcomp.symm ▸ hC.isEmbedding_action)
  exact
    { toIsInducing := hemb.toIsInducing
      injective := hemb.injective
      dense := MulAction.EllisSemigroup.denseRange_toEllisSemigroup }

/-- The **Ellis envelope** $\mathfrak{E}(C) = \mathrm{cl}(\imath_C(G)) \subseteq C^C$ of a bundled
$G$-compactification `C` of $G$, packaged as a `HausdorffCompactification G` with carrier
`MulAction.EllisSemigroup G C`. -/
@[expose]
noncomputable def ellisEnvelope (C : HausdorffCompactification G) (hC : IsGCompactification C) :
    HausdorffCompactification G :=
  { carrier := hC.EllisCarrier
    emb := @MulAction.EllisSemigroup.toEllisSemigroup G C _ hC.mulAction.toSMul
    isDenseEmbedding_emb := hC.isDenseEmbedding_toEllisSemigroup }

theorem ellisEnvelope_carrier (C : HausdorffCompactification G) (hC : IsGCompactification C) :
    (ellisEnvelope C hC).carrier = hC.EllisCarrier := by rfl

theorem ellisEnvelope_emb_toFun (C : HausdorffCompactification G) (hC : IsGCompactification C)
    (g : G) (x : C) :
    @MulAction.EllisSemigroup.toFun G C _ hC.mulAction.toSMul ((ellisEnvelope C hC).emb g) x =
      hC.action g x := by
  let _ : MulAction G C := hC.mulAction
  change ((MulAction.EllisSemigroup.toEllisSemigroup g : hC.EllisCarrier)) x = hC.action g x
  exact MulAction.EllisSemigroup.toEllisSemigroup_apply g x

/-- The Ellis envelope `ellisEnvelope C hC` of every $G$-compactification `(C, hC)` is an Ellis
compactification of $G$. -/
theorem isEllisCompactification_ellisEnvelope (C : HausdorffCompactification G)
    (hC : IsGCompactification C) : IsEllisCompactification (ellisEnvelope C hC) := by
  let _ : MulAction G C := hC.mulAction
  let _ : ContinuousConstSMul G C := hC.continuousConstSMul
  let mE : Monoid hC.EllisCarrier := MulAction.EllisSemigroup.instMonoid
  let θE : G → hC.EllisCarrier → hC.EllisCarrier :=
    fun g p ↦ MulAction.EllisSemigroup.toEllisSemigroup g * p
  have hθ_cont : Continuous (Function.uncurry θE) := by
    apply MulAction.EllisSemigroup.isInducing_coe.continuous_iff.mpr
    refine continuous_pi fun x ↦ ?_
    change Continuous fun gp : G × hC.EllisCarrier ↦ (θE gp.1 gp.2) x
    have heq : (fun gp : G × hC.EllisCarrier ↦ (θE gp.1 gp.2) x) =
        fun gp : G × hC.EllisCarrier ↦ hC.action gp.1 (gp.2 x) := by
      ext ⟨g, p⟩
      exact (MulAction.EllisSemigroup.mul_apply _ p x).trans
        (MulAction.EllisSemigroup.toEllisSemigroup_apply g (p x))
    rw [heq]
    exact hC.continuous_uncurry_action.comp
      (continuous_fst.prodMk ((MulAction.EllisSemigroup.continuous_eval x).comp continuous_snd))
  have hone : ∀ p : hC.EllisCarrier, θE 1 p = p := fun p ↦ by
    dsimp only [θE]
    rw [MulAction.EllisSemigroup.toEllisSemigroup_one, one_mul]
  have hmul : ∀ g k : G, ∀ p : hC.EllisCarrier, θE (g * k) p = θE g (θE k p) := fun g k p ↦ by
    dsimp only [θE]
    rw [MulAction.EllisSemigroup.toEllisSemigroup_mul, mul_assoc]
  have hext : ∀ g k : G, θE g ((ellisEnvelope C hC).emb k) = (ellisEnvelope C hC).emb (g * k) :=
    fun g k ↦ (MulAction.EllisSemigroup.toEllisSemigroup_mul g k).symm
  have hG_E : IsGCompactification (ellisEnvelope C hC) :=
    isGCompactification_iff.mpr ⟨θE, hθ_cont, hone, hmul, hext⟩
  exact isEllisCompactification_iff.mpr
    ⟨hG_E, mE, θE, hθ_cont, hone, hmul, hext, MulAction.EllisSemigroup.continuous_mul_right,
      fun _ _ ↦ rfl⟩

/-- Every `ellisEnvelope C hC` is in particular a $G$-compactification of $G$. -/
theorem isGCompactification_ellisEnvelope (C : HausdorffCompactification G)
    (hC : IsGCompactification C) : IsGCompactification (ellisEnvelope C hC) := by
  exact (isEllisCompactification_ellisEnvelope C hC).isGCompactification

/-- Functoriality of `ellisEnvelope`: any morphism $\varphi : C'.\mathrm{Hom}\ C$ of
$G$-compactifications of $G$ restricts via $\Phi = \mathrm{inducedSelfMap}\ \varphi\ \sigma$ to the
unique morphism `(ellisEnvelope C' hC').Hom (ellisEnvelope C hC)`. -/
noncomputable def ellisEnvelopeHom {C' C : HausdorffCompactification G}
    (hC' : IsGCompactification C') (hC : IsGCompactification C) (φ : C'.Hom C) :
    (ellisEnvelope C' hC').Hom (ellisEnvelope C hC) := by
  let _ : MulAction G C' := hC'.mulAction
  let _ : MulAction G C := hC.mulAction
  let σ : C → C' := Function.surjInv φ.surjective
  have hσ : Function.RightInverse σ φ := Function.rightInverse_surjInv φ.surjective
  let Φ : (C' → C') → (C → C) := inducedSelfMap φ σ
  have hΦ_cont : Continuous Φ := continuous_inducedSelfMap φ.continuous σ
  have hΦ_mem : ∀ p : hC'.EllisCarrier, Φ p ∈ MulAction.ellisSemigroupSet G C := by
    intro p
    have hsub : Set.range (fun g : G ↦ (g • · : C' → C')) ⊆
        Φ ⁻¹' MulAction.ellisSemigroupSet G C := by
      rintro _ ⟨g, rfl⟩
      change inducedSelfMap φ σ (hC'.action g) ∈ MulAction.ellisSemigroupSet G C
      rw [inducedSelfMap_action_eq hC' hC φ hσ g]
      exact MulAction.smul_mem_ellisSemigroupSet g
    have hp : (p : C' → C') ∈ closure (Set.range fun g : G ↦ (g • · : C' → C')) := by
      rw [← MulAction.ellisSemigroupSet_def]
      exact p.coe_mem_ellisSemigroupSet
    exact closure_minimal hsub ((MulAction.isClosed_ellisSemigroupSet G C).preimage hΦ_cont) hp
  let q : hC'.EllisCarrier → hC.EllisCarrier := fun p ↦ ⟨Φ p, hΦ_mem p⟩
  have hq_cont : Continuous q :=
    MulAction.EllisSemigroup.isInducing_coe.continuous_iff.mpr
      (hΦ_cont.comp MulAction.EllisSemigroup.continuous_coe)
  refine ⟨⟨q, hq_cont⟩, fun g ↦ ?_⟩
  apply MulAction.EllisSemigroup.ext
  intro x
  change inducedSelfMap φ σ (MulAction.EllisSemigroup.toEllisSemigroup g : hC'.EllisCarrier) x =
    (MulAction.EllisSemigroup.toEllisSemigroup g : hC.EllisCarrier) x
  have hemb' : ((MulAction.EllisSemigroup.toEllisSemigroup g : hC'.EllisCarrier) : C' → C') =
      hC'.action g :=
    funext fun y ↦ MulAction.EllisSemigroup.toEllisSemigroup_apply g y
  rw [hemb', MulAction.EllisSemigroup.toEllisSemigroup_apply,
    inducedSelfMap_action_eq hC' hC φ hσ]
  rfl

/-- Compatibility of `ellisEnvelopeHom` with the dense group embeddings. -/
theorem ellisEnvelopeHom_emb {C' C : HausdorffCompactification G}
    (hC' : IsGCompactification C') (hC : IsGCompactification C) (φ : C'.Hom C) (g : G) :
    ellisEnvelopeHom hC' hC φ ((ellisEnvelope C' hC').emb g) = (ellisEnvelope C hC).emb g := by
  exact (ellisEnvelopeHom hC' hC φ).map_emb g

/-- Equivalence of $G$-compactifications induces an equivalence of their Ellis envelopes. -/
noncomputable def ellisEnvelopeEquiv {C₁ C₂ : HausdorffCompactification G}
    (h₁ : IsGCompactification C₁) (h₂ : IsGCompactification C₂) (e : C₁.Equiv C₂) :
    (ellisEnvelope C₁ h₁).Equiv (ellisEnvelope C₂ h₂) :=
  HausdorffCompactification.equivOfHomOfHom
    (ellisEnvelopeHom h₁ h₂ e.toHom) (ellisEnvelopeHom h₂ h₁ e.symm.toHom)

/-- Evaluation at `C.emb 1` defines a morphism of compactifications
`(ellisEnvelope C hC).Hom C`, witnessing $C \le \mathfrak{E}(C)$. -/
noncomputable def ellisEnvelopeToSelfHom (C : HausdorffCompactification G)
    (hC : IsGCompactification C) : (ellisEnvelope C hC).Hom C :=
  let _ : MulAction G C := hC.mulAction
  { toContinuousMap := ⟨fun p : hC.EllisCarrier ↦ p (C.emb 1),
      MulAction.EllisSemigroup.continuous_eval (C.emb 1)⟩
    map_emb' := fun g ↦ by
      change (MulAction.EllisSemigroup.toEllisSemigroup g : hC.EllisCarrier) (C.emb 1) = C.emb g
      rw [MulAction.EllisSemigroup.toEllisSemigroup_apply]
      exact hC.action_apply_emb_one g }

@[simp, grind =]
theorem ellisEnvelopeToSelfHom_apply (C : HausdorffCompactification G)
    (hC : IsGCompactification C) (p : hC.EllisCarrier) :
    ellisEnvelopeToSelfHom C hC p =
      @MulAction.EllisSemigroup.toFun G C _ hC.mulAction.toSMul p (C.emb 1) := by rfl

/-- Every $G$-compactification `C` of $G$ is dominated by its Ellis envelope `ellisEnvelope C hC`.
-/
theorem le_ellisEnvelope (C : HausdorffCompactification G) (hC : IsGCompactification C) :
    C ≤ ellisEnvelope C hC := by
  exact ⟨ellisEnvelopeToSelfHom C hC⟩

/-- On an Ellis compactification `(C, hE)`, the orbit map $\imath_C : G \to (C \to C)$ is uniformly
continuous from the subspace uniformity on $G$ induced via `C.emb` from `uniformSpaceOfCompactR1`
to the product uniformity on $C \to C$, because each right-multiplication slice on compact `C` is
uniformly continuous. -/
theorem uniformContinuous_comap_emb_action_of_isEllisCompactification
    {C : HausdorffCompactification G} (hE : IsEllisCompactification C) :
    @UniformContinuous G (C → C) (UniformSpace.comap C.emb uniformSpaceOfCompactR1)
      (@Pi.uniformSpace C (fun _ ↦ C) fun _ ↦ uniformSpaceOfCompactR1)
      hE.isGCompactification.action := by
  rcases isEllisCompactification_iff.mp hE with ⟨_, m, θ, hθ, _, _, hext, hright, hmul_act⟩
  have hθ_eq : θ = hE.isGCompactification.action :=
    eq_of_isGCompactification hθ hE.isGCompactification.continuous_uncurry_action hext
      hE.isGCompactification.action_emb
  let uC : UniformSpace C := uniformSpaceOfCompactR1
  let _ : UniformSpace G := UniformSpace.comap C.emb uC
  refine uniformContinuous_pi.mpr fun t ↦ ?_
  have hrt_uc : @UniformContinuous C C uC uC
      (fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) x t) :=
    @CompactSpace.uniformContinuous_of_continuous C C uC uC C.compactSpace _ (hright t)
  have hfun : (fun g : G ↦ hE.isGCompactification.action g t) =
      (fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) x t) ∘ C.emb := by
    ext g
    rw [Function.comp_apply, hmul_act g t, hθ_eq]
  rw [hfun]
  exact hrt_uc.comp (@uniformContinuous_comap G C C.emb uC)

/-- On an Ellis compactification `(C, hE)` of $G$, left multiplication in the right topological
monoid structure on `C` defines a continuous morphism of compactifications
`C.Hom (ellisEnvelope C hE.isGCompactification)`, witnessing $\mathfrak{E}(C) \le C$. -/
noncomputable def selfToEllisEnvelopeHom (C : HausdorffCompactification G)
    (hE : IsEllisCompactification C) : C.Hom (ellisEnvelope C hE.isGCompactification) := by
  let hex := (isEllisCompactification_iff.mp hE).2
  let m : Monoid C := hex.choose
  let θ : G → C → C := hex.choose_spec.choose
  obtain ⟨hθ, _, _, hext, hright, hmul_act⟩ := hex.choose_spec.choose_spec
  let _ : MulAction G C := hE.isGCompactification.mulAction
  have hθ_eq : θ = hE.isGCompactification.action :=
    eq_of_isGCompactification hθ hE.isGCompactification.continuous_uncurry_action hext
      hE.isGCompactification.action_emb
  let L : C → (C → C) := fun x t ↦ @HMul.hMul C C C (@instHMul C m.toMul) x t
  have hL_cont : Continuous L := continuous_pi hright
  have hL_emb : ∀ g : G, L (C.emb g) = hE.isGCompactification.action g := fun g ↦
    funext fun t ↦ (hmul_act g t).trans (congrFun (congrFun hθ_eq g) t)
  have hL_mem : ∀ x : C, L x ∈ MulAction.ellisSemigroupSet G C := by
    intro x
    have hsub : Set.range C.emb ⊆ L ⁻¹' MulAction.ellisSemigroupSet G C := by
      rintro _ ⟨g, rfl⟩
      change L (C.emb g) ∈ MulAction.ellisSemigroupSet G C
      rw [hL_emb g]
      exact MulAction.smul_mem_ellisSemigroupSet g
    exact closure_minimal hsub ((MulAction.isClosed_ellisSemigroupSet G C).preimage hL_cont)
      (C.denseRange_emb x)
  let q : C → hE.isGCompactification.EllisCarrier := fun x ↦ ⟨L x, hL_mem x⟩
  have hq_cont : Continuous q :=
    MulAction.EllisSemigroup.isInducing_coe.continuous_iff.mpr hL_cont
  refine ⟨⟨q, hq_cont⟩, fun g ↦ ?_⟩
  apply MulAction.EllisSemigroup.ext
  intro t
  change L (C.emb g) t =
    (MulAction.EllisSemigroup.toEllisSemigroup g : hE.isGCompactification.EllisCarrier) t
  rw [hL_emb g, MulAction.EllisSemigroup.toEllisSemigroup_apply]
  rfl

/-- Every Ellis compactification `(C, hE)` dominates its Ellis envelope:
`ellisEnvelope C hE.isGCompactification ≤ C`. -/
theorem ellisEnvelope_le_of_isEllisCompactification (C : HausdorffCompactification G)
    (hE : IsEllisCompactification C) :
    ellisEnvelope C hE.isGCompactification ≤ C := by
  exact ⟨selfToEllisEnvelopeHom C hE⟩

/-- Every Ellis compactification `(C, hE)` is canonically equivalent as a Hausdorff
compactification to its Ellis envelope `ellisEnvelope C hE.isGCompactification`. -/
noncomputable def ellisEnvelopeEquivOfIsEllisCompactification (C : HausdorffCompactification G)
    (hE : IsEllisCompactification C) :
    (ellisEnvelope C hE.isGCompactification).Equiv C :=
  HausdorffCompactification.equivOfHomOfHom
    (ellisEnvelopeToSelfHom C hE.isGCompactification) (selfToEllisEnvelopeHom C hE)

/-- Representative-level fixed-point characterization: a $G$-compactification `(C, hC)` is an Ellis
compactification if and only if it is equivalent to `ellisEnvelope C hC`. -/
theorem isEllisCompactification_iff_nonempty_equiv_ellisEnvelope {C : HausdorffCompactification G}
    (hC : IsGCompactification C) :
    IsEllisCompactification C ↔ Nonempty ((ellisEnvelope C hC).Equiv C) := by
  exact ⟨fun hE ↦ ⟨ellisEnvelopeEquivOfIsEllisCompactification C hE⟩,
    fun ⟨e⟩ ↦ (isEllisCompactification_ellisEnvelope C hC).of_equiv e⟩

end EllisEnvelope

/-! ### 4. The Ellis map $\mathfrak{E} : \mathbb{G}(G) \to \mathbb{E}(G)$ on compactification
posets -/

section EllisPosetMap

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Every Ellis compactification class in `CompactificationClass G` is a $G$-compactification
class. -/
theorem IsEllisCompactificationClass.isGCompactificationClass {c : CompactificationClass G}
    (hc : IsEllisCompactificationClass c) : IsGCompactificationClass c := by
  rw [isGCompactificationClass_def]
  rw [isEllisCompactificationClass_def] at hc
  exact hc.isGCompactification

/-- Canonical forgetful inclusion $\mathbb{E}(G) \to \mathbb{G}(G)$ of posets. -/
def EllisCompactificationPoset.toGCompactificationPoset (bG : EllisCompactificationPoset G) :
    GCompactificationPoset G :=
  ⟨bG.1, bG.2.isGCompactificationClass⟩

theorem EllisCompactificationPoset.toGCompactificationPoset_def
    (bG : EllisCompactificationPoset G) :
    bG.toGCompactificationPoset = ⟨bG.1, bG.2.isGCompactificationClass⟩ := by rfl

@[simp, grind =]
theorem EllisCompactificationPoset.coe_toGCompactificationPoset
    (bG : EllisCompactificationPoset G) :
    (bG.toGCompactificationPoset : CompactificationClass G) = (bG : CompactificationClass G) := by
  rfl

@[simp, grind =]
theorem EllisCompactificationPoset.toGCompactificationPoset_mk (C : HausdorffCompactification G)
    (hC : IsEllisCompactification C) :
    (EllisCompactificationPoset.mk C hC).toGCompactificationPoset =
      GCompactificationPoset.mk C hC.isGCompactification := by
  exact GCompactificationPoset.ext (by simp)

/-- Injectivity of `EllisCompactificationPoset.toGCompactificationPoset`. -/
theorem EllisCompactificationPoset.toGCompactificationPoset_injective :
    Function.Injective (EllisCompactificationPoset.toGCompactificationPoset (G := G)) := by
  intro x y h
  apply EllisCompactificationPoset.ext
  have hval := congrArg (fun z : GCompactificationPoset G ↦ (z : CompactificationClass G)) h
  simpa using hval

@[simp, grind =]
theorem EllisCompactificationPoset.toGCompactificationPoset_le_iff
    {x y : EllisCompactificationPoset G} :
    x.toGCompactificationPoset ≤ y.toGCompactificationPoset ↔ x ≤ y := by
  rw [GCompactificationPoset.le_iff, EllisCompactificationPoset.le_iff,
    coe_toGCompactificationPoset, coe_toGCompactificationPoset]

variable (G) in
/-- Order embedding $\mathbb{E}(G) \hookrightarrow_o \mathbb{G}(G)$. -/
def ellisToGOrderEmbedding :
    EllisCompactificationPoset G ↪o GCompactificationPoset G where
  toFun := EllisCompactificationPoset.toGCompactificationPoset
  inj' := EllisCompactificationPoset.toGCompactificationPoset_injective
  map_rel_iff' := EllisCompactificationPoset.toGCompactificationPoset_le_iff

@[simp, grind =]
theorem ellisToGOrderEmbedding_apply (bG : EllisCompactificationPoset G) :
    ellisToGOrderEmbedding G bG = bG.toGCompactificationPoset := by rfl

/-- The **Ellis map** $\mathfrak{E} : \mathbb{G}(G) \to \mathbb{E}(G)$ on compactification posets,
sending the equivalence class of a $G$-compactification $bG$ to the class of its Ellis envelope
$\mathrm{cl}(\imath_{bG}(G))$. -/
noncomputable def ellisPosetMap (bG : GCompactificationPoset G) : EllisCompactificationPoset G :=
  EllisCompactificationPoset.mk (ellisEnvelope bG.out bG.isGCompactification_out)
    (isEllisCompactification_ellisEnvelope bG.out bG.isGCompactification_out)

theorem ellisPosetMap_def (bG : GCompactificationPoset G) :
    ellisPosetMap bG =
      EllisCompactificationPoset.mk (ellisEnvelope bG.out bG.isGCompactification_out)
        (isEllisCompactification_ellisEnvelope bG.out bG.isGCompactification_out) := by rfl

/-- Representative-independent computation of `ellisPosetMap` on `GCompactificationPoset.mk C hC`.
-/
@[simp, grind =]
theorem ellisPosetMap_mk (C : HausdorffCompactification G) (hC : IsGCompactification C) :
    ellisPosetMap (GCompactificationPoset.mk C hC) =
      EllisCompactificationPoset.mk (ellisEnvelope C hC)
        (isEllisCompactification_ellisEnvelope C hC) := by
  rw [ellisPosetMap_def, EllisCompactificationPoset.mk_eq_mk_iff]
  obtain ⟨e⟩ := GCompactificationPoset.mk_eq_mk_iff.mp
    (GCompactificationPoset.mk_out (GCompactificationPoset.mk C hC))
  exact ⟨ellisEnvelopeEquiv _ hC e⟩

/-- **Monotonicity of the Ellis map**: $\mathfrak{E} : \mathbb{G}(G) \to \mathbb{E}(G)$ is a
morphism of posets. -/
theorem ellisPosetMap_mono : Monotone (ellisPosetMap (G := G)) := by
  intro b₁ b₂ hle
  rw [ellisPosetMap_def, ellisPosetMap_def, EllisCompactificationPoset.mk_le_mk_iff]
  rw [← GCompactificationPoset.mk_out b₁, ← GCompactificationPoset.mk_out b₂,
    GCompactificationPoset.mk_le_mk_iff] at hle
  rcases hle with ⟨φ⟩
  exact ⟨ellisEnvelopeHom b₂.isGCompactification_out b₁.isGCompactification_out φ⟩

variable (G) in
/-- Bundled monotone poset morphism $\mathfrak{E} : \mathbb{G}(G) \to_o \mathbb{E}(G)$. -/
noncomputable def ellisOrderHom :
    GCompactificationPoset G →o EllisCompactificationPoset G where
  toFun := ellisPosetMap
  monotone' := ellisPosetMap_mono

@[simp, grind =]
theorem ellisOrderHom_apply (bG : GCompactificationPoset G) :
    ellisOrderHom G bG = ellisPosetMap bG := by rfl

/-- **Inflationarity of the Ellis map** (in `CompactificationClass G`): for every
$bG \in \mathbb{G}(G)$, $bG \le \mathfrak{E}(bG)$. -/
theorem le_ellisPosetMap (bG : GCompactificationPoset G) :
    (bG : CompactificationClass G) ≤ (ellisPosetMap bG : CompactificationClass G) := by
  rw [← GCompactificationPoset.mk_out bG, GCompactificationPoset.coe_mk, ellisPosetMap_mk,
    EllisCompactificationPoset.coe_mk]
  exact CompactificationClass.mk_mono (le_ellisEnvelope bG.out bG.isGCompactification_out)

/-- **Inflationarity of the Ellis map** (in `GCompactificationPoset G`): for every
$bG \in \mathbb{G}(G)$, $bG \le \mathfrak{E}(bG)$. -/
theorem le_toGCompactificationPoset_ellisPosetMap (bG : GCompactificationPoset G) :
    bG ≤ (ellisPosetMap bG).toGCompactificationPoset := by
  rw [GCompactificationPoset.le_iff, EllisCompactificationPoset.coe_toGCompactificationPoset]
  exact le_ellisPosetMap bG

/-- **Retraction property on $\mathbb{E}(G)$**: for every Ellis compactification
$bG \in \mathbb{E}(G)$, $\mathfrak{E}(bG) = bG$. -/
@[simp, grind =]
theorem ellisPosetMap_toGCompactificationPoset (bG : EllisCompactificationPoset G) :
    ellisPosetMap bG.toGCompactificationPoset = bG := by
  rw [← EllisCompactificationPoset.mk_out bG,
    EllisCompactificationPoset.toGCompactificationPoset_mk, ellisPosetMap_mk,
    EllisCompactificationPoset.mk_eq_mk_iff]
  exact ⟨ellisEnvelopeEquivOfIsEllisCompactification bG.out bG.isEllisCompactification_out⟩

/-- **Idempotence of the Ellis map**: $\mathfrak{E}(\mathfrak{E}(bG)) = \mathfrak{E}(bG)$ for
every $bG \in \mathbb{G}(G)$. -/
theorem ellisPosetMap_idem (bG : GCompactificationPoset G) :
    ellisPosetMap (ellisPosetMap bG).toGCompactificationPoset = ellisPosetMap bG := by
  exact ellisPosetMap_toGCompactificationPoset (ellisPosetMap bG)

/-- **Epimorphism (surjectivity) of the Ellis map**: $\mathfrak{E} : \mathbb{G}(G) \to
\mathbb{E}(G)$ is surjective. -/
theorem ellisPosetMap_surjective : Function.Surjective (ellisPosetMap (G := G)) := by
  exact fun bG ↦ ⟨bG.toGCompactificationPoset, ellisPosetMap_toGCompactificationPoset bG⟩

/-- Combined statement of the main properties of the Ellis poset map $\mathfrak{E} :
\mathbb{G}(G) \to \mathbb{E}(G)$: monotonicity, surjectivity, inflationarity
($bG \le \mathfrak{E}(bG)$), and idempotence ($\mathfrak{E} \circ \mathfrak{E} = \mathfrak{E}$). -/
theorem ellisPosetMap_properties :
    Monotone (ellisPosetMap (G := G)) ∧
      Function.Surjective (ellisPosetMap (G := G)) ∧
      (∀ bG : GCompactificationPoset G, bG ≤ (ellisPosetMap bG).toGCompactificationPoset) ∧
      ∀ bG : GCompactificationPoset G,
        ellisPosetMap (ellisPosetMap bG).toGCompactificationPoset = ellisPosetMap bG := by
  exact ⟨ellisPosetMap_mono, ellisPosetMap_surjective, le_toGCompactificationPoset_ellisPosetMap,
    ellisPosetMap_idem⟩

/-- **Fixed-point characterization of Ellis compactifications**: a $G$-compactification
$bG \in \mathbb{G}(G)$ belongs to $\mathbb{E}(G)$ (`IsEllisCompactificationClass`) if and only if
$\mathfrak{E}(bG) = bG$ in `CompactificationClass G`. -/
theorem isEllisCompactificationClass_iff_ellisPosetMap_eq (bG : GCompactificationPoset G) :
    IsEllisCompactificationClass (bG : CompactificationClass G) ↔
      (ellisPosetMap bG : CompactificationClass G) = (bG : CompactificationClass G) := by
  constructor
  · intro hE
    let eG : EllisCompactificationPoset G := ⟨(bG : CompactificationClass G), hE⟩
    have hb : bG = eG.toGCompactificationPoset := GCompactificationPoset.ext rfl
    rw [hb, ellisPosetMap_toGCompactificationPoset,
      EllisCompactificationPoset.coe_toGCompactificationPoset]
  · intro hEq
    rw [← hEq]
    exact (ellisPosetMap bG).2

/-- Range-subtype form of the fixed-point characterization: for $bG \in \mathbb{G}(G)$, the
underlying class lies in the image of $\mathbb{E}(G)$ in `CompactificationClass G` if and only if
$\mathfrak{E}(bG) = bG$. -/
theorem mem_range_ellisCompactificationPoset_coe_iff (bG : GCompactificationPoset G) :
    (bG : CompactificationClass G) ∈
        Set.range (Subtype.val : EllisCompactificationPoset G → CompactificationClass G) ↔
      (ellisPosetMap bG : CompactificationClass G) = (bG : CompactificationClass G) := by
  rw [Subtype.range_coe_subtype]
  exact isEllisCompactificationClass_iff_ellisPosetMap_eq bG

/-- Inclusion-range form of the fixed-point characterization inside $\mathbb{G}(G)$:
$bG \in \mathrm{range}(\mathbb{E}(G) \hookrightarrow \mathbb{G}(G))$ iff
$\mathfrak{E}(bG) = bG$. -/
theorem mem_range_toGCompactificationPoset_iff (bG : GCompactificationPoset G) :
    bG ∈ Set.range (EllisCompactificationPoset.toGCompactificationPoset (G := G)) ↔
      (ellisPosetMap bG).toGCompactificationPoset = bG := by
  constructor
  · rintro ⟨eG, rfl⟩
    rw [ellisPosetMap_toGCompactificationPoset]
  · intro hEq
    exact ⟨ellisPosetMap bG, hEq⟩

end EllisPosetMap

/-! ### 5. The maximal $G$-compactification $\beta_G G$ as greatest Ellis compactification -/

section MaximalEllisCompactification

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T0Space G]

/-- On any separated topological group $G$, the maximal $G$-compactification
`MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)` ($\beta_G G$) is a
$G$-compactification of $G$. -/
theorem isGCompactification_maximalGCompactification :
    IsGCompactification
      (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) := by
  refine IsGCompactification.of_continuous_ext
    (θ := (· • · : G → MaximalGCompactification G G → MaximalGCompactification G G))
    (continuous_smul (M := G) (X := MaximalGCompactification G G)) fun g h ↦ ?_
  rw [MaximalGCompactification.emb_hausdorffCompactification, smul_maximalGCompactificationUnit]
  rfl

variable {G} in
/-- **Universal maximality of $\beta_G G$ among $G$-compactifications**: every bundled
$G$-compactification `C` of $G$ is dominated by
`MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)`. -/
theorem le_maximalGCompactification_of_isGCompactification {C : HausdorffCompactification G}
    (hC : IsGCompactification C) :
    C ≤ MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G) := by
  let _ : MulAction G C := hC.mulAction
  let _ : ContinuousSMul G C := hC.continuousSMul
  have hequiv : ∀ g h : G, C.emb (g • h) = g • C.emb h := fun g h ↦ (hC.action_emb g h).symm
  refine ⟨⟨⟨MaximalGCompactification.extend G C.emb,
    MaximalGCompactification.continuous_extend G C.emb⟩, fun x ↦ ?_⟩⟩
  rw [MaximalGCompactification.emb_hausdorffCompactification]
  exact MaximalGCompactification.extend_unit (isGTychonoffSpace_self G) C.continuous_emb hequiv x

/-- On a separated topological group $G$, `GCompactificationPoset G` has a greatest element
`⊤ = [β_G G]`. -/
noncomputable instance GCompactificationPoset.instOrderTop :
    OrderTop (GCompactificationPoset G) where
  top := GCompactificationPoset.mk
    (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G))
    (isGCompactification_maximalGCompactification G)
  le_top bG := by
    rw [← GCompactificationPoset.mk_out bG, GCompactificationPoset.mk_le_mk_iff,
      ← HausdorffCompactification.le_iff_nonempty_hom]
    exact le_maximalGCompactification_of_isGCompactification bG.isGCompactification_out

theorem GCompactificationPoset.top_def :
    (⊤ : GCompactificationPoset G) =
      GCompactificationPoset.mk
        (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G))
        (isGCompactification_maximalGCompactification G) := by rfl

theorem GCompactificationPoset.coe_top :
    ((⊤ : GCompactificationPoset G) : CompactificationClass G) =
      CompactificationClass.mk
        (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) := by
  rw [top_def, GCompactificationPoset.coe_mk]

/-- **$\beta_G G$ is an Ellis compactification**: since $\beta_G G \le \mathfrak{E}(\beta_G G) \le
\beta_G G$ in $\mathbb{G}(G)$, the greatest ambit $\beta_G G$ coincides with its own Ellis
envelope and therefore satisfies `IsEllisCompactification`. -/
theorem isEllisCompactification_maximalGCompactification :
    IsEllisCompactification
      (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) := by
  have htop_eq : (ellisPosetMap (⊤ : GCompactificationPoset G)).toGCompactificationPoset = ⊤ :=
    le_antisymm le_top (le_toGCompactificationPoset_ellisPosetMap ⊤)
  have hclass : IsEllisCompactificationClass
      ((⊤ : GCompactificationPoset G) : CompactificationClass G) :=
    (isEllisCompactificationClass_iff_ellisPosetMap_eq ⊤).mpr (congrArg Subtype.val htop_eq)
  rw [GCompactificationPoset.coe_top G, isEllisCompactificationClass_mk] at hclass
  exact hclass

variable {G} in
/-- Every Ellis compactification `C` of $G$ is dominated by $\beta_G G$. -/
theorem le_maximalGCompactification_of_isEllisCompactification {C : HausdorffCompactification G}
    (hC : IsEllisCompactification C) :
    C ≤ MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G) := by
  exact le_maximalGCompactification_of_isGCompactification hC.isGCompactification

/-- On a separated topological group $G$, `EllisCompactificationPoset G` has a greatest element
`⊤ = [β_G G]`. -/
noncomputable instance EllisCompactificationPoset.instOrderTop :
    OrderTop (EllisCompactificationPoset G) where
  top := EllisCompactificationPoset.mk
    (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G))
    (isEllisCompactification_maximalGCompactification G)
  le_top bG := by
    rw [← EllisCompactificationPoset.mk_out bG, EllisCompactificationPoset.mk_le_mk_iff,
      ← HausdorffCompactification.le_iff_nonempty_hom]
    exact le_maximalGCompactification_of_isEllisCompactification bG.isEllisCompactification_out

theorem EllisCompactificationPoset.top_def :
    (⊤ : EllisCompactificationPoset G) =
      EllisCompactificationPoset.mk
        (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G))
        (isEllisCompactification_maximalGCompactification G) := by rfl

theorem EllisCompactificationPoset.coe_top :
    ((⊤ : EllisCompactificationPoset G) : CompactificationClass G) =
      CompactificationClass.mk
        (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)) := by
  rw [top_def, EllisCompactificationPoset.coe_mk]

theorem EllisCompactificationPoset.toGCompactificationPoset_top :
    (⊤ : EllisCompactificationPoset G).toGCompactificationPoset =
      (⊤ : GCompactificationPoset G) := by
  apply GCompactificationPoset.ext
  rw [EllisCompactificationPoset.coe_toGCompactificationPoset,
    EllisCompactificationPoset.coe_top G, GCompactificationPoset.coe_top G]

/-- The Ellis map sends the greatest $G$-compactification $\beta_G G$ to the greatest Ellis
compactification $\beta_G G$. -/
@[simp, grind =]
theorem ellisPosetMap_top :
    ellisPosetMap (⊤ : GCompactificationPoset G) = (⊤ : EllisCompactificationPoset G) := by
  rw [← EllisCompactificationPoset.toGCompactificationPoset_top G,
    ellisPosetMap_toGCompactificationPoset]

/-- On a SIN group $G$, `MaximalGCompactification.hausdorffCompactification` ($\beta_G G$) is
canonically equivalent to `RoelckeCompactification.hausdorffCompactification G` ($b_r G$). -/
noncomputable def maximalGCompactificationEquivRoelcke [TopologicalGroup.IsSINGroup G] :
    (MaximalGCompactification.hausdorffCompactification (isGTychonoffSpace_self G)).Equiv
      (RoelckeCompactification.hausdorffCompactification G) where
  toHomeomorph := maximalGCompactificationHomeomorphRoelckeOfSIN G
  map_emb' g := by
    rw [MaximalGCompactification.emb_hausdorffCompactification,
      RoelckeCompactification.emb_hausdorffCompactification]
    exact maximalGCompactificationHomeomorphRoelckeOfSIN_unit G g

/-- On any separated SIN group $G$, the Roelcke compactification $b_r G$ coincides with $\beta_G G$
and is therefore an Ellis compactification of $G$. -/
theorem isEllisCompactification_roelckeCompactification_of_isSINGroup
    [TopologicalGroup.IsSINGroup G] :
    IsEllisCompactification (RoelckeCompactification.hausdorffCompactification G) := by
  exact (isEllisCompactification_maximalGCompactification G).of_equiv
    (maximalGCompactificationEquivRoelcke G)

end MaximalEllisCompactification

end Papers.arxiv_2507_10353
