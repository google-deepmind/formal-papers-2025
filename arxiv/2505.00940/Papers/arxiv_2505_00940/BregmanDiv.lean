module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# General Bregman Divergence, Mirror Descent, Bregman Projection, and Product Mirror-Prox Step

This module formalizes the general Bregman divergence calculus, mirror descent updates, Bregman
projections, and per-step product Mirror-Prox analysis from Appendix A.4, Appendix A.5,
Appendix C.4, and Appendix C.7 (Bregman divergence, mirror descent, Lemma 9, Lemma 10, and the
Euclidean gradient descent specializations at `main.tex:1557–1583`) of Wang, Liu, Lei, Bach, and
Guo (`arXiv:2505.00940v3`):

1. **General Bregman divergence, mirror descent, and Bregman projection**: `bregmanDiv`,
   `innerBregmanDiv`, `bregmanDiv_three_point`, `innerBregmanDiv_three_point`,
   `bregman_prox_first_order_le`, `innerBregman_prox_first_order_le`, `IsMirrorDescentUpdate`,
   `innerBregmanDiv_half_norm_sq`, `isMirrorDescentUpdate_half_norm_sq_iff`,
   `isMirrorDescentUpdate_half_norm_sq_univ_iff`, `IsBregmanProj`,
   `bregmanProj_first_order_nonneg`, and `innerBregmanProj_first_order_nonneg`.
2. **Product Mirror-Prox geometry and one-step progress bound**: `jointBregmanDiv`, `jointPair`,
   `jointSaddleGrad`, `jointBregman_min_iff`, `bregmanProj_dual_sub_eq`,
   `bregmanProj_dual_min_iff`, `isBregmanProj_iff_isMirrorDescentUpdate`,
   `mirror_prox_step_sq_bound`, and `mirror_prox_step_le_sub`.

## Main declarations

- `Papers.arxiv_2505_00940.bregmanDiv`, `Papers.arxiv_2505_00940.innerBregmanDiv`:
  Bregman divergence with respect to a general bilinear pairing or Hilbert inner product.
- `Papers.arxiv_2505_00940.IsMirrorDescentUpdate`,
  `Papers.arxiv_2505_00940.innerBregmanDiv_half_norm_sq`,
  `Papers.arxiv_2505_00940.isMirrorDescentUpdate_half_norm_sq_iff`,
  `Papers.arxiv_2505_00940.isMirrorDescentUpdate_half_norm_sq_univ_iff`: mirror descent update
  and its Euclidean projected/unconstrained gradient descent specializations.
- `Papers.arxiv_2505_00940.IsBregmanProj`,
  `Papers.arxiv_2505_00940.bregmanDiv_three_point`,
  `Papers.arxiv_2505_00940.bregmanProj_first_order_nonneg`,
  `Papers.arxiv_2505_00940.innerBregmanProj_first_order_nonneg`,
  `Papers.arxiv_2505_00940.bregman_prox_first_order_le`: Bregman projection, three-point
  identity, first-order projection optimality inequality, and proximal inequality.
- `Papers.arxiv_2505_00940.jointBregmanDiv`, `Papers.arxiv_2505_00940.jointPair`,
  `Papers.arxiv_2505_00940.jointSaddleGrad`, `Papers.arxiv_2505_00940.jointBregman_min_iff`,
  `Papers.arxiv_2505_00940.bregmanProj_dual_min_iff`,
  `Papers.arxiv_2505_00940.isBregmanProj_iff_isMirrorDescentUpdate`: weighted product
  divergence, monotone saddle operator, separability, and dual Bregman projection equivalence.
- `Papers.arxiv_2505_00940.mirror_prox_step_sq_bound`,
  `Papers.arxiv_2505_00940.mirror_prox_step_le_sub`: per-step Mirror-Prox progress bounds.

## Source correspondence

- `main.tex` (`arXiv:2505.00940v3`):
  - Appendix A.4 (Bregman divergence, lines 1446–1458; mirror descent update, lines 1495–1508;
    Euclidean projected and unconstrained gradient descent specializations, lines 1557–1583):
    `bregmanDiv`, `innerBregmanDiv`, `IsMirrorDescentUpdate`, `innerBregmanDiv_half_norm_sq`,
    `isMirrorDescentUpdate_half_norm_sq_iff`, `isMirrorDescentUpdate_half_norm_sq_univ_iff`.
  - Appendix A.5 (product Bregman decomposition, lines 1623–1628; monotone saddle operator and
    general Mirror-Prox updates, lines 1630–1647): `jointBregmanDiv`, `jointPair`,
    `jointSaddleGrad`, `jointBregman_min_iff`.
  - Appendix C.4 (Bregman projection definition, lines 2696–2705; Lemma 9, lines 2710–2725;
    Lemma 10, lines 2732–2750; Mirror-Prox step analysis, lines 2850–3049) and Appendix C.7
    (proof of Lemma 10, lines 3272–3292): `IsBregmanProj`, `bregmanDiv_three_point`,
    `innerBregmanDiv_three_point`, `bregman_prox_first_order_le`,
    `innerBregman_prox_first_order_le`, `bregmanProj_first_order_nonneg`,
    `innerBregmanProj_first_order_nonneg`, `bregmanProj_dual_sub_eq`, `bregmanProj_dual_min_iff`,
    `isBregmanProj_iff_isMirrorDescentUpdate`, `mirror_prox_step_sq_bound`,
    `mirror_prox_step_le_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_00940

open Set
open scoped InnerProductSpace

/-! ### 1. General Bregman Divergence and Three-Point Identity -/

section BregmanThreePoint

/-- General Bregman divergence
$D_\psi(z, z') = \psi(z) - \psi(z') - \langle \nabla\psi(z'), z - z'\rangle$
with respect to a pairing `pair`, mirror potential `ψ`, and gradient map `gradΨ`. -/
@[expose]
def bregmanDiv {E : Type*} [Sub E] (pair : E → E → ℝ) (ψ : E → ℝ) (gradΨ : E → E)
    (z z' : E) : ℝ :=
  ψ z - ψ z' - pair (gradΨ z') (z - z')

/-- Definitional equation for `bregmanDiv`. -/
theorem bregmanDiv_def {E : Type*} [Sub E] (pair : E → E → ℝ) (ψ : E → ℝ) (gradΨ : E → E)
    (z z' : E) :
    bregmanDiv pair ψ gradΨ z z' = ψ z - ψ z' - pair (gradΨ z') (z - z') :=
  rfl

/-- A Bregman divergence vanishes on the diagonal whenever `pair` annihilates `0` on the right. -/
theorem bregmanDiv_self {E : Type*} [AddGroup E] (pair : E → E → ℝ)
    (hzero : ∀ u, pair u 0 = 0) (ψ : E → ℝ) (gradΨ : E → E) (z : E) :
    bregmanDiv pair ψ gradΨ z z = 0 := by
  simp [bregmanDiv_def, hzero]

/-- Specialization of `bregmanDiv` to the real inner product on a real inner product space. -/
@[expose]
def innerBregmanDiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (gradΨ : E → E) (z z' : E) : ℝ :=
  bregmanDiv (fun u v ↦ ⟪u, v⟫_ℝ) ψ gradΨ z z'

/-- Definitional equation for `innerBregmanDiv`. -/
theorem innerBregmanDiv_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (gradΨ : E → E) (z z' : E) :
    innerBregmanDiv ψ gradΨ z z' = bregmanDiv (fun u v ↦ ⟪u, v⟫_ℝ) ψ gradΨ z z' :=
  rfl

@[grind =]
theorem innerBregmanDiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (gradΨ : E → E) (z z' : E) :
    innerBregmanDiv ψ gradΨ z z' = ψ z - ψ z' - ⟪gradΨ z', z - z'⟫_ℝ :=
  rfl

@[simp, grind =]
theorem innerBregmanDiv_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (gradΨ : E → E) (z : E) :
    innerBregmanDiv ψ gradΨ z z = 0 := by
  simp [innerBregmanDiv_apply]

/-- **Three-point identity for Bregman divergences** with respect to any bilinear pairing:
$D_\psi(x, z) - D_\psi(x, y) - D_\psi(y, z) = \langle \nabla\psi(y) - \nabla\psi(z), x - y\rangle$.
-/
theorem bregmanDiv_three_point {E : Type*} [AddCommGroup E] (pair : E → E → ℝ)
    (hsub_left : ∀ u₁ u₂ v, pair (u₁ - u₂) v = pair u₁ v - pair u₂ v)
    (hsub_right : ∀ u v₁ v₂, pair u (v₁ - v₂) = pair u v₁ - pair u v₂)
    (ψ : E → ℝ) (gradΨ : E → E) (x y z : E) :
    bregmanDiv pair ψ gradΨ x z - bregmanDiv pair ψ gradΨ x y -
      bregmanDiv pair ψ gradΨ y z = pair (gradΨ y - gradΨ z) (x - y) := by
  have hxy : pair (gradΨ z) (x - y) = pair (gradΨ z) (x - z) - pair (gradΨ z) (y - z) := by
    rw [show x - y = (x - z) - (y - z) by abel, hsub_right]
  rw [bregmanDiv_def, bregmanDiv_def, bregmanDiv_def, hsub_left, hxy]
  ring

/-- **Three-point identity for inner-product Bregman divergences**. -/
theorem innerBregmanDiv_three_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (gradΨ : E → E) (x y z : E) :
    innerBregmanDiv ψ gradΨ x z - innerBregmanDiv ψ gradΨ x y -
      innerBregmanDiv ψ gradΨ y z = ⟪gradΨ y - gradΨ z, x - y⟫_ℝ :=
  bregmanDiv_three_point (fun u v ↦ ⟪u, v⟫_ℝ)
    (fun u₁ u₂ v ↦ inner_sub_left u₁ u₂ v)
    (fun u v₁ v₂ ↦ inner_sub_right u v₁ v₂) ψ gradΨ x y z

/-- **First-order Bregman proximal optimality inequality**: if $y \in Z$ satisfies the first-order
optimality condition $\langle g + \nabla\psi(y) - \nabla\psi(z), x - y\rangle \ge 0$ for all
$x \in Z$, then $\langle g, y - x\rangle \le D_\psi(x, z) - D_\psi(x, y) - D_\psi(y, z)$. -/
theorem bregman_prox_first_order_le {E : Type*} [AddCommGroup E] (pair : E → E → ℝ)
    (hadd_left : ∀ u₁ u₂ v, pair (u₁ + u₂) v = pair u₁ v + pair u₂ v)
    (hsub_left : ∀ u₁ u₂ v, pair (u₁ - u₂) v = pair u₁ v - pair u₂ v)
    (hsub_right : ∀ u v₁ v₂, pair u (v₁ - v₂) = pair u v₁ - pair u v₂)
    (ψ : E → ℝ) (gradΨ : E → E) {Z : Set E} {g y z : E}
    (hopt : ∀ x ∈ Z, 0 ≤ pair (g + gradΨ y - gradΨ z) (x - y))
    {x : E} (hx : x ∈ Z) :
    pair g (y - x) ≤
      bregmanDiv pair ψ gradΨ x z - bregmanDiv pair ψ gradΨ x y -
        bregmanDiv pair ψ gradΨ y z := by
  have h0 := hopt x hx
  have hsplit : g + gradΨ y - gradΨ z = g + (gradΨ y - gradΨ z) :=
    add_sub_assoc g (gradΨ y) (gradΨ z)
  rw [hsplit, hadd_left] at h0
  have hzero : pair g 0 = 0 := by
    have h1 := hsub_right g 0 0
    rw [sub_zero] at h1
    linarith
  have hrev : pair g (y - x) = -pair g (x - y) := by
    have h1 := hsub_right g 0 (x - y)
    rw [zero_sub, neg_sub, hzero, zero_sub] at h1
    exact h1
  rw [bregmanDiv_three_point pair hsub_left hsub_right ψ gradΨ x y z, hrev]
  linarith

/-- **First-order inner-product Bregman proximal optimality inequality**. -/
theorem innerBregman_prox_first_order_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ψ : E → ℝ) (gradΨ : E → E) {Z : Set E} {g y z : E}
    (hopt : ∀ x ∈ Z, 0 ≤ ⟪g + gradΨ y - gradΨ z, x - y⟫_ℝ)
    {x : E} (hx : x ∈ Z) :
    ⟪g, y - x⟫_ℝ ≤
      innerBregmanDiv ψ gradΨ x z - innerBregmanDiv ψ gradΨ x y -
        innerBregmanDiv ψ gradΨ y z :=
  bregman_prox_first_order_le (fun u v ↦ ⟪u, v⟫_ℝ)
    (fun u₁ u₂ v ↦ inner_add_left u₁ u₂ v)
    (fun u₁ u₂ v ↦ inner_sub_left u₁ u₂ v)
    (fun u v₁ v₂ ↦ inner_sub_right u v₁ v₂) ψ gradΨ hopt hx

/-- Mirror descent update predicate: `x_next ∈ D` minimizes
$x \mapsto \eta \langle g, x\rangle + D_\psi(x, x_{\mathrm{curr}})$ over $D$. -/
@[expose]
def IsMirrorDescentUpdate {E : Type*} [Sub E] (pair : E → E → ℝ) (ψ : E → ℝ) (gradΨ : E → E)
    (D : Set E) (η : ℝ) (g x_curr x_next : E) : Prop :=
  x_next ∈ D ∧ ∀ x ∈ D,
    η * pair g x_next + bregmanDiv pair ψ gradΨ x_next x_curr ≤
      η * pair g x + bregmanDiv pair ψ gradΨ x x_curr

/-- Definitional equation for `IsMirrorDescentUpdate`. -/
theorem isMirrorDescentUpdate_def {E : Type*} [Sub E] (pair : E → E → ℝ) (ψ : E → ℝ)
    (gradΨ : E → E) (D : Set E) (η : ℝ) (g x_curr x_next : E) :
    IsMirrorDescentUpdate pair ψ gradΨ D η g x_curr x_next =
      (x_next ∈ D ∧ ∀ x ∈ D,
        η * pair g x_next + bregmanDiv pair ψ gradΨ x_next x_curr ≤
          η * pair g x + bregmanDiv pair ψ gradΨ x x_curr) :=
  rfl

@[simp, grind =]
theorem isMirrorDescentUpdate_iff {E : Type*} [Sub E] (pair : E → E → ℝ) (ψ : E → ℝ)
    (gradΨ : E → E) (D : Set E) (η : ℝ) (g x_curr x_next : E) :
    IsMirrorDescentUpdate pair ψ gradΨ D η g x_curr x_next ↔
      x_next ∈ D ∧ ∀ x ∈ D,
        η * pair g x_next + bregmanDiv pair ψ gradΨ x_next x_curr ≤
          η * pair g x + bregmanDiv pair ψ gradΨ x x_curr :=
  Iff.rfl

/-- For the half-squared-norm potential $\psi(u) = \frac{1}{2}\|u\|^2$ with identity gradient,
the inner-product Bregman divergence reduces to $\frac{1}{2}\|x - y\|^2$. -/
theorem innerBregmanDiv_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    innerBregmanDiv (fun u : E ↦ ‖u‖ ^ 2 / 2) id x y = ‖x - y‖ ^ 2 / 2 := by
  rw [innerBregmanDiv_apply, id_eq, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm x y, norm_sub_sq_real]
  ring

private lemma half_norm_sq_mirror_obj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (η : ℝ) (g x_curr x : E) :
    η * ⟪g, x⟫_ℝ + ‖x - x_curr‖ ^ 2 / 2 =
      ‖x - (x_curr - η • g)‖ ^ 2 / 2 - η ^ 2 * ‖g‖ ^ 2 / 2 + η * ⟪g, x_curr⟫_ℝ := by
  have hsub : x - (x_curr - η • g) = (x - x_curr) + η • g := by abel
  rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, inner_sub_left, real_inner_comm g x, real_inner_comm g x_curr]
  ring

/-- Mirror descent with half-squared-norm potential $\psi(u) = \frac{1}{2}\|u\|^2$ is equivalent
to Euclidean metric projection of $x_{\mathrm{curr}} - \eta g$ onto $D$. -/
theorem isMirrorDescentUpdate_half_norm_sq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (D : Set E) (η : ℝ) (g x_curr x_next : E) :
    IsMirrorDescentUpdate (fun u v ↦ ⟪u, v⟫_ℝ) (fun u : E ↦ ‖u‖ ^ 2 / 2) id D η g x_curr x_next ↔
      x_next ∈ D ∧ ∀ x ∈ D, ‖x_next - (x_curr - η • g)‖ ^ 2 ≤ ‖x - (x_curr - η • g)‖ ^ 2 := by
  rw [isMirrorDescentUpdate_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have h1 := h x hx
    change η * ⟪g, x_next⟫_ℝ + innerBregmanDiv (fun u : E ↦ ‖u‖ ^ 2 / 2) id x_next x_curr ≤
      η * ⟪g, x⟫_ℝ + innerBregmanDiv (fun u : E ↦ ‖u‖ ^ 2 / 2) id x x_curr at h1
    rw [innerBregmanDiv_half_norm_sq, innerBregmanDiv_half_norm_sq,
      half_norm_sq_mirror_obj_eq η g x_curr x_next,
      half_norm_sq_mirror_obj_eq η g x_curr x] at h1
    linarith
  · have h1 := h x hx
    change η * ⟪g, x_next⟫_ℝ + innerBregmanDiv (fun u : E ↦ ‖u‖ ^ 2 / 2) id x_next x_curr ≤
      η * ⟪g, x⟫_ℝ + innerBregmanDiv (fun u : E ↦ ‖u‖ ^ 2 / 2) id x x_curr
    rw [innerBregmanDiv_half_norm_sq, innerBregmanDiv_half_norm_sq,
      half_norm_sq_mirror_obj_eq η g x_curr x_next,
      half_norm_sq_mirror_obj_eq η g x_curr x]
    linarith

/-- Unconstrained mirror descent on `Set.univ` with half-squared-norm potential reduces to the
classical gradient step $x_{\mathrm{next}} = x_{\mathrm{curr}} - \eta g$. -/
theorem isMirrorDescentUpdate_half_norm_sq_univ_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (η : ℝ) (g x_curr x_next : E) :
    IsMirrorDescentUpdate (fun u v ↦ ⟪u, v⟫_ℝ) (fun u : E ↦ ‖u‖ ^ 2 / 2) id Set.univ η g
        x_curr x_next ↔
      x_next = x_curr - η • g := by
  rw [isMirrorDescentUpdate_half_norm_sq_iff]
  constructor
  · rintro ⟨_, h⟩
    have h0 := h (x_curr - η • g) (mem_univ _)
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at h0
    have hsq0 : ‖x_next - (x_curr - η • g)‖ ^ 2 = 0 :=
      le_antisymm h0 (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro rfl
    refine ⟨mem_univ _, fun x _ ↦ ?_⟩
    rw [sub_self, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Bregman projection predicate: `p ∈ Z` minimizes $z \mapsto D_\psi(z, \nu)$ over $Z$. -/
@[expose]
def IsBregmanProj {E : Type*} [Sub E] (pair : E → E → ℝ) (ψ : E → ℝ) (gradΨ : E → E)
    (Z : Set E) (ν p : E) : Prop :=
  p ∈ Z ∧ ∀ z ∈ Z, bregmanDiv pair ψ gradΨ p ν ≤ bregmanDiv pair ψ gradΨ z ν

/-- Definitional equation for `IsBregmanProj`. -/
theorem isBregmanProj_def {E : Type*} [Sub E] (pair : E → E → ℝ) (ψ : E → ℝ) (gradΨ : E → E)
    (Z : Set E) (ν p : E) :
    IsBregmanProj pair ψ gradΨ Z ν p =
      (p ∈ Z ∧ ∀ z ∈ Z, bregmanDiv pair ψ gradΨ p ν ≤ bregmanDiv pair ψ gradΨ z ν) :=
  rfl

@[simp, grind =]
theorem isBregmanProj_iff {E : Type*} [Sub E] (pair : E → E → ℝ) (ψ : E → ℝ) (gradΨ : E → E)
    (Z : Set E) (ν p : E) :
    IsBregmanProj pair ψ gradΨ Z ν p ↔
      p ∈ Z ∧ ∀ z ∈ Z, bregmanDiv pair ψ gradΨ p ν ≤ bregmanDiv pair ψ gradΨ z ν :=
  Iff.rfl

/-- **First-order optimality inequality for Bregman projection**: if $Z$ is convex, $p \in Z$ is a
Bregman projection of $x$ onto $Z$, $z \in Z$, and $t \mapsto \psi(p + t(z - p))$ has directional
derivative $\langle \nabla\psi(p), z - p\rangle$ at $0$, then
$\langle \nabla\psi(p) - \nabla\psi(x), z - p\rangle \ge 0$. -/
theorem bregmanProj_first_order_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (pair : E → E → ℝ)
    (hsub_left : ∀ u₁ u₂ v, pair (u₁ - u₂) v = pair u₁ v - pair u₂ v)
    (hsub_right : ∀ u v₁ v₂, pair u (v₁ - v₂) = pair u v₁ - pair u v₂)
    (hsmul_right : ∀ u (t : ℝ) v, pair u (t • v) = t * pair u v)
    (ψ : E → ℝ) (gradΨ : E → E) {Z : Set E} (hZ : Convex ℝ Z)
    {x p z : E} (hp : IsBregmanProj pair ψ gradΨ Z x p) (hz : z ∈ Z)
    (hderiv : HasDerivAt (fun t : ℝ ↦ ψ (p + t • (z - p))) (pair (gradΨ p) (z - p)) 0) :
    0 ≤ pair (gradΨ p - gradΨ x) (z - p) := by
  let φ : ℝ → ℝ := fun t ↦ bregmanDiv pair ψ gradΨ (p + t • (z - p)) x
  have hφ_eq : φ = fun t ↦
      ψ (p + t • (z - p)) - ψ x - pair (gradΨ x) (p - x) - t * pair (gradΨ x) (z - p) := by
    ext t
    have hvec : p + t • (z - p) - x = (p - x) - (-t) • (z - p) := by
      rw [neg_smul, sub_neg_eq_add, sub_add_eq_add_sub]
    dsimp [φ]
    rw [bregmanDiv_def, hvec, hsub_right, hsmul_right]
    ring
  have hmin : IsLocalMinOn φ (Ici 0) 0 := by
    refine Filter.eventually_of_mem (Icc_mem_nhdsGE zero_lt_one) fun t ht ↦ ?_
    have hmem : p + t • (z - p) ∈ Z := hZ.add_smul_sub_mem hp.1 hz ht
    simpa [φ] using hp.2 (p + t • (z - p)) hmem
  have hφ_deriv : HasDerivAt φ (pair (gradΨ p - gradΨ x) (z - p)) 0 := by
    rw [hφ_eq, hsub_left]
    have hlin : HasDerivAt (fun t : ℝ ↦ t * pair (gradΨ x) (z - p))
        (1 * pair (gradΨ x) (z - p)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (pair (gradΨ x) (z - p))
    simpa using ((hderiv.sub_const (ψ x)).sub_const (pair (gradΨ x) (p - x))).fun_sub hlin
  exact hmin.hasDerivWithinAt_Ici_nonneg hφ_deriv.hasDerivWithinAt

/-- Inner-product specialization of `bregmanProj_first_order_nonneg`: for convex $Z$,
$p \in \mathrm{arg\,min}_{z \in Z} D_\psi(z, x)$, $z \in Z$, and directional derivative
$\langle \nabla\psi(p), z - p\rangle$ of $t \mapsto \psi(p + t(z - p))$ at $0$, we have
$\langle \nabla\psi(p) - \nabla\psi(x), z - p\rangle \ge 0$. -/
theorem innerBregmanProj_first_order_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ψ : E → ℝ) (gradΨ : E → E) {Z : Set E} (hZ : Convex ℝ Z)
    {x p z : E} (hp : IsBregmanProj (fun u v ↦ ⟪u, v⟫_ℝ) ψ gradΨ Z x p) (hz : z ∈ Z)
    (hderiv : HasDerivAt (fun t : ℝ ↦ ψ (p + t • (z - p))) ⟪gradΨ p, z - p⟫_ℝ 0) :
    0 ≤ ⟪gradΨ p - gradΨ x, z - p⟫_ℝ :=
  bregmanProj_first_order_nonneg (fun u v ↦ ⟪u, v⟫_ℝ)
    (fun u₁ u₂ v ↦ inner_sub_left u₁ u₂ v)
    (fun u v₁ v₂ ↦ inner_sub_right u v₁ v₂)
    (fun u t v ↦ real_inner_smul_right u v t) ψ gradΨ hZ hp hz hderiv

end BregmanThreePoint

/-! ### 2. Joint Bregman Divergence, Separability, and Per-Step Mirror-Prox Progress -/

section JointMirrorProx

/-- Weighted joint Bregman divergence
$D(z, z') = a D_1(x, x') + b D_2(y, y')$ on the product space $X \times Y$. -/
@[expose]
def jointBregmanDiv {X Y : Type*} (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) (a b : ℝ)
    (z z' : X × Y) : ℝ :=
  a * D₁ z.1 z'.1 + b * D₂ z.2 z'.2

/-- Definitional equation for `jointBregmanDiv`. -/
theorem jointBregmanDiv_def {X Y : Type*} (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) (a b : ℝ)
    (z z' : X × Y) :
    jointBregmanDiv D₁ D₂ a b z z' = a * D₁ z.1 z'.1 + b * D₂ z.2 z'.2 :=
  rfl

@[simp, grind =]
theorem jointBregmanDiv_mk {X Y : Type*} (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) (a b : ℝ)
    (x x' : X) (y y' : Y) :
    jointBregmanDiv D₁ D₂ a b (x, y) (x', y') = a * D₁ x x' + b * D₂ y y' :=
  rfl

/-- Additive product pairing $\langle (g_1, g_2), (x, y)\rangle = \langle g_1, x\rangle_1 +
\langle g_2, y\rangle_2$ on $X \times Y$. -/
@[expose]
def jointPair {X Y : Type*} (pair₁ : X → X → ℝ) (pair₂ : Y → Y → ℝ) (g z : X × Y) : ℝ :=
  pair₁ g.1 z.1 + pair₂ g.2 z.2

/-- Definitional equation for `jointPair`. -/
theorem jointPair_def {X Y : Type*} (pair₁ : X → X → ℝ) (pair₂ : Y → Y → ℝ) (g z : X × Y) :
    jointPair pair₁ pair₂ g z = pair₁ g.1 z.1 + pair₂ g.2 z.2 :=
  rfl

@[simp, grind =]
theorem jointPair_mk {X Y : Type*} (pair₁ : X → X → ℝ) (pair₂ : Y → Y → ℝ)
    (g₁ x : X) (g₂ y : Y) :
    jointPair pair₁ pair₂ (g₁, g₂) (x, y) = pair₁ g₁ x + pair₂ g₂ y :=
  rfl

/-- Monotone saddle-point gradient operator $G(x, y) = (\nabla_x f(x, y), -\nabla_y f(x, y))$. -/
@[expose]
def jointSaddleGrad {X Y : Type*} [Neg Y] (gradX : X → Y → X) (gradY : X → Y → Y)
    (z : X × Y) : X × Y :=
  (gradX z.1 z.2, -gradY z.1 z.2)

/-- Definitional equation for `jointSaddleGrad`. -/
theorem jointSaddleGrad_def {X Y : Type*} [Neg Y] (gradX : X → Y → X) (gradY : X → Y → Y)
    (z : X × Y) :
    jointSaddleGrad gradX gradY z = (gradX z.1 z.2, -gradY z.1 z.2) :=
  rfl

@[simp, grind =]
theorem jointSaddleGrad_mk {X Y : Type*} [Neg Y] (gradX : X → Y → X) (gradY : X → Y → Y)
    (x : X) (y : Y) :
    jointSaddleGrad gradX gradY (x, y) = (gradX x y, -gradY x y) :=
  rfl

@[simp, grind =]
theorem jointSaddleGrad_fst {X Y : Type*} [Neg Y] (gradX : X → Y → X) (gradY : X → Y → Y)
    (z : X × Y) :
    (jointSaddleGrad gradX gradY z).1 = gradX z.1 z.2 :=
  rfl

@[simp, grind =]
theorem jointSaddleGrad_snd {X Y : Type*} [Neg Y] (gradX : X → Y → X) (gradY : X → Y → Y)
    (z : X × Y) :
    (jointSaddleGrad gradX gradY z).2 = -gradY z.1 z.2 :=
  rfl

/-- **Two-step joint mirror update separability**: for positive weights $a, b > 0$, a pair
$(x^*, y^*) \in S_1 \times S_2$ minimizes the joint mirror objective
$\eta (\langle g_1, x\rangle_1 + \langle g_2, y\rangle_2) + a D_1(x, x') + b D_2(y, y')$ over
$S_1 \times S_2$ if and only if $x^*$ minimizes $(\eta / a)\langle g_1, x\rangle_1 + D_1(x, x')$
over $S_1$ and $y^*$ minimizes $(\eta / b)\langle g_2, y\rangle_2 + D_2(y, y')$ over $S_2$. -/
theorem jointBregman_min_iff {X Y : Type*} (pair₁ : X → X → ℝ) (pair₂ : Y → Y → ℝ)
    (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) {S₁ : Set X} {S₂ : Set Y}
    {a b η : ℝ} (ha : 0 < a) (hb : 0 < b) {g₁ x' xStar : X} {g₂ y' yStar : Y}
    (hxStar : xStar ∈ S₁) (hyStar : yStar ∈ S₂) :
    (∀ x ∈ S₁, ∀ y ∈ S₂,
      η * jointPair pair₁ pair₂ (g₁, g₂) (xStar, yStar) +
          jointBregmanDiv D₁ D₂ a b (xStar, yStar) (x', y') ≤
        η * jointPair pair₁ pair₂ (g₁, g₂) (x, y) +
          jointBregmanDiv D₁ D₂ a b (x, y) (x', y')) ↔
      (∀ x ∈ S₁, (η / a) * pair₁ g₁ xStar + D₁ xStar x' ≤ (η / a) * pair₁ g₁ x + D₁ x x') ∧
        (∀ y ∈ S₂, (η / b) * pair₂ g₂ yStar + D₂ yStar y' ≤ (η / b) * pair₂ g₂ y + D₂ y y') := by
  simp only [jointPair_mk, jointBregmanDiv_mk]
  constructor
  · intro h
    constructor
    · intro x hx
      have h1 := h x hx yStar hyStar
      have h2 : a * ((η / a) * pair₁ g₁ xStar + D₁ xStar x') ≤
          a * ((η / a) * pair₁ g₁ x + D₁ x x') := by
        have ha0 : a ≠ 0 := ha.ne'
        have h3 : a * ((η / a) * pair₁ g₁ xStar + D₁ xStar x') =
            η * pair₁ g₁ xStar + a * D₁ xStar x' := by
          field_simp [ha0]
        have h4 : a * ((η / a) * pair₁ g₁ x + D₁ x x') =
            η * pair₁ g₁ x + a * D₁ x x' := by
          field_simp [ha0]
        linarith
      exact le_of_mul_le_mul_left h2 ha
    · intro y hy
      have h1 := h xStar hxStar y hy
      have h2 : b * ((η / b) * pair₂ g₂ yStar + D₂ yStar y') ≤
          b * ((η / b) * pair₂ g₂ y + D₂ y y') := by
        have hb0 : b ≠ 0 := hb.ne'
        have h3 : b * ((η / b) * pair₂ g₂ yStar + D₂ yStar y') =
            η * pair₂ g₂ yStar + b * D₂ yStar y' := by
          field_simp [hb0]
        have h4 : b * ((η / b) * pair₂ g₂ y + D₂ y y') =
            η * pair₂ g₂ y + b * D₂ y y' := by
          field_simp [hb0]
        linarith
      exact le_of_mul_le_mul_left h2 hb
  · rintro ⟨hx_min, hy_min⟩ x hx y hy
    have hx_scaled := mul_le_mul_of_nonneg_left (hx_min x hx) ha.le
    have hy_scaled := mul_le_mul_of_nonneg_left (hy_min y hy) hb.le
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    have h1 : a * ((η / a) * pair₁ g₁ xStar + D₁ xStar x') =
        η * pair₁ g₁ xStar + a * D₁ xStar x' := by
      field_simp [ha0]
    have h2 : a * ((η / a) * pair₁ g₁ x + D₁ x x') =
        η * pair₁ g₁ x + a * D₁ x x' := by
      field_simp [ha0]
    have h3 : b * ((η / b) * pair₂ g₂ yStar + D₂ yStar y') =
        η * pair₂ g₂ yStar + b * D₂ yStar y' := by
      field_simp [hb0]
    have h4 : b * ((η / b) * pair₂ g₂ y + D₂ y y') =
        η * pair₂ g₂ y + b * D₂ y y' := by
      field_simp [hb0]
    linarith

/-- **Equivalent dual Bregman projection formulation of a mirror step**: if a dual point $\nu$
satisfies $\nabla\psi(\nu) = \nabla\psi(z_{\mathrm{prev}}) - g$, then for every $z, z'$,
$D_\psi(z, \nu) - D_\psi(z', \nu) = (\langle g, z\rangle + D_\psi(z, z_{\mathrm{prev}})) -
(\langle g, z'\rangle + D_\psi(z', z_{\mathrm{prev}}))$. -/
theorem bregmanProj_dual_sub_eq {E : Type*} [AddCommGroup E] (pair : E → E → ℝ)
    (hsub_left : ∀ u₁ u₂ v, pair (u₁ - u₂) v = pair u₁ v - pair u₂ v)
    (hsub_right : ∀ u v₁ v₂, pair u (v₁ - v₂) = pair u v₁ - pair u v₂)
    (ψ : E → ℝ) (gradΨ : E → E) {z_prev ν g : E}
    (hdual : gradΨ ν = gradΨ z_prev - g) (z z' : E) :
    bregmanDiv pair ψ gradΨ z ν - bregmanDiv pair ψ gradΨ z' ν =
      (pair g z + bregmanDiv pair ψ gradΨ z z_prev) -
        (pair g z' + bregmanDiv pair ψ gradΨ z' z_prev) := by
  simp only [bregmanDiv_def, hdual, hsub_left, hsub_right]
  ring

/-- Minimality equivalence between the Bregman projection
$\mathrm{arg\,min}_{z \in Z} D_\psi(z, \nu)$ and the linearized mirror update
$\mathrm{arg\,min}_{z \in Z} \{ \langle g, z\rangle + D_\psi(z, z_{\mathrm{prev}}) \}$
when $\nabla\psi(\nu) = \nabla\psi(z_{\mathrm{prev}}) - g$. -/
theorem bregmanProj_dual_min_iff {E : Type*} [AddCommGroup E] (pair : E → E → ℝ)
    (hsub_left : ∀ u₁ u₂ v, pair (u₁ - u₂) v = pair u₁ v - pair u₂ v)
    (hsub_right : ∀ u v₁ v₂, pair u (v₁ - v₂) = pair u v₁ - pair u v₂)
    (ψ : E → ℝ) (gradΨ : E → E) {Z : Set E} {z_prev ν g zStar : E}
    (hdual : gradΨ ν = gradΨ z_prev - g) :
    (∀ z ∈ Z, bregmanDiv pair ψ gradΨ zStar ν ≤ bregmanDiv pair ψ gradΨ z ν) ↔
      (∀ z ∈ Z, pair g zStar + bregmanDiv pair ψ gradΨ zStar z_prev ≤
        pair g z + bregmanDiv pair ψ gradΨ z z_prev) := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hdiff := bregmanProj_dual_sub_eq pair hsub_left hsub_right ψ gradΨ hdual z zStar
    have hle := h z hz
    linarith
  · have hdiff := bregmanProj_dual_sub_eq pair hsub_left hsub_right ψ gradΨ hdual z zStar
    have hle := h z hz
    linarith

/-- Equivalence between `IsBregmanProj` of a dual point $\nu$ satisfying
$\nabla\psi(\nu) = \nabla\psi(z_{\mathrm{prev}}) - \eta g$ and `IsMirrorDescentUpdate` with step
size $\eta$ and direction $g$. -/
theorem isBregmanProj_iff_isMirrorDescentUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (pair : E → E → ℝ)
    (hsub_left : ∀ u₁ u₂ v, pair (u₁ - u₂) v = pair u₁ v - pair u₂ v)
    (hsub_right : ∀ u v₁ v₂, pair u (v₁ - v₂) = pair u v₁ - pair u v₂)
    (hsmul_left : ∀ (t : ℝ) u v, pair (t • u) v = t * pair u v)
    (ψ : E → ℝ) (gradΨ : E → E) {Z : Set E} {z_prev ν g p : E} {η : ℝ}
    (hdual : gradΨ ν = gradΨ z_prev - η • g) :
    IsBregmanProj pair ψ gradΨ Z ν p ↔
      IsMirrorDescentUpdate pair ψ gradΨ Z η g z_prev p := by
  rw [isBregmanProj_iff, isMirrorDescentUpdate_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [bregmanProj_dual_min_iff pair hsub_left hsub_right ψ gradΨ hdual]
  simp only [hsmul_left]

/-- **Per-step Mirror-Prox progress bound (quadratic residual form)**: if $D$ satisfies the
three-point proximal inequalities at the midpoint $w$ and next iterate $z_{\mathrm{next}}$, is
$1$-strongly convex with respect to `normZ`, and $G$ is $\beta$-Lipschitz in dual pairing, then
for all $z \in Z$,
$\eta \langle G(w), w - z\rangle \le D(z, z_{\mathrm{prev}}) - D(z, z_{\mathrm{next}}) +
\frac{1}{2}(\eta^2 \beta^2 - 1) \|w - z_{\mathrm{prev}}\|_Z^2$. -/
theorem mirror_prox_step_sq_bound {E : Type*} [AddCommGroup E] (pair : E → E → ℝ)
    (hsub_left : ∀ u₁ u₂ v, pair (u₁ - u₂) v = pair u₁ v - pair u₂ v)
    (hsub_right : ∀ u v₁ v₂, pair u (v₁ - v₂) = pair u v₁ - pair u v₂)
    (D : E → E → ℝ) (normZ : E → ℝ) (G : E → E) {Z : Set E}
    {z_prev w z_next z : E} {η β : ℝ}
    (hz_prev : z_prev ∈ Z) (hw : w ∈ Z) (hz_next : z_next ∈ Z) (hz : z ∈ Z)
    (hη : 0 ≤ η)
    (hprox_w : ∀ u ∈ Z, η * pair (G z_prev) (w - u) ≤ D u z_prev - D u w - D w z_prev)
    (hprox_next : ∀ u ∈ Z, η * pair (G w) (z_next - u) ≤ D u z_prev - D u z_next - D z_next z_prev)
    (hsc : ∀ u ∈ Z, ∀ v ∈ Z, (normZ (u - v)) ^ 2 / 2 ≤ D u v)
    (hnorm_symm : normZ (w - z_next) = normZ (z_next - w))
    (hlip : |pair (G w - G z_prev) (w - z_next)| ≤ β * normZ (w - z_prev) * normZ (w - z_next)) :
    η * pair (G w) (w - z) ≤
      D z z_prev - D z z_next + (η ^ 2 * β ^ 2 - 1) * (normZ (w - z_prev)) ^ 2 / 2 := by
  have hdecomp_vec2 : w - z_next = (w - z) - (z_next - z) := by abel
  have hpair_split :
      pair (G w) (w - z) =
        pair (G w) (z_next - z) + pair (G z_prev) (w - z_next) +
          pair (G w - G z_prev) (w - z_next) := by
    have h1 : pair (G w) (w - z_next) = pair (G w) (w - z) - pair (G w) (z_next - z) := by
      rw [hdecomp_vec2, hsub_right]
    have h2 : pair (G w - G z_prev) (w - z_next) =
        pair (G w) (w - z_next) - pair (G z_prev) (w - z_next) :=
      hsub_left (G w) (G z_prev) (w - z_next)
    linarith
  have hpair_η :
      η * pair (G w) (w - z) =
        η * pair (G w) (z_next - z) + η * pair (G z_prev) (w - z_next) +
          η * pair (G w - G z_prev) (w - z_next) := by
    rw [hpair_split]
    ring
  have hstep1 := hprox_next z hz
  have hstep2 := hprox_w z_next hz_next
  have hsc1 := hsc z_next hz_next w hw
  rw [← hnorm_symm] at hsc1
  have hsc2 := hsc w hw z_prev hz_prev
  have hlip_le : pair (G w - G z_prev) (w - z_next) ≤
      β * normZ (w - z_prev) * normZ (w - z_next) :=
    (le_abs_self _).trans hlip
  have hlip_η : η * pair (G w - G z_prev) (w - z_next) ≤
      (η * β * normZ (w - z_prev)) * normZ (w - z_next) := by
    have hmul := mul_le_mul_of_nonneg_left hlip_le hη
    linarith
  have hquad :
      (η * β * normZ (w - z_prev)) * normZ (w - z_next) - (normZ (w - z_next)) ^ 2 / 2 ≤
        (η * β * normZ (w - z_prev)) ^ 2 / 2 := by
    have hsq : 0 ≤ (η * β * normZ (w - z_prev) - normZ (w - z_next)) ^ 2 := sq_nonneg _
    linarith
  have hrew :
      (η * β * normZ (w - z_prev)) ^ 2 / 2 - (normZ (w - z_prev)) ^ 2 / 2 =
        (η ^ 2 * β ^ 2 - 1) * (normZ (w - z_prev)) ^ 2 / 2 := by
    ring
  linarith

/-- **Per-step Mirror-Prox progress bound under step-size condition $\eta \beta \le 1$**:
$\eta \langle G(w), w - z\rangle \le D(z, z_{\mathrm{prev}}) - D(z, z_{\mathrm{next}})$. -/
theorem mirror_prox_step_le_sub {E : Type*} [AddCommGroup E] (pair : E → E → ℝ)
    (hsub_left : ∀ u₁ u₂ v, pair (u₁ - u₂) v = pair u₁ v - pair u₂ v)
    (hsub_right : ∀ u v₁ v₂, pair u (v₁ - v₂) = pair u v₁ - pair u v₂)
    (D : E → E → ℝ) (normZ : E → ℝ) (G : E → E) {Z : Set E}
    {z_prev w z_next z : E} {η β : ℝ}
    (hz_prev : z_prev ∈ Z) (hw : w ∈ Z) (hz_next : z_next ∈ Z) (hz : z ∈ Z)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hηβ : η * β ≤ 1)
    (hprox_w : ∀ u ∈ Z, η * pair (G z_prev) (w - u) ≤ D u z_prev - D u w - D w z_prev)
    (hprox_next : ∀ u ∈ Z, η * pair (G w) (z_next - u) ≤ D u z_prev - D u z_next - D z_next z_prev)
    (hsc : ∀ u ∈ Z, ∀ v ∈ Z, (normZ (u - v)) ^ 2 / 2 ≤ D u v)
    (hnorm_symm : normZ (w - z_next) = normZ (z_next - w))
    (hlip : |pair (G w - G z_prev) (w - z_next)| ≤ β * normZ (w - z_prev) * normZ (w - z_next)) :
    η * pair (G w) (w - z) ≤ D z z_prev - D z z_next := by
  have hsq := mirror_prox_step_sq_bound pair hsub_left hsub_right D normZ G
    hz_prev hw hz_next hz hη hprox_w hprox_next hsc hnorm_symm hlip
  have hηβ_sq : η ^ 2 * β ^ 2 ≤ 1 := by
    calc
      η ^ 2 * β ^ 2 = (η * β) * (η * β) := by ring
      _ ≤ 1 * 1 := mul_le_mul hηβ hηβ (mul_nonneg hη hβ) zero_le_one
      _ = 1 := mul_one 1
  have hneg : (η ^ 2 * β ^ 2 - 1) * (normZ (w - z_prev)) ^ 2 / 2 ≤ 0 := by
    have h1 : η ^ 2 * β ^ 2 - 1 ≤ 0 := sub_nonpos.mpr hηβ_sq
    have h2 : 0 ≤ (normZ (w - z_prev)) ^ 2 := sq_nonneg _
    have h3 : (η ^ 2 * β ^ 2 - 1) * (normZ (w - z_prev)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith
  linarith

end JointMirrorProx

end Papers.arxiv_2505_00940
