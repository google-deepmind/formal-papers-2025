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

public import Papers.arxiv_2505_00940.BregmanDiv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# General Mirror-Prox Convergence Theory for Convex-Concave Minimax Problems

This module formalizes the general $\mathcal{O}(T^{-1})$ Mirror-Prox convergence analysis for
smooth convex-concave minimax problems on weighted product spaces from Appendix A.5 and
Appendix C.4, C.7–C.8 of Wang, Liu, Lei, Bach, and Guo (`arXiv:2505.00940v3`) under standard Lean
axioms:

1. **Product geometry and block smoothness**: `jointProductNorm`, `paperMirrorProxBeta`,
   `jointBregmanDiv_min_stronglyConvex`, `coord_lipschitz_imp_block_smooth`, and
   `jointSaddleGrad_productNorm_lipschitz` (Condition 2, Lemma 11).
2. **Saddle points, initializer bound, and convergence**: `IsMinimaxSaddlePoint`,
   `IsEpsNearlySaddlePoint`, `mirror_prox_sup_sub_inf_nonneg`,
   `isEpsNearlySaddlePoint_sup_sub_inf_nonneg`,
   `mirror_prox_isEpsNearlySaddlePoint_of_forall_sub_le`,
   `isEpsNearlySaddlePoint_iff_forall_sub_le`, `convex_concave_gap_le_jointPair`,
   `bregmanDiv_le_sub_of_first_order_min`, `bregmanDiv_le_sSup_sub_sInf_of_first_order_min`,
   `mirror_prox_ergodic_gap_le`, `mirror_prox_conv_general_paper_of_step` (supporting arbitrary
   $\eta > 0$ with $\eta \beta \le \min \mu_X \mu_Y$, including $\beta = 0$), and
   `mirror_prox_conv_general_paper` (saddle-point definition, Lemma 4).

## Source correspondence

- `main.tex` (`arXiv:2505.00940v3`):
  - Appendix A.5 (saddle-point definition, Condition 2, Lemma 4), Appendix C.4 (Lemma 10,
    Lemma 11, proof of Lemma 4), and Appendix C.7–C.8 (proofs of Lemma 10 and Lemma 11).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real Set

/-! ### 1. Product Geometry, Strong Convexity, and Dual Lipschitzness -/

section ProductGeometryAndSmoothness

/-- Weighted product norm $\|z\|_Z = \sqrt{a \|x\|_X^2 + b \|y\|_Y^2}$ on $X \times Y$. -/
@[expose] noncomputable def jointProductNorm {X Y : Type*} (normX : X → ℝ) (normY : Y → ℝ)
    (a b : ℝ) (z : X × Y) : ℝ :=
  Real.sqrt (a * (normX z.1) ^ 2 + b * (normY z.2) ^ 2)

/-- Definitional equation for `jointProductNorm`. -/
theorem jointProductNorm_def {X Y : Type*} (normX : X → ℝ) (normY : Y → ℝ)
    (a b : ℝ) (z : X × Y) :
    jointProductNorm normX normY a b z =
      Real.sqrt (a * (normX z.1) ^ 2 + b * (normY z.2) ^ 2) := rfl

@[simp, grind =]
theorem jointProductNorm_mk {X Y : Type*} (normX : X → ℝ) (normY : Y → ℝ)
    (a b : ℝ) (x : X) (y : Y) :
    jointProductNorm normX normY a b (x, y) =
      Real.sqrt (a * (normX x) ^ 2 + b * (normY y) ^ 2) := rfl

/-- `jointProductNorm` is always non-negative. -/
theorem jointProductNorm_nonneg {X Y : Type*} (normX : X → ℝ) (normY : Y → ℝ)
    (a b : ℝ) (z : X × Y) : 0 ≤ jointProductNorm normX normY a b z :=
  Real.sqrt_nonneg _

/-- Squared formula for `jointProductNorm` when $a, b \ge 0$. -/
theorem jointProductNorm_sq {X Y : Type*} (normX : X → ℝ) (normY : Y → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : X × Y) :
    (jointProductNorm normX normY a b z) ^ 2 = a * (normX z.1) ^ 2 + b * (normY z.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Explicit product Mirror-Prox smoothness constant
$\beta = 2 \max\left\{\frac{\beta_{11}}{a}, \frac{\beta_{22}}{b}, \frac{\beta_{12}}{\sqrt{ab}},
\frac{\beta_{21}}{\sqrt{ab}}\right\}$ with respect to `jointProductNorm`. -/
@[expose] noncomputable def paperMirrorProxBeta (a b β₁₁ β₁₂ β₂₁ β₂₂ : ℝ) : ℝ :=
  2 * max (max (β₁₁ / a) (β₂₂ / b))
    (max (β₁₂ / Real.sqrt (a * b)) (β₂₁ / Real.sqrt (a * b)))

/-- Definitional equation for `paperMirrorProxBeta`. -/
theorem paperMirrorProxBeta_def (a b β₁₁ β₁₂ β₂₁ β₂₂ : ℝ) :
    paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂ =
      2 * max (max (β₁₁ / a) (β₂₂ / b))
        (max (β₁₂ / Real.sqrt (a * b)) (β₂₁ / Real.sqrt (a * b))) := rfl

/-- `paperMirrorProxBeta` is non-negative whenever $a \ge 0$ and $\beta_{11} \ge 0$. -/
theorem paperMirrorProxBeta_nonneg {a β₁₁ : ℝ} (b β₁₂ β₂₁ β₂₂ : ℝ)
    (ha : 0 ≤ a) (hβ₁₁ : 0 ≤ β₁₁) :
    0 ≤ paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂ := by
  rw [paperMirrorProxBeta_def]
  have h0 : 0 ≤ max (β₁₁ / a) (β₂₂ / b) := le_max_of_le_left (by positivity)
  have h1 : 0 ≤ max (max (β₁₁ / a) (β₂₂ / b))
      (max (β₁₂ / Real.sqrt (a * b)) (β₂₁ / Real.sqrt (a * b))) := le_max_of_le_left h0
  linarith

/-- **$(\mu_X \wedge \mu_Y)$-strong convexity of `jointBregmanDiv`**: if $D_1$ is $\mu_X$-strongly
convex w.r.t. `normX` and $D_2$ is $\mu_Y$-strongly convex w.r.t. `normY`, then
`jointBregmanDiv D₁ D₂ a b` is $(\min \mu_X \mu_Y)$-strongly convex w.r.t.
`jointProductNorm normX normY a b`. -/
theorem jointBregmanDiv_min_stronglyConvex {X Y : Type*} [Sub X] [Sub Y]
    (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) (normX : X → ℝ) (normY : Y → ℝ)
    {S₁ : Set X} {S₂ : Set Y} {μX μY a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsc₁ : ∀ x ∈ S₁, ∀ x' ∈ S₁, (normX (x - x')) ^ 2 * (μX / 2) ≤ D₁ x x')
    (hsc₂ : ∀ y ∈ S₂, ∀ y' ∈ S₂, (normY (y - y')) ^ 2 * (μY / 2) ≤ D₂ y y')
    {z z' : X × Y} (hz : z ∈ S₁ ×ˢ S₂) (hz' : z' ∈ S₁ ×ˢ S₂) :
    (min μX μY / 2) * (jointProductNorm normX normY a b (z - z')) ^ 2 ≤
      jointBregmanDiv D₁ D₂ a b z z' := by
  rw [jointProductNorm_sq normX normY ha hb (z - z'), jointBregmanDiv_def]
  have h1 := mul_le_mul_of_nonneg_left (hsc₁ z.1 hz.1 z'.1 hz'.1) ha
  have h2 := mul_le_mul_of_nonneg_left (hsc₂ z.2 hz.2 z'.2 hz'.2) hb
  have hm₁ : min μX μY ≤ μX := min_le_left _ _
  have hm₂ : min μX μY ≤ μY := min_le_right _ _
  have hsq₁ : 0 ≤ a * (normX (z.1 - z'.1)) ^ 2 := by positivity
  have hsq₂ : 0 ≤ b * (normY (z.2 - z'.2)) ^ 2 := by positivity
  have hc₁ : (min μX μY / 2) * (a * (normX (z.1 - z'.1)) ^ 2) ≤
      a * ((normX (z.1 - z'.1)) ^ 2 * (μX / 2)) := by nlinarith
  have hc₂ : (min μX μY / 2) * (b * (normY (z.2 - z'.2)) ^ 2) ≤
      b * ((normY (z.2 - z'.2)) ^ 2 * (μY / 2)) := by nlinarith
  dsimp at h1 h2 ⊢; linarith

/-- Coordinatewise partial Lipschitz bounds in $x$ and $y$ imply combined block smoothness by the
triangle inequality. -/
theorem coord_lipschitz_imp_block_smooth {X Y U : Type*} [AddCommGroup U] [Sub X] [Sub Y]
    (pairU : U → U → ℝ) (hsub_left : ∀ u₁ u₂ v, pairU (u₁ - u₂) v = pairU u₁ v - pairU u₂ v)
    (normX : X → ℝ) (normY : Y → ℝ) (normU : U → ℝ) (grad : X → Y → U)
    {β₁ β₂ : ℝ} {x x' : X} {y y' : Y} {du : U}
    (hlip₁ : |pairU (grad x y - grad x' y) du| ≤ β₁ * normX (x - x') * normU du)
    (hlip₂ : |pairU (grad x' y - grad x' y') du| ≤ β₂ * normY (y - y') * normU du) :
    |pairU (grad x y - grad x' y') du| ≤
      (β₁ * normX (x - x') + β₂ * normY (y - y')) * normU du := by
  have hdecomp : pairU (grad x y - grad x' y') du =
      pairU (grad x y - grad x' y) du + pairU (grad x' y - grad x' y') du := by
    rw [hsub_left, hsub_left, hsub_left]; ring
  rw [hdecomp, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hlip₁ hlip₂)

private lemma two_by_two_product_bound {c₁₁ c₁₂ c₂₁ c₂₂ : ℝ} (A₁ A₂ B₁ B₂ : ℝ)
    (hc₁₁ : 0 ≤ c₁₁) (hc₁₂ : 0 ≤ c₁₂) (hc₂₁ : 0 ≤ c₂₁) (hc₂₂ : 0 ≤ c₂₂) :
    (c₁₁ * A₁ + c₁₂ * A₂) * B₁ + (c₂₁ * A₁ + c₂₂ * A₂) * B₂ ≤
      2 * max (max c₁₁ c₂₂) (max c₁₂ c₂₁) *
        Real.sqrt (A₁ ^ 2 + A₂ ^ 2) * Real.sqrt (B₁ ^ 2 + B₂ ^ 2) := by
  set M := max (max c₁₁ c₂₂) (max c₁₂ c₂₁)
  have hM_nn : 0 ≤ M := hc₁₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hm₁₁ : c₁₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hm₂₂ : c₂₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hm₁₂ : c₁₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm₂₁ : c₂₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hcs : ((c₁₁ * A₁ + c₁₂ * A₂) * B₁ + (c₂₁ * A₁ + c₂₂ * A₂) * B₂) ^ 2 ≤
      ((c₁₁ * A₁ + c₁₂ * A₂) ^ 2 + (c₂₁ * A₁ + c₂₂ * A₂) ^ 2) * (B₁ ^ 2 + B₂ ^ 2) := by
    have hdiff : 0 ≤ ((c₁₁ * A₁ + c₁₂ * A₂) * B₂ - (c₂₁ * A₁ + c₂₂ * A₂) * B₁) ^ 2 := sq_nonneg _
    linarith
  have hrow₁ : (c₁₁ * A₁ + c₁₂ * A₂) ^ 2 ≤ 2 * (c₁₁ ^ 2 * A₁ ^ 2 + c₁₂ ^ 2 * A₂ ^ 2) := by
    have hsq : 0 ≤ (c₁₁ * A₁ - c₁₂ * A₂) ^ 2 := sq_nonneg _; linarith
  have hrow₂ : (c₂₁ * A₁ + c₂₂ * A₂) ^ 2 ≤ 2 * (c₂₁ ^ 2 * A₁ ^ 2 + c₂₂ ^ 2 * A₂ ^ 2) := by
    have hsq : 0 ≤ (c₂₁ * A₁ - c₂₂ * A₂) ^ 2 := sq_nonneg _; linarith
  have hsq_le : ∀ c : ℝ, 0 ≤ c → c ≤ M → c ^ 2 ≤ M ^ 2 := fun c hc hcM ↦ by nlinarith
  have hcol : 2 * (c₁₁ ^ 2 + c₂₁ ^ 2) * A₁ ^ 2 + 2 * (c₁₂ ^ 2 + c₂₂ ^ 2) * A₂ ^ 2 ≤
      (2 * M) ^ 2 * (A₁ ^ 2 + A₂ ^ 2) := by
    have hc₁₁_sq := hsq_le c₁₁ hc₁₁ hm₁₁; have hc₁₂_sq := hsq_le c₁₂ hc₁₂ hm₁₂
    have hc₂₁_sq := hsq_le c₂₁ hc₂₁ hm₂₁; have hc₂₂_sq := hsq_le c₂₂ hc₂₂ hm₂₂
    have hA₁ : 0 ≤ A₁ ^ 2 := sq_nonneg A₁; have hA₂ : 0 ≤ A₂ ^ 2 := sq_nonneg A₂
    nlinarith
  have hsum_rows : (c₁₁ * A₁ + c₁₂ * A₂) ^ 2 + (c₂₁ * A₁ + c₂₂ * A₂) ^ 2 ≤
      (2 * M) ^ 2 * (A₁ ^ 2 + A₂ ^ 2) := by linarith
  have hsq_bound :
      ((c₁₁ * A₁ + c₁₂ * A₂) * B₁ + (c₂₁ * A₁ + c₂₂ * A₂) * B₂) ^ 2 ≤
        (2 * M * Real.sqrt (A₁ ^ 2 + A₂ ^ 2) * Real.sqrt (B₁ ^ 2 + B₂ ^ 2)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsum_rows (by positivity : 0 ≤ B₁ ^ 2 + B₂ ^ 2)
    have hrhs : (2 * M * Real.sqrt (A₁ ^ 2 + A₂ ^ 2) * Real.sqrt (B₁ ^ 2 + B₂ ^ 2)) ^ 2 =
        (2 * M) ^ 2 * (A₁ ^ 2 + A₂ ^ 2) * (B₁ ^ 2 + B₂ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [hrhs]; exact hcs.trans hmul
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_bound

/-- **Dual Lipschitz bound for `jointSaddleGrad` with respect to `jointProductNorm`** without
cross-smoothness symmetry ($\beta_{12}$ need not equal $\beta_{21}$):
$|\langle G(z) - G(z'), d\rangle| \le \beta \|z - z'\|_Z \|d\|_Z$ with
$\beta = \mathrm{paperMirrorProxBeta}(a, b, \beta_{11}, \beta_{12}, \beta_{21}, \beta_{22})$. -/
theorem jointSaddleGrad_productNorm_lipschitz {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (pair₁ : X → X → ℝ) (pair₂ : Y → Y → ℝ)
    (hneg₂_left : ∀ g₁ g₂ dy, pair₂ (-g₁ - -g₂) dy = -pair₂ (g₁ - g₂) dy)
    (normX : X → ℝ) (normY : Y → ℝ) (gradX : X → Y → X) (gradY : X → Y → Y)
    {a b β₁₁ β₁₂ β₂₁ β₂₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ₁₁ : 0 ≤ β₁₁) (hβ₁₂ : 0 ≤ β₁₂) (hβ₂₁ : 0 ≤ β₂₁) (hβ₂₂ : 0 ≤ β₂₂)
    {z z' d : X × Y}
    (hsmooth₁ : |pair₁ (gradX z.1 z.2 - gradX z'.1 z'.2) d.1| ≤
      (β₁₁ * normX (z.1 - z'.1) + β₁₂ * normY (z.2 - z'.2)) * normX d.1)
    (hsmooth₂ : |pair₂ (gradY z.1 z.2 - gradY z'.1 z'.2) d.2| ≤
      (β₂₁ * normX (z.1 - z'.1) + β₂₂ * normY (z.2 - z'.2)) * normY d.2) :
    |jointPair pair₁ pair₂ (jointSaddleGrad gradX gradY z - jointSaddleGrad gradX gradY z') d| ≤
      paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂ *
        jointProductNorm normX normY a b (z - z') * jointProductNorm normX normY a b d := by
  rw [jointPair_def, Prod.fst_sub, Prod.snd_sub, jointSaddleGrad_fst, jointSaddleGrad_fst,
    jointSaddleGrad_snd, jointSaddleGrad_snd, hneg₂_left]
  have htri : |pair₁ (gradX z.1 z.2 - gradX z'.1 z'.2) d.1 +
      -pair₂ (gradY z.1 z.2 - gradY z'.1 z'.2) d.2| ≤
      |pair₁ (gradX z.1 z.2 - gradX z'.1 z'.2) d.1| +
        |pair₂ (gradY z.1 z.2 - gradY z'.1 z'.2) d.2| := by
    simpa [abs_neg] using abs_add_le (pair₁ (gradX z.1 z.2 - gradX z'.1 z'.2) d.1)
      (-pair₂ (gradY z.1 z.2 - gradY z'.1 z'.2) d.2)
  have hsum_smooth := add_le_add hsmooth₁ hsmooth₂
  set sX := Real.sqrt a; set sY := Real.sqrt b
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr ha; have hsY_pos : 0 < sY := Real.sqrt_pos.mpr hb
  have hsX_sq : sX * sX = a := Real.mul_self_sqrt ha.le
  have hsY_sq : sY * sY = b := Real.mul_self_sqrt hb.le
  have hsXY : sX * sY = Real.sqrt (a * b) := (Real.sqrt_mul ha.le b).symm
  set A₁ := sX * normX (z.1 - z'.1); set A₂ := sY * normY (z.2 - z'.2)
  set B₁ := sX * normX d.1; set B₂ := sY * normY d.2
  set c₁₁ := β₁₁ / a; set c₁₂ := β₁₂ / Real.sqrt (a * b)
  set c₂₁ := β₂₁ / Real.sqrt (a * b); set c₂₂ := β₂₂ / b
  have hrewrite : (β₁₁ * normX (z.1 - z'.1) + β₁₂ * normY (z.2 - z'.2)) * normX d.1 +
      (β₂₁ * normX (z.1 - z'.1) + β₂₂ * normY (z.2 - z'.2)) * normY d.2 =
      (c₁₁ * A₁ + c₁₂ * A₂) * B₁ + (c₂₁ * A₁ + c₂₂ * A₂) * B₂ := by
    dsimp [c₁₁, c₁₂, c₂₁, c₂₂, A₁, A₂, B₁, B₂]
    rw [← hsXY, ← hsX_sq, ← hsY_sq]
    field_simp [hsX_pos.ne', hsY_pos.ne']
  have hA_norm : Real.sqrt (A₁ ^ 2 + A₂ ^ 2) = jointProductNorm normX normY a b (z - z') := by
    rw [jointProductNorm_def]; congr 1; dsimp [A₁, A₂, sX, sY]
    rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hB_norm : Real.sqrt (B₁ ^ 2 + B₂ ^ 2) = jointProductNorm normX normY a b d := by
    rw [jointProductNorm_def]; congr 1; dsimp [B₁, B₂, sX, sY]
    rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hbound := two_by_two_product_bound (c₁₁ := c₁₁) (c₁₂ := c₁₂) (c₂₁ := c₂₁) (c₂₂ := c₂₂)
    A₁ A₂ B₁ B₂ (by positivity) (by positivity) (by positivity) (by positivity)
  rw [← hrewrite, hA_norm, hB_norm] at hbound
  exact htri.trans (hsum_smooth.trans (hbound.trans_eq (by rw [paperMirrorProxBeta_def])))

end ProductGeometryAndSmoothness

/-! ### 2. Saddle Points, Initializer Range Bound, and Ergodic Convergence -/

section SaddlePointAndConvergence

/-- A point $(x^*, y^*) \in S_1 \times S_2$ is a **minimax saddle point** of
$f : X \to Y \to \mathbb{R}$ on $S_1 \times S_2$ if $f(x^*, y) \le f(x^*, y^*) \le f(x, y^*)$
for all $x \in S_1$ and $y \in S_2$ (`\label{def: saddle point}`). -/
@[expose] def IsMinimaxSaddlePoint {X Y : Type*} (S₁ : Set X) (S₂ : Set Y) (f : X → Y → ℝ)
    (xStar : X) (yStar : Y) : Prop :=
  xStar ∈ S₁ ∧ yStar ∈ S₂ ∧
    ∀ x ∈ S₁, ∀ y ∈ S₂, f xStar y ≤ f xStar yStar ∧ f xStar yStar ≤ f x yStar

/-- Definitional equation for `IsMinimaxSaddlePoint`. -/
theorem isMinimaxSaddlePoint_def {X Y : Type*} (S₁ : Set X) (S₂ : Set Y) (f : X → Y → ℝ)
    (xStar : X) (yStar : Y) :
    IsMinimaxSaddlePoint S₁ S₂ f xStar yStar =
      (xStar ∈ S₁ ∧ yStar ∈ S₂ ∧
        ∀ x ∈ S₁, ∀ y ∈ S₂, f xStar y ≤ f xStar yStar ∧ f xStar yStar ≤ f x yStar) := rfl

@[simp, grind =]
theorem isMinimaxSaddlePoint_iff {X Y : Type*} (S₁ : Set X) (S₂ : Set Y) (f : X → Y → ℝ)
    (xStar : X) (yStar : Y) :
    IsMinimaxSaddlePoint S₁ S₂ f xStar yStar ↔
      xStar ∈ S₁ ∧ yStar ∈ S₂ ∧
        ∀ x ∈ S₁, ∀ y ∈ S₂, f xStar y ≤ f xStar yStar ∧ f xStar yStar ≤ f x yStar := Iff.rfl

/-- A point $(\hat{x}, \hat{y}) \in S_1 \times S_2$ is an **$\varepsilon$-nearly saddle point** of
$f : X \to Y \to \mathbb{R}$ on $S_1 \times S_2$ if $f(\hat{x}, \cdot)$ is bounded above on
$S_2$, $f(\cdot, \hat{y})$ is bounded below on $S_1$, and
$\sup_{y \in S_2} f(\hat{x}, y) - \inf_{x \in S_1} f(x, \hat{y}) \le \varepsilon$
(`\label{def: saddle point}`; non-negativity of the gap then holds automatically). -/
@[expose] def IsEpsNearlySaddlePoint {X Y : Type*} (S₁ : Set X) (S₂ : Set Y)
    (f : X → Y → ℝ) (ε : ℝ) (xHat : X) (yHat : Y) : Prop :=
  xHat ∈ S₁ ∧ yHat ∈ S₂ ∧
    BddAbove (Set.range fun y : S₂ ↦ f xHat y) ∧
    BddBelow (Set.range fun x : S₁ ↦ f x yHat) ∧
    (⨆ y : S₂, f xHat y) - (⨅ x : S₁, f x yHat) ≤ ε

/-- Definitional equation for `IsEpsNearlySaddlePoint`. -/
theorem isEpsNearlySaddlePoint_def {X Y : Type*} (S₁ : Set X) (S₂ : Set Y) (f : X → Y → ℝ)
    (ε : ℝ) (xHat : X) (yHat : Y) :
    IsEpsNearlySaddlePoint S₁ S₂ f ε xHat yHat =
      (xHat ∈ S₁ ∧ yHat ∈ S₂ ∧
        BddAbove (Set.range fun y : S₂ ↦ f xHat y) ∧
        BddBelow (Set.range fun x : S₁ ↦ f x yHat) ∧
        (⨆ y : S₂, f xHat y) - (⨅ x : S₁, f x yHat) ≤ ε) := rfl

@[simp, grind =]
theorem isEpsNearlySaddlePoint_iff {X Y : Type*} (S₁ : Set X) (S₂ : Set Y) (f : X → Y → ℝ)
    (ε : ℝ) (xHat : X) (yHat : Y) :
    IsEpsNearlySaddlePoint S₁ S₂ f ε xHat yHat ↔
      xHat ∈ S₁ ∧ yHat ∈ S₂ ∧
        BddAbove (Set.range fun y : S₂ ↦ f xHat y) ∧
        BddBelow (Set.range fun x : S₁ ↦ f x yHat) ∧
        (⨆ y : S₂, f xHat y) - (⨅ x : S₁, f x yHat) ≤ ε := Iff.rfl

/-- Under boundedness above in $y \in S_2$ and below in $x \in S_1$, the primal-dual gap
$\sup_{y \in S_2} f(\hat{x}, y) - \inf_{x \in S_1} f(x, \hat{y})$ is non-negative whenever
$(\hat{x}, \hat{y}) \in S_1 \times S_2$. -/
theorem mirror_prox_sup_sub_inf_nonneg {X Y : Type*} (S₁ : Set X) (S₂ : Set Y)
    (f : X → Y → ℝ) {xHat : X} {yHat : Y} (hxHat : xHat ∈ S₁) (hyHat : yHat ∈ S₂)
    (hbddAbove : BddAbove (Set.range fun y : S₂ ↦ f xHat y))
    (hbddBelow : BddBelow (Set.range fun x : S₁ ↦ f x yHat)) :
    0 ≤ (⨆ y : S₂, f xHat y) - (⨅ x : S₁, f x yHat) := by
  have h1 : f xHat yHat ≤ ⨆ y : S₂, f xHat y := le_ciSup hbddAbove ⟨yHat, hyHat⟩
  have h2 : ⨅ x : S₁, f x yHat ≤ f xHat yHat := ciInf_le hbddBelow ⟨xHat, hxHat⟩
  linarith

/-- Every $\varepsilon$-nearly saddle point has non-negative primal-dual gap. -/
theorem isEpsNearlySaddlePoint_sup_sub_inf_nonneg {X Y : Type*} {S₁ : Set X} {S₂ : Set Y}
    {f : X → Y → ℝ} {ε : ℝ} {xHat : X} {yHat : Y}
    (h : IsEpsNearlySaddlePoint S₁ S₂ f ε xHat yHat) :
    0 ≤ (⨆ y : S₂, f xHat y) - (⨅ x : S₁, f x yHat) :=
  mirror_prox_sup_sub_inf_nonneg S₁ S₂ f h.1 h.2.1 h.2.2.1 h.2.2.2.1

/-- If $(\hat{x}, \hat{y}) \in S_1 \times S_2$ and $f(\hat{x}, y) - f(x, \hat{y}) \le \varepsilon$
for all $(x, y) \in S_1 \times S_2$, then boundedness holds automatically and $(\hat{x}, \hat{y})$
is an $\varepsilon$-nearly saddle point on $S_1 \times S_2$. -/
theorem mirror_prox_isEpsNearlySaddlePoint_of_forall_sub_le {X Y : Type*}
    (S₁ : Set X) (S₂ : Set Y) (f : X → Y → ℝ) {xHat : X} {yHat : Y} {ε : ℝ}
    (hxHat : xHat ∈ S₁) (hyHat : yHat ∈ S₂)
    (hgap : ∀ x ∈ S₁, ∀ y ∈ S₂, f xHat y - f x yHat ≤ ε) :
    IsEpsNearlySaddlePoint S₁ S₂ f ε xHat yHat := by
  have hbddAbove : BddAbove (Set.range fun y : S₂ ↦ f xHat y) :=
    ⟨f xHat yHat + ε, by rintro _ ⟨y, rfl⟩; linarith [hgap xHat hxHat y.1 y.2]⟩
  have hbddBelow : BddBelow (Set.range fun x : S₁ ↦ f x yHat) :=
    ⟨f xHat yHat - ε, by rintro _ ⟨x, rfl⟩; linarith [hgap x.1 x.2 yHat hyHat]⟩
  have : Nonempty S₁ := ⟨⟨xHat, hxHat⟩⟩
  have : Nonempty S₂ := ⟨⟨yHat, hyHat⟩⟩
  have hinf_ge : (⨆ y : S₂, f xHat y) - ε ≤ ⨅ x : S₁, f x yHat :=
    le_ciInf fun x ↦ sub_le_iff_le_add.mpr (ciSup_le fun y ↦ by linarith [hgap x.1 x.2 y.1 y.2])
  exact ⟨hxHat, hyHat, hbddAbove, hbddBelow, by linarith⟩

/-- `IsEpsNearlySaddlePoint S₁ S₂ f ε xHat yHat` is equivalent to
$(\hat{x}, \hat{y}) \in S_1 \times S_2$ together with
$f(\hat{x}, y) - f(x, \hat{y}) \le \varepsilon$ on $S_1 \times S_2$. -/
theorem isEpsNearlySaddlePoint_iff_forall_sub_le {X Y : Type*} (S₁ : Set X) (S₂ : Set Y)
    (f : X → Y → ℝ) {ε : ℝ} {xHat : X} {yHat : Y} :
    IsEpsNearlySaddlePoint S₁ S₂ f ε xHat yHat ↔
      xHat ∈ S₁ ∧ yHat ∈ S₂ ∧ ∀ x ∈ S₁, ∀ y ∈ S₂, f xHat y - f x yHat ≤ ε := by
  constructor
  · rintro ⟨hxHat, hyHat, hbddAbove, hbddBelow, hle⟩
    refine ⟨hxHat, hyHat, fun x hx y hy ↦ ?_⟩
    have hsup : f xHat y ≤ ⨆ y' : S₂, f xHat y' := le_ciSup hbddAbove ⟨y, hy⟩
    have hinf : ⨅ x' : S₁, f x' yHat ≤ f x yHat := ciInf_le hbddBelow ⟨x, hx⟩
    linarith
  · rintro ⟨hxHat, hyHat, hgap⟩
    exact mirror_prox_isEpsNearlySaddlePoint_of_forall_sub_le S₁ S₂ f hxHat hyHat hgap

/-- Every exact minimax saddle point is an $\varepsilon$-nearly saddle point for any
$\varepsilon \ge 0$. -/
theorem isMinimaxSaddlePoint_imp_isEpsNearlySaddlePoint {X Y : Type*}
    (S₁ : Set X) (S₂ : Set Y) (f : X → Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {xStar : X} {yStar : Y} (hsp : IsMinimaxSaddlePoint S₁ S₂ f xStar yStar) :
    IsEpsNearlySaddlePoint S₁ S₂ f ε xStar yStar := by
  have hbddAbove : BddAbove (Set.range fun y : S₂ ↦ f xStar y) :=
    ⟨f xStar yStar, by rintro _ ⟨y, rfl⟩; exact (hsp.2.2 xStar hsp.1 y.1 y.2).1⟩
  have hbddBelow : BddBelow (Set.range fun x : S₁ ↦ f x yStar) :=
    ⟨f xStar yStar, by rintro _ ⟨x, rfl⟩; exact (hsp.2.2 x.1 x.2 yStar hsp.2.1).2⟩
  have : Nonempty S₁ := ⟨⟨xStar, hsp.1⟩⟩
  have : Nonempty S₂ := ⟨⟨yStar, hsp.2.1⟩⟩
  have hsup_le : (⨆ y : S₂, f xStar y) ≤ f xStar yStar :=
    ciSup_le fun y ↦ (hsp.2.2 xStar hsp.1 y.1 y.2).1
  have hle_inf : f xStar yStar ≤ ⨅ x : S₁, f x yStar :=
    le_ciInf fun x ↦ (hsp.2.2 x.1 x.2 yStar hsp.2.1).2
  exact ⟨hsp.1, hsp.2.1, hbddAbove, hbddBelow, by linarith⟩

/-- First-order convex-concave primal-dual gap upper bound at $w = (u, v) \in S_1 \times S_2$:
$f(u, y) - f(x, v) \le \langle G(w), w - z\rangle$. -/
theorem convex_concave_gap_le_jointPair {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (pair₁ : X → X → ℝ) (pair₂ : Y → Y → ℝ) (hneg₂ : ∀ g dy, pair₂ (-g) dy = -pair₂ g dy)
    (f : X → Y → ℝ) (gradX : X → Y → X) (gradY : X → Y → Y) {S₁ : Set X} {S₂ : Set Y}
    (hconv : ∀ x ∈ S₁, ∀ x' ∈ S₁, ∀ y ∈ S₂, f x' y - f x y ≤ pair₁ (gradX x' y) (x' - x))
    (hconc : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ y' ∈ S₂, f x y - f x y' ≤ -pair₂ (gradY x y') (y' - y))
    {w z : X × Y} (hw : w ∈ S₁ ×ˢ S₂) (hz : z ∈ S₁ ×ˢ S₂) :
    f w.1 z.2 - f z.1 w.2 ≤ jointPair pair₁ pair₂ (jointSaddleGrad gradX gradY w) (w - z) := by
  have h1 := hconv z.1 hz.1 w.1 hw.1 w.2 hw.2
  have h2 := hconc w.1 hw.1 z.2 hz.2 w.2 hw.2
  rw [jointPair_def, jointSaddleGrad_fst, jointSaddleGrad_snd, Prod.fst_sub, Prod.snd_sub, hneg₂]
  linarith

/-- **Initializer Bregman divergence bound from first-order potential optimality**: if $z_0$
satisfies $\langle \nabla\psi(z_0), z - z_0\rangle \ge 0$, then
$D_\psi(z, z_0) \le \psi(z) - \psi(z_0)$. -/
theorem bregmanDiv_le_sub_of_first_order_min {E : Type*} [Sub E]
    (pair : E → E → ℝ) (ψ : E → ℝ) (gradΨ : E → E) {z z₀ : E}
    (hfirst : 0 ≤ pair (gradΨ z₀) (z - z₀)) :
    bregmanDiv pair ψ gradΨ z z₀ ≤ ψ z - ψ z₀ := by
  rw [bregmanDiv_def]; linarith

/-- **Initializer Bregman divergence bound by potential oscillation**: if $z, z_0 \in Z$,
$\psi '' Z$ is bounded above and below, and $\langle \nabla\psi(z_0), z - z_0\rangle \ge 0$, then
$D_\psi(z, z_0) \le \sup_{u \in Z} \psi(u) - \inf_{u \in Z} \psi(u)$. -/
theorem bregmanDiv_le_sSup_sub_sInf_of_first_order_min {E : Type*} [Sub E]
    (pair : E → E → ℝ) (ψ : E → ℝ) (gradΨ : E → E) {Z : Set E} {z z₀ : E}
    (hz : z ∈ Z) (hz₀ : z₀ ∈ Z) (hAbove : BddAbove (ψ '' Z)) (hBelow : BddBelow (ψ '' Z))
    (hfirst : 0 ≤ pair (gradΨ z₀) (z - z₀)) :
    bregmanDiv pair ψ gradΨ z z₀ ≤ sSup (ψ '' Z) - sInf (ψ '' Z) :=
  (bregmanDiv_le_sub_of_first_order_min pair ψ gradΨ hfirst).trans
    (sub_le_sub (le_csSup hAbove ⟨z, hz, rfl⟩) (csInf_le hBelow ⟨z₀, hz₀, rfl⟩))

/-- **General Mirror-Prox telescoping ergodic duality gap bound**: over $T > 0$ iterations with
step size $\eta > 0$, averaged midpoint iterates $(\hat{x}, \hat{y})$ satisfy
$f(\hat{x}, y) - f(x, \hat{y}) \le \frac{a R_X^2 + b R_Y^2}{T \eta}$ on $S_1 \times S_2$. -/
theorem mirror_prox_ergodic_gap_le {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (pair₁ : X → X → ℝ) (pair₂ : Y → Y → ℝ) (hneg₂ : ∀ g dy, pair₂ (-g) dy = -pair₂ g dy)
    (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) (f : X → Y → ℝ) (gradX : X → Y → X) (gradY : X → Y → Y)
    {S₁ : Set X} {S₂ : Set Y} {T : ℕ} (hT : 0 < T)
    {a b η R_XSq R_YSq : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η)
    (zIter wIter : ℕ → X × Y) (hw_mem : ∀ t < T, wIter t ∈ S₁ ×ˢ S₂)
    (hconv : ∀ x ∈ S₁, ∀ x' ∈ S₁, ∀ y ∈ S₂, f x' y - f x y ≤ pair₁ (gradX x' y) (x' - x))
    (hconc : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ y' ∈ S₂, f x y - f x y' ≤ -pair₂ (gradY x y') (y' - y))
    (hstep : ∀ t < T, ∀ z ∈ S₁ ×ˢ S₂,
      η * jointPair pair₁ pair₂ (jointSaddleGrad gradX gradY (wIter t)) (wIter t - z) ≤
        jointBregmanDiv D₁ D₂ a b z (zIter t) - jointBregmanDiv D₁ D₂ a b z (zIter (t + 1)))
    (hD₁_nonneg : ∀ x ∈ S₁, 0 ≤ D₁ x (zIter T).1) (hD₂_nonneg : ∀ y ∈ S₂, 0 ≤ D₂ y (zIter T).2)
    (hR_X : ∀ x ∈ S₁, D₁ x (zIter 0).1 ≤ R_XSq) (hR_Y : ∀ y ∈ S₂, D₂ y (zIter 0).2 ≤ R_YSq)
    {xHat : X} {yHat : Y} {x : X} {y : Y} (hx : x ∈ S₁) (hy : y ∈ S₂)
    (hjensen_x : f xHat y ≤ (T : ℝ)⁻¹ * ∑ t ∈ range T, f (wIter t).1 y)
    (hjensen_y : (T : ℝ)⁻¹ * ∑ t ∈ range T, f x (wIter t).2 ≤ f x yHat) :
    f xHat y - f x yHat ≤ (a * R_XSq + b * R_YSq) / ((T : ℝ) * η) := by
  have hz : (x, y) ∈ S₁ ×ˢ S₂ := ⟨hx, hy⟩
  have hsum_step : ∑ t ∈ range T, η * (f (wIter t).1 y - f x (wIter t).2) ≤
      ∑ t ∈ range T, (jointBregmanDiv D₁ D₂ a b (x, y) (zIter t) -
        jointBregmanDiv D₁ D₂ a b (x, y) (zIter (t + 1))) := by
    refine sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := mem_range.mp ht
    exact (mul_le_mul_of_nonneg_left (convex_concave_gap_le_jointPair pair₁ pair₂ hneg₂ f
      gradX gradY hconv hconc (hw_mem t ht_lt) hz) hη.le).trans (hstep t ht_lt (x, y) hz)
  rw [sum_range_sub' (fun t ↦ jointBregmanDiv D₁ D₂ a b (x, y) (zIter t)) T, ← mul_sum] at hsum_step
  have hDT_nonneg : 0 ≤ jointBregmanDiv D₁ D₂ a b (x, y) (zIter T) := by
    rw [jointBregmanDiv_def]
    exact add_nonneg (mul_nonneg ha (hD₁_nonneg x hx)) (mul_nonneg hb (hD₂_nonneg y hy))
  have hD0_le : jointBregmanDiv D₁ D₂ a b (x, y) (zIter 0) ≤ a * R_XSq + b * R_YSq := by
    rw [jointBregmanDiv_def]
    exact add_le_add (mul_le_mul_of_nonneg_left (hR_X x hx) ha)
      (mul_le_mul_of_nonneg_left (hR_Y y hy) hb)
  have hsum_le : η * ∑ t ∈ range T, (f (wIter t).1 y - f x (wIter t).2) ≤
      a * R_XSq + b * R_YSq := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTη_pos : 0 < (T : ℝ) * η := mul_pos hT_pos hη
  have havg_le : (T : ℝ)⁻¹ * ∑ t ∈ range T, (f (wIter t).1 y - f x (wIter t).2) ≤
      (a * R_XSq + b * R_YSq) / ((T : ℝ) * η) := by
    rw [le_div_iff₀ hTη_pos]
    have h1 : (T : ℝ)⁻¹ * (∑ t ∈ range T, (f (wIter t).1 y - f x (wIter t).2)) * ((T : ℝ) * η) =
        η * ∑ t ∈ range T, (f (wIter t).1 y - f x (wIter t).2) := by
      have hT0 : (T : ℝ) ≠ 0 := hT_pos.ne'; field_simp [hT0]
    linarith
  rw [sum_sub_distrib, mul_sub] at havg_le; linarith

/-- **General Mirror-Prox Convergence Theorem (arbitrary valid step size, including $\beta = 0$)**:
under $\mu_X$- and $\mu_Y$-strong convexity of $D_1, D_2$, general
$(\beta_{11}, \beta_{12}, \beta_{21}, \beta_{22})$-smoothness, and any step size $\eta > 0$
satisfying $\eta \beta \le \min \mu_X \mu_Y$ where
$\beta = \mathrm{paperMirrorProxBeta}(a, b, \beta_{11}, \beta_{12}, \beta_{21}, \beta_{22}) \ge 0$,
the averaged midpoint iterates $(\hat{x}, \hat{y}) \in S_1 \times S_2$ achieve gap
$\frac{a R_X^2 + b R_Y^2}{T \eta}$ and form an $\varepsilon$-nearly saddle point
(`\label{thm: MP conv general}`). -/
theorem mirror_prox_conv_general_paper_of_step {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (pair₁ : X → X → ℝ) (pair₂ : Y → Y → ℝ)
    (hsub₁_left : ∀ u₁ u₂ v, pair₁ (u₁ - u₂) v = pair₁ u₁ v - pair₁ u₂ v)
    (hsub₁_right : ∀ u v₁ v₂, pair₁ u (v₁ - v₂) = pair₁ u v₁ - pair₁ u v₂)
    (hsub₂_left : ∀ u₁ u₂ v, pair₂ (u₁ - u₂) v = pair₂ u₁ v - pair₂ u₂ v)
    (hsub₂_right : ∀ u v₁ v₂, pair₂ u (v₁ - v₂) = pair₂ u v₁ - pair₂ u v₂)
    (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) (normX : X → ℝ) (normY : Y → ℝ)
    (hnormX_symm : ∀ x x' : X, normX (x - x') = normX (x' - x))
    (hnormY_symm : ∀ y y' : Y, normY (y - y') = normY (y' - y))
    (f : X → Y → ℝ) (gradX : X → Y → X) (gradY : X → Y → Y)
    {S₁ : Set X} {S₂ : Set Y} {T : ℕ} (hT : 0 < T)
    {μX μY a b β₁₁ β₁₂ β₂₁ β₂₂ η R_XSq R_YSq : ℝ}
    (hμX : 0 < μX) (hμY : 0 < μY) (ha : 0 < a) (hb : 0 < b)
    (hβ₁₁ : 0 ≤ β₁₁) (hβ₁₂ : 0 ≤ β₁₂) (hβ₂₁ : 0 ≤ β₂₁) (hβ₂₂ : 0 ≤ β₂₂)
    (hη : 0 < η) (hηβ : η * paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂ ≤ min μX μY)
    (zIter wIter : ℕ → X × Y)
    (hz_mem : ∀ t ≤ T, zIter t ∈ S₁ ×ˢ S₂) (hw_mem : ∀ t < T, wIter t ∈ S₁ ×ˢ S₂)
    (hsc₁ : ∀ x ∈ S₁, ∀ x' ∈ S₁, (normX (x - x')) ^ 2 * (μX / 2) ≤ D₁ x x')
    (hsc₂ : ∀ y ∈ S₂, ∀ y' ∈ S₂, (normY (y - y')) ^ 2 * (μY / 2) ≤ D₂ y y')
    (hsmooth₁ : ∀ z ∈ S₁ ×ˢ S₂, ∀ z' ∈ S₁ ×ˢ S₂, ∀ dx : X,
      |pair₁ (gradX z.1 z.2 - gradX z'.1 z'.2) dx| ≤
        (β₁₁ * normX (z.1 - z'.1) + β₁₂ * normY (z.2 - z'.2)) * normX dx)
    (hsmooth₂ : ∀ z ∈ S₁ ×ˢ S₂, ∀ z' ∈ S₁ ×ˢ S₂, ∀ dy : Y,
      |pair₂ (gradY z.1 z.2 - gradY z'.1 z'.2) dy| ≤
        (β₂₁ * normX (z.1 - z'.1) + β₂₂ * normY (z.2 - z'.2)) * normY dy)
    (hprox_w : ∀ t < T, ∀ u ∈ S₁ ×ˢ S₂,
      η * jointPair pair₁ pair₂ (jointSaddleGrad gradX gradY (zIter t)) (wIter t - u) ≤
        jointBregmanDiv D₁ D₂ a b u (zIter t) -
          jointBregmanDiv D₁ D₂ a b u (wIter t) - jointBregmanDiv D₁ D₂ a b (wIter t) (zIter t))
    (hprox_next : ∀ t < T, ∀ u ∈ S₁ ×ˢ S₂,
      η * jointPair pair₁ pair₂ (jointSaddleGrad gradX gradY (wIter t)) (zIter (t + 1) - u) ≤
        jointBregmanDiv D₁ D₂ a b u (zIter t) -
          jointBregmanDiv D₁ D₂ a b u (zIter (t + 1)) -
          jointBregmanDiv D₁ D₂ a b (zIter (t + 1)) (zIter t))
    (hconv : ∀ x ∈ S₁, ∀ x' ∈ S₁, ∀ y ∈ S₂, f x' y - f x y ≤ pair₁ (gradX x' y) (x' - x))
    (hconc : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ y' ∈ S₂, f x y - f x y' ≤ -pair₂ (gradY x y') (y' - y))
    (hR_X : ∀ x ∈ S₁, D₁ x (zIter 0).1 ≤ R_XSq) (hR_Y : ∀ y ∈ S₂, D₂ y (zIter 0).2 ≤ R_YSq)
    {xHat : X} {yHat : Y} (hxHat : xHat ∈ S₁) (hyHat : yHat ∈ S₂)
    (hjensen_x : ∀ y ∈ S₂, f xHat y ≤ (T : ℝ)⁻¹ * ∑ t ∈ range T, f (wIter t).1 y)
    (hjensen_y : ∀ x ∈ S₁, (T : ℝ)⁻¹ * ∑ t ∈ range T, f x (wIter t).2 ≤ f x yHat) :
    (∀ x ∈ S₁, ∀ y ∈ S₂,
      f xHat y - f x yHat ≤ (a * R_XSq + b * R_YSq) / ((T : ℝ) * η)) ∧
      IsEpsNearlySaddlePoint S₁ S₂ f ((a * R_XSq + b * R_YSq) / ((T : ℝ) * η)) xHat yHat := by
  let μ : ℝ := min μX μY
  let β : ℝ := paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂
  let normZ : X × Y → ℝ := fun z ↦ Real.sqrt μ * jointProductNorm normX normY a b z
  let β' : ℝ := β / μ
  have hμ_pos : 0 < μ := lt_min hμX hμY
  have hβ_nn : 0 ≤ β := paperMirrorProxBeta_nonneg b β₁₂ β₂₁ β₂₂ ha.le hβ₁₁
  have hβ'_nn : 0 ≤ β' := div_nonneg hβ_nn hμ_pos.le
  have hηβ' : η * β' ≤ 1 := by
    dsimp [β', β, μ]; rw [mul_div_assoc', div_le_one hμ_pos]; exact hηβ
  have hjp_sub_left : ∀ u₁ u₂ v : X × Y,
      jointPair pair₁ pair₂ (u₁ - u₂) v =
        jointPair pair₁ pair₂ u₁ v - jointPair pair₁ pair₂ u₂ v := fun u₁ u₂ v ↦ by
    simp only [jointPair_def, Prod.fst_sub, Prod.snd_sub, hsub₁_left, hsub₂_left]; ring
  have hjp_sub_right : ∀ u v₁ v₂ : X × Y,
      jointPair pair₁ pair₂ u (v₁ - v₂) =
        jointPair pair₁ pair₂ u v₁ - jointPair pair₁ pair₂ u v₂ := fun u v₁ v₂ ↦ by
    simp only [jointPair_def, Prod.fst_sub, Prod.snd_sub, hsub₁_right, hsub₂_right]; ring
  have hzero₂ : ∀ v, pair₂ 0 v = 0 := fun v ↦ by
    have h := hsub₂_left 0 0 v; rw [sub_zero] at h; linarith
  have hneg₂ : ∀ g dy, pair₂ (-g) dy = -pair₂ g dy := fun g dy ↦ by
    have h := hsub₂_left 0 g dy; rw [zero_sub, hzero₂, zero_sub] at h; exact h
  have hneg₂_left : ∀ g₁ g₂ dy, pair₂ (-g₁ - -g₂) dy = -pair₂ (g₁ - g₂) dy := fun g₁ g₂ dy ↦ by
    rw [hsub₂_left, hneg₂, hneg₂, hsub₂_left]; ring
  have hstep : ∀ t < T, ∀ z ∈ S₁ ×ˢ S₂,
      η * jointPair pair₁ pair₂ (jointSaddleGrad gradX gradY (wIter t)) (wIter t - z) ≤
        jointBregmanDiv D₁ D₂ a b z (zIter t) -
          jointBregmanDiv D₁ D₂ a b z (zIter (t + 1)) := by
    intro t ht z hz
    have hzt := hz_mem t ht.le; have hzt1 := hz_mem (t + 1) ht; have hwt := hw_mem t ht
    refine mirror_prox_step_le_sub (jointPair pair₁ pair₂) hjp_sub_left hjp_sub_right
      (jointBregmanDiv D₁ D₂ a b) normZ (jointSaddleGrad gradX gradY)
      hzt hwt hzt1 hz hη.le hβ'_nn hηβ' (hprox_w t ht) (hprox_next t ht)
      (fun u hu v hv ↦ ?_) ?_ ?_
    · have hsc := jointBregmanDiv_min_stronglyConvex D₁ D₂ normX normY ha.le hb.le hsc₁ hsc₂ hu hv
      dsimp [normZ, μ]; rw [mul_pow, Real.sq_sqrt hμ_pos.le]; linarith
    · dsimp [normZ]
      simp only [jointProductNorm_def, Prod.fst_sub, Prod.snd_sub,
        hnormX_symm (wIter t).1 (zIter (t + 1)).1, hnormY_symm (wIter t).2 (zIter (t + 1)).2]
    · have hlip := jointSaddleGrad_productNorm_lipschitz pair₁ pair₂ hneg₂_left normX normY
        gradX gradY ha hb hβ₁₁ hβ₁₂ hβ₂₁ hβ₂₂
        (hsmooth₁ (wIter t) hwt (zIter t) hzt (wIter t - zIter (t + 1)).1)
        (hsmooth₂ (wIter t) hwt (zIter t) hzt (wIter t - zIter (t + 1)).2)
      refine hlip.trans_eq ?_
      calc β * jointProductNorm normX normY a b (wIter t - zIter t) *
            jointProductNorm normX normY a b (wIter t - zIter (t + 1))
        _ = (β / μ) * (Real.sqrt μ * Real.sqrt μ) *
            jointProductNorm normX normY a b (wIter t - zIter t) *
            jointProductNorm normX normY a b (wIter t - zIter (t + 1)) := by
          rw [Real.mul_self_sqrt hμ_pos.le, div_mul_cancel₀ _ hμ_pos.ne']
        _ = β' * normZ (wIter t - zIter t) * normZ (wIter t - zIter (t + 1)) := by
          dsimp [normZ, β']; ring
  have hD₁_nonneg : ∀ x ∈ S₁, 0 ≤ D₁ x (zIter T).1 := fun x hx ↦
    le_trans (by positivity) (hsc₁ x hx (zIter T).1 (hz_mem T le_rfl).1)
  have hD₂_nonneg : ∀ y ∈ S₂, 0 ≤ D₂ y (zIter T).2 := fun y hy ↦
    le_trans (by positivity) (hsc₂ y hy (zIter T).2 (hz_mem T le_rfl).2)
  have hgap_all : ∀ x ∈ S₁, ∀ y ∈ S₂,
      f xHat y - f x yHat ≤ (a * R_XSq + b * R_YSq) / ((T : ℝ) * η) :=
    fun x hx y hy ↦ mirror_prox_ergodic_gap_le pair₁ pair₂ hneg₂ D₁ D₂ f gradX gradY
      hT ha.le hb.le hη zIter wIter hw_mem hconv hconc hstep hD₁_nonneg hD₂_nonneg
      hR_X hR_Y hx hy (hjensen_x y hy) (hjensen_y x hx)
  exact ⟨hgap_all,
    mirror_prox_isEpsNearlySaddlePoint_of_forall_sub_le S₁ S₂ f hxHat hyHat hgap_all⟩

/-- **General Mirror-Prox Convergence Lemma (`\label{thm: MP conv general}`)**: under $\mu_X$- and
$\mu_Y$-strong convexity of $D_1, D_2$, general
$(\beta_{11}, \beta_{12}, \beta_{21}, \beta_{22})$-smoothness, and step size
$\eta = (\min \mu_X \mu_Y) / \beta$ where
$\beta = \mathrm{paperMirrorProxBeta}(a, b, \beta_{11}, \beta_{12}, \beta_{21}, \beta_{22}) > 0$,
the averaged midpoint iterates $(\hat{x}, \hat{y}) \in S_1 \times S_2$ form an
$\varepsilon$-nearly saddle point with
$\varepsilon = \beta \frac{a R_X^2 + b R_Y^2}{\min \mu_X \mu_Y} \cdot \frac{1}{T}$. -/
theorem mirror_prox_conv_general_paper {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (pair₁ : X → X → ℝ) (pair₂ : Y → Y → ℝ)
    (hsub₁_left : ∀ u₁ u₂ v, pair₁ (u₁ - u₂) v = pair₁ u₁ v - pair₁ u₂ v)
    (hsub₁_right : ∀ u v₁ v₂, pair₁ u (v₁ - v₂) = pair₁ u v₁ - pair₁ u v₂)
    (hsub₂_left : ∀ u₁ u₂ v, pair₂ (u₁ - u₂) v = pair₂ u₁ v - pair₂ u₂ v)
    (hsub₂_right : ∀ u v₁ v₂, pair₂ u (v₁ - v₂) = pair₂ u v₁ - pair₂ u v₂)
    (D₁ : X → X → ℝ) (D₂ : Y → Y → ℝ) (normX : X → ℝ) (normY : Y → ℝ)
    (hnormX_symm : ∀ x x' : X, normX (x - x') = normX (x' - x))
    (hnormY_symm : ∀ y y' : Y, normY (y - y') = normY (y' - y))
    (f : X → Y → ℝ) (gradX : X → Y → X) (gradY : X → Y → Y)
    {S₁ : Set X} {S₂ : Set Y} {T : ℕ} (hT : 0 < T)
    {μX μY a b β₁₁ β₁₂ β₂₁ β₂₂ η R_XSq R_YSq : ℝ}
    (hμX : 0 < μX) (hμY : 0 < μY) (ha : 0 < a) (hb : 0 < b)
    (hβ₁₁ : 0 ≤ β₁₁) (hβ₁₂ : 0 ≤ β₁₂) (hβ₂₁ : 0 ≤ β₂₁) (hβ₂₂ : 0 ≤ β₂₂)
    (hβ_pos : 0 < paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂)
    (hη : η = min μX μY / paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂)
    (zIter wIter : ℕ → X × Y)
    (hz_mem : ∀ t ≤ T, zIter t ∈ S₁ ×ˢ S₂) (hw_mem : ∀ t < T, wIter t ∈ S₁ ×ˢ S₂)
    (hsc₁ : ∀ x ∈ S₁, ∀ x' ∈ S₁, (normX (x - x')) ^ 2 * (μX / 2) ≤ D₁ x x')
    (hsc₂ : ∀ y ∈ S₂, ∀ y' ∈ S₂, (normY (y - y')) ^ 2 * (μY / 2) ≤ D₂ y y')
    (hsmooth₁ : ∀ z ∈ S₁ ×ˢ S₂, ∀ z' ∈ S₁ ×ˢ S₂, ∀ dx : X,
      |pair₁ (gradX z.1 z.2 - gradX z'.1 z'.2) dx| ≤
        (β₁₁ * normX (z.1 - z'.1) + β₁₂ * normY (z.2 - z'.2)) * normX dx)
    (hsmooth₂ : ∀ z ∈ S₁ ×ˢ S₂, ∀ z' ∈ S₁ ×ˢ S₂, ∀ dy : Y,
      |pair₂ (gradY z.1 z.2 - gradY z'.1 z'.2) dy| ≤
        (β₂₁ * normX (z.1 - z'.1) + β₂₂ * normY (z.2 - z'.2)) * normY dy)
    (hprox_w : ∀ t < T, ∀ u ∈ S₁ ×ˢ S₂,
      η * jointPair pair₁ pair₂ (jointSaddleGrad gradX gradY (zIter t)) (wIter t - u) ≤
        jointBregmanDiv D₁ D₂ a b u (zIter t) -
          jointBregmanDiv D₁ D₂ a b u (wIter t) - jointBregmanDiv D₁ D₂ a b (wIter t) (zIter t))
    (hprox_next : ∀ t < T, ∀ u ∈ S₁ ×ˢ S₂,
      η * jointPair pair₁ pair₂ (jointSaddleGrad gradX gradY (wIter t)) (zIter (t + 1) - u) ≤
        jointBregmanDiv D₁ D₂ a b u (zIter t) -
          jointBregmanDiv D₁ D₂ a b u (zIter (t + 1)) -
          jointBregmanDiv D₁ D₂ a b (zIter (t + 1)) (zIter t))
    (hconv : ∀ x ∈ S₁, ∀ x' ∈ S₁, ∀ y ∈ S₂, f x' y - f x y ≤ pair₁ (gradX x' y) (x' - x))
    (hconc : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ y' ∈ S₂, f x y - f x y' ≤ -pair₂ (gradY x y') (y' - y))
    (hR_X : ∀ x ∈ S₁, D₁ x (zIter 0).1 ≤ R_XSq) (hR_Y : ∀ y ∈ S₂, D₂ y (zIter 0).2 ≤ R_YSq)
    {xHat : X} {yHat : Y} (hxHat : xHat ∈ S₁) (hyHat : yHat ∈ S₂)
    (hjensen_x : ∀ y ∈ S₂, f xHat y ≤ (T : ℝ)⁻¹ * ∑ t ∈ range T, f (wIter t).1 y)
    (hjensen_y : ∀ x ∈ S₁, (T : ℝ)⁻¹ * ∑ t ∈ range T, f x (wIter t).2 ≤ f x yHat) :
    (∀ x ∈ S₁, ∀ y ∈ S₂,
      f xHat y - f x yHat ≤
        paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂ * ((a * R_XSq + b * R_YSq) / min μX μY) *
          (1 / (T : ℝ))) ∧
      IsEpsNearlySaddlePoint S₁ S₂ f
        (paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂ * ((a * R_XSq + b * R_YSq) / min μX μY) *
          (1 / (T : ℝ)))
        xHat yHat := by
  have hμ_pos : 0 < min μX μY := lt_min hμX hμY
  have hη_pos : 0 < η := hη ▸ div_pos hμ_pos hβ_pos
  have hηβ : η * paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂ ≤ min μX μY := by
    rw [hη, div_mul_cancel₀ _ hβ_pos.ne']
  have hrate : (a * R_XSq + b * R_YSq) / ((T : ℝ) * η) =
      paperMirrorProxBeta a b β₁₁ β₁₂ β₂₁ β₂₂ * ((a * R_XSq + b * R_YSq) / min μX μY) *
        (1 / (T : ℝ)) := by
    have hT0 : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    rw [hη]; field_simp [hT0, hμ_pos.ne', hβ_pos.ne']
  rw [← hrate]
  exact mirror_prox_conv_general_paper_of_step pair₁ pair₂ hsub₁_left hsub₁_right hsub₂_left
    hsub₂_right D₁ D₂ normX normY hnormX_symm hnormY_symm f gradX gradY hT hμX hμY ha hb
    hβ₁₁ hβ₁₂ hβ₂₁ hβ₂₂ hη_pos hηβ zIter wIter hz_mem hw_mem hsc₁ hsc₂ hsmooth₁ hsmooth₂
    hprox_w hprox_next hconv hconc hR_X hR_Y hxHat hyHat hjensen_x hjensen_y

end SaddlePointAndConvergence

end Papers.arxiv_2505_00940
