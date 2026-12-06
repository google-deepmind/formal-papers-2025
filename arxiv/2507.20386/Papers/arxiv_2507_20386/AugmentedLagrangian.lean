module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Brosch, Jan Schwiddessen, Angelika
   Wiegele, "The Augmented Mixing Method: Computing High-Accuracy Primal-Dual Solutions to
   Large-Scale SDPs via Column Updates", arXiv:2507.20386, https://arxiv.org/abs/2507.20386,
   DOI: https://doi.org/10.1080/10556788.2026.2683647. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20386.MixedSDP
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Augmented Lagrangian, Slack Elimination, Expanded Form, and Exact Gradient

Formalization of the Burer–Monteiro augmented Lagrangian formulation, slack-variable elimination,
active-set expansion, exact Frobenius gradient, and $C^1$ regularity from Section 3.2 of
Brosch–Schwiddessen–Wiegele (`arXiv:2507.20386`):

1. **Slack-variable Augmented Lagrangian (`augLagWithSlack`)**: slack-equality reformulation of
   inequality constraints (`isBmPrimalFeasible_iff_exists_slack`) and the quadratic penalty
   Lagrangian $\bar{\mathcal{L}}(V, s, y^a, y^b; \mu)$.
2. **Slack elimination (`augLag`, `optimalSlackSq`, `optimalSlack`)**: closed-form completion of
   the square (`augLagWithSlack_eq_sq_add`), exact attainment (`augLagWithSlack_optimalSlack`),
   pointwise lower bound (`augLag_le_augLagWithSlack`), characterization of global slack minimizers
   (`isMinOn_augLagWithSlack_iff`), and `IsGLB` / `iInf` equivalence (`isGLB_augLagWithSlack`,
   `augLag_eq_iInf`).
3. **Active inequality set and expanded form (`activeIneqFinset`, `inactiveIneqFinset`)**:
   partition of `[m_b]` into active ($I$) and inactive ($I^c$) constraints, exact penalty
   decomposition (`ineqPenalty_eq_expanded`), and expanded augmented Lagrangian
   (`augLag_eq_expanded`).
4. **Exact gradient and $C^1$ regularity (`augLagGrad`, `augLagGradCLM`)**: explicit gradient
   matrix matching `2 V (C - \sum (y_i^a + \mu(a_i - \langle A_i, V^\top V\rangle)) A_i -
   \sum_{j \in I} (y_j^b + \mu(b_j - \langle B_j, V^\top V\rangle)) B_j)`, dual-slack
   factorization (`augLagGrad_eq_dualSlack`), Fréchet derivative (`hasFDerivAt_augLag`), Hilbert
   gradient (`hasGradientAt_augLag`, `gradient_augLag`), $C^1$ smoothness (`contDiff_augLag`),
   first-order optimality at local extrema, and stationarity at KKT points
   (`augLagGrad_eq_zero_of_isKktTriple`).
5. **Concrete non-degenerate witness (`augLag_fin2_witness`)**: explicit evaluation on a
   `MixedSdp 2 1 2` instance with strictly separating active and inactive inequality constraints,
   positive optimal slack, strict gap above slack minimum, nonzero explicit gradient, and KKT
   stationarity.

## Main declarations

- `Papers.arxiv_2507_20386.augLagWithSlack`, `Papers.arxiv_2507_20386.augLag`,
  `Papers.arxiv_2507_20386.optimalSlackSq`, `Papers.arxiv_2507_20386.optimalSlack`,
  `Papers.arxiv_2507_20386.isBmPrimalFeasible_iff_exists_slack`,
  `Papers.arxiv_2507_20386.augLagWithSlack_optimalSlack`,
  `Papers.arxiv_2507_20386.augLag_le_augLagWithSlack`,
  `Papers.arxiv_2507_20386.isMinOn_augLagWithSlack_iff`,
  `Papers.arxiv_2507_20386.isGLB_augLagWithSlack`,
  `Papers.arxiv_2507_20386.augLag_eq_iInf`.
- `Papers.arxiv_2507_20386.activeIneqFinset`,
  `Papers.arxiv_2507_20386.inactiveIneqFinset`,
  `Papers.arxiv_2507_20386.ineqPenalty_eq_expanded`,
  `Papers.arxiv_2507_20386.augLag_eq_expanded`.
- `Papers.arxiv_2507_20386.FrobeniusDual`,
  `Papers.arxiv_2507_20386.frobeniusDualCLM`,
  `Papers.arxiv_2507_20386.augLagGrad`, `Papers.arxiv_2507_20386.augLagGradCLM`,
  `Papers.arxiv_2507_20386.augLagGrad_eq_sum_max`,
  `Papers.arxiv_2507_20386.augLagGrad_eq_dualSlack`,
  `Papers.arxiv_2507_20386.hasFDerivAt_augLag`,
  `Papers.arxiv_2507_20386.hasGradientAt_augLag`,
  `Papers.arxiv_2507_20386.gradient_augLag`,
  `Papers.arxiv_2507_20386.contDiff_augLag`,
  `Papers.arxiv_2507_20386.augLagGrad_eq_zero_of_isKktTriple`,
  `Papers.arxiv_2507_20386.augLag_fin2_witness`.

## Source correspondence

- Section 3.2 (slack transformation and $\bar{\mathcal{L}}$):
  `isBmPrimalFeasible_iff_exists_slack`, `augLagWithSlack`.
- Section 3.2 (Rockafellar slack elimination $\mathcal{L} = \min_s \bar{\mathcal{L}}$):
  `augLag`, `optimalSlackSq`, `optimalSlack`, `isMinOn_augLagWithSlack_iff`,
  `isGLB_augLagWithSlack`, `augLag_eq_iInf`.
- Section 3.2 (active set $I$, $I^c$, expanded $\mathcal{L}$):
  `activeIneqFinset`, `inactiveIneqFinset`, `ineqPenalty_eq_expanded`, `augLag_eq_expanded`.
- Section 3.2 (gradient $\nabla_V \mathcal{L}$ and $C^1$ regularity):
  `augLagGrad`, `augLagGradCLM`, `hasFDerivAt_augLag`, `hasGradientAt_augLag`,
  `gradient_augLag`, `contDiff_augLag`.

## Formalization Notes

None.
-/

public section

open Matrix Set Filter Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius Gradient

namespace Papers.arxiv_2507_20386

/-! ### 1. Slack-variable and Rockafellar-eliminated Augmented Lagrangians -/

section SlackAndElimination

variable {k n mₐ m_b : ℕ}

private lemma inner_eqResidual_eq_sum (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    ⟪yₐ, WithLp.toLp 2 P.a - P.eqOp (bmFactor V)⟫_ℝ =
      ∑ i : Fin mₐ, yₐ.ofLp i * (P.a i - (P.eqOp (bmFactor V)).ofLp i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eqResidual_eq_sum (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) :
    ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor V)‖ ^ 2 =
      ∑ i : Fin mₐ, (P.a i - (P.eqOp (bmFactor V)).ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Reformulation of Burer–Monteiro primal feasibility via squared slack variables
$b_j - \langle B_j, V^\top V \rangle + s_j^2 = 0$. -/
theorem isBmPrimalFeasible_iff_exists_slack (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) :
    P.IsBmPrimalFeasible V ↔
      P.eqOp (bmFactor V) = WithLp.toLp 2 P.a ∧
        ∃ s : Fin m_b → ℝ, ∀ j, P.b j - (P.ineqOp (bmFactor V)).ofLp j + s j ^ 2 = 0 := by
  rw [MixedSdp.isBmPrimalFeasible_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨heq, fun j ↦ Real.sqrt ((P.ineqOp (bmFactor V)).ofLp j - P.b j),
    fun j ↦ ?_⟩, fun ⟨heq, s, hs⟩ ↦ ⟨heq, fun j ↦ ?_⟩⟩
  · rw [Real.sq_sqrt (sub_nonneg.mpr (hineq j))]; ring
  · linarith [sq_nonneg (s j), hs j]

/-- Slack-variable Augmented Lagrangian
$\bar{\mathcal{L}}(V, s, y^a, y^b; \mu)$ for the Burer–Monteiro formulation of a mixed SDP,
obtained by introducing squared slacks $s_i^2$ into each inequality constraint. -/
@[expose] noncomputable def augLagWithSlack (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (s : Fin m_b → ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) : ℝ :=
  P.bmObj V + ⟪yₐ, WithLp.toLp 2 P.a - P.eqOp (bmFactor V)⟫_ℝ +
    (μ / 2) * ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor V)‖ ^ 2 +
    ∑ i : Fin m_b,
      (y_b.ofLp i * (P.b i - (P.ineqOp (bmFactor V)).ofLp i + s i ^ 2) +
        (μ / 2) * (P.b i - (P.ineqOp (bmFactor V)).ofLp i + s i ^ 2) ^ 2)

/-- Definitional formula for `augLagWithSlack`. -/
lemma augLagWithSlack_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (s : Fin m_b → ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagWithSlack P V s yₐ y_b μ =
      P.bmObj V + ⟪yₐ, WithLp.toLp 2 P.a - P.eqOp (bmFactor V)⟫_ℝ +
        (μ / 2) * ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor V)‖ ^ 2 +
        ∑ i : Fin m_b,
          (y_b.ofLp i * (P.b i - (P.ineqOp (bmFactor V)).ofLp i + s i ^ 2) +
            (μ / 2) * (P.b i - (P.ineqOp (bmFactor V)).ofLp i + s i ^ 2) ^ 2) :=
  rfl

/-- Evaluation formula for `augLagWithSlack`. -/
@[simp, grind =]
lemma augLagWithSlack_apply (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (s : Fin m_b → ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagWithSlack P V s yₐ y_b μ =
      P.bmObj V + ⟪yₐ, WithLp.toLp 2 P.a - P.eqOp (bmFactor V)⟫_ℝ +
        (μ / 2) * ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor V)‖ ^ 2 +
        ∑ i : Fin m_b,
          (y_b.ofLp i * (P.b i - (P.ineqOp (bmFactor V)).ofLp i + s i ^ 2) +
            (μ / 2) * (P.b i - (P.ineqOp (bmFactor V)).ofLp i + s i ^ 2) ^ 2) :=
  rfl

/-- Componentwise sum expansion of `augLagWithSlack`. -/
theorem augLagWithSlack_eq_sum (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (s : Fin m_b → ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagWithSlack P V s yₐ y_b μ =
      P.bmObj V +
        ∑ i : Fin mₐ, yₐ.ofLp i * (P.a i - (P.eqOp (bmFactor V)).ofLp i) +
        (μ / 2) * ∑ i : Fin mₐ, (P.a i - (P.eqOp (bmFactor V)).ofLp i) ^ 2 +
        ∑ j : Fin m_b,
          (y_b.ofLp j * (P.b j - (P.ineqOp (bmFactor V)).ofLp j + s j ^ 2) +
            (μ / 2) * (P.b j - (P.ineqOp (bmFactor V)).ofLp j + s j ^ 2) ^ 2) := by
  rw [augLagWithSlack_def, inner_eqResidual_eq_sum, norm_sq_eqResidual_eq_sum]

/-- On the slack-equality feasible manifold, `augLagWithSlack` agrees with `P.bmObj V`. -/
theorem augLagWithSlack_eq_bmObj_of_slack_eq_zero (P : MixedSdp n mₐ m_b)
    {V : Matrix (Fin k) (Fin n) ℝ} {s : Fin m_b → ℝ}
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ)
    (heq : P.eqOp (bmFactor V) = WithLp.toLp 2 P.a)
    (hs : ∀ j, P.b j - (P.ineqOp (bmFactor V)).ofLp j + s j ^ 2 = 0) :
    augLagWithSlack P V s yₐ y_b μ = P.bmObj V := by
  rw [augLagWithSlack_def, heq, sub_self, inner_zero_right, norm_zero, sq, mul_zero, mul_zero,
    add_zero, add_zero]
  have hsum0 : (∑ i : Fin m_b,
      (y_b.ofLp i * (P.b i - (P.ineqOp (bmFactor V)).ofLp i + s i ^ 2) +
        (μ / 2) * (P.b i - (P.ineqOp (bmFactor V)).ofLp i + s i ^ 2) ^ 2)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hs j]; ring
  rw [hsum0, add_zero]

/-- Rockafellar slack-eliminated Augmented Lagrangian $\mathcal{L}(V, y^a, y^b; \mu)$ for the
Burer–Monteiro formulation of a mixed SDP. -/
@[expose] noncomputable def augLag (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) : ℝ :=
  P.bmObj V + ⟪yₐ, WithLp.toLp 2 P.a - P.eqOp (bmFactor V)⟫_ℝ +
    (μ / 2) * ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor V)‖ ^ 2 +
    (1 / (2 * μ)) * ‖WithLp.toLp 2 (fun j : Fin m_b ↦
      max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0)‖ ^ 2 -
    (1 / (2 * μ)) * ‖y_b‖ ^ 2

/-- Definitional formula for `augLag`. -/
lemma augLag_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLag P V yₐ y_b μ =
      P.bmObj V + ⟪yₐ, WithLp.toLp 2 P.a - P.eqOp (bmFactor V)⟫_ℝ +
        (μ / 2) * ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor V)‖ ^ 2 +
        (1 / (2 * μ)) * ‖WithLp.toLp 2 (fun j : Fin m_b ↦
          max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0)‖ ^ 2 -
        (1 / (2 * μ)) * ‖y_b‖ ^ 2 :=
  rfl

/-- Evaluation formula for `augLag`. -/
@[simp, grind =]
lemma augLag_apply (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLag P V yₐ y_b μ =
      P.bmObj V + ⟪yₐ, WithLp.toLp 2 P.a - P.eqOp (bmFactor V)⟫_ℝ +
        (μ / 2) * ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor V)‖ ^ 2 +
        (1 / (2 * μ)) * ‖WithLp.toLp 2 (fun j : Fin m_b ↦
          max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0)‖ ^ 2 -
        (1 / (2 * μ)) * ‖y_b‖ ^ 2 :=
  rfl

/-- Optimal squared slack value
$s_j^{*2} = \max\{0, -(y_j^b / \mu + b_j - \langle B_j, V^\top V \rangle)\}$
minimizing `augLagWithSlack` over $s \in \mathbb{R}^{m_b}$ for fixed $V$. -/
@[expose] noncomputable def optimalSlackSq (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) : ℝ :=
  max 0 (-(y_b.ofLp j / μ + (P.b j - (P.ineqOp (bmFactor V)).ofLp j)))

/-- Definitional formula for `optimalSlackSq`. -/
lemma optimalSlackSq_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) :
    optimalSlackSq P V y_b μ j =
      max 0 (-(y_b.ofLp j / μ + (P.b j - (P.ineqOp (bmFactor V)).ofLp j))) :=
  rfl

/-- Componentwise evaluation of `optimalSlackSq`. -/
@[simp, grind =]
lemma optimalSlackSq_apply (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) :
    optimalSlackSq P V y_b μ j =
      max 0 (-(y_b.ofLp j / μ + (P.b j - (P.ineqOp (bmFactor V)).ofLp j))) :=
  rfl

/-- Every entry of `optimalSlackSq` is nonnegative. -/
lemma optimalSlackSq_nonneg (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) :
    0 ≤ optimalSlackSq P V y_b μ j :=
  le_max_left _ _

/-- Optimal slack vector $s_j^* = \sqrt{\max\{0, -(y_j^b/\mu + b_j -
\langle B_j, V^\top V \rangle)\}}$ minimizing `augLagWithSlack` over $s \in \mathbb{R}^{m_b}$
for fixed $V$. -/
@[expose] noncomputable def optimalSlack (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) : ℝ :=
  Real.sqrt (optimalSlackSq P V y_b μ j)

/-- Definitional formula for `optimalSlack`. -/
lemma optimalSlack_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) :
    optimalSlack P V y_b μ j = Real.sqrt (optimalSlackSq P V y_b μ j) :=
  rfl

/-- Componentwise evaluation of `optimalSlack`. -/
@[simp, grind =]
lemma optimalSlack_apply (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) :
    optimalSlack P V y_b μ j = Real.sqrt (optimalSlackSq P V y_b μ j) :=
  rfl

/-- Squaring `optimalSlack` recovers `optimalSlackSq`. -/
lemma optimalSlack_sq (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) :
    optimalSlack P V y_b μ j ^ 2 = optimalSlackSq P V y_b μ j :=
  Real.sq_sqrt (optimalSlackSq_nonneg P V y_b μ j)

private lemma max_zero_neg_add_self (r : ℝ) : max 0 (-r) + r = max r 0 := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right (neg_nonneg.mpr h), max_eq_right h]; ring
  · rw [max_eq_left (neg_nonpos.mpr h), max_eq_left h]; ring

private lemma scalar_slack_sq_identity {y d t μ : ℝ} (hμ : μ ≠ 0) :
    y * (d + t) + (μ / 2) * (d + t) ^ 2 =
      (μ / 2) * (t + (y / μ + d)) ^ 2 - (1 / (2 * μ)) * y ^ 2 := by
  field_simp [hμ]; ring

private lemma scalar_slack_min_value {y d μ : ℝ} (hμ : 0 < μ) :
    (μ / 2) * (max 0 (-(y / μ + d)) + (y / μ + d)) ^ 2 - (1 / (2 * μ)) * y ^ 2 =
      (1 / (2 * μ)) * (max (y + μ * d) 0) ^ 2 - (1 / (2 * μ)) * y ^ 2 := by
  rw [max_zero_neg_add_self]
  have hmax : max (y / μ + d) 0 = max (y + μ * d) 0 / μ := by
    rw [show y / μ + d = (y + μ * d) / μ by field_simp [hμ.ne']]
    rcases le_total (y + μ * d) 0 with h | h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hμ.le), max_eq_right h, zero_div]
    · rw [max_eq_left (div_nonneg h hμ.le), max_eq_left h]
  rw [hmax]; field_simp [hμ.ne']

private lemma scalar_slack_sq_le {r t : ℝ} (ht : 0 ≤ t) :
    (max r 0) ^ 2 ≤ (t + r) ^ 2 ∧ ((t + r) ^ 2 = (max r 0) ^ 2 ↔ t = max 0 (-r)) := by
  rcases le_total r 0 with hr | hr
  · rw [max_eq_right hr, max_eq_right (neg_nonneg.mpr hr), sq, mul_zero]
    exact ⟨sq_nonneg _, by rw [sq_eq_zero_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  · rw [max_eq_left hr, max_eq_left (neg_nonpos.mpr hr)]
    refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun h0 ↦ by rw [h0, zero_add]⟩⟩
    rcases mul_eq_zero.mp (show (t + r - r) * (t + r + r) = 0 by linarith) with h1 | h2 <;> linarith

/-- Completion-of-the-square identity for `augLagWithSlack` as a quadratic in `s j ^ 2`
for any `μ ≠ 0`. -/
theorem augLagWithSlack_eq_sq_add (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (s : Fin m_b → ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : μ ≠ 0) :
    augLagWithSlack P V s yₐ y_b μ =
      P.bmObj V + ⟪yₐ, WithLp.toLp 2 P.a - P.eqOp (bmFactor V)⟫_ℝ +
        (μ / 2) * ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor V)‖ ^ 2 +
        ∑ j : Fin m_b,
          ((μ / 2) * (s j ^ 2 + (y_b.ofLp j / μ + (P.b j - (P.ineqOp (bmFactor V)).ofLp j))) ^ 2) -
        (1 / (2 * μ)) * ‖y_b‖ ^ 2 := by
  rw [augLagWithSlack_def, EuclideanSpace.norm_sq_eq y_b]
  have hsplit : (∑ j : Fin m_b,
      (y_b.ofLp j * (P.b j - (P.ineqOp (bmFactor V)).ofLp j + s j ^ 2) +
        (μ / 2) * (P.b j - (P.ineqOp (bmFactor V)).ofLp j + s j ^ 2) ^ 2)) =
      (∑ j : Fin m_b, (μ / 2) *
        (s j ^ 2 + (y_b.ofLp j / μ + (P.b j - (P.ineqOp (bmFactor V)).ofLp j))) ^ 2) -
        (1 / (2 * μ)) * ∑ j : Fin m_b, ‖y_b.ofLp j‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact scalar_slack_sq_identity hμ
  rw [hsplit]
  ring

/-- Exact attainment of the slack minimum: `augLagWithSlack` evaluated at `optimalSlack` equals
`augLag` for every `0 < μ`. -/
theorem augLagWithSlack_optimalSlack (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    augLagWithSlack P V (optimalSlack P V y_b μ) yₐ y_b μ = augLag P V yₐ y_b μ := by
  rw [augLagWithSlack_eq_sq_add P V (optimalSlack P V y_b μ) yₐ y_b hμ.ne', augLag_def,
    EuclideanSpace.norm_sq_eq y_b,
    EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun j : Fin m_b ↦
      max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0))]
  have hsum :
      (∑ j : Fin m_b, (μ / 2) * (optimalSlack P V y_b μ j ^ 2 +
          (y_b.ofLp j / μ + (P.b j - (P.ineqOp (bmFactor V)).ofLp j))) ^ 2) =
      (1 / (2 * μ)) * ∑ j : Fin m_b, ‖(WithLp.toLp 2 (fun j : Fin m_b ↦
          max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0)).ofLp j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hm := scalar_slack_min_value (y := y_b.ofLp j)
      (d := P.b j - (P.ineqOp (bmFactor V)).ofLp j) hμ
    rw [optimalSlack_sq, optimalSlackSq_apply]
    linarith
  linarith

/-- Global slack lower bound: for `0 < μ`, `augLag P V yₐ y_b μ ≤ augLagWithSlack P V s yₐ y_b μ`
for every slack vector `s : Fin m_b → ℝ`. -/
theorem augLag_le_augLagWithSlack (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (s : Fin m_b → ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    augLag P V yₐ y_b μ ≤ augLagWithSlack P V s yₐ y_b μ := by
  rw [← augLagWithSlack_optimalSlack P V yₐ y_b hμ,
    augLagWithSlack_eq_sq_add P V (optimalSlack P V y_b μ) yₐ y_b hμ.ne',
    augLagWithSlack_eq_sq_add P V s yₐ y_b hμ.ne']
  have hle :
      (∑ j : Fin m_b, (μ / 2) * (optimalSlack P V y_b μ j ^ 2 +
        (y_b.ofLp j / μ + (P.b j - (P.ineqOp (bmFactor V)).ofLp j))) ^ 2) ≤
      ∑ j : Fin m_b, (μ / 2) * (s j ^ 2 +
        (y_b.ofLp j / μ + (P.b j - (P.ineqOp (bmFactor V)).ofLp j))) ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (half_pos hμ).le
    rw [optimalSlack_sq, optimalSlackSq_apply, max_zero_neg_add_self]
    exact (scalar_slack_sq_le (sq_nonneg (s j))).1
  linarith

/-- Characterization of global slack minimizers: for `0 < μ`, a slack vector `s` globally
minimizes `w ↦ augLagWithSlack P V w yₐ y_b μ` over `ℝ^{m_b}` if and only if
`s j ^ 2 = optimalSlackSq P V y_b μ j` for every `j : Fin m_b`. -/
theorem isMinOn_augLagWithSlack_iff (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ)
    (s : Fin m_b → ℝ) :
    IsMinOn (fun w : Fin m_b → ℝ ↦ augLagWithSlack P V w yₐ y_b μ) Set.univ s ↔
      ∀ j : Fin m_b, s j ^ 2 = optimalSlackSq P V y_b μ j := by
  refine ⟨fun hs j ↦ ?_, fun hs w _ ↦ ?_⟩
  · have hle : augLagWithSlack P V s yₐ y_b μ ≤
        augLagWithSlack P V (optimalSlack P V y_b μ) yₐ y_b μ := hs (Set.mem_univ _)
    have hge := augLagWithSlack_optimalSlack P V yₐ y_b hμ ▸
      augLag_le_augLagWithSlack P V s yₐ y_b hμ
    have heq : augLagWithSlack P V s yₐ y_b μ =
        augLagWithSlack P V (optimalSlack P V y_b μ) yₐ y_b μ := le_antisymm hle hge
    rw [augLagWithSlack_eq_sq_add P V s yₐ y_b hμ.ne',
      augLagWithSlack_eq_sq_add P V (optimalSlack P V y_b μ) yₐ y_b hμ.ne'] at heq
    have hdiff_nn : ∀ i : Fin m_b, 0 ≤
        (μ / 2) * (s i ^ 2 + (y_b.ofLp i / μ + (P.b i - (P.ineqOp (bmFactor V)).ofLp i))) ^ 2 -
        (μ / 2) * (optimalSlack P V y_b μ i ^ 2 +
          (y_b.ofLp i / μ + (P.b i - (P.ineqOp (bmFactor V)).ofLp i))) ^ 2 := fun i ↦ by
      rw [optimalSlack_sq, optimalSlackSq_apply, max_zero_neg_add_self]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (scalar_slack_sq_le (sq_nonneg (s i))).1 (half_pos hμ).le)
    have hsum0 : (∑ i : Fin m_b,
        ((μ / 2) * (s i ^ 2 + (y_b.ofLp i / μ + (P.b i - (P.ineqOp (bmFactor V)).ofLp i))) ^ 2 -
          (μ / 2) * (optimalSlack P V y_b μ i ^ 2 +
            (y_b.ofLp i / μ + (P.b i - (P.ineqOp (bmFactor V)).ofLp i))) ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hdiff_nn i).mp hsum0 j
      (Finset.mem_univ j)
    have hterm := mul_left_cancel₀ (half_pos hμ).ne' (sub_eq_zero.mp hj0)
    rw [optimalSlack_sq, optimalSlackSq_apply, max_zero_neg_add_self] at hterm
    exact (scalar_slack_sq_le (sq_nonneg (s j))).2.mp hterm
  · have hsame : augLagWithSlack P V s yₐ y_b μ = augLag P V yₐ y_b μ := by
      rw [← augLagWithSlack_optimalSlack P V yₐ y_b hμ, augLagWithSlack_def, augLagWithSlack_def]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [hs j, optimalSlack_sq]
    change augLagWithSlack P V s yₐ y_b μ ≤ augLagWithSlack P V w yₐ y_b μ
    rw [hsame]; exact augLag_le_augLagWithSlack P V w yₐ y_b hμ

/-- `optimalSlack` globally minimizes `s ↦ augLagWithSlack P V s yₐ y_b μ` over `ℝ^{m_b}`. -/
theorem isMinOn_augLagWithSlack_optimalSlack (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    IsMinOn (fun w : Fin m_b → ℝ ↦ augLagWithSlack P V w yₐ y_b μ) Set.univ
      (optimalSlack P V y_b μ) :=
  (isMinOn_augLagWithSlack_iff P V yₐ y_b hμ _).mpr fun j ↦ optimalSlack_sq P V y_b μ j

/-- `augLag` is the exact greatest lower bound of `s ↦ augLagWithSlack P V s yₐ y_b μ`. -/
theorem isGLB_augLagWithSlack (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    IsGLB (Set.range fun s : Fin m_b → ℝ ↦ augLagWithSlack P V s yₐ y_b μ)
      (augLag P V yₐ y_b μ) := by
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨s, rfl⟩; exact augLag_le_augLagWithSlack P V s yₐ y_b hμ
  · rw [← augLagWithSlack_optimalSlack P V yₐ y_b hμ]
    exact hc ⟨optimalSlack P V y_b μ, rfl⟩

/-- Exact slack minimization identity:
$\mathcal{L}(V, y^a, y^b; \mu) = \inf_s \bar{\mathcal{L}}(V, s, y^a, y^b; \mu)$ for $0 < \mu$. -/
theorem augLag_eq_iInf (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    augLag P V yₐ y_b μ = ⨅ s : Fin m_b → ℝ, augLagWithSlack P V s yₐ y_b μ :=
  (isGLB_augLagWithSlack P V yₐ y_b hμ).ciInf_eq.symm

/-- For any Burer–Monteiro primal feasible $V$ and nonnegative dual multiplier $y^b \ge 0$,
$\mathcal{L}(V, y^a, y^b; \mu) \le \langle C, V^\top V \rangle$ when $0 < \mu$. -/
theorem augLag_le_bmObj_of_isBmPrimalFeasible (P : MixedSdp n mₐ m_b)
    {V : Matrix (Fin k) (Fin n) ℝ} (yₐ : EuclideanSpace ℝ (Fin mₐ))
    {y_b : EuclideanSpace ℝ (Fin m_b)} {μ : ℝ} (hμ : 0 < μ)
    (hV : P.IsBmPrimalFeasible V) (hyb : ∀ j, 0 ≤ y_b.ofLp j) :
    augLag P V yₐ y_b μ ≤ P.bmObj V := by
  rw [augLag_def, hV.1, sub_self, inner_zero_right, norm_zero, sq, mul_zero, mul_zero,
    add_zero, add_zero, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsum :
      (∑ j : Fin m_b, ‖(WithLp.toLp 2 (fun j : Fin m_b ↦
        max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0)).ofLp j‖ ^ 2) ≤
      ∑ j : Fin m_b, ‖y_b.ofLp j‖ ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hd : P.b j - (P.ineqOp (bmFactor V)).ofLp j ≤ 0 := sub_nonpos.mpr (hV.2 j)
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by nlinarith) (hyb j)) 2
  nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (2 * μ))]

end SlackAndElimination

/-! ### 2. Active inequality index set and expanded Augmented Lagrangian -/

section ActiveSetAndExpanded

variable {k n mₐ m_b : ℕ}

/-- Active inequality constraint index set
$I = \{ j \in [m_b] : y_j^b + \mu(b_j - \langle B_j, V^\top V \rangle) > 0 \}$. -/
@[expose] noncomputable def activeIneqFinset (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) : Finset (Fin m_b) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun j ↦ 0 < y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)

/-- Definitional formula for `activeIneqFinset`. -/
lemma activeIneqFinset_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    let _ := Classical.propDecidable
    activeIneqFinset P V y_b μ =
      Finset.univ.filter fun j ↦ 0 < y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j) :=
  rfl

/-- Membership characterization for `activeIneqFinset`. -/
@[simp, grind =]
lemma mem_activeIneqFinset_iff (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) :
    j ∈ activeIneqFinset P V y_b μ ↔
      0 < y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j) := by
  rw [activeIneqFinset_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ j)

/-- Inactive inequality constraint index set
$I^c = [m_b] \setminus I = \{ j \in [m_b] :
y_j^b + \mu(b_j - \langle B_j, V^\top V \rangle) \le 0 \}$. -/
@[expose]
noncomputable def inactiveIneqFinset (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) : Finset (Fin m_b) :=
  Finset.univ \ activeIneqFinset P V y_b μ

/-- Definitional formula for `inactiveIneqFinset`. -/
lemma inactiveIneqFinset_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    inactiveIneqFinset P V y_b μ = Finset.univ \ activeIneqFinset P V y_b μ :=
  rfl

/-- Complement form of `inactiveIneqFinset`. -/
lemma inactiveIneqFinset_eq_compl (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    inactiveIneqFinset P V y_b μ = (activeIneqFinset P V y_b μ)ᶜ :=
  (Finset.compl_eq_univ_sdiff (activeIneqFinset P V y_b μ)).symm

/-- Membership characterization for `inactiveIneqFinset`. -/
@[simp, grind =]
lemma mem_inactiveIneqFinset_iff (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) (j : Fin m_b) :
    j ∈ inactiveIneqFinset P V y_b μ ↔
      y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j) ≤ 0 := by
  rw [inactiveIneqFinset_eq_compl, Finset.mem_compl, mem_activeIneqFinset_iff, not_lt]

/-- `activeIneqFinset` and `inactiveIneqFinset` are disjoint. -/
lemma disjoint_active_inactive (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    Disjoint (activeIneqFinset P V y_b μ) (inactiveIneqFinset P V y_b μ) := by
  rw [inactiveIneqFinset_eq_compl]; exact disjoint_compl_right

/-- `activeIneqFinset` and `inactiveIneqFinset` partition `Finset.univ`. -/
@[simp]
lemma active_union_inactive (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    activeIneqFinset P V y_b μ ∪ inactiveIneqFinset P V y_b μ = Finset.univ := by
  ext j
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_activeIneqFinset_iff,
    mem_inactiveIneqFinset_iff]
  exact lt_or_ge _ _

/-- Active-set identity for the inequality penalty term of `augLag` whenever `μ ≠ 0`. -/
theorem ineqPenalty_eq_expanded (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : μ ≠ 0) :
    (1 / (2 * μ)) * ‖WithLp.toLp 2 (fun j : Fin m_b ↦
      max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0)‖ ^ 2 -
      (1 / (2 * μ)) * ‖y_b‖ ^ 2 =
      (μ / 2) * ∑ j ∈ activeIneqFinset P V y_b μ,
          (P.b j - (P.ineqOp (bmFactor V)).ofLp j) ^ 2 +
        ∑ j ∈ activeIneqFinset P V y_b μ,
          y_b.ofLp j * (P.b j - (P.ineqOp (bmFactor V)).ofLp j) -
        (1 / (2 * μ)) * ∑ j ∈ inactiveIneqFinset P V y_b μ, y_b.ofLp j ^ 2 := by
  let I := activeIneqFinset P V y_b μ
  let Ic := inactiveIneqFinset P V y_b μ
  have hpart : ∀ f : Fin m_b → ℝ, (∑ j : Fin m_b, f j) = (∑ j ∈ I, f j) + ∑ j ∈ Ic, f j :=
    fun f ↦ by rw [← Finset.sum_union (disjoint_active_inactive P V y_b μ), active_union_inactive]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hpos_sum :
      (∑ j : Fin m_b, ‖(WithLp.toLp 2 (fun j : Fin m_b ↦
        max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0)).ofLp j‖ ^ 2) =
      ∑ j ∈ I, (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) ^ 2 := by
    have hsimp : (∑ j : Fin m_b, ‖(WithLp.toLp 2 (fun j : Fin m_b ↦
        max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0)).ofLp j‖ ^ 2) =
        ∑ j : Fin m_b, (max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Real.norm_eq_abs, sq_abs]
    rw [hsimp, hpart]
    have hI : (∑ j ∈ I, (max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0) ^ 2) =
        ∑ j ∈ I, (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [max_eq_left ((mem_activeIneqFinset_iff P V y_b μ j).mp hj).le]
    have hIc :
        (∑ j ∈ Ic, (max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [max_eq_right ((mem_inactiveIneqFinset_iff P V y_b μ j).mp hj), sq, mul_zero]
    rw [hI, hIc, add_zero]
  have hy_sum : (∑ j : Fin m_b, ‖y_b.ofLp j‖ ^ 2) =
      (∑ j ∈ I, y_b.ofLp j ^ 2) + ∑ j ∈ Ic, y_b.ofLp j ^ 2 := by
    rw [show (∑ j : Fin m_b, ‖y_b.ofLp j‖ ^ 2) = ∑ j : Fin m_b, y_b.ofLp j ^ 2 from
      Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs], hpart]
  have hI_diff :
      (1 / (2 * μ)) * (∑ j ∈ I, (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) ^ 2) -
        (1 / (2 * μ)) * (∑ j ∈ I, y_b.ofLp j ^ 2) =
      (μ / 2) * (∑ j ∈ I, (P.b j - (P.ineqOp (bmFactor V)).ofLp j) ^ 2) +
        ∑ j ∈ I, y_b.ofLp j * (P.b j - (P.ineqOp (bmFactor V)).ofLp j) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hμ]; ring
  rw [hpos_sum, hy_sum]; linarith

/-- Expanded active-set form of the Rockafellar Augmented Lagrangian `augLag` whenever `μ ≠ 0`. -/
theorem augLag_eq_expanded (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : μ ≠ 0) :
    augLag P V yₐ y_b μ =
      P.bmObj V +
        (μ / 2) * ∑ j : Fin mₐ, (P.a j - (P.eqOp (bmFactor V)).ofLp j) ^ 2 +
        ∑ j : Fin mₐ, yₐ.ofLp j * (P.a j - (P.eqOp (bmFactor V)).ofLp j) +
        (μ / 2) * ∑ j ∈ activeIneqFinset P V y_b μ,
          (P.b j - (P.ineqOp (bmFactor V)).ofLp j) ^ 2 +
        ∑ j ∈ activeIneqFinset P V y_b μ,
          y_b.ofLp j * (P.b j - (P.ineqOp (bmFactor V)).ofLp j) -
        (1 / (2 * μ)) * ∑ j ∈ inactiveIneqFinset P V y_b μ, y_b.ofLp j ^ 2 := by
  rw [augLag_def, inner_eqResidual_eq_sum, norm_sq_eqResidual_eq_sum]
  linarith [ineqPenalty_eq_expanded P V y_b hμ]

end ActiveSetAndExpanded

/-! ### 3. Explicit gradient, Fréchet derivative, and $C^1$ regularity -/

section GradientAndRegularity

variable {k n mₐ m_b : ℕ}

/-- Explicit matrix gradient $\nabla_V \mathcal{L}(V, y^a, y^b; \mu) \in \mathbb{R}^{k \times n}$
of the Rockafellar Augmented Lagrangian with respect to the Burer–Monteiro factor $V$. -/
@[expose] noncomputable def augLagGrad (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  (2 : ℝ) • (V * (P.C.toMatrix -
    ∑ i : Fin mₐ,
      (yₐ.ofLp i + μ * (P.a i - (P.eqOp (bmFactor V)).ofLp i)) • (P.A i).toMatrix -
    ∑ j ∈ activeIneqFinset P V y_b μ,
      (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) • (P.B j).toMatrix))

/-- Definitional formula for `augLagGrad`. -/
lemma augLagGrad_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagGrad P V yₐ y_b μ =
      (2 : ℝ) • (V * (P.C.toMatrix -
        ∑ i : Fin mₐ,
          (yₐ.ofLp i + μ * (P.a i - (P.eqOp (bmFactor V)).ofLp i)) • (P.A i).toMatrix -
        ∑ j ∈ activeIneqFinset P V y_b μ,
          (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) • (P.B j).toMatrix)) :=
  rfl

/-- Entrywise evaluation of `augLagGrad`. -/
@[simp, grind =]
lemma augLagGrad_apply (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ)
    (q : Fin k) (i : Fin n) :
    augLagGrad P V yₐ y_b μ q i =
      2 * (V * (P.C.toMatrix -
        ∑ r : Fin mₐ,
          (yₐ.ofLp r + μ * (P.a r - (P.eqOp (bmFactor V)).ofLp r)) • (P.A r).toMatrix -
        ∑ j ∈ activeIneqFinset P V y_b μ,
          (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) • (P.B j).toMatrix)) q i :=
  rfl

/-- Continuous-multiplier form of `augLagGrad` replacing the active-set sum by a full sum over
`Fin m_b` with nonnegative clamped weights $\max(y_j^b + \mu(b_j - \langle B_j, V^\top V\rangle),
0)$. -/
theorem augLagGrad_eq_sum_max (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagGrad P V yₐ y_b μ =
      (2 : ℝ) • (V * (P.C.toMatrix -
        ∑ i : Fin mₐ,
          (yₐ.ofLp i + μ * (P.a i - (P.eqOp (bmFactor V)).ofLp i)) • (P.A i).toMatrix -
        ∑ j : Fin m_b,
          (max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0) •
            (P.B j).toMatrix)) := by
  rw [augLagGrad_def]
  congr 3
  symm
  rw [← active_union_inactive P V y_b μ, Finset.sum_union (disjoint_active_inactive P V y_b μ)]
  have hI :
      (∑ j ∈ activeIneqFinset P V y_b μ,
        (max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0) • (P.B j).toMatrix) =
      ∑ j ∈ activeIneqFinset P V y_b μ,
        (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) • (P.B j).toMatrix :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [max_eq_left ((mem_activeIneqFinset_iff P V y_b μ j).mp hj).le]
  have hIc :
      (∑ j ∈ inactiveIneqFinset P V y_b μ,
        (max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0) •
          (P.B j).toMatrix) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [max_eq_right ((mem_inactiveIneqFinset_iff P V y_b μ j).mp hj), zero_smul]
  rw [hI, hIc, add_zero]

/-- Dual-slack factorization of `augLagGrad`: $\nabla_V \mathcal{L}(V, y^a, y^b; \mu) =
2 V Z(y^{a,+}, y^{b,+})$ where $y^{a,+} = y^a + \mu(a - \mathcal{A}(V^\top V))$ and
$y^{b,+} = [y^b + \mu(b - \mathcal{B}(V^\top V))]_+$. -/
theorem augLagGrad_eq_dualSlack (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagGrad P V yₐ y_b μ =
      (2 : ℝ) • (V * (P.dualSlack
        (yₐ + μ • (WithLp.toLp 2 P.a - P.eqOp (bmFactor V)))
        (WithLp.toLp 2 fun j : Fin m_b ↦
          max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0)).toMatrix) := by
  rw [augLagGrad_eq_sum_max, MixedSdp.dualSlack_apply, map_sub, map_sub,
    MixedSdp.toMatrix_eqAdjoint, MixedSdp.toMatrix_ineqAdjoint]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]

private lemma eq_zero_of_forall_inner_eq_zero {k n : ℕ} {G : Matrix (Fin k) (Fin n) ℝ}
    (h : ∀ H : Matrix (Fin k) (Fin n) ℝ, ⟪G, H⟫_ℝ = 0) : G = 0 := by
  have h0 := h G
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  exact h0

/-- Continuous real-valued linear functionals on `Matrix (Fin k) (Fin n) ℝ` equipped with the
Frobenius normed topology and module structure, matching `HasFDerivAt` and `fderiv`. -/
abbrev FrobeniusDual (k n : ℕ) : Type :=
  @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix (Fin k) (Fin n) ℝ)
    (Matrix.frobeniusSeminormedAddCommGroup :
      SeminormedAddCommGroup
        (Matrix (Fin k) (Fin n) ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (Matrix.frobeniusSeminormedAddCommGroup :
      SeminormedAddCommGroup (Matrix (Fin k) (Fin n) ℝ)).toAddCommMonoid
    ℝ _ _
    (Matrix.frobeniusNormedSpace :
      NormedSpace ℝ (Matrix (Fin k) (Fin n) ℝ)).toModule _

private lemma smul_frobenius_apply {k n : ℕ} (c : ℝ) (H : Matrix (Fin k) (Fin n) ℝ)
    (q : Fin k) (i : Fin n) :
    (@HSMul.hSMul ℝ (Matrix (Fin k) (Fin n) ℝ) (Matrix (Fin k) (Fin n) ℝ)
      (@instHSMul ℝ (Matrix (Fin k) (Fin n) ℝ)
        (Matrix.frobeniusNormedSpace :
          NormedSpace ℝ (Matrix (Fin k) (Fin n) ℝ)).toSMul) c H) q i = c * H q i :=
  rfl

private lemma add_frobenius_apply {k n : ℕ} (H₁ H₂ : Matrix (Fin k) (Fin n) ℝ)
    (q : Fin k) (i : Fin n) :
    (@HAdd.hAdd (Matrix (Fin k) (Fin n) ℝ) (Matrix (Fin k) (Fin n) ℝ)
      (Matrix (Fin k) (Fin n) ℝ)
      (@instHAdd (Matrix (Fin k) (Fin n) ℝ)
        (Matrix.frobeniusSeminormedAddCommGroup :
          SeminormedAddCommGroup (Matrix (Fin k) (Fin n) ℝ)).toAdd) H₁ H₂) q i =
      H₁ q i + H₂ q i :=
  rfl

/-- Canonical Riesz dual functional $H \mapsto \langle G, H \rangle_F$ on
`Matrix (Fin k) (Fin n) ℝ` viewed in `FrobeniusDual k n`. -/
@[expose] noncomputable def frobeniusDualCLM {k n : ℕ} (G : Matrix (Fin k) (Fin n) ℝ) :
    FrobeniusDual k n :=
  @LinearMap.mkContinuous ℝ ℝ (Matrix (Fin k) (Fin n) ℝ) ℝ _ _
    Matrix.frobeniusSeminormedAddCommGroup _
    (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix (Fin k) (Fin n) ℝ)).toModule _
    (RingHom.id ℝ)
    { toFun := fun H ↦ ⟪G, H⟫_ℝ
      map_add' := fun H₁ H₂ ↦ by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_frobenius_apply]; ring
      map_smul' := fun c H ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Matrix.frobenius_real_inner_eq_sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_frobenius_apply]; ring }
    ‖G‖
    fun H ↦ by
      change |⟪G, H⟫_ℝ| ≤ ‖G‖ * ‖H‖
      exact abs_real_inner_le_norm G H

/-- Application formula for `frobeniusDualCLM`. -/
@[simp, grind =]
lemma frobeniusDualCLM_apply {k n : ℕ} (G H : Matrix (Fin k) (Fin n) ℝ) :
    frobeniusDualCLM G H = ⟪G, H⟫_ℝ :=
  rfl

/-- Fréchet derivative linear functional $H \mapsto \langle \nabla_V \mathcal{L}, H \rangle_F$
associated with `augLagGrad`. -/
@[expose] noncomputable def augLagGradCLM (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    FrobeniusDual k n :=
  frobeniusDualCLM (augLagGrad P V yₐ y_b μ)

/-- Definitional formula for `augLagGradCLM`. -/
lemma augLagGradCLM_def (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagGradCLM P V yₐ y_b μ = frobeniusDualCLM (augLagGrad P V yₐ y_b μ) :=
  rfl

/-- Application formula for `augLagGradCLM` via the Frobenius inner product. -/
@[simp, grind =]
lemma augLagGradCLM_apply (P : MixedSdp n mₐ m_b) (V H : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagGradCLM P V yₐ y_b μ H = ⟪augLagGrad P V yₐ y_b μ, H⟫_ℝ :=
  rfl

/-- Trace representation of `augLagGradCLM`. -/
theorem augLagGradCLM_eq_trace (P : MixedSdp n mₐ m_b) (V H : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagGradCLM P V yₐ y_b μ H = ((augLagGrad P V yₐ y_b μ)ᵀ * H).trace := by
  rw [augLagGradCLM_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Entrywise sum representation of `augLagGradCLM`. -/
theorem augLagGradCLM_eq_sum (P : MixedSdp n mₐ m_b) (V H : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    augLagGradCLM P V yₐ y_b μ H = ∑ q : Fin k, ∑ i : Fin n, augLagGrad P V yₐ y_b μ q i * H q i :=
  Matrix.frobenius_real_inner_eq_sum_mul _ _

private noncomputable def entryCLM (k n : ℕ) (q : Fin k) (i : Fin n) : FrobeniusDual k n :=
  @LinearMap.mkContinuous ℝ ℝ (Matrix (Fin k) (Fin n) ℝ) ℝ _ _
    Matrix.frobeniusSeminormedAddCommGroup _
    (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix (Fin k) (Fin n) ℝ)).toModule _
    (RingHom.id ℝ)
    { toFun := fun V ↦ V q i
      map_add' := fun H₁ H₂ ↦ add_frobenius_apply H₁ H₂ q i
      map_smul' := fun c H ↦ smul_frobenius_apply c H q i }
    1
    fun V ↦ by
      change |V q i| ≤ 1 * ‖V‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact Matrix.norm_apply_le_frobenius_norm V q i

private lemma entryCLM_apply (k n : ℕ) (q : Fin k) (i : Fin n) (H : Matrix (Fin k) (Fin n) ℝ) :
    entryCLM k n q i H = H q i :=
  rfl

private noncomputable def bmQuadFDeriv {k n : ℕ} (M : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) : FrobeniusDual k n :=
  frobeniusDualCLM ((2 : ℝ) • (V * M.toMatrix))

private lemma bmQuadFDeriv_apply {k n : ℕ} (M : Matrix.SymmFrobenius (Fin n))
    (V H : Matrix (Fin k) (Fin n) ℝ) :
    bmQuadFDeriv M V H = ⟪(2 : ℝ) • (V * M.toMatrix), H⟫_ℝ :=
  rfl

private lemma hasFDerivAt_inner_bmFactor {k n : ℕ} (M : Matrix.SymmFrobenius (Fin n))
    (V : Matrix (Fin k) (Fin n) ℝ) :
    HasFDerivAt (fun W : Matrix (Fin k) (Fin n) ℝ ↦ inner ℝ M (bmFactor W))
      (bmQuadFDeriv M V) V := by
  have hfun : (fun W : Matrix (Fin k) (Fin n) ℝ ↦ inner ℝ M (bmFactor W)) =
      fun W ↦ ∑ i : Fin n, ∑ j : Fin n, M.toMatrix i j * ∑ q : Fin k, W q i * W q j := by
    ext W; rw [Matrix.SymmFrobenius.inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [toMatrix_bmFactor_apply]
  have hderiv : HasFDerivAt
      (fun W : Matrix (Fin k) (Fin n) ℝ ↦
        ∑ i : Fin n, ∑ j : Fin n, M.toMatrix i j * ∑ q : Fin k, W q i * W q j)
      (∑ i : Fin n, ∑ j : Fin n,
        M.toMatrix i j • ∑ q : Fin k, (V q i • entryCLM k n q j + V q j • entryCLM k n q i)) V :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (HasFDerivAt.fun_sum fun q _ ↦
        (entryCLM k n q i).hasFDerivAt.mul (entryCLM k n q j).hasFDerivAt).const_mul
        (M.toMatrix i j)
  have heq :
      (∑ i : Fin n, ∑ j : Fin n,
        M.toMatrix i j • ∑ q : Fin k, (V q i • entryCLM k n q j + V q j • entryCLM k n q i)) =
      bmQuadFDeriv M V := by
    ext H
    simp only [FunLike.coe_sum, FunLike.coe_smul, add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, entryCLM_apply, bmQuadFDeriv_apply, Finset.sum_add_distrib]
    change (∑ i : Fin n, ∑ j : Fin n,
        M.toMatrix i j * (∑ q : Fin k, V q i * H q j + ∑ q : Fin k, V q j * H q i)) =
      ⟪(2 : ℝ) • (V * M.toMatrix), H⟫_ℝ
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    have h1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin k, M.toMatrix i j * (V q i * H q j)) =
        ∑ q : Fin k, ∑ j : Fin n, (∑ i : Fin n, V q i * M.toMatrix i j) * H q j := by
      calc (∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin k, M.toMatrix i j * (V q i * H q j))
        _ = ∑ i : Fin n, ∑ q : Fin k, ∑ j : Fin n, M.toMatrix i j * (V q i * H q j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ q : Fin k, ∑ i : Fin n, ∑ j : Fin n, M.toMatrix i j * (V q i * H q j) :=
          Finset.sum_comm
        _ = ∑ q : Fin k, ∑ j : Fin n, ∑ i : Fin n, M.toMatrix i j * (V q i * H q j) :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
        _ = ∑ q : Fin k, ∑ j : Fin n, (∑ i : Fin n, V q i * M.toMatrix i j) * H q j :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin k, M.toMatrix i j * (V q j * H q i)) =
        ∑ q : Fin k, ∑ j : Fin n, (∑ i : Fin n, V q i * M.toMatrix i j) * H q j := by
      calc (∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin k, M.toMatrix i j * (V q j * H q i))
        _ = ∑ i : Fin n, ∑ q : Fin k, ∑ j : Fin n, M.toMatrix i j * (V q j * H q i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ q : Fin k, ∑ i : Fin n, ∑ j : Fin n, M.toMatrix i j * (V q j * H q i) :=
          Finset.sum_comm
        _ = ∑ q : Fin k, ∑ j : Fin n, (∑ i : Fin n, V q i * M.toMatrix i j) * H q j :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [M.toMatrix_apply_comm i j]; ring
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [h1, h2, ← two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.mul_sum]; ring
  rw [hfun]; exact heq ▸ hderiv

private lemma continuous_inner_bmFactor {k n : ℕ} (M : Matrix.SymmFrobenius (Fin n)) :
    Continuous (fun W : Matrix (Fin k) (Fin n) ℝ ↦ inner ℝ M (bmFactor W)) :=
  continuous_iff_continuousAt.mpr fun V ↦ (hasFDerivAt_inner_bmFactor M V).continuousAt

private lemma hasDerivAt_half_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (max s 0) ^ 2) (max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs ↦ by simp [max_eq_right hs.le])
  · rw [max_self, hasDerivAt_iff_tendsto_slope]
    have hslope :
        (fun s : ℝ ↦ slope (fun x ↦ (1 / 2 : ℝ) * (max x 0) ^ 2) 0 s) =ᶠ[𝓝[≠] 0]
          fun s : ℝ ↦ if s ≤ 0 then 0 else (1 / 2 : ℝ) * s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      by_cases hle : s ≤ 0
      · simp [slope, hle]
      · simp only [slope, max_self, zero_pow two_ne_zero, mul_zero, sub_zero, vsub_eq_sub,
          smul_eq_mul, max_eq_left (lt_of_not_ge hle).le, hle, ↓reduceIte]
        field_simp [hs]
    refine Filter.Tendsto.congr' hslope.symm ?_
    have hlim : Filter.Tendsto (fun s : ℝ ↦ if s ≤ 0 then (0 : ℝ) else (1 / 2) * s)
        (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      rw [Real.dist_eq, sub_zero]
      split_ifs
      · simpa using hε
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
    exact hlim.mono_left nhdsWithin_le_nhds
  · rw [max_eq_left ht.le]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
    exact hd.congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs ↦ by simp [max_eq_left hs.le])

/-- Exact Fréchet derivative of `W ↦ augLag P W yₐ y_b μ` for any `μ ≠ 0`. -/
theorem hasFDerivAt_augLag_of_ne_zero (P : MixedSdp n mₐ m_b)
    (V : Matrix (Fin k) (Fin n) ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : μ ≠ 0) :
    HasFDerivAt (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ)
      (augLagGradCLM P V yₐ y_b μ) V := by
  have hfun : (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ) =
      fun W ↦ inner ℝ P.C (bmFactor W) +
        (∑ i : Fin mₐ, yₐ.ofLp i * (P.a i - inner ℝ (P.A i) (bmFactor W))) +
        (∑ i : Fin mₐ, (μ / 2) * (P.a i - inner ℝ (P.A i) (bmFactor W)) ^ 2) +
        (∑ j : Fin m_b, (1 / μ) * ((1 / 2 : ℝ) *
          (max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor W))) 0) ^ 2)) -
        (1 / (2 * μ)) * ‖y_b‖ ^ 2 := by
    ext W
    rw [augLag_def, MixedSdp.bmObj_apply, MixedSdp.primalObj_apply, inner_eqResidual_eq_sum,
      norm_sq_eqResidual_eq_sum, EuclideanSpace.norm_sq_eq]
    have heq3 :
        (1 / (2 * μ)) * ∑ j : Fin m_b, ‖(WithLp.toLp 2 (fun j : Fin m_b ↦
          max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor W)).ofLp j)) 0)).ofLp j‖ ^ 2 =
        ∑ j : Fin m_b, (1 / μ) * ((1 / 2 : ℝ) *
          (max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor W))) 0) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp only [MixedSdp.ineqOp_apply, Real.norm_eq_abs, sq_abs]; ring
    simp only [MixedSdp.eqOp_apply]
    rw [Finset.mul_sum, heq3]
  have hd_C : HasFDerivAt (fun W ↦ inner ℝ P.C (bmFactor W)) (bmQuadFDeriv P.C V) V :=
    hasFDerivAt_inner_bmFactor P.C V
  have hd_lin : HasFDerivAt
      (fun W ↦ ∑ i : Fin mₐ, yₐ.ofLp i * (P.a i - inner ℝ (P.A i) (bmFactor W)))
      (∑ i : Fin mₐ, (-yₐ.ofLp i) • bmQuadFDeriv (P.A i) V) V := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi := ((hasFDerivAt_const (P.a i) V).sub (hasFDerivAt_inner_bmFactor (P.A i) V)).const_mul
      (yₐ.ofLp i)
    refine hi.congr_fderiv ?_
    ext H
    change yₐ.ofLp i * (0 - bmQuadFDeriv (P.A i) V H) = (-yₐ.ofLp i) * bmQuadFDeriv (P.A i) V H
    ring
  have hd_quad : HasFDerivAt
      (fun W ↦ ∑ i : Fin mₐ, (μ / 2) * (P.a i - inner ℝ (P.A i) (bmFactor W)) ^ 2)
      (∑ i : Fin mₐ,
        (-(μ * (P.a i - inner ℝ (P.A i) (bmFactor V)))) • bmQuadFDeriv (P.A i) V) V := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi := (hasFDerivAt_const (P.a i) V).sub (hasFDerivAt_inner_bmFactor (P.A i) V)
    have hsq := (HasDerivAt.comp_hasFDerivAt V
      (hasDerivAt_pow 2 (P.a i - inner ℝ (P.A i) (bmFactor V))) hi).const_mul (μ / 2)
    refine hsq.congr_fderiv ?_
    ext H
    change (μ / 2) * (((2 : ℕ) : ℝ) * (P.a i - inner ℝ (P.A i) (bmFactor V)) ^ (2 - 1) *
        (0 - bmQuadFDeriv (P.A i) V H)) =
      (-(μ * (P.a i - inner ℝ (P.A i) (bmFactor V)))) * bmQuadFDeriv (P.A i) V H
    norm_num; ring
  have hd_ineq : HasFDerivAt
      (fun W ↦ ∑ j : Fin m_b, (1 / μ) * ((1 / 2 : ℝ) *
        (max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor W))) 0) ^ 2))
      (∑ j : Fin m_b,
        (-(max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor V))) 0)) •
          bmQuadFDeriv (P.B j) V) V := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hj : HasFDerivAt (fun W ↦ y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor W)))
        ((-μ) • bmQuadFDeriv (P.B j) V) V := by
      have h2 := (hasFDerivAt_const (y_b.ofLp j) V).add
        (((hasFDerivAt_const (P.b j) V).sub (hasFDerivAt_inner_bmFactor (P.B j) V)).const_mul μ)
      refine h2.congr_fderiv ?_
      ext H
      change 0 + μ * (0 - bmQuadFDeriv (P.B j) V H) = (-μ) * bmQuadFDeriv (P.B j) V H
      ring
    have hcomp := (HasDerivAt.comp_hasFDerivAt V (hasDerivAt_half_max_zero_sq
      (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor V)))) hj).const_mul (1 / μ)
    refine hcomp.congr_fderiv ?_
    ext H
    change (1 / μ) * (max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor V))) 0 *
        ((-μ) * bmQuadFDeriv (P.B j) V H)) =
      (-(max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor V))) 0)) *
        bmQuadFDeriv (P.B j) V H
    field_simp [hμ]
  have hd_total := (((hd_C.add hd_lin).add hd_quad).add hd_ineq).sub
    (hasFDerivAt_const ((1 / (2 * μ)) * ‖y_b‖ ^ 2) V)
  have hclm_eq :
      bmQuadFDeriv P.C V +
          (∑ i : Fin mₐ, (-yₐ.ofLp i) • bmQuadFDeriv (P.A i) V) +
          (∑ i : Fin mₐ,
            (-(μ * (P.a i - inner ℝ (P.A i) (bmFactor V)))) • bmQuadFDeriv (P.A i) V) +
          (∑ j : Fin m_b,
            (-(max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor V))) 0)) •
              bmQuadFDeriv (P.B j) V) - 0 =
        augLagGradCLM P V yₐ y_b μ := by
    rw [sub_zero]
    ext H
    simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, bmQuadFDeriv_apply, augLagGradCLM_apply]
    rw [augLagGrad_eq_sum_max]
    change ⟪(2 : ℝ) • (V * P.C.toMatrix), H⟫_ℝ +
        ∑ i : Fin mₐ, (-yₐ.ofLp i) * ⟪(2 : ℝ) • (V * (P.A i).toMatrix), H⟫_ℝ +
        ∑ i : Fin mₐ, (-(μ * (P.a i - inner ℝ (P.A i) (bmFactor V)))) *
          ⟪(2 : ℝ) • (V * (P.A i).toMatrix), H⟫_ℝ +
        ∑ j : Fin m_b, (-(max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor V))) 0)) *
          ⟪(2 : ℝ) • (V * (P.B j).toMatrix), H⟫_ℝ =
      ⟪(2 : ℝ) • (V * (P.C.toMatrix -
        ∑ i : Fin mₐ, (yₐ.ofLp i + μ * (P.a i - (P.eqOp (bmFactor V)).ofLp i)) •
          (P.A i).toMatrix -
        ∑ j : Fin m_b, (max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0) •
          (P.B j).toMatrix)), H⟫_ℝ
    rw [Matrix.mul_sub, Matrix.mul_sub, smul_sub, smul_sub, inner_sub_left, inner_sub_left,
      Matrix.mul_sum, Finset.smul_sum, sum_inner, Matrix.mul_sum, Finset.smul_sum, sum_inner]
    have hsumA :
        (∑ i : Fin mₐ, (-yₐ.ofLp i) * ⟪(2 : ℝ) • (V * (P.A i).toMatrix), H⟫_ℝ) +
          (∑ i : Fin mₐ,
            (-(μ * (P.a i - inner ℝ (P.A i) (bmFactor V)))) *
              ⟪(2 : ℝ) • (V * (P.A i).toMatrix), H⟫_ℝ) =
        -(∑ i : Fin mₐ, ⟪(2 : ℝ) • (V * ((yₐ.ofLp i +
          μ * (P.a i - (P.eqOp (bmFactor V)).ofLp i)) • (P.A i).toMatrix)), H⟫_ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, smul_comm]
      simp_rw [Matrix.frobenius_inner_smul_left, conj_trivial, MixedSdp.eqOp_apply]
      ring
    have hsumB :
        (∑ j : Fin m_b,
          (-(max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor V))) 0)) *
            ⟪(2 : ℝ) • (V * (P.B j).toMatrix), H⟫_ℝ) =
        -(∑ j : Fin m_b, ⟪(2 : ℝ) • (V * ((max (y_b.ofLp j +
          μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0) • (P.B j).toMatrix)), H⟫_ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, smul_comm]
      simp_rw [Matrix.frobenius_inner_smul_left, conj_trivial, MixedSdp.ineqOp_apply]
      ring
    linarith
  rw [hfun]; exact hclm_eq ▸ hd_total

/-- Exact Fréchet derivative of `W ↦ augLag P W yₐ y_b μ` for any `0 < μ`. -/
theorem hasFDerivAt_augLag (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    HasFDerivAt (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ)
      (augLagGradCLM P V yₐ y_b μ) V :=
  hasFDerivAt_augLag_of_ne_zero P V yₐ y_b hμ.ne'

/-- Exact `fderiv` identity for `augLag` whenever `μ ≠ 0`. -/
theorem fderiv_augLag_of_ne_zero (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : μ ≠ 0) :
    fderiv ℝ (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ) V =
      augLagGradCLM P V yₐ y_b μ :=
  (hasFDerivAt_augLag_of_ne_zero P V yₐ y_b hμ).fderiv

/-- Exact `fderiv` identity for `augLag` whenever `0 < μ`. -/
theorem fderiv_augLag (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    fderiv ℝ (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ) V =
      augLagGradCLM P V yₐ y_b μ :=
  (hasFDerivAt_augLag P V yₐ y_b hμ).fderiv

/-- Exact Hilbert gradient statement `HasGradientAt` for `augLag` with respect to the Frobenius
inner product on `Matrix (Fin k) (Fin n) ℝ`, for `0 < μ`. -/
theorem hasGradientAt_augLag (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    HasGradientAt (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ)
      (augLagGrad P V yₐ y_b μ) V := by
  refine hasGradientAt_iff_isLittleO.mpr ?_
  have hlo := (hasFDerivAt_augLag P V yₐ y_b hμ).isLittleO
  refine hlo.congr (fun W ↦ ?_) (fun _ ↦ rfl)
  rw [augLagGradCLM_apply]

/-- Exact `gradient` identity `∇ (augLag P · yₐ y_b μ) V = augLagGrad P V yₐ y_b μ`
for `0 < μ`. -/
theorem gradient_augLag (P : MixedSdp n mₐ m_b) (V : Matrix (Fin k) (Fin n) ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    gradient (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ) V =
      augLagGrad P V yₐ y_b μ :=
  (hasGradientAt_augLag P V yₐ y_b hμ).gradient

/-- Continuity of the Augmented Lagrangian gradient `V ↦ augLagGrad P V yₐ y_b μ`. -/
theorem continuous_augLagGrad (P : MixedSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    Continuous (fun V : Matrix (Fin k) (Fin n) ℝ ↦ augLagGrad P V yₐ y_b μ) := by
  have heq : (fun V : Matrix (Fin k) (Fin n) ℝ ↦ augLagGrad P V yₐ y_b μ) =
      fun V ↦ (2 : ℝ) • (V * (P.C.toMatrix -
        ∑ i : Fin mₐ,
          (yₐ.ofLp i + μ * (P.a i - inner ℝ (P.A i) (bmFactor V))) • (P.A i).toMatrix -
        ∑ j : Fin m_b,
          (max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor V))) 0) •
            (P.B j).toMatrix)) := by
    ext V q i; simp only [augLagGrad_eq_sum_max, MixedSdp.eqOp_apply, MixedSdp.ineqOp_apply]
  rw [heq]
  have hC : Continuous (fun _ : Matrix (Fin k) (Fin n) ℝ ↦ P.C.toMatrix) := continuous_const
  have hA : Continuous (fun V : Matrix (Fin k) (Fin n) ℝ ↦ ∑ i : Fin mₐ,
      (yₐ.ofLp i + μ * (P.a i - inner ℝ (P.A i) (bmFactor V))) • (P.A i).toMatrix) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_const.add (continuous_const.mul
      (continuous_const.sub (continuous_inner_bmFactor (P.A i))))).smul continuous_const
  have hB : Continuous (fun V : Matrix (Fin k) (Fin n) ℝ ↦ ∑ j : Fin m_b,
      (max (y_b.ofLp j + μ * (P.b j - inner ℝ (P.B j) (bmFactor V))) 0) • (P.B j).toMatrix) :=
    continuous_finsetSum Finset.univ fun j _ ↦ ((continuous_const.add (continuous_const.mul
      (continuous_const.sub (continuous_inner_bmFactor (P.B j))))).max continuous_const).smul
      continuous_const
  have hV : Continuous (fun V : Matrix (Fin k) (Fin n) ℝ ↦ V) := continuous_id
  exact Continuous.const_smul (hV.matrix_mul ((hC.sub hA).sub hB)) (2 : ℝ)

/-- Continuous differentiability (`ContDiff ℝ 1`) of the Augmented Lagrangian
`V ↦ augLag P V yₐ y_b μ` whenever `μ ≠ 0`. -/
theorem contDiff_augLag_of_ne_zero (P : MixedSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : μ ≠ 0) :
    ContDiff ℝ 1 (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun V ↦ (hasFDerivAt_augLag_of_ne_zero P V yₐ y_b hμ).differentiableAt, ?_⟩
  rw [Metric.continuous_iff]
  intro V ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp (continuous_augLagGrad P yₐ y_b μ) V ε hε
  refine ⟨δ, hδ, fun W hW ↦ ?_⟩
  rw [dist_eq_norm]
  have hnorm : ‖augLagGradCLM P W yₐ y_b μ - augLagGradCLM P V yₐ y_b μ‖ ≤
      ‖augLagGrad P W yₐ y_b μ - augLagGrad P V yₐ y_b μ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun H ↦ ?_
    rw [sub_apply, augLagGradCLM_apply, augLagGradCLM_apply, ← inner_sub_left, Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  exact (congrArg (· < ε) (congrArg₂ (fun x y : FrobeniusDual k n ↦ ‖x - y‖)
    (fderiv_augLag_of_ne_zero P W yₐ y_b hμ)
    (fderiv_augLag_of_ne_zero P V yₐ y_b hμ))).mpr
    (lt_of_le_of_lt hnorm (by simpa only [dist_eq_norm] using hcont W hW))

/-- Continuous differentiability (`ContDiff ℝ 1`) of the Augmented Lagrangian
`V ↦ augLag P V yₐ y_b μ` for every `0 < μ`. -/
theorem contDiff_augLag (P : MixedSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ) :=
  contDiff_augLag_of_ne_zero P yₐ y_b hμ.ne'

/-- First-order criticality at any local minimum of `W ↦ augLag P W yₐ y_b μ`:
`augLagGrad P V yₐ y_b μ = 0`. -/
theorem augLagGrad_eq_zero_of_isLocalMin (P : MixedSdp n mₐ m_b)
    {V : Matrix (Fin k) (Fin n) ℝ} (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ)
    (hmin : IsLocalMin (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ) V) :
    augLagGrad P V yₐ y_b μ = 0 := by
  have hclm := hmin.hasFDerivAt_eq_zero (hasFDerivAt_augLag P V yₐ y_b hμ)
  exact eq_zero_of_forall_inner_eq_zero fun H ↦ by
    have h0 := DFunLike.congr_fun hclm H
    simpa only [augLagGradCLM_apply, zero_apply] using h0

/-- First-order criticality at any local maximum of `W ↦ augLag P W yₐ y_b μ`:
`augLagGrad P V yₐ y_b μ = 0`. -/
theorem augLagGrad_eq_zero_of_isLocalMax (P : MixedSdp n mₐ m_b)
    {V : Matrix (Fin k) (Fin n) ℝ} (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 < μ)
    (hmax : IsLocalMax (fun W : Matrix (Fin k) (Fin n) ℝ ↦ augLag P W yₐ y_b μ) V) :
    augLagGrad P V yₐ y_b μ = 0 := by
  have hclm := hmax.hasFDerivAt_eq_zero (hasFDerivAt_augLag P V yₐ y_b hμ)
  exact eq_zero_of_forall_inner_eq_zero fun H ↦ by
    have h0 := DFunLike.congr_fun hclm H
    simpa only [augLagGradCLM_apply, zero_apply] using h0

/-- **KKT stationarity and exactness of the Augmented Lagrangian**: whenever
`(bmFactor V, yₐ, y_b)` is a KKT triple of `P` and `0 < μ`, we have
`augLag P V yₐ y_b μ = P.bmObj V` and `augLagGrad P V yₐ y_b μ = 0`. -/
theorem augLagGrad_eq_zero_of_isKktTriple (P : MixedSdp n mₐ m_b)
    {V : Matrix (Fin k) (Fin n) ℝ} {yₐ : EuclideanSpace ℝ (Fin mₐ)}
    {y_b : EuclideanSpace ℝ (Fin m_b)} {μ : ℝ} (hμ : 0 < μ)
    (hkkt : P.IsKktTriple (bmFactor V) yₐ y_b) :
    augLag P V yₐ y_b μ = P.bmObj V ∧ augLagGrad P V yₐ y_b μ = 0 := by
  rw [MixedSdp.isKktTriple_iff, MixedSdp.isPrimalFeasible_iff, MixedSdp.isDualFeasible_iff] at hkkt
  obtain ⟨⟨hpsdV, heqV, hineqV⟩, ⟨hyb_nn, hZ_psd⟩, hcs, hsc⟩ := hkkt
  have hmax_eq :
      WithLp.toLp 2 (fun j : Fin m_b ↦
        max (y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0) = y_b := by
    ext j
    rcases mul_eq_zero.mp (hsc j) with hy0 | hslack0
    · have harg : y_b.ofLp j + μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j) ≤ 0 := by
        rw [hy0, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr (hineqV j))
      rw [WithLp.ofLp_toLp, max_eq_right harg, hy0]
    · have h0 : P.b j - (P.ineqOp (bmFactor V)).ofLp j = 0 := by linarith
      rw [WithLp.ofLp_toLp, h0, mul_zero, add_zero, max_eq_left (hyb_nn j)]
  have hval : augLag P V yₐ y_b μ = P.bmObj V := by
    rw [augLag_def, heqV, sub_self, inner_zero_right, norm_zero, sq, mul_zero, mul_zero,
      add_zero, add_zero, hmax_eq]
    ring
  refine ⟨hval, ?_⟩
  have hgrad_Z : augLagGrad P V yₐ y_b μ = (2 : ℝ) • (V * (P.dualSlack yₐ y_b).toMatrix) := by
    rw [augLagGrad_eq_dualSlack, heqV, sub_self, smul_zero, add_zero, hmax_eq]
  have hmul_zero : (bmFactor V).toMatrix * (P.dualSlack yₐ y_b).toMatrix = 0 := by
    rw [ProperCone.mem_psdCone_iff] at hpsdV hZ_psd
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul] at hcs
    exact (hpsdV.trace_mul_eq_zero_iff hZ_psd).mp hcs
  have hVZ_norm : ‖V * (P.dualSlack yₐ y_b).toMatrix‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.SymmFrobenius.transpose_toMatrix, Matrix.mul_assoc (P.dualSlack yₐ y_b).toMatrix Vᵀ,
      ← Matrix.mul_assoc Vᵀ V (P.dualSlack yₐ y_b).toMatrix, ← toMatrix_bmFactor, hmul_zero,
      Matrix.mul_zero, Matrix.trace_zero]
  rw [hgrad_Z, norm_eq_zero.mp (sq_eq_zero_iff.mp hVZ_norm), smul_zero]

end GradientAndRegularity

/-! ### 4. Concrete non-degenerate `Fin 2` witness -/

section Fin2Witness

/-- Concrete non-degenerate `Fin 2` witness for `MixedSdp 2 1 2` with cost `diag(2, 5)`,
equality constraint `tr(X) = 5`, and two inequality constraints `2 X₀₁ ≥ 6` and `X₀₀ ≥ 1`:
at $V = \begin{pmatrix} 2 & 1 \\ 0 & 0 \end{pmatrix}$, $y^a = (1)$, $y^b = (1, 1)$, and $\mu = 1$:
1. `activeIneqFinset` equals `{0}` and `inactiveIneqFinset` equals `{1}` (strict partition of
   `Fin 2`);
2. `optimalSlackSq` is `(0, 2)` and `optimalSlack` is `(0, √2)`, achieving
   `augLagWithSlack ... optimalSlack = 33 / 2 = augLag < 37 / 2 = augLagWithSlack ... 0`;
3. `augLagGrad` equals $\begin{pmatrix} -2 & -4 \\ 0 & 0 \end{pmatrix} \ne 0$, matching both
   `fderiv` via `augLagGradCLM` and `gradient`;
4. on the shifted feasible `b₀ = 4` instance at the KKT multipliers `(1, (2, 0))`,
   `augLag = 13 = P.bmObj V` and `augLagGrad = 0` for all `0 < μ`. -/
theorem augLag_fin2_witness :
    let Cmat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 1, 1 => 5 | _, _ => 0
    let Amat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B0mat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
    let B1mat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | _, _ => 0
    let C := Matrix.SymmFrobenius.ofIsSymm Cmat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let A0 := Matrix.SymmFrobenius.ofIsSymm Amat Matrix.isSymm_one
    let B0 := Matrix.SymmFrobenius.ofIsSymm B0mat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let B1 := Matrix.SymmFrobenius.ofIsSymm B1mat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let P : MixedSdp 2 1 2 :=
      { C := C, A := fun _ ↦ A0, B := ![B0, B1], a := fun _ ↦ 5, b := ![6, 1] }
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun q i ↦ match q, i with | 0, 0 => 2 | 0, 1 => 1 | _, _ => 0
    let yₐ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let y_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1
    let Gexp : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun q i ↦ match q, i with | 0, 0 => -2 | 0, 1 => -4 | _, _ => 0
    let Pkkt : MixedSdp 2 1 2 :=
      { C := C, A := fun _ ↦ A0, B := ![B0, B1], a := fun _ ↦ 5, b := ![4, 1] }
    let y_bkkt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    (0 : Fin 2) ∈ activeIneqFinset P V y_b 1 ∧
      (1 : Fin 2) ∈ inactiveIneqFinset P V y_b 1 ∧
      activeIneqFinset P V y_b 1 = {0} ∧
      optimalSlackSq P V y_b 1 0 = 0 ∧
      optimalSlackSq P V y_b 1 1 = 2 ∧
      augLag P V yₐ y_b 1 = 33 / 2 ∧
      augLagWithSlack P V (optimalSlack P V y_b 1) yₐ y_b 1 = 33 / 2 ∧
      augLagWithSlack P V 0 yₐ y_b 1 = 37 / 2 ∧
      augLagGrad P V yₐ y_b 1 = Gexp ∧
      augLagGrad P V yₐ y_b 1 ≠ 0 ∧
      fderiv ℝ (fun W ↦ augLag P W yₐ y_b 1) V = augLagGradCLM P V yₐ y_b 1 ∧
      gradient (fun W ↦ augLag P W yₐ y_b 1) V = Gexp ∧
      Pkkt.IsKktTriple (bmFactor V) yₐ y_bkkt ∧
      ∀ μ : ℝ, 0 < μ → augLag Pkkt V yₐ y_bkkt μ = 13 ∧ augLagGrad Pkkt V yₐ y_bkkt μ = 0 := by
  intro Cmat Amat B0mat B1mat C A0 B0 B1 P V yₐ y_b Gexp Pkkt y_bkkt
  have hbmObj : P.bmObj V = 13 := by
    rw [MixedSdp.bmObj_apply, MixedSdp.primalObj_apply, Matrix.SymmFrobenius.inner_eq_sum]
    simp only [P, C, Cmat, Matrix.SymmFrobenius.toMatrix_ofIsSymm, toMatrix_bmFactor_apply,
      Fin.sum_univ_two, V]; norm_num
  have heqV : (P.eqOp (bmFactor V)).ofLp 0 = 5 := by
    rw [MixedSdp.eqOp_apply, Matrix.SymmFrobenius.inner_eq_sum]
    simp only [P, A0, Amat, Matrix.SymmFrobenius.toMatrix_ofIsSymm, toMatrix_bmFactor_apply,
      Fin.sum_univ_two, V]; norm_num
  have hineq0 : (P.ineqOp (bmFactor V)).ofLp 0 = 4 := by
    rw [MixedSdp.ineqOp_apply, Matrix.SymmFrobenius.inner_eq_sum]
    simp only [P, Matrix.cons_val_zero, B0, B0mat, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      toMatrix_bmFactor_apply, Fin.sum_univ_two, V]; norm_num
  have hineq1 : (P.ineqOp (bmFactor V)).ofLp 1 = 4 := by
    rw [MixedSdp.ineqOp_apply, Matrix.SymmFrobenius.inner_eq_sum]
    simp only [P, Matrix.cons_val_one, Matrix.cons_val_zero, B1, B1mat,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, toMatrix_bmFactor_apply, Fin.sum_univ_two, V]
    norm_num
  have hact0 : (0 : Fin 2) ∈ activeIneqFinset P V y_b 1 := by
    rw [mem_activeIneqFinset_iff, hineq0]; simp only [y_b, P, Matrix.cons_val_zero]; norm_num
  have hinact1 : (1 : Fin 2) ∈ inactiveIneqFinset P V y_b 1 := by
    rw [mem_inactiveIneqFinset_iff, hineq1]
    simp only [y_b, P, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have hact_eq : activeIneqFinset P V y_b 1 = {0} := by
    ext j; fin_cases j
    · simp [hact0]
    · simp only [Finset.mem_singleton]
      exact ⟨fun hj ↦ absurd hinact1 (Finset.disjoint_left.mp
        (disjoint_active_inactive P V y_b 1) hj), fun h ↦ by cases h⟩
  have hsl0 : optimalSlackSq P V y_b 1 0 = 0 := by
    rw [optimalSlackSq_apply, hineq0]; simp only [y_b, P, Matrix.cons_val_zero]; norm_num
  have hsl1 : optimalSlackSq P V y_b 1 1 = 2 := by
    rw [optimalSlackSq_apply, hineq1]
    simp only [y_b, P, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have haug : augLag P V yₐ y_b 1 = 33 / 2 := by
    rw [augLag_eq_expanded P V yₐ y_b one_ne_zero, hbmObj, hact_eq]
    have hinact_eq : inactiveIneqFinset P V y_b 1 = {1} := by
      rw [inactiveIneqFinset_def, hact_eq]; decide
    rw [hinact_eq]
    simp only [Fin.sum_univ_one, heqV, Finset.sum_singleton, hineq0, P, yₐ, y_b,
      Matrix.cons_val_zero]
    norm_num
  have hopt_val : augLagWithSlack P V (optimalSlack P V y_b 1) yₐ y_b 1 = 33 / 2 := by
    rw [augLagWithSlack_optimalSlack P V yₐ y_b one_pos, haug]
  have hzero_val : augLagWithSlack P V 0 yₐ y_b 1 = 37 / 2 := by
    rw [augLagWithSlack_eq_sum, hbmObj]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, heqV, hineq0, hineq1, P, yₐ, y_b,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hgrad : augLagGrad P V yₐ y_b 1 = Gexp := by
    rw [augLagGrad_def, hact_eq, Fin.sum_univ_one, heqV, Finset.sum_singleton, hineq0]
    ext q i; fin_cases q <;> fin_cases i <;>
      simp [P, C, Cmat, A0, Amat, B0, B0mat, V, yₐ, y_b, Gexp,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hgrad_ne : augLagGrad P V yₐ y_b 1 ≠ 0 := by
    intro h0; have h00 := congr_fun (congr_fun h0 0) 0; rw [hgrad] at h00; simp [Gexp] at h00
  have hfderiv_eq : fderiv ℝ (fun W ↦ augLag P W yₐ y_b 1) V = augLagGradCLM P V yₐ y_b 1 :=
    fderiv_augLag P V yₐ y_b one_pos
  have hgrad_calc : gradient (fun W ↦ augLag P W yₐ y_b 1) V = Gexp := by
    rw [gradient_augLag P V yₐ y_b one_pos, hgrad]
  have hkkt_ineq : ∀ j : Fin 2, (Pkkt.ineqOp (bmFactor V)).ofLp j = 4 := fun j ↦ by
    fin_cases j
    · exact hineq0
    · exact hineq1
  have hkkt : Pkkt.IsKktTriple (bmFactor V) yₐ y_bkkt := by
    rw [MixedSdp.isKktTriple_iff, MixedSdp.isPrimalFeasible_iff, MixedSdp.isDualFeasible_iff]
    refine ⟨⟨bmFactor_mem_psdCone V, ?_, fun j ↦ ?_⟩, ⟨fun j ↦ ?_, ?_⟩, ?_, fun j ↦ ?_⟩
    · ext i; fin_cases i; simpa [Pkkt, P] using heqV
    · rw [hkkt_ineq j]; fin_cases j
      · simp [Pkkt]
      · simp only [Pkkt]; norm_num
    · fin_cases j <;> simp [y_bkkt]
    · rw [ProperCone.mem_psdCone_iff]
      let Z : Matrix (Fin 2) (Fin 2) ℝ := (Pkkt.dualSlack yₐ y_bkkt).toMatrix
      have hZ : Z = Matrix.vecMulVec (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -2)
          (star (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -2)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Z, Pkkt, C, Cmat, A0, Amat, B0, B0mat, B1, B1mat, yₐ, y_bkkt,
            Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.vecMulVec_apply,
            Fin.sum_univ_two] <;> norm_num
      change Z.PosSemidef; rw [hZ]; exact Matrix.posSemidef_vecMulVec_self_star _
    · rw [Matrix.SymmFrobenius.inner_eq_sum]
      simp [Pkkt, C, Cmat, A0, Amat, B0, B0mat, B1, B1mat, yₐ, y_bkkt, V,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Fin.sum_univ_two]; norm_num
    · rw [hkkt_ineq j]; fin_cases j
      · simp [Pkkt, y_bkkt]
      · simp [y_bkkt]
  refine ⟨hact0, hinact1, hact_eq, hsl0, hsl1, haug, hopt_val, hzero_val, hgrad, hgrad_ne,
    hfderiv_eq, hgrad_calc, hkkt, fun μ hμ ↦ ?_⟩
  have hstat := augLagGrad_eq_zero_of_isKktTriple Pkkt hμ hkkt
  have hbm_kkt : Pkkt.bmObj V = 13 := hbmObj
  rwa [hbm_kkt] at hstat

end Fin2Witness

attribute [nolint defsWithUnderscore] augLagWithSlack augLag optimalSlackSq optimalSlack
  activeIneqFinset inactiveIneqFinset augLagGrad FrobeniusDual frobeniusDualCLM augLagGradCLM

end Papers.arxiv_2507_20386
