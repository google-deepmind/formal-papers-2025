module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468 (v5),
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2510_16468.Smoothness

import Papers.arxiv_2510_16468.Geometry
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fixed-Stepsize $(L_0, L_1)$-Frank–Wolfe Algorithm, Descent Lemma, and Regime Counters

Formalization of the fixed-parameter $(L_0, L_1)$-Frank–Wolfe algorithm, its one-step descent
inequality, and the large/small gradient regime step counters from A. A. Vyguzov and
F. S. Stonyakin, *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions* (`arXiv:2510.16468v5`,
compiled source `FW_L0,L1.tex`), on general real Hilbert spaces `E`.

## Main declarations

- **Algorithm**:
  `Papers.arxiv_2510_16468.l0l1FWStepSize` (`_def`, `_self`, `_le_one`, `_nonneg_of_isLMO`,
  `_eq_of_lt_one`, `_mul_le_one`),
  `Papers.arxiv_2510_16468.l0l1FWStep` (`_def`, `_self`),
  `Papers.arxiv_2510_16468.IsL0L1FWTraj` (`_def`, `_iff`, `.x0_mem`, `.s_mem`, `.lmo`,
  `.step_eq`, `.mem`),
  `Papers.arxiv_2510_16468.exists_isL0L1FWTraj_of_isCompact`.
- **Descent inequality**:
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.descent_le_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.descent_le_of_isL0L1Smooth`.
- **Gradient-regime step counters**:
  `Papers.arxiv_2510_16468.largeGradCount` (`_def`, `_zero`, `_succ_of_le`, `_succ_of_lt`),
  `Papers.arxiv_2510_16468.smallGradCount` (`_def`, `_zero`, `_succ_of_le`, `_succ_of_lt`),
  `Papers.arxiv_2510_16468.largeGradCount_add_smallGradCount`.

## Source correspondence

Read against `FW_L0,L1.tex` (`arXiv:2510.16468v5`):

- Section 3, Algorithm 1 (`FW_L0,L1.tex`, lines 195–210) and Section 2, Eq. (7)
  (`FW_L0,L1.tex`, lines 100–103):
  `Papers.arxiv_2510_16468.l0l1FWStepSize`,
  `Papers.arxiv_2510_16468.l0l1FWStepSize_def`,
  `Papers.arxiv_2510_16468.l0l1FWStepSize_self`,
  `Papers.arxiv_2510_16468.l0l1FWStepSize_le_one`,
  `Papers.arxiv_2510_16468.l0l1FWStepSize_nonneg_of_isLMO`,
  `Papers.arxiv_2510_16468.l0l1FWStepSize_eq_of_lt_one`,
  `Papers.arxiv_2510_16468.l0l1FWStepSize_mul_le_one`,
  `Papers.arxiv_2510_16468.l0l1FWStep`,
  `Papers.arxiv_2510_16468.l0l1FWStep_def`,
  `Papers.arxiv_2510_16468.l0l1FWStep_self`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj`,
  `Papers.arxiv_2510_16468.isL0L1FWTraj_def`,
  `Papers.arxiv_2510_16468.isL0L1FWTraj_iff`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.x0_mem`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.s_mem`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.lmo`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.step_eq`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.mem`,
  `Papers.arxiv_2510_16468.exists_isL0L1FWTraj_of_isCompact`.
- Section 3, Lemma 2 (`FW_L0,L1.tex`, lines 215–225, stated in the source for `k ≥ 1`, and proved
  here for all `k : ℕ` including `k = 0`):
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.descent_le_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.IsL0L1FWTraj.descent_le_of_isL0L1Smooth`.
- Section 3, regime step counters (`T` and `K` in Theorem 1 and Theorem 2):
  `Papers.arxiv_2510_16468.largeGradCount`,
  `Papers.arxiv_2510_16468.largeGradCount_def`,
  `Papers.arxiv_2510_16468.largeGradCount_zero`,
  `Papers.arxiv_2510_16468.largeGradCount_succ_of_le`,
  `Papers.arxiv_2510_16468.largeGradCount_succ_of_lt`,
  `Papers.arxiv_2510_16468.smallGradCount`,
  `Papers.arxiv_2510_16468.smallGradCount_def`,
  `Papers.arxiv_2510_16468.smallGradCount_zero`,
  `Papers.arxiv_2510_16468.smallGradCount_succ_of_le`,
  `Papers.arxiv_2510_16468.smallGradCount_succ_of_lt`,
  `Papers.arxiv_2510_16468.largeGradCount_add_smallGradCount`.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped Gradient InnerProductSpace RealInnerProductSpace

/-! ### Fixed-stepsize $(L_0, L_1)$-Frank–Wolfe step and trajectory API -/

section Algorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fixed-parameter $(L_0, L_1)$-Frank–Wolfe shortest step size
`min 1 (-⟪gradient f x, s - x⟫_ℝ / ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1))`. -/
noncomputable def l0l1FWStepSize (f : E → ℝ) (L₀ L₁ : ℝ) (x s : E) : ℝ :=
  min 1 (-⟪gradient f x, s - x⟫_ℝ / ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1))

/-- Definitional unfolding of `l0l1FWStepSize`. -/
theorem l0l1FWStepSize_def (f : E → ℝ) (L₀ L₁ : ℝ) (x s : E) :
    l0l1FWStepSize f L₀ L₁ x s =
      min 1 (-⟪gradient f x, s - x⟫_ℝ /
        ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1)) := by rfl

/-- At `s = x`, the fixed-parameter $(L_0, L_1)$-Frank–Wolfe step size vanishes. -/
@[simp, grind =]
theorem l0l1FWStepSize_self (f : E → ℝ) (L₀ L₁ : ℝ) (x : E) :
    l0l1FWStepSize f L₀ L₁ x x = 0 := by simp [l0l1FWStepSize_def]

/-- The fixed-parameter $(L_0, L_1)$-Frank–Wolfe step size never exceeds `1`. -/
theorem l0l1FWStepSize_le_one (f : E → ℝ) (L₀ L₁ : ℝ) (x s : E) :
    l0l1FWStepSize f L₀ L₁ x s ≤ 1 := min_le_left _ _

/-- Nonnegativity of `l0l1FWStepSize` when `0 ≤ L₀`, `0 ≤ L₁`, `x ∈ Q`, and `s` minimizes the
linearized objective `⟪gradient f x, ·⟫_ℝ` over `Q`. -/
theorem l0l1FWStepSize_nonneg_of_isLMO {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : E}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hlmo : ∀ z ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, z⟫_ℝ) (hx : x ∈ Q) :
    0 ≤ l0l1FWStepSize f L₀ L₁ x s := by
  rw [l0l1FWStepSize_def]
  refine le_min zero_le_one (div_nonneg ?_ (by positivity [Real.exp_pos 1]))
  have := hlmo x hx; rw [inner_sub_right]; linarith

/-- When `l0l1FWStepSize f L₀ L₁ x s < 1`, the step size equals the unclipped ratio
`-⟪gradient f x, s - x⟫_ℝ / ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1)`. -/
theorem l0l1FWStepSize_eq_of_lt_one {f : E → ℝ} {L₀ L₁ : ℝ} {x s : E}
    (h : l0l1FWStepSize f L₀ L₁ x s < 1) :
    l0l1FWStepSize f L₀ L₁ x s =
      -⟪gradient f x, s - x⟫_ℝ /
        ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1) := by
  rw [l0l1FWStepSize_def] at h ⊢
  exact min_eq_right ((min_lt_iff.1 h).resolve_left (lt_irrefl 1)).le

/-- Key step-length bound `l0l1FWStepSize f L₀ L₁ x s * (L₁ * ‖s - x‖) ≤ 1` ensuring that the
step remains within the local smoothness radius `1 / L₁`. -/
theorem l0l1FWStepSize_mul_le_one {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : E}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hlmo : ∀ z ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, z⟫_ℝ) (hx : x ∈ Q) :
    l0l1FWStepSize f L₀ L₁ x s * (L₁ * ‖s - x‖) ≤ 1 := by
  by_cases hsx : s = x
  · simp [hsx]
  · have hnorm : 0 < ‖s - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hsx)
    have hgap : 0 ≤ -⟪gradient f x, s - x⟫_ℝ := by
      have := hlmo x hx; rw [inner_sub_right]; linarith
    by_cases hg : gradient f x = 0
    · rw [l0l1FWStepSize_def, hg, inner_zero_left, neg_zero, zero_div,
        min_eq_right zero_le_one, zero_mul]; exact zero_le_one
    · have hexp_ge : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hratio : -⟪gradient f x, s - x⟫_ℝ /
          ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1) ≤ (L₁ * ‖s - x‖)⁻¹ := by
        rw [div_le_iff₀ (by positivity [Real.exp_pos 1])]
        have hcs : -⟪gradient f x, s - x⟫_ℝ ≤ ‖gradient f x‖ * ‖s - x‖ := by
          rw [← abs_of_nonneg hgap, abs_neg]; exact abs_real_inner_le_norm _ _
        have ha : L₁ * ‖gradient f x‖ ≤ L₀ + L₁ * ‖gradient f x‖ := by linarith
        have hmul1 : ‖gradient f x‖ * ‖s - x‖ ≤
            (L₁ * ‖s - x‖)⁻¹ * ((L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * 1) := by
          have h1 := hL₁.ne'; have h2 := hnorm.ne'; field_simp; nlinarith
        exact hcs.trans (hmul1.trans (by gcongr))
      exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hratio)
        (by positivity)).trans_eq (inv_mul_cancel₀ (mul_pos hL₁ hnorm).ne')

/-- One fixed-parameter $(L_0, L_1)$-Frank–Wolfe step `x + l0l1FWStepSize f L₀ L₁ x s • (s - x)`. -/
noncomputable def l0l1FWStep (f : E → ℝ) (L₀ L₁ : ℝ) (x s : E) : E :=
  x + l0l1FWStepSize f L₀ L₁ x s • (s - x)

/-- Definitional unfolding of `l0l1FWStep`. -/
theorem l0l1FWStep_def (f : E → ℝ) (L₀ L₁ : ℝ) (x s : E) :
    l0l1FWStep f L₀ L₁ x s = x + l0l1FWStepSize f L₀ L₁ x s • (s - x) := by rfl

/-- At `s = x`, a fixed-parameter $(L_0, L_1)$-Frank–Wolfe step leaves `x` unchanged. -/
@[simp, grind =]
theorem l0l1FWStep_self (f : E → ℝ) (L₀ L₁ : ℝ) (x : E) :
    l0l1FWStep f L₀ L₁ x x = x := by simp [l0l1FWStep_def]

/-- Predicate characterizing a fixed-parameter $(L_0, L_1)$-Frank–Wolfe iterate sequence `x` and
linear minimization oracle sequence `s` on `Q` for objective `f`. -/
def IsL0L1FWTraj (Q : Set E) (f : E → ℝ) (L₀ L₁ : ℝ) (x s : ℕ → E) : Prop :=
  x 0 ∈ Q ∧
    ∀ k : ℕ, s k ∈ Q ∧ (∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ) ∧
      x (k + 1) = l0l1FWStep f L₀ L₁ (x k) (s k)

/-- Definitional unfolding of `IsL0L1FWTraj`. -/
theorem isL0L1FWTraj_def (Q : Set E) (f : E → ℝ) (L₀ L₁ : ℝ) (x s : ℕ → E) :
    IsL0L1FWTraj Q f L₀ L₁ x s =
      (x 0 ∈ Q ∧
        ∀ k : ℕ, s k ∈ Q ∧ (∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ) ∧
          x (k + 1) = l0l1FWStep f L₀ L₁ (x k) (s k)) := by rfl

/-- Characterization of `IsL0L1FWTraj` in terms of feasibility and the LMO step recurrence. -/
@[grind =]
theorem isL0L1FWTraj_iff {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : ℕ → E} :
    IsL0L1FWTraj Q f L₀ L₁ x s ↔
      x 0 ∈ Q ∧
        ∀ k : ℕ, s k ∈ Q ∧ (∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ) ∧
          x (k + 1) = l0l1FWStep f L₀ L₁ (x k) (s k) := Iff.rfl

namespace IsL0L1FWTraj

/-- The initial iterate `x 0` of an `IsL0L1FWTraj` lies in `Q`. -/
theorem x0_mem {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : ℕ → E}
    (h : IsL0L1FWTraj Q f L₀ L₁ x s) : x 0 ∈ Q := h.1

/-- Every oracle point `s k` in an `IsL0L1FWTraj` lies in `Q`. -/
theorem s_mem {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : ℕ → E}
    (h : IsL0L1FWTraj Q f L₀ L₁ x s) (k : ℕ) : s k ∈ Q := (h.2 k).1

/-- Every oracle point `s k` minimizes `⟪gradient f (x k), ·⟫_ℝ` over `Q`. -/
theorem lmo {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : ℕ → E}
    (h : IsL0L1FWTraj Q f L₀ L₁ x s) (k : ℕ) :
    ∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ := (h.2 k).2.1

/-- Update recurrence `x (k + 1) = l0l1FWStep f L₀ L₁ (x k) (s k)` of `IsL0L1FWTraj`. -/
theorem step_eq {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : ℕ → E}
    (h : IsL0L1FWTraj Q f L₀ L₁ x s) (k : ℕ) :
    x (k + 1) = l0l1FWStep f L₀ L₁ (x k) (s k) := (h.2 k).2.2

/-- Every iterate `x k` remains in `Q` when `Q` is convex and `0 ≤ L₀`, `0 ≤ L₁`. -/
theorem mem {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : ℕ → E}
    (h : IsL0L1FWTraj Q f L₀ L₁ x s) (hQ : Convex ℝ Q) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    ∀ k : ℕ, x k ∈ Q := fun k ↦ by
  induction k with
  | zero => exact h.x0_mem
  | succ k ih =>
    rw [h.step_eq k, l0l1FWStep_def]
    set α : ℝ := l0l1FWStepSize f L₀ L₁ (x k) (s k)
    rw [show x k + α • (s k - x k) = (1 - α) • x k + α • s k by module]
    exact hQ ih (h.s_mem k) (sub_nonneg.2 (l0l1FWStepSize_le_one f L₀ L₁ (x k) (s k)))
      (l0l1FWStepSize_nonneg_of_isLMO hL₀ hL₁ (h.lmo k) ih) (sub_add_cancel 1 α)

end IsL0L1FWTraj

/-- Existence of a fixed-parameter $(L_0, L_1)$-Frank–Wolfe trajectory starting from any initial
point `x₀ ∈ Q` on a compact set `Q`. -/
theorem exists_isL0L1FWTraj_of_isCompact {Q : Set E} (hcomp : IsCompact Q) (f : E → ℝ)
    (L₀ L₁ : ℝ) {x₀ : E} (hx₀ : x₀ ∈ Q) :
    ∃ x s : ℕ → E, x 0 = x₀ ∧ IsL0L1FWTraj Q f L₀ L₁ x s := by
  classical
  choose sFun hsQ hlmo using fun y : E ↦ exists_isLMO_of_isCompact hcomp ⟨x₀, hx₀⟩ (gradient f y)
  let x : ℕ → E := fun k ↦ Nat.recOn k x₀ fun _ xk ↦ l0l1FWStep f L₀ L₁ xk (sFun xk)
  exact ⟨x, fun k ↦ sFun (x k), rfl, hx₀, fun k ↦ ⟨hsQ (x k), hlmo (x k), rfl⟩⟩

end Algorithm

/-! ### Descent inequality for fixed-parameter $(L_0, L_1)$-Frank–Wolfe -/

section DescentLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem descent_le_of_exp_upper_bound {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hQ : Convex ℝ Q)
    (hub : ∀ u v : E, f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ +
      (L₀ + L₁ * ‖gradient f u‖) / 2 * Real.exp (L₁ * ‖u - v‖) * ‖u - v‖ ^ 2)
    (k : ℕ) :
    f (x (k + 1)) - f (x k) ≤
      (⟪gradient f (x k), s k - x k⟫_ℝ / 2) * l0l1FWStepSize f L₀ L₁ (x k) (s k) := by
  set α : ℝ := l0l1FWStepSize f L₀ L₁ (x k) (s k)
  set d : E := s k - x k; set g : E := gradient f (x k); set a : ℝ := L₀ + L₁ * ‖g‖
  have hxk : x k ∈ Q := htraj.mem hQ hL₀ hL₁.le k
  have hα0 : 0 ≤ α := l0l1FWStepSize_nonneg_of_isLMO hL₀ hL₁.le (htraj.lmo k) hxk
  have hstep_mul : α * (L₁ * ‖d‖) ≤ 1 := l0l1FWStepSize_mul_le_one hL₀ hL₁ (htraj.lmo k) hxk
  have hx_next : x (k + 1) - x k = α • d := by
    rw [htraj.step_eq k, l0l1FWStep_def, add_sub_cancel_left]
  have hnorm_next : ‖x k - x (k + 1)‖ = α * ‖d‖ := by
    rw [norm_sub_rev, hx_next, norm_smul, Real.norm_of_nonneg hα0]
  have ha0 : 0 ≤ a := by positivity
  have hexp_le : Real.exp (L₁ * ‖x k - x (k + 1)‖) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 (by rw [hnorm_next]; nlinarith [hstep_mul])
  have hupper := hub (x k) (x (k + 1)); rw [hx_next, inner_smul_right] at hupper
  have hquad : f (x (k + 1)) - f (x k) ≤ α * ⟪g, d⟫_ℝ + a * Real.exp 1 / 2 * α ^ 2 * ‖d‖ ^ 2 := by
    have hcoeff : 0 ≤ (a / 2) * ‖x k - x (k + 1)‖ ^ 2 := by positivity
    have hmono : a / 2 * Real.exp (L₁ * ‖x k - x (k + 1)‖) * ‖x k - x (k + 1)‖ ^ 2 ≤
        a * Real.exp 1 / 2 * α ^ 2 * ‖d‖ ^ 2 :=
      ((mul_le_mul_of_nonneg_left hexp_le hcoeff).trans_eq' (by ring)).trans_eq
        (by rw [hnorm_next, mul_pow]; ring)
    linarith
  have hq_bound : a * Real.exp 1 * α * ‖d‖ ^ 2 ≤ -⟪g, d⟫_ℝ := by
    by_cases hden : a * ‖d‖ ^ 2 * Real.exp 1 = 0
    · rcases mul_eq_zero.1 hden with h1 | hexp0
      · rcases mul_eq_zero.1 h1 with ha0 | hd0
        · simp [g, norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right
            (by linarith) hL₁) (norm_nonneg g)), ha0]
        · simp [d, norm_eq_zero.1 (sq_eq_zero_iff.1 hd0)]
      · exact absurd hexp0 (Real.exp_pos 1).ne'
    · have hden_pos : 0 < a * ‖d‖ ^ 2 * Real.exp 1 :=
        lt_of_le_of_ne (by positivity [Real.exp_pos 1]) (Ne.symm hden)
      have hα_le : α ≤ -⟪g, d⟫_ℝ / (a * ‖d‖ ^ 2 * Real.exp 1) := min_le_right 1 _
      have hmul := mul_le_mul_of_nonneg_right hα_le hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul; linarith
  have hhalf := mul_le_mul_of_nonneg_left hq_bound (div_nonneg hα0 zero_le_two)
  linarith [show α / 2 * (a * Real.exp 1 * α * ‖d‖ ^ 2) = a * Real.exp 1 / 2 * α ^ 2 * ‖d‖ ^ 2
    by ring, show α / 2 * (-⟪g, d⟫_ℝ) = -(α * ⟪g, d⟫_ℝ) / 2 by ring]

/-- **Descent inequality** for fixed-parameter $(L_0, L_1)$-Frank–Wolfe on locally
$(L_0, L_1)$-smooth objectives with `0 < L₁` on a convex feasible set `Q`. -/
theorem IsL0L1FWTraj.descent_le_of_isLocalL0L1Smooth {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ}
    {x s : ℕ → E} (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hL₁ : 0 < L₁) (hQ : Convex ℝ Q) (k : ℕ) :
    f (x (k + 1)) - f (x k) ≤
      (⟪gradient f (x k), s k - x k⟫_ℝ / 2) * l0l1FWStepSize f L₀ L₁ (x k) (s k) :=
  descent_le_of_exp_upper_bound htraj hf.nonneg_left hL₁ hQ
    hf.apply_le_add_inner_add_exp_mul_norm_sq k

/-- **Descent inequality** for fixed-parameter $(L_0, L_1)$-Frank–Wolfe on convex
$(L_0, L_1)$-smooth objectives (`IsL0L1Smooth`) with `0 ≤ L₀` and `0 < L₁` on a convex feasible
set `Q`. -/
theorem IsL0L1FWTraj.descent_le_of_isL0L1Smooth {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ}
    {x s : ℕ → E} (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hQ : Convex ℝ Q) (k : ℕ) :
    f (x (k + 1)) - f (x k) ≤
      (⟪gradient f (x k), s k - x k⟫_ℝ / 2) * l0l1FWStepSize f L₀ L₁ (x k) (s k) :=
  descent_le_of_exp_upper_bound htraj hL₀ hL₁ hQ
    (isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf hL₀ hL₁.le) k

end DescentLemma

/-! ### Gradient-regime step counters -/

section RegimeCounters

variable {E : Type*} [Norm E]

private lemma card_filter_range_succ (p : ℕ → Prop) (n : ℕ) :
    (@Finset.filter ℕ p (Classical.decPred _) (Finset.range (n + 1))).card =
      (@Finset.filter ℕ p (Classical.decPred _) (Finset.range n)).card +
        (@ite ℕ (p n) (Classical.propDecidable _) 1 0) := by
  classical
  have hc : ∀ s : Finset ℕ,
      (@Finset.filter ℕ p (Classical.decPred _) s).card = (s.filter p).card := fun s ↦ by congr 1
  rw [hc, hc, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- Number of iterations `i < n` in the large-gradient regime `L₀ ≤ L₁ * ‖g i‖`. -/
noncomputable def largeGradCount (L₀ L₁ : ℝ) (g : ℕ → E) (n : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun i ↦ L₀ ≤ L₁ * ‖g i‖) (Classical.decPred _) (Finset.range n)).card

/-- Definitional unfolding of `largeGradCount`. -/
theorem largeGradCount_def (L₀ L₁ : ℝ) (g : ℕ → E) (n : ℕ) :
    largeGradCount L₀ L₁ g n =
      (@Finset.filter ℕ (fun i ↦ L₀ ≤ L₁ * ‖g i‖) (Classical.decPred _)
        (Finset.range n)).card := by rfl

/-- At `n = 0`, `largeGradCount` is `0`. -/
@[simp, grind =]
theorem largeGradCount_zero (L₀ L₁ : ℝ) (g : ℕ → E) :
    largeGradCount L₀ L₁ g 0 = 0 := by simp [largeGradCount_def]

/-- Recurrence for `largeGradCount` when step `n` satisfies `L₀ ≤ L₁ * ‖g n‖`. -/
theorem largeGradCount_succ_of_le {L₀ L₁ : ℝ} {g : ℕ → E} {n : ℕ} (h : L₀ ≤ L₁ * ‖g n‖) :
    largeGradCount L₀ L₁ g (n + 1) = largeGradCount L₀ L₁ g n + 1 := by
  classical rw [largeGradCount_def, largeGradCount_def, card_filter_range_succ]; simp [h]

/-- Recurrence for `largeGradCount` when step `n` satisfies `L₁ * ‖g n‖ < L₀`. -/
theorem largeGradCount_succ_of_lt {L₀ L₁ : ℝ} {g : ℕ → E} {n : ℕ} (h : L₁ * ‖g n‖ < L₀) :
    largeGradCount L₀ L₁ g (n + 1) = largeGradCount L₀ L₁ g n := by
  classical rw [largeGradCount_def, largeGradCount_def, card_filter_range_succ]; simp [not_le.2 h]

/-- Number of iterations `i < n` in the small-gradient regime `L₁ * ‖g i‖ < L₀`. -/
noncomputable def smallGradCount (L₀ L₁ : ℝ) (g : ℕ → E) (n : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun i ↦ L₁ * ‖g i‖ < L₀) (Classical.decPred _) (Finset.range n)).card

/-- Definitional unfolding of `smallGradCount`. -/
theorem smallGradCount_def (L₀ L₁ : ℝ) (g : ℕ → E) (n : ℕ) :
    smallGradCount L₀ L₁ g n =
      (@Finset.filter ℕ (fun i ↦ L₁ * ‖g i‖ < L₀) (Classical.decPred _)
        (Finset.range n)).card := by rfl

/-- At `n = 0`, `smallGradCount` is `0`. -/
@[simp, grind =]
theorem smallGradCount_zero (L₀ L₁ : ℝ) (g : ℕ → E) :
    smallGradCount L₀ L₁ g 0 = 0 := by simp [smallGradCount_def]

/-- Recurrence for `smallGradCount` when step `n` satisfies `L₀ ≤ L₁ * ‖g n‖`. -/
theorem smallGradCount_succ_of_le {L₀ L₁ : ℝ} {g : ℕ → E} {n : ℕ} (h : L₀ ≤ L₁ * ‖g n‖) :
    smallGradCount L₀ L₁ g (n + 1) = smallGradCount L₀ L₁ g n := by
  classical rw [smallGradCount_def, smallGradCount_def, card_filter_range_succ]; simp [not_lt.2 h]

/-- Recurrence for `smallGradCount` when step `n` satisfies `L₁ * ‖g n‖ < L₀`. -/
theorem smallGradCount_succ_of_lt {L₀ L₁ : ℝ} {g : ℕ → E} {n : ℕ} (h : L₁ * ‖g n‖ < L₀) :
    smallGradCount L₀ L₁ g (n + 1) = smallGradCount L₀ L₁ g n + 1 := by
  classical rw [smallGradCount_def, smallGradCount_def, card_filter_range_succ]; simp [h]

/-- The large-gradient and small-gradient step counts partition all `n` steps. -/
theorem largeGradCount_add_smallGradCount (L₀ L₁ : ℝ) (g : ℕ → E) (n : ℕ) :
    largeGradCount L₀ L₁ g n + smallGradCount L₀ L₁ g n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases le_or_gt L₀ (L₁ * ‖g n‖) with h | h
    · rw [largeGradCount_succ_of_le h, smallGradCount_succ_of_le h]; omega
    · rw [largeGradCount_succ_of_lt h, smallGradCount_succ_of_lt h]; omega

end RegimeCounters

end Papers.arxiv_2510_16468

end
