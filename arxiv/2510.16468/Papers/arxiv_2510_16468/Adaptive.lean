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

public import PaperLib.Optimization.FirstOrder.AffineSmoothness
public import Papers.arxiv_2510_16468.AdaptiveSteps
public import Papers.arxiv_2510_16468.Smoothness

import PaperLib.Optimization.FirstOrder.Smoothness
import Papers.arxiv_2510_16468.Geometry
import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adaptive $(L_0, L_1)$-Frank–Wolfe Trajectory Specification, Invariants, and Existence

Formalization of the adaptive $(L_0, L_1)$-Frank–Wolfe trajectory predicate, invariant parameter
and feasibility bounds, inner-loop termination, and trajectory existence on compact convex sets
from Algorithm 2 of A. A. Vyguzov and F. S. Stonyakin, *Frank-Wolfe Algorithms for
$(L_0, L_1)$-smooth functions* (`arXiv:2510.16468v5`, compiled source
`FW_L0,L1.tex`), on general real Hilbert spaces `E`.

## Main declarations

- **Trajectory specification**: `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj`
  (`isAdaptL0L1FWTraj_def`, `isAdaptL0L1FWTraj_iff`, `.x0_mem`, `.L₀In_zero`, `.L₁In_zero`,
  `.togIn_zero`, `.s_mem`, `.isLMO`, `.step_spec`).
- **Trajectory invariants**: `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.nonneg_bounds_in_out`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.pos_bounds_in_out`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.mem`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.pos_L₀Out`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.pos_L₁Out`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.le_max_L₀Out`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.le_max_L₁Out`.
- **Inner-loop termination and trajectory existence**:
  `Papers.arxiv_2510_16468.exists_adapt_inner_break_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.exists_adapt_inner_break_of_isL0L1Smooth`,
  `Papers.arxiv_2510_16468.exists_isAdaptL0L1FWTraj_of_isCompact`,
  `Papers.arxiv_2510_16468.exists_isAdaptL0L1FWTraj_of_isL0L1Smooth_isCompact`.

## Source correspondence

- Section 4, Algorithm 2 (`FW_L0,L1.tex`, lines 537–574, `arXiv:2510.16468v5`):
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj`,
  `Papers.arxiv_2510_16468.exists_adapt_inner_break_of_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.exists_adapt_inner_break_of_isL0L1Smooth`,
  `Papers.arxiv_2510_16468.exists_isAdaptL0L1FWTraj_of_isCompact`,
  `Papers.arxiv_2510_16468.exists_isAdaptL0L1FWTraj_of_isL0L1Smooth_isCompact`.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Adaptive trajectory specification -/

section TrajectoryDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Adaptive `(L₀, L₁)`-Frank–Wolfe trajectory predicate**:
starting from `x 0 ∈ Q`, `L₀In 0 = L₀₀`, `L₁In 0 = L₁₀`, `togIn 0 = false`, at every step `k`
`s k ∈ Q` solves the linear minimization oracle over `Q`, and `nChecks k = t + 1` where `t` is the
first inner-loop index at which `adaptCheckPasses` succeeds starting from `(L₀d, L₁d, togIn k)`. -/
def IsAdaptL0L1FWTraj (Q : Set E) (f : E → ℝ) (rho L₀₀ L₁₀ : ℝ)
    (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ)
    (togIn : ℕ → Bool) : Prop :=
  x 0 ∈ Q ∧ L₀In 0 = L₀₀ ∧ L₁In 0 = L₁₀ ∧ togIn 0 = false ∧
    ∀ k : ℕ, s k ∈ Q ∧ (∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ) ∧
      ∃ t : ℕ, nChecks k = t + 1 ∧
        (let L₀d := adaptDivL₀ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
         let L₁d := adaptDivL₁ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
         let trace := adaptInnerTrace ‖gradient f (x k)‖ rho L₀d L₁d (togIn k)
         adaptCheckPasses f (x k) (s k) (trace t).1 (trace t).2.1 ∧
           (∀ j < t, ¬ adaptCheckPasses f (x k) (s k) (trace j).1 (trace j).2.1) ∧
           L₀Out k = (trace t).1 ∧ L₁Out k = (trace t).2.1 ∧
           L₀In (k + 1) = L₀Out k ∧ L₁In (k + 1) = L₁Out k ∧
           togIn (k + 1) = (trace t).2.2 ∧
           x (k + 1) = x k + adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k) • (s k - x k))

/-- Definitional unfolding of `IsAdaptL0L1FWTraj`. -/
theorem isAdaptL0L1FWTraj_def (Q : Set E) (f : E → ℝ) (rho L₀₀ L₁₀ : ℝ)
    (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ) (togIn : ℕ → Bool) :
    IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn =
      (x 0 ∈ Q ∧ L₀In 0 = L₀₀ ∧ L₁In 0 = L₁₀ ∧ togIn 0 = false ∧
        ∀ k : ℕ, s k ∈ Q ∧ (∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ) ∧
          ∃ t : ℕ, nChecks k = t + 1 ∧
            (let L₀d := adaptDivL₀ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
             let L₁d := adaptDivL₁ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
             let trace := adaptInnerTrace ‖gradient f (x k)‖ rho L₀d L₁d (togIn k)
             adaptCheckPasses f (x k) (s k) (trace t).1 (trace t).2.1 ∧
               (∀ j < t, ¬ adaptCheckPasses f (x k) (s k) (trace j).1 (trace j).2.1) ∧
               L₀Out k = (trace t).1 ∧ L₁Out k = (trace t).2.1 ∧
               L₀In (k + 1) = L₀Out k ∧ L₁In (k + 1) = L₁Out k ∧
               togIn (k + 1) = (trace t).2.2 ∧
               x (k + 1) =
                 x k + adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k) • (s k - x k))) :=
  by rfl

/-- Characterization of `IsAdaptL0L1FWTraj`. -/
@[grind =]
theorem isAdaptL0L1FWTraj_iff {Q : Set E} {f : E → ℝ} {rho L₀₀ L₁₀ : ℝ}
    {x s : ℕ → E} {L₀In L₁In L₀Out L₁Out : ℕ → ℝ} {nChecks : ℕ → ℕ} {togIn : ℕ → Bool} :
    IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn ↔
      x 0 ∈ Q ∧ L₀In 0 = L₀₀ ∧ L₁In 0 = L₁₀ ∧ togIn 0 = false ∧
        ∀ k : ℕ, s k ∈ Q ∧ (∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ) ∧
          ∃ t : ℕ, nChecks k = t + 1 ∧
            (let L₀d := adaptDivL₀ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
             let L₁d := adaptDivL₁ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
             let trace := adaptInnerTrace ‖gradient f (x k)‖ rho L₀d L₁d (togIn k)
             adaptCheckPasses f (x k) (s k) (trace t).1 (trace t).2.1 ∧
               (∀ j < t, ¬ adaptCheckPasses f (x k) (s k) (trace j).1 (trace j).2.1) ∧
               L₀Out k = (trace t).1 ∧ L₁Out k = (trace t).2.1 ∧
               L₀In (k + 1) = L₀Out k ∧ L₁In (k + 1) = L₁Out k ∧
               togIn (k + 1) = (trace t).2.2 ∧
               x (k + 1) =
                 x k + adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k) • (s k - x k)) :=
  Iff.rfl

end TrajectoryDefs

/-! ### Trajectory invariants, inner-loop termination, and existence -/

section TrajectoryInvariants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section TrajHelpers

variable {Q : Set E} {f : E → ℝ} {rho L₀₀ L₁₀ : ℝ} {x s : ℕ → E}
  {L₀In L₁In L₀Out L₁Out : ℕ → ℝ} {nChecks : ℕ → ℕ} {togIn : ℕ → Bool}

namespace IsAdaptL0L1FWTraj

/-- Initial iterate feasibility `x 0 ∈ Q` along an adaptive Frank–Wolfe trajectory. -/
theorem x0_mem
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    : x 0 ∈ Q := htraj.1

/-- Initial value `L₀In 0 = L₀₀` along an adaptive Frank–Wolfe trajectory. -/
theorem L₀In_zero
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    : L₀In 0 = L₀₀ := htraj.2.1

/-- Initial value `L₁In 0 = L₁₀` along an adaptive Frank–Wolfe trajectory. -/
theorem L₁In_zero
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    : L₁In 0 = L₁₀ := htraj.2.2.1

/-- Initial toggle value `togIn 0 = false` along an adaptive Frank–Wolfe trajectory. -/
theorem togIn_zero
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    : togIn 0 = false := htraj.2.2.2.1

/-- Oracle point membership `s k ∈ Q` along an adaptive Frank–Wolfe trajectory. -/
theorem s_mem
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (k : ℕ) : s k ∈ Q := (htraj.2.2.2.2 k).1

/-- Linear minimization oracle optimality along an adaptive Frank–Wolfe trajectory. -/
theorem isLMO
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (k : ℕ) : ∀ z ∈ Q, ⟪gradient f (x k), s k⟫_ℝ ≤ ⟪gradient f (x k), z⟫_ℝ :=
  (htraj.2.2.2.2 k).2.1

/-- Inner-loop termination and step-update specification at outer iteration `k` along an adaptive
Frank–Wolfe trajectory. -/
theorem step_spec
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (k : ℕ) :
    ∃ t : ℕ, nChecks k = t + 1 ∧
      (let L₀d := adaptDivL₀ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
       let L₁d := adaptDivL₁ (L₀In k) (L₁In k) ‖gradient f (x k)‖ rho
       let trace := adaptInnerTrace ‖gradient f (x k)‖ rho L₀d L₁d (togIn k)
       adaptCheckPasses f (x k) (s k) (trace t).1 (trace t).2.1 ∧
         (∀ j < t, ¬ adaptCheckPasses f (x k) (s k) (trace j).1 (trace j).2.1) ∧
         L₀Out k = (trace t).1 ∧ L₁Out k = (trace t).2.1 ∧
         L₀In (k + 1) = L₀Out k ∧ L₁In (k + 1) = L₁Out k ∧
         togIn (k + 1) = (trace t).2.2 ∧
         x (k + 1) = x k + adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k) • (s k - x k)) :=
  (htraj.2.2.2.2 k).2.2

private theorem bounds_in_out_ind {P : ℝ → Prop}
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (h0 : P L₀₀ ∧ P L₁₀)
    (hstep : ∀ n : ℕ, P (L₀In n) ∧ P (L₁In n) → P (L₀Out n) ∧ P (L₁Out n)) (k : ℕ) :
    P (L₀In k) ∧ P (L₁In k) ∧ P (L₀Out k) ∧ P (L₁Out k) := by
  have hin : ∀ n : ℕ, P (L₀In n) ∧ P (L₁In n) := fun n ↦ by
    induction n with
    | zero => rw [htraj.L₀In_zero, htraj.L₁In_zero]; exact h0
    | succ m ih =>
      obtain ⟨_, _, _, _, _, _, hL0, hL1, _⟩ := htraj.step_spec m
      rw [hL0, hL1]; exact hstep m ih
  exact ⟨(hin k).1, (hin k).2, hstep k (hin k)⟩

/-- Nonnegativity invariance of `(L₀In k, L₁In k, L₀Out k, L₁Out k)` along an adaptive trajectory
when `1 ≤ rho`, `0 ≤ L₀₀`, and `0 ≤ L₁₀`. -/
theorem nonneg_bounds_in_out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 ≤ rho) (hL₀₀ : 0 ≤ L₀₀) (hL₁₀ : 0 ≤ L₁₀) (k : ℕ) :
    0 ≤ L₀In k ∧ 0 ≤ L₁In k ∧ 0 ≤ L₀Out k ∧ 0 ≤ L₁Out k :=
  bounds_in_out_ind htraj ⟨hL₀₀, hL₁₀⟩ (fun n ⟨ha, hb⟩ ↦ by
    obtain ⟨t, _, _, _, hL₀eq, hL₁eq, _⟩ := htraj.step_spec n
    have hg := norm_nonneg (gradient f (x n)); rw [hL₀eq, hL₁eq]
    exact adaptInnerTrace_inv_nonneg (togIn n) hg hrho
      (by rw [adaptDivL₀_def]; exact div_nonneg ha (by positivity))
      (by rw [adaptDivL₁_def]; exact div_nonneg hb (by positivity)) t) k

/-- Strict positivity invariance of `(L₀In k, L₁In k, L₀Out k, L₁Out k)` along an adaptive
trajectory when `1 < rho`, `0 < L₀₀`, and `0 < L₁₀`. -/
theorem pos_bounds_in_out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (k : ℕ) :
    0 < L₀In k ∧ 0 < L₁In k ∧ 0 < L₀Out k ∧ 0 < L₁Out k :=
  bounds_in_out_ind htraj ⟨hL₀₀, hL₁₀⟩ (fun n ⟨ha, hb⟩ ↦ by
    obtain ⟨t, _, _, _, hL₀eq, hL₁eq, _⟩ := htraj.step_spec n
    have hg := norm_nonneg (gradient f (x n)); rw [hL₀eq, hL₁eq]
    exact adaptInnerTrace_inv (togIn n) hg hrho
      (adaptDivL₀_pos ha hb.le hg (by linarith))
      (adaptDivL₁_pos ha.le hb hg (by linarith)) t) k

/-- Iterate feasibility `x k ∈ Q` along an adaptive `(L₀, L₁)`-Frank–Wolfe trajectory on a convex
set `Q` whenever `1 ≤ rho`, `0 < L₀₀`, and `0 < L₁₀`. -/
theorem mem
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hrho : 1 ≤ rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (k : ℕ) :
    x k ∈ Q := by
  induction k with
  | zero => exact htraj.x0_mem
  | succ m ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hx_next⟩ := htraj.step_spec m
    have hb := htraj.nonneg_bounds_in_out hrho hL₀₀.le hL₁₀.le m
    rw [hx_next]; exact hQ.add_smul_sub_mem ih (htraj.s_mem m)
      ⟨adaptStepSize_nonneg_of_isLMO hb.2.2.1 hb.2.2.2 ih (htraj.isLMO m),
        adaptStepSize_le_one _ _ _ _ _⟩

/-- Strict positivity of `L₀Out k` along an adaptive trajectory when `1 < rho`, `0 < L₀₀`, and
`0 < L₁₀`. -/
theorem pos_L₀Out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (k : ℕ) : 0 < L₀Out k :=
  (htraj.pos_bounds_in_out hrho hL₀₀ hL₁₀ k).2.2.1

/-- Strict positivity of `L₁Out k` along an adaptive trajectory when `1 < rho`, `0 < L₀₀`, and
`0 < L₁₀`. -/
theorem pos_L₁Out
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 1 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (k : ℕ) : 0 < L₁Out k :=
  (htraj.pos_bounds_in_out hrho hL₀₀ hL₁₀ k).2.2.2

private theorem prefix_toggle_bounds
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (k : ℕ) :
    ∃ M₀ M₁ : ℕ,
      M₀ + M₁ = ∑ i ∈ Finset.range (k + 1), (nChecks i - 1) ∧
      M₀ = M₁ + (if togIn (k + 1) then 1 else 0) ∧
      ((rho - 1) ^ M₀ / (rho + 1) ^ (k + 1)) * L₀₀ ≤ L₀Out k ∧
      ((rho - 1) ^ M₁ / (rho + 1) ^ (k + 1)) * L₁₀ ≤ L₁Out k ∧
      L₀Out k ≤ (rho ^ M₀ / rho ^ (k + 1)) * L₀₀ ∧
      L₁Out k ≤ (rho ^ M₁ / rho ^ (k + 1)) * L₁₀ := by
  have hrho0 := zero_lt_two.trans hrho
  have hrho1 := one_lt_two.trans hrho
  have hm1 : 0 ≤ rho - 1 := by linarith
  have hp1 : 0 < rho + 1 := by linarith
  have hpos := fun j ↦ htraj.pos_bounds_in_out hrho1 hL₀₀ hL₁₀ j
  induction k with
  | zero =>
    obtain ⟨t, hnt, _, _, hL₀eq, hL₁eq, _, _, htog1, _⟩ := htraj.step_spec 0
    have hg0 : 0 ≤ ‖gradient f (x 0)‖ := norm_nonneg _
    set L₀d := adaptDivL₀ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ rho
    set L₁d := adaptDivL₁ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ rho
    obtain ⟨m₀, m₁, hsum, hbal, hg_l0, hg_l1, hu_l0, hu_l1⟩ := adaptInnerTrace_toggle_bounds
      (togIn 0) hg0 hrho1.le (adaptDivL₀_pos (hpos 0).1 (hpos 0).2.1.le hg0 hrho0).le
      (adaptDivL₁_pos (hpos 0).1.le (hpos 0).2.1 hg0 hrho0).le t
    dsimp only [L₀d, L₁d] at hL₀eq hL₁eq htog1
    rw [htraj.togIn_zero] at hL₀eq hL₁eq
    rw [← htog1, htraj.togIn_zero] at hbal
    rw [htraj.togIn_zero, ← hL₀eq] at hg_l0 hu_l0
    rw [htraj.togIn_zero, ← hL₁eq] at hg_l1 hu_l1
    have hd0_lo : L₀₀ / (rho + 1) ≤ L₀d := by
      rw [← htraj.L₀In_zero]
      exact adaptDivL₀_ge_div_add_one (hpos 0).1.le (hpos 0).2.1.le hg0 hrho0
    have hd1_lo : L₁₀ / (rho + 1) ≤ L₁d := by
      rw [← htraj.L₁In_zero]
      exact adaptDivL₁_ge_div_add_one (hpos 0).1.le (hpos 0).2.1.le hg0 hrho0
    have hd0_hi : L₀d ≤ L₀₀ / rho := by
      rw [← htraj.L₀In_zero]
      exact adaptDivL₀_le_div (hpos 0).1.le (hpos 0).2.1.le hg0 hrho0
    have hd1_hi : L₁d ≤ L₁₀ / rho := by
      rw [← htraj.L₁In_zero]
      exact adaptDivL₁_le_div (hpos 0).1.le (hpos 0).2.1.le hg0 hrho0
    refine ⟨m₀, m₁, ?_, by simpa using hbal, ?_, ?_, ?_, ?_⟩
    · simp [hnt, hsum]
    · rw [pow_one, div_mul_eq_mul_div, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hd0_lo (pow_nonneg hm1 m₀)).trans hg_l0
    · rw [pow_one, div_mul_eq_mul_div, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hd1_lo (pow_nonneg hm1 m₁)).trans hg_l1
    · rw [pow_one, div_mul_eq_mul_div, mul_div_assoc]
      exact hu_l0.trans (mul_le_mul_of_nonneg_left hd0_hi (pow_nonneg hrho0.le m₀))
    · rw [pow_one, div_mul_eq_mul_div, mul_div_assoc]
      exact hu_l1.trans (mul_le_mul_of_nonneg_left hd1_hi (pow_nonneg hrho0.le m₁))
  | succ j ih =>
    rcases ih with ⟨M₀, M₁, hsum, hbal, hg_0, hg_1, hu_0, hu_1⟩
    obtain ⟨_, _, _, _, _, _, hL₀in, hL₁in, _⟩ := htraj.step_spec j
    obtain ⟨t, hnt, _, _, hL₀eq, hL₁eq, _, _, htog, _⟩ := htraj.step_spec (j + 1)
    have hgj : 0 ≤ ‖gradient f (x (j + 1))‖ := norm_nonneg _
    set L₀d := adaptDivL₀ (L₀In (j + 1)) (L₁In (j + 1)) ‖gradient f (x (j + 1))‖ rho
    set L₁d := adaptDivL₁ (L₀In (j + 1)) (L₁In (j + 1)) ‖gradient f (x (j + 1))‖ rho
    obtain ⟨m₀, m₁, hsum', hbal', hg_l0, hg_l1, hu_l0, hu_l1⟩ := adaptInnerTrace_toggle_bounds
      (togIn (j + 1)) hgj hrho1.le
      (adaptDivL₀_pos (hpos (j + 1)).1 (hpos (j + 1)).2.1.le hgj hrho0).le
      (adaptDivL₁_pos (hpos (j + 1)).1.le (hpos (j + 1)).2.1 hgj hrho0).le t
    dsimp only [L₀d, L₁d] at hL₀eq hL₁eq htog
    rw [← htog] at hbal'
    rw [← hL₀eq] at hg_l0 hu_l0
    rw [← hL₁eq] at hg_l1 hu_l1
    have hd0_lo : L₀Out j / (rho + 1) ≤ L₀d := by
      rw [show L₀Out j = L₀In (j + 1) from hL₀in.symm]
      exact adaptDivL₀_ge_div_add_one (hpos (j + 1)).1.le (hpos (j + 1)).2.1.le hgj hrho0
    have hd1_lo : L₁Out j / (rho + 1) ≤ L₁d := by
      rw [show L₁Out j = L₁In (j + 1) from hL₁in.symm]
      exact adaptDivL₁_ge_div_add_one (hpos (j + 1)).1.le (hpos (j + 1)).2.1.le hgj hrho0
    have hd0_hi : L₀d ≤ L₀Out j / rho := by
      rw [show L₀Out j = L₀In (j + 1) from hL₀in.symm]
      exact adaptDivL₀_le_div (hpos (j + 1)).1.le (hpos (j + 1)).2.1.le hgj hrho0
    have hd1_hi : L₁d ≤ L₁Out j / rho := by
      rw [show L₁Out j = L₁In (j + 1) from hL₁in.symm]
      exact adaptDivL₁_le_div (hpos (j + 1)).1.le (hpos (j + 1)).2.1.le hgj hrho0
    refine ⟨M₀ + m₀, M₁ + m₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, hnt, Nat.add_sub_cancel, ← hsum, ← hsum']; ring
    · omega
    · calc ((rho - 1) ^ (M₀ + m₀) / (rho + 1) ^ (j + 1 + 1)) * L₀₀
          = (rho - 1) ^ m₀ * ((((rho - 1) ^ M₀ / (rho + 1) ^ (j + 1)) * L₀₀) / (rho + 1)) := by
              rw [pow_add, pow_succ (rho + 1) (j + 1)]; field_simp [hp1.ne']
        _ ≤ (rho - 1) ^ m₀ * (L₀Out j / (rho + 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg_0 hp1.le)
                (pow_nonneg hm1 m₀)
        _ ≤ (rho - 1) ^ m₀ * L₀d := mul_le_mul_of_nonneg_left hd0_lo (pow_nonneg hm1 m₀)
        _ ≤ L₀Out (j + 1) := hg_l0
    · calc ((rho - 1) ^ (M₁ + m₁) / (rho + 1) ^ (j + 1 + 1)) * L₁₀
          = (rho - 1) ^ m₁ * ((((rho - 1) ^ M₁ / (rho + 1) ^ (j + 1)) * L₁₀) / (rho + 1)) := by
              rw [pow_add, pow_succ (rho + 1) (j + 1)]; field_simp [hp1.ne']
        _ ≤ (rho - 1) ^ m₁ * (L₁Out j / (rho + 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg_1 hp1.le)
                (pow_nonneg hm1 m₁)
        _ ≤ (rho - 1) ^ m₁ * L₁d := mul_le_mul_of_nonneg_left hd1_lo (pow_nonneg hm1 m₁)
        _ ≤ L₁Out (j + 1) := hg_l1
    · calc L₀Out (j + 1)
          ≤ rho ^ m₀ * L₀d := hu_l0
        _ ≤ rho ^ m₀ * (L₀Out j / rho) :=
              mul_le_mul_of_nonneg_left hd0_hi (pow_nonneg hrho0.le m₀)
        _ ≤ rho ^ m₀ * (((rho ^ M₀ / rho ^ (j + 1)) * L₀₀) / rho) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_0 hrho0.le)
                (pow_nonneg hrho0.le m₀)
        _ = (rho ^ (M₀ + m₀) / rho ^ (j + 1 + 1)) * L₀₀ := by
              rw [pow_add, pow_succ rho (j + 1)]; field_simp [hrho0.ne']; ring
    · calc L₁Out (j + 1)
          ≤ rho ^ m₁ * L₁d := hu_l1
        _ ≤ rho ^ m₁ * (L₁Out j / rho) :=
              mul_le_mul_of_nonneg_left hd1_hi (pow_nonneg hrho0.le m₁)
        _ ≤ rho ^ m₁ * (((rho ^ M₁ / rho ^ (j + 1)) * L₁₀) / rho) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_1 hrho0.le)
                (pow_nonneg hrho0.le m₁)
        _ = (rho ^ (M₁ + m₁) / rho ^ (j + 1 + 1)) * L₁₀ := by
              rw [pow_add, pow_succ rho (j + 1)]; field_simp [hrho0.ne']; ring

private theorem le_max_LOut_of_quad_exp_bnd {L₀ L₁ : ℝ}
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀)
    (hub : ∀ u v : E, f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ +
      (L₀ + L₁ * ‖gradient f u‖) / 2 * Real.exp (L₁ * ‖u - v‖) * ‖u - v‖ ^ 2) (k : ℕ) :
    L₀Out k ≤ max (rho * L₀)
      (L₀₀ * ((rho + 1) ^ (k + 1) * max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))) ^
        (Real.log rho / Real.log (rho - 1))) ∧
    L₁Out k ≤ max (rho * L₁)
      (L₁₀ * ((rho + 1) ^ (k + 1) * max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))) ^
        (Real.log rho / Real.log (rho - 1))) := by
  have hrho0 := zero_lt_two.trans hrho
  have hrho1 := one_lt_two.trans hrho
  have hm1_gt1 : 1 < rho - 1 := by linarith
  have hm1_pos : 0 < rho - 1 := by linarith
  have hp1_gt1 : 1 < rho + 1 := by linarith
  have hlog_m1_pos : 0 < Real.log (rho - 1) := Real.log_pos hm1_gt1
  have hlog_rho_pos : 0 < Real.log rho := Real.log_pos hrho1
  have hexp_nn : 0 ≤ Real.log rho / Real.log (rho - 1) :=
    div_nonneg hlog_rho_pos.le hlog_m1_pos.le
  set M_cap : ℝ := max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))
  set C : ℝ := (rho + 1) ^ (k + 1) * M_cap
  have hM_ge1 : 1 ≤ M_cap := le_max_left _ _
  have hpow_p1_ge1 : 1 ≤ (rho + 1) ^ (k + 1) := one_le_pow₀ hp1_gt1.le
  have hC_ge1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hpow_p1_ge1 hM_ge1
  have hCrpow_ge1 : 1 ≤ C ^ (Real.log rho / Real.log (rho - 1)) :=
    Real.one_le_rpow hC_ge1 hexp_nn
  have hrho_pow_le_rpow : ∀ M : ℕ, (rho - 1) ^ M ≤ C →
      rho ^ M ≤ C ^ (Real.log rho / Real.log (rho - 1)) := fun M hM ↦ by
    have hpow_pos : 0 < (rho - 1) ^ M := pow_pos hm1_pos M
    have hEq : rho ^ M = ((rho - 1) ^ M) ^ (Real.log rho / Real.log (rho - 1)) := by
      rw [← Real.rpow_natCast rho M, Real.rpow_def_of_pos hrho0,
        Real.rpow_def_of_pos hpow_pos, Real.log_pow]
      congr 1
      field_simp [hlog_m1_pos.ne']
    rw [hEq]
    exact Real.rpow_le_rpow hpow_pos.le hM hexp_nn
  have hn_ge1 : ∀ i : ℕ, 1 ≤ nChecks i := fun i ↦ by
    obtain ⟨t, hnt, _⟩ := htraj.step_spec i; omega
  by_cases hfilt : ((Finset.range (k + 1)).filter (fun i ↦ 1 < nChecks i)).Nonempty
  · set kStar := ((Finset.range (k + 1)).filter (fun i ↦ 1 < nChecks i)).max' hfilt
    have hkStar_mem : kStar ∈ (Finset.range (k + 1)).filter (fun i ↦ 1 < nChecks i) :=
      Finset.max'_mem _ hfilt
    have hkStar_le : kStar ≤ k :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hkStar_mem).1)
    have hkStar_gt : 1 < nChecks kStar := (Finset.mem_filter.1 hkStar_mem).2
    have hmono_kStar : ∀ m : ℕ, kStar ≤ m → m ≤ k →
        L₀Out m ≤ L₀Out kStar ∧ L₁Out m ≤ L₁Out kStar := fun m hm_lo hm_hi ↦ by
      induction m with
      | zero =>
        have hk0 : kStar = 0 := by omega
        rw [hk0]; exact ⟨le_rfl, le_rfl⟩
      | succ j ih =>
        rcases eq_or_lt_of_le hm_lo with heq | hlt
        · rw [heq]; exact ⟨le_rfl, le_rfl⟩
        · have hj_ih := ih (by omega) (by omega)
          have hnot_gt : ¬ 1 < nChecks (j + 1) := fun hgt ↦ by
            have hle_max := Finset.le_max'
              ((Finset.range (k + 1)).filter (fun i ↦ 1 < nChecks i)) (j + 1)
              (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hgt⟩)
            change j + 1 ≤ kStar at hle_max
            omega
          have hn1 : nChecks (j + 1) = 1 := by have := hn_ge1 (j + 1); omega
          obtain ⟨t, hnt, _, _, hL₀eq, hL₁eq, _⟩ := htraj.step_spec (j + 1)
          have ht0 : t = 0 := by omega
          obtain ⟨_, _, _, _, _, _, hL₀in, hL₁in, _⟩ := htraj.step_spec j
          have hpos_j1 := htraj.pos_bounds_in_out hrho1 hL₀₀ hL₁₀ (j + 1)
          have hgk : 0 ≤ ‖gradient f (x (j + 1))‖ := norm_nonneg _
          have h0 : L₀Out (j + 1) ≤ L₀Out j := by
            rw [hL₀eq, ht0, adaptInnerTrace_zero, ← hL₀in]
            exact adaptDivL₀_le hpos_j1.1.le hpos_j1.2.1.le hgk hrho1.le
          have h1 : L₁Out (j + 1) ≤ L₁Out j := by
            rw [hL₁eq, ht0, adaptInnerTrace_zero, ← hL₁in]
            exact adaptDivL₁_le hpos_j1.1.le hpos_j1.2.1.le hgk hrho1.le
          exact ⟨h0.trans hj_ih.1, h1.trans hj_ih.2⟩
    obtain ⟨hk0_le, hk1_le⟩ := hmono_kStar k hkStar_le le_rfl
    obtain ⟨M₀, M₁, _, hbalM, hg0, hg1, hu0, hu1⟩ :=
      prefix_toggle_bounds htraj hrho hL₀₀ hL₁₀ kStar
    obtain ⟨t, hnt, _, hfail, hL₀eq, hL₁eq, _⟩ := htraj.step_spec kStar
    have ht_pos : 1 ≤ t := by omega
    have hpos_in := htraj.pos_bounds_in_out hrho1 hL₀₀ hL₁₀ kStar
    have hgk : 0 ≤ ‖gradient f (x kStar)‖ := norm_nonneg _
    set L₀d := adaptDivL₀ (L₀In kStar) (L₁In kStar) ‖gradient f (x kStar)‖ rho
    set L₁d := adaptDivL₁ (L₀In kStar) (L₁In kStar) ‖gradient f (x kStar)‖ rho
    have hL₀d_pos := adaptDivL₀_pos hpos_in.1 hpos_in.2.1.le hgk hrho0
    have hL₁d_pos := adaptDivL₁_pos hpos_in.1.le hpos_in.2.1 hgk hrho0
    have htr_inv := adaptInnerTrace_inv (togIn kStar) hgk hrho1 hL₀d_pos hL₁d_pos (t - 1)
    have hfail_prev := hfail (t - 1) (by omega)
    have hmem_k := htraj.mem hQ hrho1.le hL₀₀ hL₁₀ kStar
    have hinner_k : ⟪gradient f (x kStar), s kStar - x kStar⟫_ℝ ≤ 0 := by
      rw [inner_sub_right]; linarith [htraj.isLMO kStar (x kStar) hmem_k]
    have hnot_both : ¬ (L₀ ≤ (adaptInnerTrace ‖gradient f (x kStar)‖ rho L₀d L₁d
        (togIn kStar) (t - 1)).1 ∧
        L₁ ≤ (adaptInnerTrace ‖gradient f (x kStar)‖ rho L₀d L₁d (togIn kStar) (t - 1)).2.1) :=
      fun ⟨h0, h1⟩ ↦ hfail_prev (adaptCheckPasses_of_quad_exp_bnd hL₀_nn hL₁_nn h0 h1
        htr_inv.1 htr_inv.2 hinner_k (hub (x kStar)))
    have hstep_le := adaptInnerTrace_step_le (togIn kStar) hgk hrho1.le hL₀d_pos.le hL₁d_pos.le
      (t - 1)
    dsimp only [L₀d, L₁d] at hL₀eq hL₁eq
    rw [show t - 1 + 1 = t by omega, ← hL₀eq, ← hL₁eq] at hstep_le
    have hpow_p1_mono : (rho + 1) ^ (kStar + 1) ≤ (rho + 1) ^ (k + 1) :=
      pow_le_pow_right₀ hp1_gt1.le (by omega)
    have hpow_rho_ge1 : 1 ≤ rho ^ (kStar + 1) := one_le_pow₀ hrho1.le
    rw [not_and_or, not_le, not_le] at hnot_both
    rcases hnot_both with hlt0 | hlt1
    · have hL₀_ub : L₀Out kStar ≤ rho * L₀ :=
        hstep_le.1.trans (mul_le_mul_of_nonneg_left hlt0.le hrho0.le)
      have hM0_le : (rho - 1) ^ M₀ ≤ C := by
        have h1 : (rho - 1) ^ M₀ / (rho + 1) ^ (kStar + 1) ≤ rho * L₀ / L₀₀ :=
          (le_div_iff₀ hL₀₀).2 (hg0.trans hL₀_ub)
        have h2 : (rho - 1) ^ M₀ ≤ (rho + 1) ^ (kStar + 1) * (rho * L₀ / L₀₀) :=
          (div_le_iff₀' (by positivity)).1 h1
        exact h2.trans (mul_le_mul hpow_p1_mono
          ((le_max_left _ _).trans (le_max_right _ _))
          (div_nonneg (mul_nonneg hrho0.le hL₀_nn) hL₀₀.le) (by positivity))
      have hM1_le_M0 : M₁ ≤ M₀ := by
        cases hb : togIn (kStar + 1) <;> simp [hb] at hbalM <;> omega
      have hM1_le : (rho - 1) ^ M₁ ≤ C :=
        (pow_le_pow_right₀ hm1_gt1.le hM1_le_M0).trans hM0_le
      have hL₁_ub : L₁Out kStar ≤ L₁₀ * C ^ (Real.log rho / Real.log (rho - 1)) := by
        have hdiv : rho ^ M₁ / rho ^ (kStar + 1) ≤ rho ^ M₁ :=
          div_le_self (pow_nonneg hrho0.le M₁) hpow_rho_ge1
        calc L₁Out kStar
            ≤ (rho ^ M₁ / rho ^ (kStar + 1)) * L₁₀ := hu1
          _ ≤ rho ^ M₁ * L₁₀ := mul_le_mul_of_nonneg_right hdiv hL₁₀.le
          _ = L₁₀ * rho ^ M₁ := mul_comm _ _
          _ ≤ L₁₀ * C ^ (Real.log rho / Real.log (rho - 1)) :=
                mul_le_mul_of_nonneg_left (hrho_pow_le_rpow M₁ hM1_le) hL₁₀.le
      exact ⟨(hk0_le.trans hL₀_ub).trans (le_max_left _ _),
        (hk1_le.trans hL₁_ub).trans (le_max_right _ _)⟩
    · have hL₁_ub : L₁Out kStar ≤ rho * L₁ :=
        hstep_le.2.trans (mul_le_mul_of_nonneg_left hlt1.le hrho0.le)
      have hM1_le : (rho - 1) ^ M₁ ≤ C := by
        have h1 : (rho - 1) ^ M₁ / (rho + 1) ^ (kStar + 1) ≤ rho * L₁ / L₁₀ :=
          (le_div_iff₀ hL₁₀).2 (hg1.trans hL₁_ub)
        have h2 : (rho - 1) ^ M₁ ≤ (rho + 1) ^ (kStar + 1) * (rho * L₁ / L₁₀) :=
          (div_le_iff₀' (by positivity)).1 h1
        exact h2.trans (mul_le_mul hpow_p1_mono
          ((le_max_right _ _).trans (le_max_right _ _))
          (div_nonneg (mul_nonneg hrho0.le hL₁_nn) hL₁₀.le) (by positivity))
      have hM0_le : M₀ ≤ M₁ + 1 := by
        cases hb : togIn (kStar + 1) <;> simp [hb] at hbalM <;> omega
      have hdiv_le : rho ^ M₀ / rho ^ (kStar + 1) ≤ rho ^ M₁ := by
        have hnum : rho ^ M₀ ≤ rho ^ (M₁ + 1) := pow_le_pow_right₀ hrho1.le hM0_le
        have hden : rho ≤ rho ^ (kStar + 1) := by
          simpa [pow_one] using pow_le_pow_right₀ hrho1.le (Nat.succ_pos kStar)
        calc rho ^ M₀ / rho ^ (kStar + 1)
            ≤ rho ^ (M₁ + 1) / rho := div_le_div₀ (pow_nonneg hrho0.le _) hnum hrho0 hden
          _ = rho ^ M₁ := by rw [pow_succ]; field_simp [hrho0.ne']
      have hL₀_ub : L₀Out kStar ≤ L₀₀ * C ^ (Real.log rho / Real.log (rho - 1)) := by
        calc L₀Out kStar
            ≤ (rho ^ M₀ / rho ^ (kStar + 1)) * L₀₀ := hu0
          _ ≤ rho ^ M₁ * L₀₀ := mul_le_mul_of_nonneg_right hdiv_le hL₀₀.le
          _ = L₀₀ * rho ^ M₁ := mul_comm _ _
          _ ≤ L₀₀ * C ^ (Real.log rho / Real.log (rho - 1)) :=
                mul_le_mul_of_nonneg_left (hrho_pow_le_rpow M₁ hM1_le) hL₀₀.le
      exact ⟨(hk0_le.trans hL₀_ub).trans (le_max_right _ _),
        (hk1_le.trans hL₁_ub).trans (le_max_left _ _)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hfilt
    have hzero : ∀ i ∈ Finset.range (k + 1), nChecks i - 1 = 0 := fun i hi ↦ by
      have hnot : ¬ 1 < nChecks i := fun hgt ↦ by
        have : i ∈ (Finset.range (k + 1)).filter (fun i ↦ 1 < nChecks i) :=
          Finset.mem_filter.2 ⟨hi, hgt⟩
        rw [hfilt] at this
        simp at this
      omega
    obtain ⟨M₀, M₁, hsumM, _, _, _, hu0, hu1⟩ :=
      prefix_toggle_bounds htraj hrho hL₀₀ hL₁₀ k
    rw [Finset.sum_eq_zero hzero] at hsumM
    have hM0 : M₀ = 0 := by omega
    have hM1 : M₁ = 0 := by omega
    have hpow_rho_ge1 : 1 ≤ rho ^ (k + 1) := one_le_pow₀ hrho1.le
    have hL₀_ub : L₀Out k ≤ L₀₀ * C ^ (Real.log rho / Real.log (rho - 1)) := by
      rw [hM0, pow_zero] at hu0
      calc L₀Out k
          ≤ (1 / rho ^ (k + 1)) * L₀₀ := hu0
        _ ≤ 1 * L₀₀ := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hpow_rho_ge1 (by positivity))
              hL₀₀.le
        _ = L₀₀ := one_mul _
        _ ≤ L₀₀ * C ^ (Real.log rho / Real.log (rho - 1)) :=
              le_mul_of_one_le_right hL₀₀.le hCrpow_ge1
    have hL₁_ub : L₁Out k ≤ L₁₀ * C ^ (Real.log rho / Real.log (rho - 1)) := by
      rw [hM1, pow_zero] at hu1
      calc L₁Out k
          ≤ (1 / rho ^ (k + 1)) * L₁₀ := hu1
        _ ≤ 1 * L₁₀ := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hpow_rho_ge1 (by positivity))
              hL₁₀.le
        _ = L₁₀ := one_mul _
        _ ≤ L₁₀ * C ^ (Real.log rho / Real.log (rho - 1)) :=
              le_mul_of_one_le_right hL₁₀.le hCrpow_ge1
    exact ⟨hL₀_ub.trans (le_max_right _ _), hL₁_ub.trans (le_max_right _ _)⟩

/-- Upper bound on `L₀Out k` along an adaptive `(L₀, L₁)`-Frank–Wolfe trajectory on a convex set
`Q` for a locally `(L₀, L₁)`-smooth objective `f`, given `2 < rho`, `0 < L₀₀`, and `0 < L₁₀`. -/
theorem le_max_L₀Out {L₀ L₁ : ℝ}
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (k : ℕ) :
    L₀Out k ≤ max (rho * L₀)
      (L₀₀ * ((rho + 1) ^ (k + 1) * max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))) ^
        (Real.log rho / Real.log (rho - 1))) :=
  (le_max_LOut_of_quad_exp_bnd htraj hQ hf.nonneg_left hf.nonneg_right hrho hL₀₀ hL₁₀
    (hf.apply_le_add_inner_add_exp_mul_norm_sq) k).1

/-- Upper bound on `L₁Out k` along an adaptive `(L₀, L₁)`-Frank–Wolfe trajectory on a convex set
`Q` for a locally `(L₀, L₁)`-smooth objective `f`, given `2 < rho`, `0 < L₀₀`, and `0 < L₁₀`. -/
theorem le_max_L₁Out {L₀ L₁ : ℝ}
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (k : ℕ) :
    L₁Out k ≤ max (rho * L₁)
      (L₁₀ * ((rho + 1) ^ (k + 1) * max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))) ^
        (Real.log rho / Real.log (rho - 1))) :=
  (le_max_LOut_of_quad_exp_bnd htraj hQ hf.nonneg_left hf.nonneg_right hrho hL₀₀ hL₁₀
    (hf.apply_le_add_inner_add_exp_mul_norm_sq) k).2

end IsAdaptL0L1FWTraj

end TrajHelpers

private theorem exists_adapt_inner_break_of_quad_exp_bnd {L₀ L₁ rho L₀d L₁d : ℝ}
    {f : E → ℝ} {x s : E} (tog_init : Bool) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hrho : 2 < rho) (hL₀d : 0 < L₀d) (hL₁d : 0 < L₁d)
    (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0)
    (hub : ∀ y : E, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (L₀ + L₁ * ‖gradient f x‖) / 2 * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ ^ 2) :
    ∃ t : ℕ,
      let trace := adaptInnerTrace ‖gradient f x‖ rho L₀d L₁d tog_init
      adaptCheckPasses f x s (trace t).1 (trace t).2.1 ∧
        ∀ j < t, ¬ adaptCheckPasses f x s (trace j).1 (trace j).2.1 := by
  classical
  have hg := norm_nonneg (gradient f x)
  have hr : 1 < rho - 1 := by linarith
  have hrho1 : 1 < rho := by linarith
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (L₀ / L₀d) hr
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt (L₁ / L₁d) hr
  set m := max m₀ m₁; let tr := adaptInnerTrace ‖gradient f x‖ rho L₀d L₁d tog_init
  have hev := adaptInnerTrace_even_ge tog_init hg hrho hL₀d hL₁d m
  have hinv := adaptInnerTrace_inv tog_init hg hrho1 hL₀d hL₁d (2 * m)
  have hm_L₀ : L₀ ≤ (tr (2 * m)).1 :=
    ((div_le_iff₀ hL₀d).1 ((pow_le_pow_right₀ hr.le (le_max_left m₀ m₁)).trans' hm₀.le)).trans
      hev.1
  have hm_L₁ : L₁ ≤ (tr (2 * m)).2.1 :=
    ((div_le_iff₀ hL₁d).1 ((pow_le_pow_right₀ hr.le (le_max_right m₀ m₁)).trans' hm₁.le)).trans
      hev.2
  have hex : ∃ n : ℕ, adaptCheckPasses f x s (tr n).1 (tr n).2.1 :=
    ⟨2 * m, adaptCheckPasses_of_quad_exp_bnd hL₀_nn hL₁_nn hm_L₀ hm_L₁
      hinv.1 hinv.2 hinner hub⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩

/-- **Inner-loop termination under local `(L₀, L₁)`-smoothness**: for `2 < rho`,
`0 < L₀d`, `0 < L₁d`, and `⟪gradient f x, s - x⟫_ℝ ≤ 0`, the adaptive inner loop terminates at a
unique minimal step `t`. -/
theorem exists_adapt_inner_break_of_isLocalL0L1Smooth {L₀ L₁ rho L₀d L₁d : ℝ}
    {f : E → ℝ} {x s : E} (tog_init : Bool) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hrho : 2 < rho) (hL₀d : 0 < L₀d) (hL₁d : 0 < L₁d)
    (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0) :
    ∃ t : ℕ,
      let trace := adaptInnerTrace ‖gradient f x‖ rho L₀d L₁d tog_init
      adaptCheckPasses f x s (trace t).1 (trace t).2.1 ∧
        ∀ j < t, ¬ adaptCheckPasses f x s (trace j).1 (trace j).2.1 :=
  exists_adapt_inner_break_of_quad_exp_bnd tog_init hf.nonneg_left hf.nonneg_right hrho
    hL₀d hL₁d hinner (hf.apply_le_add_inner_add_exp_mul_norm_sq x)

/-- **Inner-loop termination under `IsL0L1Smooth`**. -/
theorem exists_adapt_inner_break_of_isL0L1Smooth {L₀ L₁ rho L₀d L₁d : ℝ}
    {f : E → ℝ} {x s : E} (tog_init : Bool) (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hrho : 2 < rho) (hL₀d : 0 < L₀d) (hL₁d : 0 < L₁d)
    (hinner : ⟪gradient f x, s - x⟫_ℝ ≤ 0) :
    ∃ t : ℕ,
      let trace := adaptInnerTrace ‖gradient f x‖ rho L₀d L₁d tog_init
      adaptCheckPasses f x s (trace t).1 (trace t).2.1 ∧
        ∀ j < t, ¬ adaptCheckPasses f x s (trace j).1 (trace j).2.1 :=
  exists_adapt_inner_break_of_quad_exp_bnd tog_init hL₀_nn hL₁_nn hrho
    hL₀d hL₁d hinner
    (isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf hL₀_nn hL₁_nn x)

private theorem exists_isAdaptL0L1FWTraj_of_quad_exp_bnd {Q : Set E} {f : E → ℝ}
    {L₀ L₁ rho L₀₀ L₁₀ : ℝ} {x₀ : E}
    (hQ : Convex ℝ Q) (hcomp : IsCompact Q) (hx₀ : x₀ ∈ Q)
    (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀)
    (hub : ∀ x y : E, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (L₀ + L₁ * ‖gradient f x‖) / 2 * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ ^ 2) :
    ∃ (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      x 0 = x₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn := by
  classical
  have hrho0 : 0 < rho := by linarith
  have hrho1' : 1 < rho := by linarith
  let State := {st : E × ℝ × ℝ × Bool // st.1 ∈ Q ∧ 0 < st.2.1 ∧ 0 < st.2.2.1}
  have hlmo_all : ∀ x : E, ∃ s ∈ Q, ∀ z ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, z⟫_ℝ :=
    fun x ↦ exists_isLMO_of_isCompact hcomp ⟨x₀, hx₀⟩ (gradient f x)
  let sChoice : State → E := fun st ↦ Classical.choose (hlmo_all st.1.1)
  have hsM := fun st : State ↦ (Classical.choose_spec (hlmo_all st.1.1)).1
  have hsL := fun st : State ↦ (Classical.choose_spec (hlmo_all st.1.1)).2
  let d₀ := fun st : State ↦ adaptDivL₀ st.1.2.1 st.1.2.2.1 ‖gradient f st.1.1‖ rho
  let d₁ := fun st : State ↦ adaptDivL₁ st.1.2.1 st.1.2.2.1 ‖gradient f st.1.1‖ rho
  have hex_state : ∀ st : State, ∃ t : ℕ,
      let tr := adaptInnerTrace ‖gradient f st.1.1‖ rho (d₀ st) (d₁ st) st.1.2.2.2
      adaptCheckPasses f st.1.1 (sChoice st) (tr t).1 (tr t).2.1 ∧
        ∀ j < t, ¬ adaptCheckPasses f st.1.1 (sChoice st) (tr j).1 (tr j).2.1 := fun st ↦
    exists_adapt_inner_break_of_quad_exp_bnd st.1.2.2.2 hL₀_nn hL₁_nn hrho
      (adaptDivL₀_pos st.2.2.1 st.2.2.2.le (norm_nonneg _) hrho0)
      (adaptDivL₁_pos st.2.2.1.le st.2.2.2 (norm_nonneg _) hrho0)
      (by rw [inner_sub_right]; linarith [hsL st st.1.1 st.2.1]) (hub st.1.1)
  let tChoice : State → ℕ := fun st ↦ Classical.choose (hex_state st)
  let seq : ℕ → State := fun k ↦ Nat.rec
    ⟨(x₀, L₀₀, L₁₀, false), hx₀, hL₀₀, hL₁₀⟩ (fun _ st ↦
      let out := adaptInnerTrace ‖gradient f st.1.1‖ rho (d₀ st) (d₁ st)
        st.1.2.2.2 (tChoice st)
      have hinv := adaptInnerTrace_inv st.1.2.2.2 (norm_nonneg _) hrho1'
        (adaptDivL₀_pos st.2.2.1 st.2.2.2.le (norm_nonneg _) hrho0)
        (adaptDivL₁_pos st.2.2.1.le st.2.2.2 (norm_nonneg _) hrho0)
        (tChoice st)
      ⟨(st.1.1 + adaptStepSize f out.1 out.2.1 st.1.1 (sChoice st) • (sChoice st - st.1.1),
        out.1, out.2.1, out.2.2), hQ.add_smul_sub_mem st.2.1 (hsM st)
        ⟨adaptStepSize_nonneg_of_isLMO hinv.1.le hinv.2.le st.2.1 (hsL st),
         adaptStepSize_le_one _ _ _ _ _⟩, hinv⟩) k
  let stOut := fun k ↦ adaptInnerTrace ‖gradient f (seq k).1.1‖ rho
    (d₀ (seq k)) (d₁ (seq k)) (seq k).1.2.2.2 (tChoice (seq k))
  refine ⟨fun k ↦ (seq k).1.1, fun k ↦ sChoice (seq k), fun k ↦ (seq k).1.2.1,
    fun k ↦ (seq k).1.2.2.1, fun k ↦ (stOut k).1, fun k ↦ (stOut k).2.1,
    fun k ↦ tChoice (seq k) + 1, fun k ↦ (seq k).1.2.2.2, rfl, hx₀, rfl, rfl, rfl, fun k ↦ ?_⟩
  have hsp := Classical.choose_spec (hex_state (seq k))
  exact ⟨hsM (seq k), hsL (seq k), tChoice (seq k), rfl, hsp.1, hsp.2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Existence of an adaptive `(L₀, L₁)`-Frank–Wolfe trajectory** on any compact convex set `Q`
for a locally `(L₀, L₁)`-smooth objective `f`, given `x₀ ∈ Q`, `2 < rho`, `0 < L₀₀`, and
`0 < L₁₀`. -/
theorem exists_isAdaptL0L1FWTraj_of_isCompact {Q : Set E} {f : E → ℝ}
    {L₀ L₁ rho L₀₀ L₁₀ : ℝ} {x₀ : E}
    (hQ : Convex ℝ Q) (hcomp : IsCompact Q) (hx₀ : x₀ ∈ Q)
    (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) :
    ∃ (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      x 0 = x₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn :=
  exists_isAdaptL0L1FWTraj_of_quad_exp_bnd hQ hcomp hx₀ hf.nonneg_left hf.nonneg_right
    hrho hL₀₀ hL₁₀ (hf.apply_le_add_inner_add_exp_mul_norm_sq)

/-- **Existence of an adaptive `(L₀, L₁)`-Frank–Wolfe trajectory** on a compact convex set `Q`
for an `IsL0L1Smooth` objective `f`. -/
theorem exists_isAdaptL0L1FWTraj_of_isL0L1Smooth_isCompact {Q : Set E} {f : E → ℝ}
    {L₀ L₁ rho L₀₀ L₁₀ : ℝ} {x₀ : E}
    (hQ : Convex ℝ Q) (hcomp : IsCompact Q) (hx₀ : x₀ ∈ Q)
    (hf : IsL0L1Smooth L₀ L₁ f) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) :
    ∃ (x s : ℕ → E) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      x 0 = x₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn :=
  exists_isAdaptL0L1FWTraj_of_quad_exp_bnd hQ hcomp hx₀ hL₀_nn hL₁_nn
    hrho hL₀₀ hL₁₀
    (isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf hL₀_nn hL₁_nn)

end TrajectoryInvariants

end Papers.arxiv_2510_16468

end
