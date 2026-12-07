module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, "Revisiting the Geometrically
   Decaying Step Size: Linear Convergence for Smooth or Non-Smooth Functions", arXiv:2508.13569,
   https://arxiv.org/abs/2508.13569. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13569.ConditionNumber
public import Papers.arxiv_2508_13569.Examples
public import Papers.arxiv_2508_13569.MinimizerUniqueness
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometrically Decaying Subgradient Descent Algorithms and Linear Convergence

Generalized subgradient descent with geometrically decaying step sizes under a positive Clarke
condition number (`arXiv:2508.13569v3`, Section 3).

## Main declarations

- `Papers.arxiv_2508_13569.alg1StepSize`, `Papers.arxiv_2508_13569.IsAlg1Seq`:
  step size $\eta_t = r(1 - r^2)^{t/2}\|x_0 - x^*\|/\|g_t\|$ and trajectory relation for
  exact-distance generalized subgradient descent.
- `Papers.arxiv_2508_13569.alg2StepSize`, `Papers.arxiv_2508_13569.IsAlg2Seq`:
  step size $\eta_t = r(1 + (\beta^2 - 2\beta)r^2)^{t/2} R / \|g_t\|$ and trajectory relation for
  estimated-distance generalized subgradient descent.
- `Papers.arxiv_2508_13569.exists_isAlg1Seq`, `Papers.arxiv_2508_13569.exists_isAlg2Seq`:
  trajectory existence for locally Lipschitz functions on Hilbert spaces.
- `Papers.arxiv_2508_13569.mem_sublevelDistSet_of_isAlg1Seq`,
  `Papers.arxiv_2508_13569.mem_sublevelDistSet_of_isAlg2Seq`,
  `Papers.arxiv_2508_13569.mem_sublevelDistSet_of_isAlg1Seq_of_subsingleton`,
  `Papers.arxiv_2508_13569.mem_sublevelDistSet_of_isAlg2Seq_of_subsingleton`:
  invariance of the distance sublevel set $S$ along algorithm trajectories.
- `Papers.arxiv_2508_13569.theorem1_active`,
  `Papers.arxiv_2508_13569.theorem1_break_mem_minimizers`,
  `Papers.arxiv_2508_13569.theorem1_of_unique_minimizer`,
  `Papers.arxiv_2508_13569.theorem1_of_two_le`:
  pre-termination linear convergence, optimality upon stopping, and all-step R-linear convergence
  when $\mathcal{X}^* = \{x^*\}$ or in dimension $n \ge 2$ for exact-distance subgradient descent.
- `Papers.arxiv_2508_13569.theorem2_active`,
  `Papers.arxiv_2508_13569.theorem2_break_mem_minimizers`,
  `Papers.arxiv_2508_13569.theorem2_of_unique_minimizer`,
  `Papers.arxiv_2508_13569.theorem2_of_two_le`,
  `Papers.arxiv_2508_13569.alg2_rate_mem_Ioo`,
  `Papers.arxiv_2508_13569.alg2_rate_lt_one_of_pos`,
  `Papers.arxiv_2508_13569.alg2_rate_antitone_beta`:
  pre-termination linear convergence, optimality upon stopping, all-step R-linear convergence when
  $\mathcal{X}^* = \{x^*\}$ or in dimension $n \ge 2$, and contraction-factor bounds and
  monotonicity for estimated-distance subgradient descent.
- `Papers.arxiv_2508_13569.theorem1_counterexample_nonunique`,
  `Papers.arxiv_2508_13569.theorem2_counterexample_nonunique`:
  counterexamples on $f(x) = \max(0, x)$ showing that when $\mathcal{X}^*$ has multiple minimizers,
  trajectories can terminate at a minimizer $x_1 \neq x^*$.
- `Papers.arxiv_2508_13569.example1Fun_alg1_alg2_convergence`,
  `Papers.arxiv_2508_13569.example4Fun_alg1_alg2_convergence`:
  concrete trajectory instantiations on the nonconvex nonsmooth benchmark `example1Fun` and the
  smooth non-sharp benchmark `example4Fun`.

## Source correspondence

- `revisit.tex` (`arXiv:2508.13569v3`):
  - Section 3, Algorithm 1: `alg1StepSize`, `IsAlg1Seq`,
    `exists_isAlg1Seq`.
  - Section 3, Theorem 1: `theorem1_active`,
    `theorem1_break_mem_minimizers`, `theorem1_of_unique_minimizer`, `theorem1_of_two_le`,
    `theorem1_counterexample_nonunique`.
  - Section 3, Algorithm 2: `alg2StepSize`, `IsAlg2Seq`,
    `exists_isAlg2Seq`.
  - Section 3, Theorem 2 & Remark 3: `theorem2_active`,
    `theorem2_break_mem_minimizers`, `theorem2_of_unique_minimizer`, `theorem2_of_two_le`,
    `alg2_rate_mem_Ioo`, `alg2_rate_lt_one_of_pos`, `alg2_rate_antitone_beta`,
    `theorem2_counterexample_nonunique`, `example1Fun_alg1_alg2_convergence`,
    `example4Fun_alg1_alg2_convergence`.

## Formalization notes

- In `revisit.tex:259-291, 328-366` (`arXiv:2508.13569v3`, Section 3, Theorems 1 and 2), when
  $\mathcal{X}^*$ contains more than one minimizer, an algorithm run may hit
  $0 \in \partial^\circ f(x_T)$ at a minimizer $x_T \neq x^*$ and terminate (`Break`), so
  $\|x_t - x^*\| \le \rho^{t/2} \|x_0 - x^*\|$ holds for all pre-termination steps
  (`theorem1_active`, `theorem2_active`), for all $t \in \mathbb{N}$ when $\mathcal{X}^* = \{x^*\}$
  (`theorem1_of_unique_minimizer`, `theorem2_of_unique_minimizer`), and automatically in dimension
  $n \ge 2$ when $x_0 \notin \mathcal{X}^*$ (`theorem1_of_two_le`, `theorem2_of_two_le`), while
  failing after termination in general (`theorem1_counterexample_nonunique`,
  `theorem2_counterexample_nonunique`).
-/

@[expose] public section

namespace Papers.arxiv_2508_13569

open Filter Set
open scoped Topology RealInnerProductSpace

section StepSizesAndSequences

/-- Step size $\eta_t = r (1 - r^2)^{t/2} \|x_0 - x^*\| / \|g\|$ for the exact-distance
geometrically decaying subgradient descent scheme. -/
noncomputable def alg1StepSize {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (x₀ xStar g : E) (t : ℕ) : ℝ :=
  r * (1 - r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖ / ‖g‖

/-- Definitional unfolding of `alg1StepSize`. -/
theorem alg1StepSize_def {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (x₀ xStar g : E) (t : ℕ) :
    alg1StepSize r x₀ xStar g t =
      r * (1 - r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖ / ‖g‖ := rfl

/-- Evaluation formula for `alg1StepSize`. -/
@[simp] theorem alg1StepSize_apply {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (x₀ xStar g : E) (t : ℕ) :
    alg1StepSize r x₀ xStar g t =
      r * (1 - r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖ / ‖g‖ := rfl

/-- Trajectory relation for exact-distance geometrically decaying subgradient descent: starting from
`x 0 = x₀`, at each step `t`, if `0 ∈ clarkeGradSubdiff f (x t)` then `x (t + 1) = x t`; otherwise
`g t ∈ clarkeGradSubdiff f (x t)` and `x (t + 1) = x t - alg1StepSize r x₀ xStar (g t) t • g t`. -/
def IsAlg1Seq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (r : ℝ) (x₀ xStar : E) (x g : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℕ,
    ((0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) → x (t + 1) = x t) ∧
    ((0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f (x t) →
      g t ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) ∧
        x (t + 1) = x t - alg1StepSize r x₀ xStar (g t) t • g t)

/-- Definitional unfolding of `IsAlg1Seq`. -/
theorem isAlg1Seq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (r : ℝ) (x₀ xStar : E) (x g : ℕ → E) :
    IsAlg1Seq f r x₀ xStar x g =
      (x 0 = x₀ ∧ ∀ t : ℕ,
        ((0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) → x (t + 1) = x t) ∧
        ((0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f (x t) →
          g t ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) ∧
            x (t + 1) = x t - alg1StepSize r x₀ xStar (g t) t • g t)) := rfl

/-- Logical characterization of `IsAlg1Seq`. -/
@[simp, grind =] theorem isAlg1Seq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {r : ℝ} {x₀ xStar : E} {x g : ℕ → E} :
    IsAlg1Seq f r x₀ xStar x g ↔
      x 0 = x₀ ∧ ∀ t : ℕ,
        ((0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) → x (t + 1) = x t) ∧
        ((0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f (x t) →
          g t ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) ∧
            x (t + 1) = x t - alg1StepSize r x₀ xStar (g t) t • g t) := Iff.rfl

/-- Step size $\eta_t = r (1 + (\beta^2 - 2\beta)r^2)^{t/2} R / \|g\|$ for the estimated-distance
geometrically decaying subgradient descent scheme. -/
noncomputable def alg2StepSize {E : Type*} [NormedAddCommGroup E]
    (r β R : ℝ) (g : E) (t : ℕ) : ℝ :=
  r * (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) * R / ‖g‖

/-- Definitional unfolding of `alg2StepSize`. -/
theorem alg2StepSize_def {E : Type*} [NormedAddCommGroup E]
    (r β R : ℝ) (g : E) (t : ℕ) :
    alg2StepSize r β R g t =
      r * (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) * R / ‖g‖ := rfl

/-- Evaluation formula for `alg2StepSize`. -/
@[simp] theorem alg2StepSize_apply {E : Type*} [NormedAddCommGroup E]
    (r β R : ℝ) (g : E) (t : ℕ) :
    alg2StepSize r β R g t =
      r * (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) * R / ‖g‖ := rfl

/-- Trajectory relation for estimated-distance geometrically decaying subgradient descent: starting
from `x 0 = x₀`, at each step `t`, if `0 ∈ clarkeGradSubdiff f (x t)` then `x (t + 1) = x t`;
otherwise `g t ∈ clarkeGradSubdiff f (x t)` and
`x (t + 1) = x t - alg2StepSize r β R (g t) t • g t`. -/
def IsAlg2Seq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (r β R : ℝ) (x₀ : E) (x g : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℕ,
    ((0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) → x (t + 1) = x t) ∧
    ((0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f (x t) →
      g t ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) ∧
        x (t + 1) = x t - alg2StepSize r β R (g t) t • g t)

/-- Definitional unfolding of `IsAlg2Seq`. -/
theorem isAlg2Seq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (r β R : ℝ) (x₀ : E) (x g : ℕ → E) :
    IsAlg2Seq f r β R x₀ x g =
      (x 0 = x₀ ∧ ∀ t : ℕ,
        ((0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) → x (t + 1) = x t) ∧
        ((0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f (x t) →
          g t ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) ∧
            x (t + 1) = x t - alg2StepSize r β R (g t) t • g t)) := rfl

/-- Logical characterization of `IsAlg2Seq`. -/
@[simp, grind =] theorem isAlg2Seq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {r β R : ℝ} {x₀ : E} {x g : ℕ → E} :
    IsAlg2Seq f r β R x₀ x g ↔
      x 0 = x₀ ∧ ∀ t : ℕ,
        ((0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) → x (t + 1) = x t) ∧
        ((0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f (x t) →
          g t ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) ∧
            x (t + 1) = x t - alg2StepSize r β R (g t) t • g t) := Iff.rfl

/-- Strict contraction factor bound `1 + (β ^ 2 - 2 * β) * r ^ 2 < 1` for `β ∈ (0, 1 / 2]` and
`0 < r`. -/
theorem alg2_rate_lt_one_of_pos {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hr0 : 0 < r) :
    1 + (β ^ 2 - 2 * β) * r ^ 2 < 1 := by
  have hneg : β ^ 2 - 2 * β < 0 := by nlinarith
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  nlinarith

/-- For `β ∈ (0, 1 / 2]` and `r ∈ (0, 1]`, the per-step squared-norm contraction factor
`1 + (β ^ 2 - 2 * β) * r ^ 2` lies strictly in `(0, 1)`. -/
theorem alg2_rate_mem_Ioo {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 + (β ^ 2 - 2 * β) * r ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, alg2_rate_lt_one_of_pos hβ0 hβ1 hr0⟩
  have hident : 1 + (β ^ 2 - 2 * β) * r ^ 2 = (1 - r ^ 2) + (1 - β) ^ 2 * r ^ 2 := by ring
  have hr2_le : r ^ 2 ≤ 1 := by nlinarith
  have h1β : 0 < (1 - β) ^ 2 := by nlinarith
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  nlinarith

/-- Monotonicity of Algorithm 2's squared-norm contraction factor in `β` (Remark 3): smaller
`β ∈ (0, 1 / 2]` yields a larger (worse) linear convergence ratio. -/
theorem alg2_rate_antitone_beta {β₁ β₂ r : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hβ₂ : β₂ ≤ 1 / 2) :
    1 + (β₂ ^ 2 - 2 * β₂) * r ^ 2 ≤ 1 + (β₁ ^ 2 - 2 * β₁) * r ^ 2 := by
  have hdiff : (1 + (β₁ ^ 2 - 2 * β₁) * r ^ 2) - (1 + (β₂ ^ 2 - 2 * β₂) * r ^ 2) =
      (β₂ - β₁) * (2 - β₁ - β₂) * r ^ 2 := by ring
  have h1 : 0 ≤ β₂ - β₁ := sub_nonneg.2 hβ₁₂
  have h2 : 0 ≤ 2 - β₁ - β₂ := by linarith
  have h3 : 0 ≤ r ^ 2 := sq_nonneg r
  linarith [mul_nonneg (mul_nonneg h1 h2) h3]

private lemma exists_subdiff_trajectory {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (stepSize : E → ℕ → ℝ) (x₀ : E) :
    ∃ x g : ℕ → E, x 0 = x₀ ∧ ∀ t : ℕ,
      ((0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) → x (t + 1) = x t) ∧
      ((0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f (x t) →
        g t ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) ∧
          x (t + 1) = x t - stepSize (g t) t • g t) := by
  classical
  let pick : E → E := fun z ↦ (hf z).nonempty_clarkeGradSubdiff.some
  have hpick : ∀ z : E, pick z ∈ VariationalAnalysis.clarkeGradSubdiff f z := fun z ↦
    (hf z).nonempty_clarkeGradSubdiff.some_mem
  let x : ℕ → E := Nat.rec x₀ fun t xt ↦
    if (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f xt then xt
    else xt - stepSize (pick xt) t • pick xt
  let g : ℕ → E := fun t ↦ pick (x t)
  refine ⟨x, g, rfl, fun t ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ ⟨hpick (x t), ?_⟩⟩⟩
  · change (if (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) then x t
      else x t - stepSize (pick (x t)) t • pick (x t)) = x t
    exact ite_eq_left_iff.2 fun hnot ↦ absurd h0 hnot
  · change (if (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) then x t
      else x t - stepSize (pick (x t)) t • pick (x t)) =
      x t - stepSize (g t) t • g t
    exact ite_eq_right_iff.2 fun hmem ↦ absurd hmem h0

/-- Existence of a valid trajectory `(x, g)` for exact-distance geometrically decaying subgradient
descent whenever `f` is locally Lipschitz everywhere on a Hilbert space `E`. -/
theorem exists_isAlg1Seq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (r : ℝ) (x₀ xStar : E) :
    ∃ x g : ℕ → E, IsAlg1Seq f r x₀ xStar x g :=
  exists_subdiff_trajectory hf (fun g t ↦ alg1StepSize r x₀ xStar g t) x₀

/-- Existence of a valid trajectory `(x, g)` for estimated-distance geometrically decaying
subgradient descent whenever `f` is locally Lipschitz everywhere on a Hilbert space `E`. -/
theorem exists_isAlg2Seq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (r β R : ℝ) (x₀ : E) :
    ∃ x g : ℕ → E, IsAlg2Seq f r β R x₀ x g :=
  exists_subdiff_trajectory hf (fun g t ↦ alg2StepSize r β R g t) x₀

end StepSizesAndSequences

section StepContractionAndSublevel

private lemma rpow_half_sq_mul {c : ℝ} (hc : 0 < c) (s : ℕ) :
    c * (c ^ ((s : ℝ) / 2)) ^ 2 = (c ^ (((s + 1 : ℕ) : ℝ) / 2)) ^ 2 := by
  rw [← Real.rpow_natCast (c ^ ((s : ℝ) / 2)) 2, ← Real.rpow_mul hc.le]
  rw [← Real.rpow_natCast (c ^ (((s + 1 : ℕ) : ℝ) / 2)) 2, ← Real.rpow_mul hc.le]
  have h1 : (s : ℝ) / 2 * ((2 : ℕ) : ℝ) = (s : ℝ) := by norm_num
  have h2 : ((s + 1 : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, Real.rpow_add hc, Real.rpow_one, mul_comm]

private lemma one_sub_sq_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2) :
    1 / 2 ≤ 1 - r ^ 2 ∧ 1 - r ^ 2 < 1 := by
  have hsq : r ^ 2 ≤ 1 / 2 := by
    have h1 : r ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := sq_le_sq' (by linarith) hr1
    simpa [div_pow] using h1
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  exact ⟨by linarith, by linarith⟩

private lemma alg1_step_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {r : ℝ} {x₀ xStar x_s g_s x_next : E} {s : ℕ}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2)
    (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (hx_sub : x_s ∈ sublevelDistSet f x₀)
    (hact : (0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f x_s)
    (hg : g_s ∈ VariationalAnalysis.clarkeGradSubdiff f x_s)
    (hstep : x_next = x_s - alg1StepSize r x₀ xStar g_s s • g_s)
    (ih : ‖x_s - xStar‖ ≤ (1 - r ^ 2) ^ ((s : ℝ) / 2) * ‖x₀ - xStar‖) :
    ‖x_next - xStar‖ ≤ (1 - r ^ 2) ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖ := by
  have hx_not : x_s ∉ minimizers f := fun hm ↦
    hact ((mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
      hpos hx_sub).1 hm)
  have hx_sd : x_s ∈ sublevelDistSet f x₀ \ minimizers f := ⟨hx_sub, hx_not⟩
  have hg0 : g_s ≠ 0 := fun h0 ↦ hact (h0 ▸ hg)
  have hgnorm : 0 < ‖g_s‖ := norm_pos_iff.2 hg0
  obtain ⟨hc_half, _⟩ := one_sub_sq_bounds hr0 hr1
  set c : ℝ := 1 - r ^ 2
  have hc_pos : 0 < c := by linarith
  set M : ℝ := c ^ ((s : ℝ) / 2) * ‖x₀ - xStar‖
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hc_pos.le _) (norm_nonneg _)
  set η : ℝ := alg1StepSize r x₀ xStar g_s s
  have hη_nn : 0 ≤ η := by simp only [η, alg1StepSize_apply]; positivity
  have hηg : η * ‖g_s‖ = r * M := by
    simp only [η, alg1StepSize_apply, M, c]
    field_simp [hgnorm.ne']
  have hinner : r * (‖g_s‖ * ‖x_s - xStar‖) ≤ ⟪g_s, x_s - xStar⟫ :=
    hpos.mul_norm_le_inner hrmu hxStar hx_sd hg
  have hsq_step : ‖x_next - xStar‖ ^ 2 ≤
      ‖x_s - xStar‖ ^ 2 - 2 * r ^ 2 * M * ‖x_s - xStar‖ + r ^ 2 * M ^ 2 := by
    have hsub : x_next - xStar = (x_s - xStar) - η • g_s := by rw [hstep]; module
    have hcomm : ⟪x_s - xStar, g_s⟫ = ⟪g_s, x_s - xStar⟫ := real_inner_comm _ _
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, hcomm, norm_smul, Real.norm_of_nonneg hη_nn]
    have h1 : 2 * r * (η * ‖g_s‖) * ‖x_s - xStar‖ ≤ 2 * (η * ⟪g_s, x_s - xStar⟫) := by
      calc 2 * r * (η * ‖g_s‖) * ‖x_s - xStar‖
          = 2 * η * (r * (‖g_s‖ * ‖x_s - xStar‖)) := by ring
        _ ≤ 2 * η * ⟪g_s, x_s - xStar⟫ := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 2 * (η * ⟪g_s, x_s - xStar⟫) := by ring
    rw [hηg] at h1
    have h2 : (η * ‖g_s‖) ^ 2 = r ^ 2 * M ^ 2 := by rw [hηg]; ring
    linarith
  have hpoly : ‖x_s - xStar‖ ^ 2 - 2 * r ^ 2 * M * ‖x_s - xStar‖ + r ^ 2 * M ^ 2 ≤ c * M ^ 2 := by
    have hdiff : c * M ^ 2 -
        (‖x_s - xStar‖ ^ 2 - 2 * r ^ 2 * M * ‖x_s - xStar‖ + r ^ 2 * M ^ 2) =
        (M - ‖x_s - xStar‖) * ((1 - 2 * r ^ 2) * M + ‖x_s - xStar‖) := by
      dsimp [c]; ring
    have hf1 : 0 ≤ M - ‖x_s - xStar‖ := sub_nonneg.2 ih
    have hf2 : 0 ≤ (1 - 2 * r ^ 2) * M + ‖x_s - xStar‖ := by
      have h12 : 0 ≤ 1 - 2 * r ^ 2 := by linarith
      exact add_nonneg (mul_nonneg h12 hM_nn) (norm_nonneg _)
    linarith [mul_nonneg hf1 hf2]
  have hsq_target : c * M ^ 2 = (c ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖) ^ 2 := by
    calc c * M ^ 2 = (c * (c ^ ((s : ℝ) / 2)) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by dsimp [M]; ring
      _ = (c ^ (((s + 1 : ℕ) : ℝ) / 2)) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
          rw [rpow_half_sq_mul hc_pos s]
      _ = (c ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖) ^ 2 := by ring
  have hrhs_nn : 0 ≤ c ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖ :=
    mul_nonneg (Real.rpow_nonneg hc_pos.le _) (norm_nonneg _)
  exact le_of_sq_le_sq (hsq_step.trans (hpoly.trans_eq hsq_target)) hrhs_nn

private lemma alg2_step_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {r β R : ℝ} {x₀ xStar x_s g_s x_next : E} {s : ℕ}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hR1 : β * ‖x₀ - xStar‖ ≤ R) (hR2 : R ≤ (1 - β) * ‖x₀ - xStar‖)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (hx_sub : x_s ∈ sublevelDistSet f x₀)
    (hact : (0 : E) ∉ VariationalAnalysis.clarkeGradSubdiff f x_s)
    (hg : g_s ∈ VariationalAnalysis.clarkeGradSubdiff f x_s)
    (hstep : x_next = x_s - alg2StepSize r β R g_s s • g_s)
    (ih : ‖x_s - xStar‖ ≤ (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((s : ℝ) / 2) * ‖x₀ - xStar‖) :
    ‖x_next - xStar‖ ≤
      (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖ := by
  have hx_not : x_s ∉ minimizers f := fun hm ↦
    hact ((mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
      hpos hx_sub).1 hm)
  have hx_sd : x_s ∈ sublevelDistSet f x₀ \ minimizers f := ⟨hx_sub, hx_not⟩
  have hg0 : g_s ≠ 0 := fun h0 ↦ hact (h0 ▸ hg)
  have hgnorm : 0 < ‖g_s‖ := norm_pos_iff.2 hg0
  set c : ℝ := 1 + (β ^ 2 - 2 * β) * r ^ 2
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := alg2_rate_mem_Ioo hβ0 hβ1 hr0 hr1
  have hc_pos : 0 < c := hc_mem.1
  have hM₀_pos : 0 < ‖x₀ - xStar‖ := by
    by_contra hle
    push Not at hle
    have hx₀_eq : x₀ = xStar := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))
    have hxs_le : ‖x_s - xStar‖ ≤ 0 := by simpa [hx₀_eq] using ih
    have hxs_eq : x_s = xStar := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hxs_le (norm_nonneg _)))
    exact hx_not (hxs_eq ▸ hxStar)
  set q : ℝ := R / ‖x₀ - xStar‖
  have hq_ge : β ≤ q := (le_div_iff₀ hM₀_pos).2 hR1
  have hq_le : q ≤ 1 - β := (div_le_iff₀ hM₀_pos).2 hR2
  have hR_eq : R = q * ‖x₀ - xStar‖ := (div_mul_cancel₀ R hM₀_pos.ne').symm
  set M : ℝ := c ^ ((s : ℝ) / 2) * ‖x₀ - xStar‖
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hc_pos.le _) (norm_nonneg _)
  set η : ℝ := alg2StepSize r β R g_s s
  have hR_nn : 0 ≤ R := le_trans (mul_nonneg hβ0.le (norm_nonneg _)) hR1
  have hη_nn : 0 ≤ η := by simp only [η, alg2StepSize_apply]; positivity
  have hηg : η * ‖g_s‖ = r * q * M := by
    simp only [η, alg2StepSize_apply, M, c, hR_eq]
    field_simp [hgnorm.ne']
  have hinner : r * (‖g_s‖ * ‖x_s - xStar‖) ≤ ⟪g_s, x_s - xStar⟫ :=
    hpos.mul_norm_le_inner hrmu hxStar hx_sd hg
  have hsq_step : ‖x_next - xStar‖ ^ 2 ≤
      ‖x_s - xStar‖ ^ 2 - 2 * r ^ 2 * q * M * ‖x_s - xStar‖ + r ^ 2 * q ^ 2 * M ^ 2 := by
    have hsub : x_next - xStar = (x_s - xStar) - η • g_s := by rw [hstep]; module
    have hcomm : ⟪x_s - xStar, g_s⟫ = ⟪g_s, x_s - xStar⟫ := real_inner_comm _ _
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, hcomm, norm_smul, Real.norm_of_nonneg hη_nn]
    have h1 : 2 * r * (η * ‖g_s‖) * ‖x_s - xStar‖ ≤ 2 * (η * ⟪g_s, x_s - xStar⟫) := by
      calc 2 * r * (η * ‖g_s‖) * ‖x_s - xStar‖
          = 2 * η * (r * (‖g_s‖ * ‖x_s - xStar‖)) := by ring
        _ ≤ 2 * η * ⟪g_s, x_s - xStar⟫ := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 2 * (η * ⟪g_s, x_s - xStar⟫) := by ring
    rw [hηg] at h1
    have h2 : (η * ‖g_s‖) ^ 2 = r ^ 2 * q ^ 2 * M ^ 2 := by rw [hηg]; ring
    linarith
  have hpoly : ‖x_s - xStar‖ ^ 2 - 2 * r ^ 2 * q * M * ‖x_s - xStar‖ + r ^ 2 * q ^ 2 * M ^ 2 ≤
      c * M ^ 2 := by
    have hdiff : c * M ^ 2 -
        (‖x_s - xStar‖ ^ 2 - 2 * r ^ 2 * q * M * ‖x_s - xStar‖ + r ^ 2 * q ^ 2 * M ^ 2) =
        (M - ‖x_s - xStar‖) * ((1 + (β ^ 2 - 2 * β - q ^ 2) * r ^ 2) * M + ‖x_s - xStar‖) +
          (q - β) * (2 - β - q) * r ^ 2 * M * ‖x_s - xStar‖ := by
      dsimp [c]; ring
    have hf1 : 0 ≤ M - ‖x_s - xStar‖ := sub_nonneg.2 ih
    have hcoef1 : 0 ≤ 1 + (β ^ 2 - 2 * β - q ^ 2) * r ^ 2 := by
      have hid : 1 + (β ^ 2 - 2 * β - q ^ 2) * r ^ 2 =
          (1 - r ^ 2) + (1 - β - q) * (1 - β + q) * r ^ 2 := by ring
      have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
      have h1bq : 0 ≤ 1 - β - q := by linarith
      have h1bq2 : 0 ≤ 1 - β + q := by linarith
      rw [hid]
      positivity
    have hf2 : 0 ≤ (1 + (β ^ 2 - 2 * β - q ^ 2) * r ^ 2) * M + ‖x_s - xStar‖ :=
      add_nonneg (mul_nonneg hcoef1 hM_nn) (norm_nonneg _)
    have hterm2 : 0 ≤ (q - β) * (2 - β - q) * r ^ 2 * M * ‖x_s - xStar‖ := by
      have hqb : 0 ≤ q - β := by linarith
      have h2bq : 0 ≤ 2 - β - q := by linarith
      have hnorm : 0 ≤ ‖x_s - xStar‖ := norm_nonneg _
      positivity
    linarith [add_nonneg (mul_nonneg hf1 hf2) hterm2]
  have hsq_target : c * M ^ 2 = (c ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖) ^ 2 := by
    calc c * M ^ 2 = (c * (c ^ ((s : ℝ) / 2)) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by dsimp [M]; ring
      _ = (c ^ (((s + 1 : ℕ) : ℝ) / 2)) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
          rw [rpow_half_sq_mul hc_pos s]
      _ = (c ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖) ^ 2 := by ring
  have hrhs_nn : 0 ≤ c ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖ :=
    mul_nonneg (Real.rpow_nonneg hc_pos.le _) (norm_nonneg _)
  exact le_of_sq_le_sq (hsq_step.trans (hpoly.trans_eq hsq_target)) hrhs_nn

private lemma seq_eq_of_zero_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x : ℕ → E}
    (hstep : ∀ t : ℕ, (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t) → x (t + 1) = x t)
    {t : ℕ} (ht : (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x t)) :
    ∀ s ≥ t, x s = x t := by
  intro s hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact (hstep (t + k) (ih ▸ ht)).trans ih

/-- Sublevel-set invariance in any real inner product space when `minimizers f` has at most one
element for exact-distance subgradient descent. -/
theorem mem_sublevelDistSet_of_isAlg1Seq_of_subsingleton {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {r : ℝ} {x₀ xStar : E} {x g : ℕ → E}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hsub : (minimizers f).Subsingleton)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2)
    (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg1Seq f r x₀ xStar x g) :
    ∀ t : ℕ, x t ∈ sublevelDistSet f x₀ := by
  have hmin_eq : minimizers f = {xStar} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hxStar, fun y hy ↦ hsub hy hxStar⟩
  obtain ⟨hc_half, hc_lt1⟩ := one_sub_sq_bounds hr0 hr1
  have hc_pos : 0 < 1 - r ^ 2 := by linarith
  have hboth : ∀ t : ℕ, x t ∈ sublevelDistSet f x₀ ∧
      ‖x t - xStar‖ ≤ (1 - r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖ := by
    intro t
    induction t with
    | zero =>
      simp only [halg.1, self_mem_sublevelDistSet, CharP.cast_eq_zero, zero_div, Real.rpow_zero,
        one_mul, le_rfl, and_self]
    | succ s ih =>
      by_cases h0 : (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x s)
      · have hxs1 : x (s + 1) = x s := (halg.2 s).1 h0
        have hxs_min : x s ∈ minimizers f :=
          (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
            hpos ih.1).2 h0
        have hxs_eq : x s = xStar := hsub hxs_min hxStar
        refine ⟨hxs1 ▸ ih.1, ?_⟩
        rw [hxs1, hxs_eq, sub_self, norm_zero]
        exact mul_nonneg (Real.rpow_nonneg hc_pos.le _) (norm_nonneg _)
      · obtain ⟨hg_mem, hstep⟩ := (halg.2 s).2 h0
        have hnorm : ‖x (s + 1) - xStar‖ ≤
            (1 - r ^ 2) ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖ :=
          alg1_step_norm_le hpos hxStar hr0 hr1 hrmu ih.1 h0 hg_mem hstep ih.2
        refine ⟨?_, hnorm⟩
        rw [mem_sublevelDistSet_iff, hmin_eq, Metric.infDist_singleton, Metric.infDist_singleton,
          dist_eq_norm, dist_eq_norm]
        have hpow_le : (1 - r ^ 2) ^ (((s + 1 : ℕ) : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one hc_pos.le hc_lt1.le (by positivity)
        calc ‖x (s + 1) - xStar‖
            ≤ (1 - r ^ 2) ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖ := hnorm
          _ ≤ 1 * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
          _ = ‖x₀ - xStar‖ := one_mul _
  exact fun t ↦ (hboth t).1

/-- Sublevel-set invariance in any Hilbert space when `minimizers f` has at most one element
for estimated-distance subgradient descent. -/
theorem mem_sublevelDistSet_of_isAlg2Seq_of_subsingleton {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {r β R : ℝ} {x₀ xStar : E} {x g : ℕ → E}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hsub : (minimizers f).Subsingleton)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hR1 : β * ‖x₀ - xStar‖ ≤ R) (hR2 : R ≤ (1 - β) * ‖x₀ - xStar‖)
    (hr0 : 0 < r) (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg2Seq f r β R x₀ x g) :
    ∀ t : ℕ, x t ∈ sublevelDistSet f x₀ := by
  by_cases hx₀ : x₀ ∈ minimizers f
  · have h0 : (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x 0) := by
      rw [halg.1]
      exact (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
        hpos (self_mem_sublevelDistSet f x₀)).1 hx₀
    intro t
    rw [seq_eq_of_zero_mem (fun s ↦ (halg.2 s).1) h0 t (Nat.zero_le t), halg.1]
    exact self_mem_sublevelDistSet f x₀
  · have hr1 : r ≤ 1 := by
      have h1 := clarkeConditionNumber_le_one_of_notMem hpos hx₀
      exact EReal.coe_le_coe_iff.1 (hrmu.trans h1)
    have hmin_eq : minimizers f = {xStar} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hxStar, fun y hy ↦ hsub hy hxStar⟩
    have hc_mem := alg2_rate_mem_Ioo hβ0 hβ1 hr0 hr1
    have hboth : ∀ t : ℕ, x t ∈ sublevelDistSet f x₀ ∧
        ‖x t - xStar‖ ≤ (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖ := by
      intro t
      induction t with
      | zero =>
        simp only [halg.1, self_mem_sublevelDistSet, CharP.cast_eq_zero, zero_div, Real.rpow_zero,
          one_mul, le_rfl, and_self]
      | succ s ih =>
        by_cases h0 : (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x s)
        · have hxs1 : x (s + 1) = x s := (halg.2 s).1 h0
          have hxs_min : x s ∈ minimizers f :=
            (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
              hpos ih.1).2 h0
          have hxs_eq : x s = xStar := hsub hxs_min hxStar
          refine ⟨hxs1 ▸ ih.1, ?_⟩
          rw [hxs1, hxs_eq, sub_self, norm_zero]
          exact mul_nonneg (Real.rpow_nonneg hc_mem.1.le _) (norm_nonneg _)
        · obtain ⟨hg_mem, hstep⟩ := (halg.2 s).2 h0
          have hnorm : ‖x (s + 1) - xStar‖ ≤
              (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖ :=
            alg2_step_norm_le hpos hxStar hβ0 hβ1 hR1 hR2 hr0 hr1 hrmu ih.1 h0 hg_mem hstep ih.2
          refine ⟨?_, hnorm⟩
          rw [mem_sublevelDistSet_iff, hmin_eq, Metric.infDist_singleton, Metric.infDist_singleton,
            dist_eq_norm, dist_eq_norm]
          have hpow_le : (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ (((s + 1 : ℕ) : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one hc_mem.1.le hc_mem.2.le (by positivity)
          calc ‖x (s + 1) - xStar‖
              ≤ (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ (((s + 1 : ℕ) : ℝ) / 2) * ‖x₀ - xStar‖ := hnorm
            _ ≤ 1 * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
            _ = ‖x₀ - xStar‖ := one_mul _
    exact fun t ↦ (hboth t).1

private def finOneIsometry : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ where
  toFun x := x 0
  invFun y := WithLp.toLp 2 (fun _ : Fin 1 ↦ y)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.2 fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs]
    exact (Real.sqrt_sq_eq_abs _).symm

private lemma finOneIsometry_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    finOneIsometry.symm (finOneIsometry x) = x :=
  finOneIsometry.left_inv x

private lemma infDist_finOne_image (S : Set ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Metric.infDist x (finOneIsometry.symm '' S) = Metric.infDist (x 0) S := by
  have heq : finOneIsometry.symm '' S = finOneIsometry ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      exact ⟨finOneIsometry z, hz, finOneIsometry.left_inv z⟩
  rw [heq]
  rcases Set.eq_empty_or_nonempty S with rfl | hne
  · simp
  · refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hne).2 fun y hy ↦ ?_
      have hmem : finOneIsometry.symm y ∈ finOneIsometry ⁻¹' S := by simpa using hy
      calc Metric.infDist x (finOneIsometry ⁻¹' S)
          ≤ dist x (finOneIsometry.symm y) := Metric.infDist_le_dist_of_mem hmem
        _ = dist (finOneIsometry x) (finOneIsometry (finOneIsometry.symm y)) :=
            (finOneIsometry.dist_eq x _).symm
        _ = dist (x 0) y := by simp [finOneIsometry]
    · have hne' : (finOneIsometry ⁻¹' S).Nonempty :=
        let ⟨y, hy⟩ := hne; ⟨finOneIsometry.symm y, by simpa using hy⟩
      refine (Metric.le_infDist hne').2 fun z hz ↦ ?_
      calc Metric.infDist (x 0) S
          ≤ dist (x 0) (finOneIsometry z) := Metric.infDist_le_dist_of_mem hz
        _ = dist (finOneIsometry x) (finOneIsometry z) := rfl
        _ = dist x z := finOneIsometry.dist_eq x z

private lemma infDist_real_of_upper_bound {K : Set ℝ} {m y : ℝ}
    (hm : m ∈ K) (hub : ∀ z ∈ K, z ≤ m) (hmy : m ≤ y) :
    Metric.infDist y K = y - m := by
  refine le_antisymm ?_ ?_
  · calc Metric.infDist y K ≤ dist y m := Metric.infDist_le_dist_of_mem hm
      _ = y - m := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hmy)]
  · refine (Metric.le_infDist ⟨m, hm⟩).2 fun z hz ↦ ?_
    have hzm : z ≤ m := hub z hz
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

private lemma infDist_real_of_lower_bound {K : Set ℝ} {m y : ℝ}
    (hm : m ∈ K) (hlb : ∀ z ∈ K, m ≤ z) (hym : y ≤ m) :
    Metric.infDist y K = m - y := by
  refine le_antisymm ?_ ?_
  · calc Metric.infDist y K ≤ dist y m := Metric.infDist_le_dist_of_mem hm
      _ = m - y := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hym)] ; ring
  · refine (Metric.le_infDist ⟨m, hm⟩).2 fun z hz ↦ ?_
    have hmz : m ≤ z := hlb z hz
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith

private lemma mem_sublevelDistSet_finOne_of_step_bound
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin 1)}
    {x : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hx₀_not : x₀ ∉ minimizers f) (hx0 : x 0 = x₀)
    (hstep : ∀ s : ℕ, x s ∈ sublevelDistSet f x₀ →
      ‖x (s + 1) - x s‖ ≤ ‖x₀ - xStar‖ ∧
      ((0 : EuclideanSpace ℝ (Fin 1)) ∈ VariationalAnalysis.clarkeGradSubdiff f (x s) →
        x (s + 1) = x s) ∧
      ((0 : EuclideanSpace ℝ (Fin 1)) ∉ VariationalAnalysis.clarkeGradSubdiff f (x s) →
        ∃ g_s ∈ VariationalAnalysis.clarkeGradSubdiff f (x s),
          ∃ η_s : ℝ, 0 ≤ η_s ∧ x (s + 1) = x s - η_s • g_s)) :
    ∀ t : ℕ, x t ∈ sublevelDistSet f x₀ := by
  let K : Set ℝ := finOneIsometry '' minimizers f
  have hmin_img : minimizers f = finOneIsometry.symm '' K := by
    ext z
    simp [K]
  have hK_closed : IsClosed K := by
    have hcl : IsClosed (minimizers f) :=
      isClosed_minimizers_of_locallyLipschitzOn hpos.locallyLipschitzOn
    have hpre : K = finOneIsometry.symm ⁻¹' minimizers f := by
      ext y
      simp only [K, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, hy⟩ ↦ by rw [← hy, finOneIsometry_symm_apply]; exact hz,
        fun hy ↦ ⟨finOneIsometry.symm y, hy, rfl⟩⟩
    rw [hpre]
    exact hcl.preimage finOneIsometry.symm.continuous
  have hK_conv : Convex ℝ K := by
    have hconv : Convex ℝ (minimizers f) :=
      convex_minimizers_of_hasPositiveConditionNumber hpos hx₀_not
    let L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ z 0
        map_add' := fun a b ↦ rfl
        map_smul' := fun c a ↦ rfl }
    exact hconv.linear_image L
  set y₀ : ℝ := x₀ 0
  set yStar : ℝ := xStar 0
  have hy₀_not : y₀ ∉ K := by
    rintro ⟨z, hz, hz0⟩
    have hzx : z = x₀ := by ext i; fin_cases i; exact hz0
    exact hx₀_not (hzx ▸ hz)
  have hyStar_mem : yStar ∈ K := ⟨xStar, hxStar, rfl⟩
  have hmem_sub_iff : ∀ z : EuclideanSpace ℝ (Fin 1),
      z ∈ sublevelDistSet f x₀ ↔ Metric.infDist (z 0) K ≤ Metric.infDist y₀ K := by
    intro z
    rw [mem_sublevelDistSet_iff, hmin_img, infDist_finOne_image, infDist_finOne_image]
  have hnorm_fin1 : ∀ u v : EuclideanSpace ℝ (Fin 1), ‖u - v‖ = |u 0 - v 0| := fun u v ↦ by
    rw [← dist_eq_norm, ← finOneIsometry.dist_eq u v, Real.dist_eq]
    rfl
  have hinner_fin1 : ∀ u v : EuclideanSpace ℝ (Fin 1), ⟪u, v⟫ = u 0 * v 0 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [RCLike.inner_apply, mul_comm]
  have hdich : (∀ y ∈ K, y < y₀) ∨ (∀ y ∈ K, y₀ < y) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨y₁, hy₁, hy₁_ge⟩, ⟨y₂, hy₂, hy₂_le⟩⟩ := hnot
    have hy₂_lt : y₂ < y₀ := lt_of_le_of_ne hy₂_le fun hEq ↦ hy₀_not (hEq ▸ hy₂)
    have hy₀_lt : y₀ < y₁ := lt_of_le_of_ne hy₁_ge fun hEq ↦ hy₀_not (hEq.symm ▸ hy₁)
    exact hy₀_not (hK_conv.ordConnected.out hy₂ hy₁ ⟨hy₂_lt.le, hy₀_lt.le⟩)
  have hcoord_bounds : ∀ (x_s g_s : EuclideanSpace ℝ (Fin 1)) (η_s : ℝ),
      x_s ∈ sublevelDistSet f x₀ → x_s ∉ minimizers f →
      g_s ∈ VariationalAnalysis.clarkeGradSubdiff f x_s → 0 ≤ η_s →
      η_s * |g_s 0| ≤ |y₀ - yStar| →
      (yStar < x_s 0 →
        x_s 0 - |y₀ - yStar| ≤ x_s 0 - η_s * g_s 0 ∧ x_s 0 - η_s * g_s 0 ≤ x_s 0) ∧
      (x_s 0 < yStar →
        x_s 0 ≤ x_s 0 - η_s * g_s 0 ∧ x_s 0 - η_s * g_s 0 ≤ x_s 0 + |y₀ - yStar|) := by
    intro x_s g_s η_s hxs_sub hxs_not hg_mem hη_nn hbd
    have hpos_inner : 0 < g_s 0 * (x_s 0 - yStar) := by
      have h := hpos.inner_pos hxStar ⟨hxs_sub, hxs_not⟩ hg_mem
      rwa [hinner_fin1] at h
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · have hg_pos : 0 < g_s 0 := pos_of_mul_pos_left hpos_inner (sub_pos.2 hgt).le
      have hηg_nn : 0 ≤ η_s * g_s 0 := mul_nonneg hη_nn hg_pos.le
      have hηg_le : η_s * g_s 0 ≤ |y₀ - yStar| := by
        rwa [abs_of_pos hg_pos] at hbd
      exact ⟨by linarith, by linarith⟩
    · have hg_neg : g_s 0 < 0 := neg_of_mul_pos_left hpos_inner (sub_neg.2 hlt).le
      have hηg_nn : 0 ≤ -(η_s * g_s 0) := by nlinarith
      have hηg_le : -(η_s * g_s 0) ≤ |y₀ - yStar| := by
        rw [abs_of_neg hg_neg] at hbd
        linarith
      exact ⟨by linarith, by linarith⟩
  rcases hdich with hleft | hright
  · set m : ℝ := sSup K
    have hm_mem : m ∈ K := hK_closed.csSup_mem ⟨yStar, hyStar_mem⟩ ⟨y₀, fun y hy ↦ (hleft y hy).le⟩
    have hm_ub : ∀ y ∈ K, y ≤ m := fun y hy ↦ le_csSup ⟨y₀, fun z hz ↦ (hleft z hz).le⟩ hy
    have hm_lt : m < y₀ := hleft m hm_mem
    have hyStar_le : yStar ≤ m := hm_ub yStar hyStar_mem
    set R₀ : ℝ := y₀ - m
    have hR₀_pos : 0 < R₀ := sub_pos.2 hm_lt
    have hinf_y₀ : Metric.infDist y₀ K = R₀ := infDist_real_of_upper_bound hm_mem hm_ub hm_lt.le
    have hIcc_sub : ∀ y ∈ Set.Icc (yStar - R₀) y₀, Metric.infDist y K ≤ R₀ := by
      intro y hy
      rcases le_total y yStar with hy1 | hy1
      · calc Metric.infDist y K ≤ dist y yStar := Metric.infDist_le_dist_of_mem hyStar_mem
          _ = yStar - y := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hy1)]; ring
          _ ≤ R₀ := by linarith [hy.1]
      · rcases le_total y m with hy2 | hy2
        · rw [Metric.infDist_zero_of_mem (hK_conv.ordConnected.out hyStar_mem hm_mem ⟨hy1, hy2⟩)]
          exact hR₀_pos.le
        · rw [infDist_real_of_upper_bound hm_mem hm_ub hy2]
          linarith [hy.2]
    have hinv : ∀ t : ℕ, x t 0 ∈ Set.Icc (yStar - R₀) y₀ := by
      intro t
      induction t with
      | zero => rw [hx0]; exact ⟨by linarith, le_rfl⟩
      | succ s ih =>
        have hxs_sub : x s ∈ sublevelDistSet f x₀ :=
          (hmem_sub_iff (x s)).2 (hinf_y₀ ▸ hIcc_sub (x s 0) ih)
        obtain ⟨hbd, hstop, hgo⟩ := hstep s hxs_sub
        by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ VariationalAnalysis.clarkeGradSubdiff f (x s)
        · rw [hstop h0]; exact ih
        · obtain ⟨g_s, hg_mem, η_s, hη_nn, hstep_eq⟩ := hgo h0
          have hxs_not : x s ∉ minimizers f := fun hm ↦
            h0 ((mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
              hpos hxs_sub).1 hm)
          have hxs_notK : x s 0 ∉ K := fun hmem ↦
            hxs_not (hmin_img ▸ ⟨x s 0, hmem, finOneIsometry.left_inv (x s)⟩)
          have hstep_coord : x (s + 1) 0 = x s 0 - η_s * g_s 0 := by rw [hstep_eq]; rfl
          have hbd_coord : η_s * |g_s 0| ≤ |y₀ - yStar| := by
            rw [hnorm_fin1 (x (s + 1)) (x s), hnorm_fin1 x₀ xStar] at hbd
            have heq : x (s + 1) 0 - x s 0 = -(η_s * g_s 0) := by rw [hstep_coord]; ring
            rwa [heq, abs_neg, abs_mul, abs_of_nonneg hη_nn] at hbd
          obtain ⟨hgt, hlt⟩ := hcoord_bounds (x s) g_s η_s hxs_sub hxs_not hg_mem hη_nn hbd_coord
          have habs_eq : |y₀ - yStar| = y₀ - yStar := abs_of_nonneg (by linarith)
          rw [habs_eq] at hgt hlt
          have hcases : m < x s 0 ∨ x s 0 < yStar := by
            by_contra hnot; push Not at hnot
            exact hxs_notK (hK_conv.ordConnected.out hyStar_mem hm_mem ⟨hnot.2, hnot.1⟩)
          rw [hstep_coord]
          rcases hcases with hm_s | hs_star
          · obtain ⟨hl, hr⟩ := hgt (by linarith)
            exact ⟨by linarith, by linarith [ih.2]⟩
          · obtain ⟨hl, hr⟩ := hlt hs_star
            exact ⟨by linarith [ih.1], by linarith⟩
    exact fun t ↦ (hmem_sub_iff (x t)).2 (hinf_y₀ ▸ hIcc_sub (x t 0) (hinv t))
  · set m : ℝ := sInf K
    have hm_mem : m ∈ K := hK_closed.csInf_mem ⟨yStar, hyStar_mem⟩ ⟨y₀, fun y hy ↦ (hright y hy).le⟩
    have hm_lb : ∀ y ∈ K, m ≤ y := fun y hy ↦ csInf_le ⟨y₀, fun z hz ↦ (hright z hz).le⟩ hy
    have hm_gt : y₀ < m := hright m hm_mem
    have hyStar_ge : m ≤ yStar := hm_lb yStar hyStar_mem
    set R₀ : ℝ := m - y₀
    have hR₀_pos : 0 < R₀ := sub_pos.2 hm_gt
    have hinf_y₀ : Metric.infDist y₀ K = R₀ := infDist_real_of_lower_bound hm_mem hm_lb hm_gt.le
    have hIcc_sub : ∀ y ∈ Set.Icc y₀ (yStar + R₀), Metric.infDist y K ≤ R₀ := by
      intro y hy
      rcases le_total y m with hy1 | hy1
      · rw [infDist_real_of_lower_bound hm_mem hm_lb hy1]; linarith [hy.1]
      · rcases le_total y yStar with hy2 | hy2
        · rw [Metric.infDist_zero_of_mem (hK_conv.ordConnected.out hm_mem hyStar_mem ⟨hy1, hy2⟩)]
          exact hR₀_pos.le
        · calc Metric.infDist y K ≤ dist y yStar := Metric.infDist_le_dist_of_mem hyStar_mem
            _ = y - yStar := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy2)]
            _ ≤ R₀ := by linarith [hy.2]
    have hinv : ∀ t : ℕ, x t 0 ∈ Set.Icc y₀ (yStar + R₀) := by
      intro t
      induction t with
      | zero => rw [hx0]; exact ⟨le_rfl, by linarith⟩
      | succ s ih =>
        have hxs_sub : x s ∈ sublevelDistSet f x₀ :=
          (hmem_sub_iff (x s)).2 (hinf_y₀ ▸ hIcc_sub (x s 0) ih)
        obtain ⟨hbd, hstop, hgo⟩ := hstep s hxs_sub
        by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ VariationalAnalysis.clarkeGradSubdiff f (x s)
        · rw [hstop h0]; exact ih
        · obtain ⟨g_s, hg_mem, η_s, hη_nn, hstep_eq⟩ := hgo h0
          have hxs_not : x s ∉ minimizers f := fun hm ↦
            h0 ((mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
              hpos hxs_sub).1 hm)
          have hxs_notK : x s 0 ∉ K := fun hmem ↦
            hxs_not (hmin_img ▸ ⟨x s 0, hmem, finOneIsometry.left_inv (x s)⟩)
          have hstep_coord : x (s + 1) 0 = x s 0 - η_s * g_s 0 := by rw [hstep_eq]; rfl
          have hbd_coord : η_s * |g_s 0| ≤ |y₀ - yStar| := by
            rw [hnorm_fin1 (x (s + 1)) (x s), hnorm_fin1 x₀ xStar] at hbd
            have heq : x (s + 1) 0 - x s 0 = -(η_s * g_s 0) := by rw [hstep_coord]; ring
            rwa [heq, abs_neg, abs_mul, abs_of_nonneg hη_nn] at hbd
          obtain ⟨hgt, hlt⟩ := hcoord_bounds (x s) g_s η_s hxs_sub hxs_not hg_mem hη_nn hbd_coord
          have habs_eq : |y₀ - yStar| = yStar - y₀ := by rw [abs_of_nonpos (by linarith)]; ring
          rw [habs_eq] at hgt hlt
          have hcases : x s 0 < m ∨ yStar < x s 0 := by
            by_contra hnot; push Not at hnot
            exact hxs_notK (hK_conv.ordConnected.out hm_mem hyStar_mem ⟨hnot.1, hnot.2⟩)
          rw [hstep_coord]
          rcases hcases with hm_s | hs_star
          · obtain ⟨hl, hr⟩ := hlt (by linarith)
            exact ⟨by linarith [ih.1], by linarith⟩
          · obtain ⟨hl, hr⟩ := hgt hs_star
            exact ⟨by linarith, by linarith [ih.2]⟩
    exact fun t ↦ (hmem_sub_iff (x t)).2 (hinf_y₀ ▸ hIcc_sub (x t 0) (hinv t))

/-- Sublevel-set invariance on `EuclideanSpace ℝ (Fin n)` for exact-distance geometrically decaying
subgradient descent. -/
theorem mem_sublevelDistSet_of_isAlg1Seq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2)
    (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg1Seq f r x₀ xStar x g) :
    ∀ t : ℕ, x t ∈ sublevelDistSet f x₀ := by
  rcases n with _ | _ | n
  · exact mem_sublevelDistSet_of_isAlg1Seq_of_subsingleton hpos hxStar
      Set.subsingleton_of_subsingleton hr0 hr1 hrmu halg
  · by_cases hx₀ : x₀ ∈ minimizers f
    · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ VariationalAnalysis.clarkeGradSubdiff f (x 0) := by
        rw [halg.1]
        exact (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
          hpos (self_mem_sublevelDistSet f x₀)).1 hx₀
      intro t
      rw [seq_eq_of_zero_mem (fun s ↦ (halg.2 s).1) h0 t (Nat.zero_le t), halg.1]
      exact self_mem_sublevelDistSet f x₀
    · refine mem_sublevelDistSet_finOne_of_step_bound hpos hxStar hx₀ halg.1 fun s hxs_sub ↦ ?_
      refine ⟨?_, (halg.2 s).1, fun h0 ↦ ?_⟩
      · by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ VariationalAnalysis.clarkeGradSubdiff f (x s)
        · rw [(halg.2 s).1 h0, sub_self, norm_zero]
          exact norm_nonneg _
        · obtain ⟨hg_mem, hstep_eq⟩ := (halg.2 s).2 h0
          have hxs_not : x s ∉ minimizers f := fun hm ↦
            h0 ((mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
              hpos hxs_sub).1 hm)
          have hg0 : g s ≠ 0 :=
            fun hzero ↦ hpos.zero_notMem (x s) ⟨hxs_sub, hxs_not⟩ (hzero ▸ hg_mem)
          have hgnorm : 0 < ‖g s‖ := norm_pos_iff.2 hg0
          obtain ⟨hc_half, hc_lt1⟩ := one_sub_sq_bounds hr0 hr1
          have hc_pos : 0 < 1 - r ^ 2 := by linarith
          have hr_lt1 : r < 1 := by
            have h12 : (1 / Real.sqrt 2 : ℝ) < 1 := by
              rw [div_lt_one (Real.sqrt_pos.2 zero_lt_two)]
              exact Real.lt_sqrt_of_sq_lt (by norm_num)
            exact hr1.trans_lt h12
          rw [hstep_eq, sub_sub_cancel_left, norm_neg, norm_smul, alg1StepSize_apply]
          have hη_nn : 0 ≤ r * (1 - r ^ 2) ^ ((s : ℝ) / 2) * ‖x₀ - xStar‖ / ‖g s‖ := by positivity
          rw [Real.norm_of_nonneg hη_nn, div_mul_cancel₀ _ hgnorm.ne']
          have hpow_le : (1 - r ^ 2) ^ ((s : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one hc_pos.le hc_lt1.le (by positivity)
          calc r * (1 - r ^ 2) ^ ((s : ℝ) / 2) * ‖x₀ - xStar‖
              ≤ 1 * 1 * ‖x₀ - xStar‖ := by gcongr
            _ = ‖x₀ - xStar‖ := by ring
      · obtain ⟨hg_mem, hstep_eq⟩ := (halg.2 s).2 h0
        have hc_pos : 0 < 1 - r ^ 2 := by linarith [(one_sub_sq_bounds hr0 hr1).1]
        have hpow_nn : 0 ≤ (1 - r ^ 2) ^ ((s : ℝ) / 2) := Real.rpow_nonneg hc_pos.le _
        exact ⟨g s, hg_mem, alg1StepSize r x₀ xStar (g s) s,
          by simp only [alg1StepSize_apply]; positivity, hstep_eq⟩
  · by_cases hx₀ : x₀ ∈ minimizers f
    · have h0 : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈
          VariationalAnalysis.clarkeGradSubdiff f (x 0) := by
        rw [halg.1]
        exact (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
          hpos (self_mem_sublevelDistSet f x₀)).1 hx₀
      intro t
      rw [seq_eq_of_zero_mem (fun s ↦ (halg.2 s).1) h0 t (Nat.zero_le t), halg.1]
      exact self_mem_sublevelDistSet f x₀
    · exact mem_sublevelDistSet_of_isAlg1Seq_of_subsingleton hpos hxStar
        (unique_minimizer_of_hasPositiveConditionNumber_of_two_le (by omega) hpos hx₀)
        hr0 hr1 hrmu halg

/-- Sublevel-set invariance on `EuclideanSpace ℝ (Fin n)` for estimated-distance geometrically
decaying subgradient descent. -/
theorem mem_sublevelDistSet_of_isAlg2Seq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {r β R : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hR1 : β * ‖x₀ - xStar‖ ≤ R) (hR2 : R ≤ (1 - β) * ‖x₀ - xStar‖)
    (hr0 : 0 < r) (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg2Seq f r β R x₀ x g) :
    ∀ t : ℕ, x t ∈ sublevelDistSet f x₀ := by
  rcases n with _ | _ | n
  · exact mem_sublevelDistSet_of_isAlg2Seq_of_subsingleton hpos hxStar
      Set.subsingleton_of_subsingleton hβ0 hβ1 hR1 hR2 hr0 hrmu halg
  · by_cases hx₀ : x₀ ∈ minimizers f
    · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ VariationalAnalysis.clarkeGradSubdiff f (x 0) := by
        rw [halg.1]
        exact (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
          hpos (self_mem_sublevelDistSet f x₀)).1 hx₀
      intro t
      rw [seq_eq_of_zero_mem (fun s ↦ (halg.2 s).1) h0 t (Nat.zero_le t), halg.1]
      exact self_mem_sublevelDistSet f x₀
    · have hr1 : r ≤ 1 := by
        have h1 := clarkeConditionNumber_le_one_of_notMem hpos hx₀
        exact EReal.coe_le_coe_iff.1 (hrmu.trans h1)
      have hc_mem := alg2_rate_mem_Ioo hβ0 hβ1 hr0 hr1
      have hc_pos : 0 < 1 + (β ^ 2 - 2 * β) * r ^ 2 := hc_mem.1
      have hc_lt1 : 1 + (β ^ 2 - 2 * β) * r ^ 2 < 1 := hc_mem.2
      have hR_nn : 0 ≤ R := le_trans (mul_nonneg hβ0.le (norm_nonneg _)) hR1
      refine mem_sublevelDistSet_finOne_of_step_bound hpos hxStar hx₀ halg.1 fun s hxs_sub ↦ ?_
      refine ⟨?_, (halg.2 s).1, fun h0 ↦ ?_⟩
      · by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ VariationalAnalysis.clarkeGradSubdiff f (x s)
        · rw [(halg.2 s).1 h0, sub_self, norm_zero]
          exact norm_nonneg _
        · obtain ⟨hg_mem, hstep_eq⟩ := (halg.2 s).2 h0
          have hxs_not : x s ∉ minimizers f := fun hm ↦
            h0 ((mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
              hpos hxs_sub).1 hm)
          have hg0 : g s ≠ 0 :=
            fun hzero ↦ hpos.zero_notMem (x s) ⟨hxs_sub, hxs_not⟩ (hzero ▸ hg_mem)
          have hgnorm : 0 < ‖g s‖ := norm_pos_iff.2 hg0
          rw [hstep_eq, sub_sub_cancel_left, norm_neg, norm_smul, alg2StepSize_apply]
          have hη_nn :
              0 ≤ r * (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((s : ℝ) / 2) * R / ‖g s‖ := by
            positivity
          rw [Real.norm_of_nonneg hη_nn, div_mul_cancel₀ _ hgnorm.ne']
          have hpow_le : (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((s : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one hc_pos.le hc_lt1.le (by positivity)
          have hR_le : R ≤ ‖x₀ - xStar‖ := by
            calc R ≤ (1 - β) * ‖x₀ - xStar‖ := hR2
              _ ≤ 1 * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ = ‖x₀ - xStar‖ := one_mul _
          calc r * (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((s : ℝ) / 2) * R
              ≤ 1 * 1 * ‖x₀ - xStar‖ := by gcongr
            _ = ‖x₀ - xStar‖ := by ring
      · obtain ⟨hg_mem, hstep_eq⟩ := (halg.2 s).2 h0
        have hpow_nn : 0 ≤ (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((s : ℝ) / 2) :=
          Real.rpow_nonneg hc_pos.le _
        exact ⟨g s, hg_mem, alg2StepSize r β R (g s) s,
          by simp only [alg2StepSize_apply]; positivity, hstep_eq⟩
  · by_cases hx₀ : x₀ ∈ minimizers f
    · have h0 : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈
          VariationalAnalysis.clarkeGradSubdiff f (x 0) := by
        rw [halg.1]
        exact (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
          hpos (self_mem_sublevelDistSet f x₀)).1 hx₀
      intro t
      rw [seq_eq_of_zero_mem (fun s ↦ (halg.2 s).1) h0 t (Nat.zero_le t), halg.1]
      exact self_mem_sublevelDistSet f x₀
    · exact mem_sublevelDistSet_of_isAlg2Seq_of_subsingleton hpos hxStar
        (unique_minimizer_of_hasPositiveConditionNumber_of_two_le (by omega) hpos hx₀)
        hβ0 hβ1 hR1 hR2 hr0 hrmu halg

end StepContractionAndSublevel

section MainConvergenceTheorems

/-- Pre-termination distance decay bound for exact-distance geometrically decaying subgradient
descent on `EuclideanSpace ℝ (Fin n)`: for every step `t` prior to stopping (`∀ k < t`,
`0 ∉ clarkeGradSubdiff f (x k)`), `‖x t - xStar‖ ≤ (1 - r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖`. -/
theorem theorem1_active {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2)
    (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg1Seq f r x₀ xStar x g)
    {t : ℕ} (hact : ∀ k < t, (0 : EuclideanSpace ℝ (Fin n)) ∉
      VariationalAnalysis.clarkeGradSubdiff f (x k)) :
    ‖x t - xStar‖ ≤ (1 - r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖ := by
  have hsub := mem_sublevelDistSet_of_isAlg1Seq hpos hxStar hr0 hr1 hrmu halg
  induction t with
  | zero =>
    simp only [halg.1, CharP.cast_eq_zero, zero_div, Real.rpow_zero, one_mul, le_rfl]
  | succ s ih =>
    have ihs := ih fun k hk ↦ hact k (Nat.lt_succ_of_lt hk)
    have hs_act := hact s (Nat.lt_succ_self s)
    obtain ⟨hg_mem, hstep_eq⟩ := (halg.2 s).2 hs_act
    exact alg1_step_norm_le hpos hxStar hr0 hr1 hrmu (hsub s) hs_act hg_mem hstep_eq ihs

/-- Stopping characterization for exact-distance geometrically decaying subgradient descent: if
`0 ∈ clarkeGradSubdiff f (x t)`, then `x t ∈ minimizers f` and all subsequent iterates remain
equal to `x t`. -/
theorem theorem1_break_mem_minimizers {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2)
    (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg1Seq f r x₀ xStar x g)
    {t : ℕ} (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      VariationalAnalysis.clarkeGradSubdiff f (x t)) :
    x t ∈ minimizers f ∧ ∀ s ≥ t, x s = x t := by
  have hsub := mem_sublevelDistSet_of_isAlg1Seq hpos hxStar hr0 hr1 hrmu halg t
  exact ⟨(mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
    hpos hsub).2 h0, seq_eq_of_zero_mem (fun s ↦ (halg.2 s).1) h0⟩

/-- All-step geometric convergence and R-linear convergence of exact-distance geometrically
decaying subgradient descent on any real inner product space `E` when `minimizers f = {xStar}`.
-/
theorem theorem1_of_unique_minimizer {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {r : ℝ} {x₀ xStar : E} {x g : ℕ → E}
    (hpos : HasPositiveConditionNumber f x₀) (hmin : minimizers f = {xStar})
    (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2)
    (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg1Seq f r x₀ xStar x g) :
    (∀ t : ℕ, ‖x t - xStar‖ ≤ (1 - r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖) ∧
      Optimization.ConvergesRLinearlyTo x xStar := by
  have hxStar : xStar ∈ minimizers f := hmin ▸ Set.mem_singleton xStar
  have hsub_set : (minimizers f).Subsingleton := hmin ▸ Set.subsingleton_singleton
  have hsub := mem_sublevelDistSet_of_isAlg1Seq_of_subsingleton
    hpos hxStar hsub_set hr0 hr1 hrmu halg
  obtain ⟨hc_half, hc_lt1⟩ := one_sub_sq_bounds hr0 hr1
  have hc_pos : 0 < 1 - r ^ 2 := by linarith
  have hbound : ∀ t : ℕ, ‖x t - xStar‖ ≤ (1 - r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖ := by
    intro t
    induction t with
    | zero =>
      simp only [halg.1, CharP.cast_eq_zero, zero_div, Real.rpow_zero, one_mul, le_rfl]
    | succ s ih =>
      by_cases h0 : (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x s)
      · have hxs1 : x (s + 1) = x s := (halg.2 s).1 h0
        have hxs_min : x s ∈ minimizers f :=
          (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
            hpos (hsub s)).2 h0
        have hxs_eq : x s = xStar := by rwa [hmin, Set.mem_singleton_iff] at hxs_min
        rw [hxs1, hxs_eq, sub_self, norm_zero]
        exact mul_nonneg (Real.rpow_nonneg hc_pos.le _) (norm_nonneg _)
      · obtain ⟨hg_mem, hstep_eq⟩ := (halg.2 s).2 h0
        exact alg1_step_norm_le hpos hxStar hr0 hr1 hrmu (hsub s) h0 hg_mem hstep_eq ih
  refine ⟨hbound, ?_⟩
  set μ : ℝ := Real.sqrt (1 - r ^ 2)
  have hμ_pos : 0 < μ := Real.sqrt_pos.2 hc_pos
  have hμ_lt : μ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hc_pos.le hc_lt1
  have hle : ∀ᶠ t in atTop, dist (x t) xStar ≤ ‖x₀ - xStar‖ * μ ^ t := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [dist_eq_norm]
    refine (hbound t).trans_eq ?_
    have hrpow_eq : (1 - r ^ 2) ^ ((t : ℝ) / 2) = μ ^ t := by
      rw [show (t : ℝ) / 2 = (1 / 2 : ℝ) * (t : ℝ) by ring, Real.rpow_mul hc_pos.le,
        ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    rw [hrpow_eq, mul_comm]
  exact Optimization.convergesRLinearlyTo_of_eventually_le hμ_pos hμ_lt hle

/-- Pre-termination distance decay bound for estimated-distance geometrically decaying subgradient
descent on `EuclideanSpace ℝ (Fin n)`: for every step `t` prior to stopping (`∀ k < t`,
`0 ∉ clarkeGradSubdiff f (x k)`),
`‖x t - xStar‖ ≤ (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖`. -/
theorem theorem2_active {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {r β R : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hR1 : β * ‖x₀ - xStar‖ ≤ R) (hR2 : R ≤ (1 - β) * ‖x₀ - xStar‖)
    (hr0 : 0 < r) (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg2Seq f r β R x₀ x g)
    {t : ℕ} (hact : ∀ k < t, (0 : EuclideanSpace ℝ (Fin n)) ∉
      VariationalAnalysis.clarkeGradSubdiff f (x k)) :
    ‖x t - xStar‖ ≤ (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [halg.1, CharP.cast_eq_zero, zero_div, Real.rpow_zero, one_mul, le_rfl]
  · have h0_act : (0 : EuclideanSpace ℝ (Fin n)) ∉
        VariationalAnalysis.clarkeGradSubdiff f (x 0) := hact 0 ht_pos
    have hx₀_not : x₀ ∉ minimizers f := fun hm ↦
      h0_act (halg.1 ▸ (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
        hpos (self_mem_sublevelDistSet f x₀)).1 hm)
    have hr1 : r ≤ 1 := by
      have h1 := clarkeConditionNumber_le_one_of_notMem hpos hx₀_not
      exact EReal.coe_le_coe_iff.1 (hrmu.trans h1)
    have hsub := mem_sublevelDistSet_of_isAlg2Seq hpos hxStar hβ0 hβ1 hR1 hR2 hr0 hrmu halg
    clear ht_pos h0_act hx₀_not
    induction t with
    | zero =>
      simp only [halg.1, CharP.cast_eq_zero, zero_div, Real.rpow_zero, one_mul, le_rfl]
    | succ s ih =>
      have ihs := ih fun k hk ↦ hact k (Nat.lt_succ_of_lt hk)
      have hs_act := hact s (Nat.lt_succ_self s)
      obtain ⟨hg_mem, hstep_eq⟩ := (halg.2 s).2 hs_act
      exact alg2_step_norm_le hpos hxStar hβ0 hβ1 hR1 hR2 hr0 hr1 hrmu
        (hsub s) hs_act hg_mem hstep_eq ihs

/-- Stopping characterization for estimated-distance geometrically decaying subgradient descent: if
`0 ∈ clarkeGradSubdiff f (x t)`, then `x t ∈ minimizers f` and all subsequent iterates remain
equal to `x t`. -/
theorem theorem2_break_mem_minimizers {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {r β R : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hR1 : β * ‖x₀ - xStar‖ ≤ R) (hR2 : R ≤ (1 - β) * ‖x₀ - xStar‖)
    (hr0 : 0 < r) (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg2Seq f r β R x₀ x g)
    {t : ℕ} (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      VariationalAnalysis.clarkeGradSubdiff f (x t)) :
    x t ∈ minimizers f ∧ ∀ s ≥ t, x s = x t := by
  have hsub := mem_sublevelDistSet_of_isAlg2Seq hpos hxStar hβ0 hβ1 hR1 hR2 hr0 hrmu halg t
  exact ⟨(mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
    hpos hsub).2 h0, seq_eq_of_zero_mem (fun s ↦ (halg.2 s).1) h0⟩

/-- All-step geometric convergence and R-linear convergence of estimated-distance geometrically
decaying subgradient descent on any Hilbert space `E` when `minimizers f = {xStar}`. -/
theorem theorem2_of_unique_minimizer {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {r β R : ℝ} {x₀ xStar : E} {x g : ℕ → E}
    (hpos : HasPositiveConditionNumber f x₀) (hmin : minimizers f = {xStar})
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hR1 : β * ‖x₀ - xStar‖ ≤ R) (hR2 : R ≤ (1 - β) * ‖x₀ - xStar‖)
    (hr0 : 0 < r) (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg2Seq f r β R x₀ x g) :
    (∀ t : ℕ, ‖x t - xStar‖ ≤ (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖) ∧
      Optimization.ConvergesRLinearlyTo x xStar := by
  have hxStar : xStar ∈ minimizers f := hmin ▸ Set.mem_singleton xStar
  by_cases hx₀ : x₀ ∈ minimizers f
  · have hx₀_eq : x₀ = xStar := by rwa [hmin, Set.mem_singleton_iff] at hx₀
    have h0 : (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x 0) := by
      rw [halg.1]
      exact (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
        hpos (self_mem_sublevelDistSet f x₀)).1 hx₀
    have hxt : ∀ t : ℕ, x t = xStar := fun t ↦ by
      rw [seq_eq_of_zero_mem (fun s ↦ (halg.2 s).1) h0 t (Nat.zero_le t), halg.1, hx₀_eq]
    refine ⟨fun t ↦ ?_, ?_⟩
    · simp [hxt t, hx₀_eq]
    · have hle : ∀ᶠ t in atTop, dist (x t) xStar ≤ (0 : ℝ) * (1 / 2 : ℝ) ^ t :=
        Eventually.of_forall fun t ↦ by rw [dist_eq_norm, hxt t, sub_self, norm_zero, zero_mul]
      exact Optimization.convergesRLinearlyTo_of_eventually_le
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hle
  · have hr1 : r ≤ 1 := by
      have h1 := clarkeConditionNumber_le_one_of_notMem hpos hx₀
      exact EReal.coe_le_coe_iff.1 (hrmu.trans h1)
    have hsub_set : (minimizers f).Subsingleton := hmin ▸ Set.subsingleton_singleton
    have hsub := mem_sublevelDistSet_of_isAlg2Seq_of_subsingleton hpos hxStar hsub_set
      hβ0 hβ1 hR1 hR2 hr0 hrmu halg
    have hc_mem := alg2_rate_mem_Ioo hβ0 hβ1 hr0 hr1
    have hbound : ∀ t : ℕ, ‖x t - xStar‖ ≤
        (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖ := by
      intro t
      induction t with
      | zero =>
        simp only [halg.1, CharP.cast_eq_zero, zero_div, Real.rpow_zero, one_mul, le_rfl]
      | succ s ih =>
        by_cases h0 : (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f (x s)
        · have hxs1 : x (s + 1) = x s := (halg.2 s).1 h0
          have hxs_min : x s ∈ minimizers f :=
            (mem_minimizers_iff_zero_mem_of_hasPositiveConditionNumber
              hpos (hsub s)).2 h0
          have hxs_eq : x s = xStar := by rwa [hmin, Set.mem_singleton_iff] at hxs_min
          rw [hxs1, hxs_eq, sub_self, norm_zero]
          exact mul_nonneg (Real.rpow_nonneg hc_mem.1.le _) (norm_nonneg _)
        · obtain ⟨hg_mem, hstep_eq⟩ := (halg.2 s).2 h0
          exact alg2_step_norm_le hpos hxStar hβ0 hβ1 hR1 hR2 hr0 hr1 hrmu
            (hsub s) h0 hg_mem hstep_eq ih
    refine ⟨hbound, ?_⟩
    set μ : ℝ := Real.sqrt (1 + (β ^ 2 - 2 * β) * r ^ 2)
    have hμ_pos : 0 < μ := Real.sqrt_pos.2 hc_mem.1
    have hμ_lt : μ < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hc_mem.1.le hc_mem.2
    have hle : ∀ᶠ t in atTop, dist (x t) xStar ≤ ‖x₀ - xStar‖ * μ ^ t := by
      refine Eventually.of_forall fun t ↦ ?_
      rw [dist_eq_norm]
      refine (hbound t).trans_eq ?_
      have hrpow_eq : (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) = μ ^ t := by
        rw [show (t : ℝ) / 2 = (1 / 2 : ℝ) * (t : ℝ) by ring, Real.rpow_mul hc_mem.1.le,
          ← Real.sqrt_eq_rpow, Real.rpow_natCast]
      rw [hrpow_eq, mul_comm]
    exact Optimization.convergesRLinearlyTo_of_eventually_le hμ_pos hμ_lt hle

/-- All-step geometric convergence and R-linear convergence of exact-distance subgradient descent
on `EuclideanSpace ℝ (Fin n)` with `2 ≤ n` and `x₀ ∉ minimizers f` (uniqueness of minimizers is
deduced automatically from `unique_minimizer_of_hasPositiveConditionNumber_of_two_le`). -/
theorem theorem1_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hx₀ : x₀ ∉ minimizers f)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2)
    (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg1Seq f r x₀ xStar x g) :
    (∀ t : ℕ, ‖x t - xStar‖ ≤ (1 - r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖) ∧
      Optimization.ConvergesRLinearlyTo x xStar := by
  have hsub := unique_minimizer_of_hasPositiveConditionNumber_of_two_le hn hpos hx₀
  have hmin : minimizers f = {xStar} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hxStar, fun y hy ↦ hsub hy hxStar⟩
  exact theorem1_of_unique_minimizer hpos hmin hr0 hr1 hrmu halg

/-- All-step geometric convergence and R-linear convergence of estimated-distance subgradient
descent on `EuclideanSpace ℝ (Fin n)` with `2 ≤ n` and `x₀ ∉ minimizers f` (uniqueness of
minimizers is deduced automatically). -/
theorem theorem2_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {r β R : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpos : HasPositiveConditionNumber f x₀) (hxStar : xStar ∈ minimizers f)
    (hx₀ : x₀ ∉ minimizers f)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hR1 : β * ‖x₀ - xStar‖ ≤ R) (hR2 : R ≤ (1 - β) * ‖x₀ - xStar‖)
    (hr0 : 0 < r) (hrmu : (r : EReal) ≤ clarkeConditionNumber f x₀)
    (halg : IsAlg2Seq f r β R x₀ x g) :
    (∀ t : ℕ, ‖x t - xStar‖ ≤ (1 + (β ^ 2 - 2 * β) * r ^ 2) ^ ((t : ℝ) / 2) * ‖x₀ - xStar‖) ∧
      Optimization.ConvergesRLinearlyTo x xStar := by
  have hsub := unique_minimizer_of_hasPositiveConditionNumber_of_two_le hn hpos hx₀
  have hmin : minimizers f = {xStar} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hxStar, fun y hy ↦ hsub hy hxStar⟩
  exact theorem2_of_unique_minimizer hpos hmin hβ0 hβ1 hR1 hR2 hr0 hrmu halg

end MainConvergenceTheorems

section CounterexamplesAndInstantiations

private lemma max_zero_mem_minimizers_iff (x : ℝ) :
    x ∈ minimizers (fun z : ℝ ↦ max 0 z) ↔ x ≤ 0 := by
  rw [mem_minimizers_iff]
  constructor
  · intro h
    have h0 := h 0
    simpa using h0
  · intro hx y
    simp [hx]

private lemma max_zero_clarkeGradSubdiff_pos {x : ℝ} (hx : 0 < x) :
    VariationalAnalysis.clarkeGradSubdiff (fun z : ℝ ↦ max 0 z) x = {1} := by
  have hid : HasStrictFDerivAt (fun z : ℝ ↦ z) (innerSL ℝ (1 : ℝ)) x := by
    have h1 : (innerSL ℝ (1 : ℝ)) = ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) := by
      ext
      simp
    rw [h1]
    exact (hasStrictDerivAt_id x).hasStrictFDerivAt
  have hev : (fun z : ℝ ↦ z) =ᶠ[𝓝 x] (fun z : ℝ ↦ max 0 z) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz ↦ (max_eq_right (le_of_lt hz)).symm
  exact (hid.congr_of_eventuallyEq hev).clarkeGradSubdiff_eq_singleton

private lemma max_zero_clarkeGradSubdiff_neg {x : ℝ} (hx : x < 0) :
    VariationalAnalysis.clarkeGradSubdiff (fun z : ℝ ↦ max 0 z) x = {0} := by
  have hconst : HasStrictFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) x := by
    rw [map_zero]
    exact hasStrictFDerivAt_const 0 x
  have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 x] (fun z : ℝ ↦ max 0 z) :=
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun z hz ↦ (max_eq_left (le_of_lt hz)).symm
  exact (hconst.congr_of_eventuallyEq hev).clarkeGradSubdiff_eq_singleton

private lemma max_zero_clarkeConditionNumber_ge_one :
    ((1 : ℝ) : EReal) ≤ clarkeConditionNumber (fun z : ℝ ↦ max 0 z) 1 := by
  rw [coe_le_clarkeConditionNumber_iff]
  intro xStar hxStar x hx u hu _
  have hxStar_le : xStar ≤ 0 := (max_zero_mem_minimizers_iff xStar).1 hxStar
  have hx_pos : 0 < x := not_le.1 ((max_zero_mem_minimizers_iff x).not.1 hx.2)
  rw [max_zero_clarkeGradSubdiff_pos hx_pos, Set.mem_singleton_iff] at hu
  subst hu
  have hdiff_pos : 0 < x - xStar := by linarith
  have hinner : ⟪(1 : ℝ), x - xStar⟫ = x - xStar := by
    simp [RCLike.inner_apply]
  have hnorm : ‖(1 : ℝ)‖ * ‖x - xStar‖ = x - xStar := by
    simp [Real.norm_eq_abs, abs_of_pos hdiff_pos]
  rw [hinner, hnorm, div_self hdiff_pos.ne']

private lemma max_zero_hasPositiveConditionNumber :
    HasPositiveConditionNumber (fun z : ℝ ↦ max 0 z) 1 := by
  refine ⟨⟨0, (max_zero_mem_minimizers_iff 0).2 le_rfl⟩,
    fun x _ ↦ ⟨1, zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [Real.norm_eq_abs, one_mul]
    rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz
    · rw [max_eq_right hy, max_eq_right hz]
    · rw [max_eq_right hy, max_eq_left hz, sub_zero, abs_le]
      exact ⟨by linarith [abs_nonneg (y - z)], by linarith [le_abs_self (y - z)]⟩
    · rw [max_eq_left hy, max_eq_right hz, zero_sub, abs_neg, abs_le]
      exact ⟨by linarith [abs_nonneg (y - z)],
        by linarith [le_abs_self (z - y), abs_sub_comm z y]⟩
    · rw [max_eq_left hy, max_eq_left hz, sub_self, abs_zero]
      exact abs_nonneg _
  · intro x hx
    have hx_pos : 0 < x := not_le.1 ((max_zero_mem_minimizers_iff x).not.1 hx.2)
    rw [max_zero_clarkeGradSubdiff_pos hx_pos, Set.mem_singleton_iff]
    norm_num
  · exact lt_of_lt_of_le (by exact_mod_cast zero_lt_one) max_zero_clarkeConditionNumber_ge_one

/-- Counterexample showing that when `minimizers f` is not a singleton, an exact-distance
subgradient descent trajectory satisfying all Algorithm 1 parameter hypotheses can stop at a
minimizer `x 1 ≠ xStar`, violating the distance bound relative to `xStar` at later steps. -/
theorem theorem1_counterexample_nonunique :
    let f : ℝ → ℝ := fun x ↦ max 0 x
    ∃ x g : ℕ → ℝ,
      HasPositiveConditionNumber f 1 ∧
      (-10 : ℝ) ∈ minimizers f ∧
      ((1 / 2 : ℝ) : EReal) ≤ clarkeConditionNumber f 1 ∧
      (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 ∧
      IsAlg1Seq f (1 / 2) 1 (-10) x g ∧
      x 1 ∈ minimizers f ∧
      ∃ t : ℕ,
        (1 - (1 / 2 : ℝ) ^ 2) ^ ((t : ℝ) / 2) * ‖(1 : ℝ) - (-10)‖ < ‖x t - (-10)‖ := by
  intro f
  let x : ℕ → ℝ := fun t ↦ if t = 0 then 1 else -9 / 2
  let g : ℕ → ℝ := fun _ ↦ 1
  have hr1 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 zero_lt_two), mul_comm,
      ← le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hrmu : ((1 / 2 : ℝ) : EReal) ≤ clarkeConditionNumber f 1 :=
    le_trans (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1))
      max_zero_clarkeConditionNumber_ge_one
  refine ⟨x, g, max_zero_hasPositiveConditionNumber,
    (max_zero_mem_minimizers_iff (-10)).2 (by norm_num), hrmu, hr1, ⟨rfl, fun t ↦ ?_⟩,
    (max_zero_mem_minimizers_iff (x 1)).2 (by norm_num [x]), 6, ?_⟩
  · cases t with
    | zero =>
      have hsub : VariationalAnalysis.clarkeGradSubdiff f (x 0) = {1} := by
        simpa [x, f] using max_zero_clarkeGradSubdiff_pos zero_lt_one
      refine ⟨fun h0 ↦ ?_, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [hsub, Set.mem_singleton_iff] at h0
        norm_num at h0
      · rw [hsub, Set.mem_singleton_iff]
      · simp only [x, g, alg1StepSize_apply]
        norm_num
    | succ k =>
      have hsub : VariationalAnalysis.clarkeGradSubdiff f (x (k + 1)) = {0} := by
        simpa [x, f] using max_zero_clarkeGradSubdiff_neg (by norm_num : (-9 / 2 : ℝ) < 0)
      refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
      · simp [x]
      · exact absurd (by rw [hsub, Set.mem_singleton_iff]) hnot
  · have hpow : (1 - (1 / 2 : ℝ) ^ 2) ^ (((6 : ℕ) : ℝ) / 2) = (3 / 4 : ℝ) ^ (3 : ℕ) := by
      norm_num
    rw [hpow]
    norm_num [x]

/-- Counterexample showing that when `minimizers f` is not a singleton, an estimated-distance
subgradient descent trajectory satisfying all Algorithm 2 parameter hypotheses can stop at a
minimizer `x 1 ≠ xStar`, violating the distance bound relative to `xStar` at later steps. -/
theorem theorem2_counterexample_nonunique :
    let f : ℝ → ℝ := fun x ↦ max 0 x
    ∃ x g : ℕ → ℝ,
      HasPositiveConditionNumber f 1 ∧
      (-10 : ℝ) ∈ minimizers f ∧
      ((1 : ℝ) : EReal) ≤ clarkeConditionNumber f 1 ∧
      (1 / 2 : ℝ) * ‖(1 : ℝ) - (-10)‖ ≤ 11 / 2 ∧
      (11 / 2 : ℝ) ≤ (1 - 1 / 2) * ‖(1 : ℝ) - (-10)‖ ∧
      IsAlg2Seq f 1 (1 / 2) (11 / 2) 1 x g ∧
      x 1 ∈ minimizers f ∧
      ∃ t : ℕ,
        (1 + ((1 / 2 : ℝ) ^ 2 - 2 * (1 / 2)) * 1 ^ 2) ^ ((t : ℝ) / 2) *
          ‖(1 : ℝ) - (-10)‖ < ‖x t - (-10)‖ := by
  intro f
  let x : ℕ → ℝ := fun t ↦ if t = 0 then 1 else -9 / 2
  let g : ℕ → ℝ := fun _ ↦ 1
  refine ⟨x, g, max_zero_hasPositiveConditionNumber,
    (max_zero_mem_minimizers_iff (-10)).2 (by norm_num),
    max_zero_clarkeConditionNumber_ge_one, by norm_num, by norm_num, ⟨rfl, fun t ↦ ?_⟩,
    (max_zero_mem_minimizers_iff (x 1)).2 (by norm_num [x]), 2, ?_⟩
  · cases t with
    | zero =>
      have hsub : VariationalAnalysis.clarkeGradSubdiff f (x 0) = {1} := by
        simpa [x, f] using max_zero_clarkeGradSubdiff_pos zero_lt_one
      refine ⟨fun h0 ↦ ?_, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [hsub, Set.mem_singleton_iff] at h0
        norm_num at h0
      · rw [hsub, Set.mem_singleton_iff]
      · simp only [x, g, alg2StepSize_apply]
        norm_num
    | succ k =>
      have hsub : VariationalAnalysis.clarkeGradSubdiff f (x (k + 1)) = {0} := by
        simpa [x, f] using max_zero_clarkeGradSubdiff_neg (by norm_num : (-9 / 2 : ℝ) < 0)
      refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
      · simp [x]
      · exact absurd (by rw [hsub, Set.mem_singleton_iff]) hnot
  · have hpow : (1 + ((1 / 2 : ℝ) ^ 2 - 2 * (1 / 2)) * 1 ^ 2) ^ (((2 : ℕ) : ℝ) / 2) =
        (1 / 4 : ℝ) ^ (1 : ℕ) := by
      norm_num
    rw [hpow]
    norm_num [x]

/-- Concrete trajectory instantiation on the 2-dimensional quadratic `f(x) = ‖x‖ ^ 2`: both
exact-distance and estimated-distance subgradient descent exist and converge R-linearly to `0`. -/
theorem quadratic_fin2_alg1_alg2_convergence :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    HasPositiveConditionNumber f x₀ ∧
      (∃ x g : ℕ → EuclideanSpace ℝ (Fin 2),
        IsAlg1Seq f (1 / 2) x₀ 0 x g ∧ Optimization.ConvergesRLinearlyTo x 0) ∧
      (∃ x g : ℕ → EuclideanSpace ℝ (Fin 2),
        IsAlg2Seq f (1 / 2) (1 / 2) (‖x₀‖ / 2) x₀ x g ∧
          Optimization.ConvergesRLinearlyTo x 0) := by
  intro f x₀
  have hf_eq : f = example4Fun := rfl
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [x₀] at h0'
  have hpos : HasPositiveConditionNumber f x₀ := hf_eq ▸ hasPositiveConditionNumber_example4Fun x₀
  have hmin : minimizers f = {0} := hf_eq ▸ minimizers_example4Fun
  have hlip : ∀ x : EuclideanSpace ℝ (Fin 2), VariationalAnalysis.IsLocallyLipschitzAt f x :=
    fun x ↦
      (hf_eq ▸ hasPositiveConditionNumber_example4Fun x).locallyLipschitzOn x
        (self_mem_sublevelDistSet f x)
  have hmu : clarkeConditionNumber f x₀ = (1 : ℝ) :=
    hf_eq ▸ clarkeConditionNumber_example4Fun hx₀_ne
  have hrmu : ((1 / 2 : ℝ) : EReal) ≤ clarkeConditionNumber f x₀ := by
    rw [hmu]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hr1 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 zero_lt_two), mul_comm,
      ← le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨x₁, g₁, halg₁⟩ := exists_isAlg1Seq hlip (1 / 2) x₀ 0
  obtain ⟨x₂, g₂, halg₂⟩ := exists_isAlg2Seq hlip (1 / 2) (1 / 2) (‖x₀‖ / 2) x₀
  refine ⟨hpos, ⟨x₁, g₁, halg₁, ?_⟩, ⟨x₂, g₂, halg₂, ?_⟩⟩
  · exact (theorem1_of_unique_minimizer hpos hmin (by norm_num) hr1 hrmu halg₁).2
  · have hR1 : (1 / 2 : ℝ) * ‖x₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖x₀‖ / 2 := by
      simp [sub_zero]; ring_nf; exact le_rfl
    have hR2 : ‖x₀‖ / 2 ≤ (1 - (1 / 2 : ℝ)) * ‖x₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ := by
      simp [sub_zero]; ring_nf; exact le_rfl
    exact (theorem2_of_unique_minimizer hpos hmin (by norm_num) (by norm_num)
      hR1 hR2 (by norm_num) hrmu halg₂).2

/-- Concrete trajectory instantiation on the nonconvex nonsmooth benchmark `example1Fun`:
both exact-distance and estimated-distance subgradient descent starting from `x₀ = 1` exist and
converge R-linearly to `0`. -/
theorem example1Fun_alg1_alg2_convergence :
    HasPositiveConditionNumber example1Fun 1 ∧
      (∃ x g : ℕ → ℝ,
        IsAlg1Seq example1Fun (1 / 2) 1 0 x g ∧ Optimization.ConvergesRLinearlyTo x 0) ∧
      (∃ x g : ℕ → ℝ,
        IsAlg2Seq example1Fun (1 / 2) (1 / 2) (1 / 2) 1 x g ∧
          Optimization.ConvergesRLinearlyTo x 0) := by
  have hpos := hasPositiveConditionNumber_example1Fun 1
  have hmin := minimizers_example1Fun
  have hlip : ∀ x : ℝ, VariationalAnalysis.IsLocallyLipschitzAt example1Fun x := fun x ↦
    (hasPositiveConditionNumber_example1Fun x).locallyLipschitzOn x
      (self_mem_sublevelDistSet example1Fun x)
  have hmu : clarkeConditionNumber example1Fun 1 = (1 : ℝ) :=
    clarkeConditionNumber_example1Fun one_ne_zero
  have hrmu : ((1 / 2 : ℝ) : EReal) ≤ clarkeConditionNumber example1Fun 1 := by
    rw [hmu]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hr1 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 zero_lt_two), mul_comm,
      ← le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨x₁, g₁, halg₁⟩ := exists_isAlg1Seq hlip (1 / 2) 1 0
  obtain ⟨x₂, g₂, halg₂⟩ := exists_isAlg2Seq hlip (1 / 2) (1 / 2) (1 / 2) 1
  refine ⟨hpos, ⟨x₁, g₁, halg₁, ?_⟩, ⟨x₂, g₂, halg₂, ?_⟩⟩
  · exact (theorem1_of_unique_minimizer hpos hmin (by norm_num) hr1 hrmu halg₁).2
  · have hR1 : (1 / 2 : ℝ) * ‖(1 : ℝ) - 0‖ ≤ 1 / 2 := by norm_num
    have hR2 : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ‖(1 : ℝ) - 0‖ := by norm_num
    exact (theorem2_of_unique_minimizer hpos hmin (by norm_num) (by norm_num)
      hR1 hR2 (by norm_num) hrmu halg₂).2

/-- Concrete trajectory instantiation on the two-dimensional quadratic benchmark `example4Fun`:
both exact-distance and estimated-distance subgradient descent exist and converge R-linearly to
`0`. -/
theorem example4Fun_alg1_alg2_convergence :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    HasPositiveConditionNumber example4Fun x₀ ∧
      (∃ x g : ℕ → EuclideanSpace ℝ (Fin 2),
        IsAlg1Seq example4Fun (1 / 2) x₀ 0 x g ∧ Optimization.ConvergesRLinearlyTo x 0) ∧
      (∃ x g : ℕ → EuclideanSpace ℝ (Fin 2),
        IsAlg2Seq example4Fun (1 / 2) (1 / 2) (‖x₀‖ / 2) x₀ x g ∧
          Optimization.ConvergesRLinearlyTo x 0) :=
  quadratic_fin2_alg1_alg2_convergence

end CounterexamplesAndInstantiations

end Papers.arxiv_2508_13569
