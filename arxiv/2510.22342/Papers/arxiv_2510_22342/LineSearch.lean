module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishan Kumar, Ashutosh Sharma, Gauransh
   Dingwani, Nikhil Gupta, Vaishnavi Gupta, Ishan Bajaj, "INTHOP: A Second-Order Globally
   Convergent Method for Nonconvex Optimization", arXiv:2510.22342 (v4),
   https://arxiv.org/abs/2510.22342. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.ArmijoNewton
public import Papers.arxiv_2510_22342.SearchDirection

import TauCeti.Analysis.Calculus.Gradient

/-!
# Symmetric Interval Boxes, Backtracking Armijo Line Search, and INTHOP Trajectories

Formalization of the symmetric interval generation scheme around an iterate, backtracking Armijo
line search termination and sufficient decrease for differentiable objectives without global
Lipschitz assumptions, and the unified `IsInthopTrajectory` interface shared across fixed and
adaptive INTHOP variants, verified under standard Lean axioms.

## Main declarations

* **Symmetric interval boxes**: `Papers.arxiv_2510_22342.symBoxLower`, `symBoxUpper`, `symBox`,
  `symBoxLower_le_symBoxUpper`, `self_mem_symBox`, `midpoint_symBox`, `symBoxUpper_sub_symBoxLower`,
  `diam_symBox`, `symBox_subset_add_closedBall`.
* **Backtracking Armijo line search**: `Papers.arxiv_2510_22342.backtrackingStep`,
  `backtrackingStep_one_eq_armijoBacktrackingStep`, `backtrackingStep_pos`,
  `backtrackingStep_le_init`, `exists_armijo_exp_of_descent`,
  `backtrackingStep_le_of_zero_or_descent`, `backtrackingStep_strict_decrease`,
  `backtrackingStep_satisfiesArmijo_of_descent`, `backtrackingStep_div_nu_gt`,
  `armijoBacktrackingStep_le_of_zero_or_descent`, `armijoBacktrackingStep_strict_decrease`,
  `armijoBacktrackingStep_satisfiesArmijo_of_descent`, `armijoBacktrackingStep_div_nu_gt`.
* **Unified INTHOP trajectory predicate**: `Papers.arxiv_2510_22342.IsInthopTrajectory`,
  `IsInthopTrajectory.direction`, `IsInthopTrajectory.armijo_le`,
  `IsInthopTrajectory.objective_le_succ`, `IsInthopTrajectory.objective_antitone`.

## Source correspondence

Anchored to `Version1.tex` (`arXiv:2510.22342v4`):
- `Algorithm 2` (`L450–462`): symmetric interval generation (`symBoxLower`, `symBoxUpper`,
  `symBox`).
- `Algorithm 4` (`L494–507`, `L407`): backtracking Armijo line search
  (`backtrackingStep`, `Optimization.armijoBacktrackingStep`, strict objective decrease).
- `Algorithms 1, 5, 6` (`L394–649`, `L677–872`): common iterative trajectory
  structure (`IsInthopTrajectory`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Optimization PaperLib.Optimization Set Topology
open scoped ContDiff Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_22342

noncomputable section

/-! ### 1. Symmetric Interval Generation Scheme -/

section SymBox

variable {n : ℕ}

/-- Coordinatewise lower endpoint `x i - δ / 2` of the symmetric interval box around `x`. -/
@[nolint defsWithUnderscore]
def symBoxLower (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : Fin n → ℝ :=
  fun i ↦ x i - δ / 2

/-- Definitional expansion of `symBoxLower`. -/
theorem symBoxLower_def (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    symBoxLower x δ = fun i ↦ x i - δ / 2 := by rfl

/-- Coordinate evaluation of `symBoxLower`. -/
@[simp, grind =]
theorem symBoxLower_apply (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    symBoxLower x δ i = x i - δ / 2 := by rfl

/-- Coordinatewise upper endpoint `x i + δ / 2` of the symmetric interval box around `x`. -/
@[nolint defsWithUnderscore]
def symBoxUpper (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : Fin n → ℝ :=
  fun i ↦ x i + δ / 2

/-- Definitional expansion of `symBoxUpper`. -/
theorem symBoxUpper_def (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    symBoxUpper x δ = fun i ↦ x i + δ / 2 := by rfl

/-- Coordinate evaluation of `symBoxUpper`. -/
@[simp, grind =]
theorem symBoxUpper_apply (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    symBoxUpper x δ i = x i + δ / 2 := by rfl

/-- Symmetric closed hyperbox `[x - δ / 2, x + δ / 2]` of width `δ` centered at `x`. -/
@[nolint defsWithUnderscore]
def symBox (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBox (symBoxLower x δ) (symBoxUpper x δ)

/-- Definitional expansion of `symBox`. -/
theorem symBox_def (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    symBox x δ = closedBox (symBoxLower x δ) (symBoxUpper x δ) := by rfl

/-- Coordinatewise membership characterization for `symBox`. -/
@[simp, grind =]
theorem mem_symBox_iff {x y : EuclideanSpace ℝ (Fin n)} {δ : ℝ} :
    y ∈ symBox x δ ↔ ∀ i : Fin n, x i - δ / 2 ≤ y i ∧ y i ≤ x i + δ / 2 := by
  simp [symBox_def]

/-- Endpoint ordering `symBoxLower x δ i ≤ symBoxUpper x δ i` for `0 ≤ δ`. -/
theorem symBoxLower_le_symBoxUpper (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (i : Fin n) : symBoxLower x δ i ≤ symBoxUpper x δ i := by
  simp only [symBoxLower_apply, symBoxUpper_apply]
  linarith

/-- Every point `x` belongs to its own symmetric interval box `symBox x δ` when `0 ≤ δ`. -/
theorem self_mem_symBox (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ) :
    x ∈ symBox x δ := by
  rw [mem_symBox_iff]
  exact fun _ ↦ ⟨by linarith, by linarith⟩

/-- The coordinate midpoint of `symBox x δ` recovers its center `x`. -/
theorem midpoint_symBox (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    WithLp.toLp 2 (fun i ↦ (symBoxLower x δ i + symBoxUpper x δ i) / 2) = x := by
  ext i
  change (symBoxLower x δ i + symBoxUpper x δ i) / 2 = x i
  simp only [symBoxLower_apply, symBoxUpper_apply]
  ring

/-- Each coordinate side length of `symBox x δ` equals `δ`. -/
theorem symBoxUpper_sub_symBoxLower (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (i : Fin n) :
    symBoxUpper x δ i - symBoxLower x δ i = δ := by
  simp only [symBoxLower_apply, symBoxUpper_apply]
  ring

/-- Euclidean diameter of `symBox x δ` equals `√n * δ` for `0 ≤ δ`. -/
theorem diam_symBox (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.diam (symBox x δ) = Real.sqrt n * δ := by
  rw [symBox_def]
  exact diam_closedBox_eq_of_uniform hδ (symBoxUpper_sub_symBoxLower x δ)

/-- If `x ∈ S` and `0 ≤ δ ≤ δMax`, then `symBox x δ ⊆ S + Metric.closedBall 0 (√n * (δMax / 2))`. -/
theorem symBox_subset_add_closedBall {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) {δ δMax : ℝ} (hδ : 0 ≤ δ) (hle : δ ≤ δMax) :
    symBox x δ ⊆
      S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n * (δMax / 2)) := by
  intro y hy
  rw [Set.mem_add]
  refine ⟨x, hx, y - x, ?_, add_sub_cancel x y⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [symBox_def] at hy
  have hnorm := norm_sub_midpoint_le_half_diam (symBoxLower_le_symBoxUpper x hδ) hy
  rw [midpoint_symBox, ← symBox_def, diam_symBox x hδ] at hnorm
  calc
    ‖y - x‖ ≤ Real.sqrt n * δ / 2 := hnorm
    _ = Real.sqrt n * (δ / 2) := by ring
    _ ≤ Real.sqrt n * (δMax / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg n)

end SymBox

/-! ### 2. Backtracking Armijo Line Search Without Global Lipschitz Assumptions -/

section LineSearch

variable {n : ℕ}

/-- Backtracking Armijo step length with arbitrary initial trial step `θ₀ > 0`, shrinkage factor
`ν`, and sufficient-decrease constant `η`. -/
@[nolint defsWithUnderscore]
def backtrackingStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ₀ η ν : ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if h : ∃ j : ℕ, f (x + (θ₀ * ν ^ j) • p) ≤ f x + η * (θ₀ * ν ^ j) * ⟪gradient f x, p⟫
    then θ₀ * ν ^ Nat.find h else θ₀

/-- Definitional expansion of `backtrackingStep`. -/
theorem backtrackingStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ₀ η ν : ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) :
    backtrackingStep f θ₀ η ν x p = (by
      classical
      exact if h : ∃ j : ℕ,
          f (x + (θ₀ * ν ^ j) • p) ≤ f x + η * (θ₀ * ν ^ j) * ⟪gradient f x, p⟫
        then θ₀ * ν ^ Nat.find h else θ₀) := by rfl

/-- With unit initial trial step `θ₀ = 1`, `backtrackingStep` agrees identically with
`Optimization.armijoBacktrackingStep`. -/
@[simp, grind =]
theorem backtrackingStep_one_eq_armijoBacktrackingStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η ν : ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    backtrackingStep f 1 η ν x p = armijoBacktrackingStep f (gradient f) ν η x p := by
  classical
  rw [backtrackingStep_def, armijoBacktrackingStep_def, armijoBacktrackingExp_def]
  simp only [one_mul]
  split_ifs <;> simp

/-- Positivity of `backtrackingStep` whenever `0 < θ₀` and `0 < ν`. -/
theorem backtrackingStep_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ₀ η ν : ℝ}
    (hθ₀ : 0 < θ₀) (hν : 0 < ν) (x p : EuclideanSpace ℝ (Fin n)) :
    0 < backtrackingStep f θ₀ η ν x p := by
  classical
  rw [backtrackingStep_def]
  split_ifs with h
  · exact mul_pos hθ₀ (pow_pos hν _)
  · exact hθ₀

/-- Upper bound `backtrackingStep f θ₀ η ν x p ≤ θ₀` when `0 < θ₀` and `0 ≤ ν ≤ 1`. -/
theorem backtrackingStep_le_init {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ₀ η ν : ℝ}
    (hθ₀ : 0 < θ₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (x p : EuclideanSpace ℝ (Fin n)) :
    backtrackingStep f θ₀ η ν x p ≤ θ₀ := by
  classical
  rw [backtrackingStep_def]
  split_ifs with h
  · exact mul_le_of_le_one_right hθ₀.le (pow_le_one₀ hν0 hν1)
  · exact le_rfl

private lemma hasDerivAt_line (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (p : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • p)) ⟪gradient f x, p⟫ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x
  have h2 : HasFDerivAt f
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x))
      (x + (0 : ℝ) • p) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • p))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x)) p) 0 :=
    h2.comp_hasDerivAt 0 h1
  simpa only [InnerProductSpace.toDual_apply_apply] using hcomp

/-- Finite termination of Armijo backtracking for any differentiable objective `f` at `x` along any
strict descent direction `⟪gradient f x, p⟫ < 0`, without global smoothness hypotheses. -/
theorem exists_armijo_exp_of_descent {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) {θ₀ η ν : ℝ}
    (hθ₀ : 0 < θ₀) (hη : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hdesc : ⟪gradient f x, p⟫ < 0) :
    ∃ j : ℕ, f (x + (θ₀ * ν ^ j) • p) ≤ f x + η * (θ₀ * ν ^ j) * ⟪gradient f x, p⟫ := by
  have hderiv := (hasDerivAt_line f hf p).tendsto_slope_zero_right
  have hlt : ⟪gradient f x, p⟫ < η * ⟪gradient f x, p⟫ := by nlinarith
  have hev := hderiv.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hev
  have htend : Tendsto (fun j : ℕ ↦ θ₀ * ν ^ j) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hν0.le hν1)
  obtain ⟨j, hj⟩ := (htend.eventually hev).exists
  have ht_pos : 0 < θ₀ * ν ^ j := mul_pos hθ₀ (pow_pos hν0 j)
  have hslope := hj ht_pos
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hslope
  refine ⟨j, ?_⟩
  have hmul := (inv_mul_lt_iff₀ ht_pos).mp hslope
  linarith

/-- For any differentiable `f` at `x`, `0 < θ₀`, `η < 1`, `0 < ν < 1`, and
`p = 0 ∨ ⟪gradient f x, p⟫ < 0`, `backtrackingStep` satisfies the Armijo sufficient-decrease
inequality. -/
theorem backtrackingStep_le_of_zero_or_descent {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) {θ₀ η ν : ℝ}
    (hθ₀ : 0 < θ₀) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hp : p = 0 ∨ ⟪gradient f x, p⟫ < 0) :
    let θ := backtrackingStep f θ₀ η ν x p
    f (x + θ • p) ≤ f x + η * θ * ⟪gradient f x, p⟫ := by
  classical
  dsimp only
  rcases hp with rfl | hlt
  · simp
  · obtain ⟨j, hj⟩ := exists_armijo_exp_of_descent hf hθ₀ hη1 hν0 hν1 hlt
    have hex : ∃ i : ℕ,
        f (x + (θ₀ * ν ^ i) • p) ≤ f x + η * (θ₀ * ν ^ i) * ⟪gradient f x, p⟫ := ⟨j, hj⟩
    have hfind := Nat.find_spec hex
    rw [backtrackingStep_def]
    split_ifs
    exact hfind

/-- Along a strict descent direction `⟪gradient f x, p⟫ < 0` with `0 < θ₀`, `η < 1`, and
`0 < ν < 1`, `backtrackingStep` satisfies `Optimization.SatisfiesArmijo`. -/
theorem backtrackingStep_satisfiesArmijo_of_descent {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) {θ₀ η ν : ℝ}
    (hθ₀ : 0 < θ₀) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1) (hdesc : ⟪gradient f x, p⟫ < 0) :
    SatisfiesArmijo (fun t : ℝ ↦ f (x + t • p)) η (backtrackingStep f θ₀ η ν x p) := by
  rw [satisfiesArmijo_iff, (hasDerivAt_line f hf p).deriv]
  refine ⟨backtrackingStep_pos hθ₀ hν0 x p, ?_⟩
  simpa using backtrackingStep_le_of_zero_or_descent hf hθ₀ hη1 hν0 hν1 (Or.inr hdesc)

/-- Strict decrease `f (x + θ • p) < f x` for `backtrackingStep` along any strict descent
direction `⟪gradient f x, p⟫ < 0`. -/
theorem backtrackingStep_strict_decrease {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) {θ₀ η ν : ℝ}
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hdesc : ⟪gradient f x, p⟫ < 0) :
    f (x + backtrackingStep f θ₀ η ν x p • p) < f x := by
  have hle := backtrackingStep_le_of_zero_or_descent hf hθ₀ hη1 hν0 hν1 (Or.inr hdesc)
  have hθ : 0 < backtrackingStep f θ₀ η ν x p := backtrackingStep_pos hθ₀ hν0 x p
  have hneg : η * backtrackingStep f θ₀ η ν x p * ⟪gradient f x, p⟫ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hη0 hθ) hdesc
  linarith

/-- Minimality of backtracking: if `backtrackingStep f θ₀ η ν x p < θ₀`, then the preceding trial
step `θ / ν ≤ θ₀` violates the Armijo sufficient-decrease condition. -/
theorem backtrackingStep_div_nu_gt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} {θ₀ η ν : ℝ}
    (hθ₀ : 0 < θ₀) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hlt : backtrackingStep f θ₀ η ν x p < θ₀) :
    let θ := backtrackingStep f θ₀ η ν x p / ν
    θ ≤ θ₀ ∧ f x + η * θ * ⟪gradient f x, p⟫ < f (x + θ • p) := by
  classical
  dsimp only
  have hex : ∃ j : ℕ,
      f (x + (θ₀ * ν ^ j) • p) ≤ f x + η * (θ₀ * ν ^ j) * ⟪gradient f x, p⟫ := by
    by_contra hno
    rw [backtrackingStep_def] at hlt
    split_ifs at hlt
    exact lt_irrefl θ₀ hlt
  have hstep : backtrackingStep f θ₀ η ν x p = θ₀ * ν ^ Nat.find hex := by
    rw [backtrackingStep_def]
    split_ifs
    rfl
  have hk_pos : 0 < Nat.find hex := by
    by_contra hk0
    have hk_zero : Nat.find hex = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hstep, hk_zero, pow_zero, mul_one] at hlt
    exact lt_irrefl θ₀ hlt
  have hdiv : backtrackingStep f θ₀ η ν x p / ν = θ₀ * ν ^ (Nat.find hex - 1) := by
    rw [hstep]
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ, ← mul_assoc]
    exact mul_div_cancel_right₀ _ hν0.ne'
  rw [hdiv]
  refine ⟨mul_le_of_le_one_right hθ₀.le (pow_le_one₀ hν0.le hν1.le), ?_⟩
  have hmin : Nat.find hex - 1 < Nat.find hex := by omega
  have hnot := Nat.find_min hex hmin
  linarith

/-- For any differentiable `f` at `x` when `p = 0 ∨ ⟪gradient f x, p⟫ < 0`,
`Optimization.armijoBacktrackingStep` satisfies the Armijo sufficient-decrease inequality. -/
theorem armijoBacktrackingStep_le_of_zero_or_descent {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) {η ν : ℝ}
    (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1) (hp : p = 0 ∨ ⟪gradient f x, p⟫ < 0) :
    let θ := armijoBacktrackingStep f (gradient f) ν η x p
    f (x + θ • p) ≤ f x + η * θ * ⟪gradient f x, p⟫ := by
  simpa only [← backtrackingStep_one_eq_armijoBacktrackingStep] using
    backtrackingStep_le_of_zero_or_descent hf one_pos hη1 hν0 hν1 hp

/-- Along a strict descent direction `⟪gradient f x, p⟫ < 0` with `η < 1` and `0 < ν < 1`,
`Optimization.armijoBacktrackingStep` satisfies `Optimization.SatisfiesArmijo`. -/
theorem armijoBacktrackingStep_satisfiesArmijo_of_descent {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) {η ν : ℝ}
    (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1) (hdesc : ⟪gradient f x, p⟫ < 0) :
    SatisfiesArmijo (fun t : ℝ ↦ f (x + t • p)) η
      (armijoBacktrackingStep f (gradient f) ν η x p) := by
  simpa only [← backtrackingStep_one_eq_armijoBacktrackingStep] using
    backtrackingStep_satisfiesArmijo_of_descent hf one_pos hη1 hν0 hν1 hdesc

/-- Strict decrease `f (x + θ • p) < f x` for `Optimization.armijoBacktrackingStep` along any
strict descent direction `⟪gradient f x, p⟫ < 0`. -/
theorem armijoBacktrackingStep_strict_decrease {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) {η ν : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1) (hdesc : ⟪gradient f x, p⟫ < 0) :
    f (x + armijoBacktrackingStep f (gradient f) ν η x p • p) < f x := by
  simpa only [← backtrackingStep_one_eq_armijoBacktrackingStep] using
    backtrackingStep_strict_decrease hf one_pos hη0 hη1 hν0 hν1 hdesc

/-- Minimality of backtracking: if `armijoBacktrackingStep f (gradient f) ν η x p < 1`, then the
preceding trial step `θ / ν ≤ 1` violates the Armijo sufficient-decrease condition. -/
theorem armijoBacktrackingStep_div_nu_gt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} {η ν : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1)
    (hlt1 : armijoBacktrackingStep f (gradient f) ν η x p < 1) :
    let θ := armijoBacktrackingStep f (gradient f) ν η x p / ν
    θ ≤ 1 ∧ f x + η * θ * ⟪gradient f x, p⟫ < f (x + θ • p) := by
  simpa only [← backtrackingStep_one_eq_armijoBacktrackingStep] using
    backtrackingStep_div_nu_gt one_pos hν0 hν1 (by
      simpa only [backtrackingStep_one_eq_armijoBacktrackingStep] using hlt1)

end LineSearch

/-! ### 3. Unified INTHOP Trajectory Specification -/

section Trajectory

variable {n : ℕ}

/-- Unified trajectory predicate capturing sequences generated by fixed and adaptive INTHOP
algorithms (`INTHOP:F`, `INTHOP:A1`, and `INTHOP:A2`) with arbitrary initial Armijo trial step
`θ₀ > 0` and per-iteration regularization scale `gTilde k > 0`. -/
structure IsInthopTrajectory (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ θ₀ η ν : ℝ)
    (x center : ℕ → EuclideanSpace ℝ (Fin n)) (gTilde α θ : ℕ → ℝ) : Prop where
  /-- Positivity of regularization multiplier `c₁`. -/
  c₁_pos : 0 < c₁
  /-- Positivity of gradient-scale damping parameter `gTilde k`. -/
  gTilde_pos : ∀ k, 0 < gTilde k
  /-- Positivity of initial Armijo trial step `θ₀`. -/
  θ₀_pos : 0 < θ₀
  /-- Positivity of Armijo parameter `η`. -/
  η_pos : 0 < η
  /-- Upper bound `η < 1` on Armijo parameter. -/
  η_lt_one : η < 1
  /-- Positivity of backtracking contraction factor `ν`. -/
  ν_pos : 0 < ν
  /-- Contraction bound `ν < 1` on backtracking factor. -/
  ν_lt_one : ν < 1
  /-- Nonnegativity of convexification shift `α k`. -/
  α_nonneg : ∀ k, 0 ≤ α k
  /-- Positive semidefiniteness of `∇²f(x_t) + 2α_t I` at the active interval center. -/
  hessian_posSemidef :
    ∀ k, (hessianMatrix f (center k) + (2 * α k) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
  /-- Every active interval center `center k` is a previously visited iterate `x j` (`j ≤ k`). -/
  center_mem_prefix : ∀ k, ∃ j ≤ k, center k = x j
  /-- Step length `θ k` is computed by backtracking Armijo line search starting at `θ₀`. -/
  step_eq : ∀ k, θ k = backtrackingStep f θ₀ η ν (x k)
    (inthopDirection f (x k) (inthopRegHessian f (center k) (α k) c₁ (gTilde k)))
  /-- Iterate update `x (k + 1) = x k + θ k • p k`. -/
  iterate_succ : ∀ k, x (k + 1) = x k + θ k •
    inthopDirection f (x k) (inthopRegHessian f (center k) (α k) c₁ (gTilde k))

namespace IsInthopTrajectory

/-- Search direction `p k = -(∇²H_t)⁻¹ g_k` at iteration `k` along an INTHOP trajectory. -/
@[nolint defsWithUnderscore]
def direction {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (_h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  inthopDirection f (x k) (inthopRegHessian f (center k) (α k) c₁ (gTilde k))

/-- Definitional expansion of `IsInthopTrajectory.direction`. -/
theorem direction_def {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ) (k : ℕ) :
    h.direction k =
      inthopDirection f (x k) (inthopRegHessian f (center k) (α k) c₁ (gTilde k)) := by rfl

/-- Either `h.direction k = 0` or `⟪gradient f (x k), h.direction k⟫ < 0`. -/
theorem direction_eq_zero_or_descent {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ) (k : ℕ) :
    h.direction k = 0 ∨ ⟪gradient f (x k), h.direction k⟫ < 0 := by
  rw [h.direction_def]
  by_cases hg : gradient f (x k) = 0
  · left
    ext i
    simp [inthopDirection_ofLp, hg]
  · exact Or.inr (inner_gradient_inthopDirection_inthopRegHessian_lt_zero
      (h.hessian_posSemidef k) h.c₁_pos (h.gTilde_pos k) hg)

/-- Nonpositivity of directional derivative `⟪gradient f (x k), h.direction k⟫ ≤ 0`. -/
theorem inner_gradient_direction_nonpos {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ) (k : ℕ) :
    ⟪gradient f (x k), h.direction k⟫ ≤ 0 := by
  rcases h.direction_eq_zero_or_descent k with h0 | hlt
  · simp [h0]
  · exact hlt.le

/-- Armijo sufficient-decrease inequality at iteration `k`. -/
theorem armijo_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : Differentiable ℝ f) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) + η * θ k * ⟪gradient f (x k), h.direction k⟫ := by
  rw [h.iterate_succ k, h.step_eq k, ← h.direction_def k]
  exact backtrackingStep_le_of_zero_or_descent (hf (x k)) h.θ₀_pos h.η_lt_one h.ν_pos h.ν_lt_one
    (h.direction_eq_zero_or_descent k)

/-- Stepwise monotonicity `f (x (k + 1)) ≤ f (x k)` along any differentiable INTHOP trajectory. -/
theorem objective_le_succ {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : Differentiable ℝ f) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  have harm := h.armijo_le hf k
  have hθ : 0 < θ k := by
    rw [h.step_eq k]
    exact backtrackingStep_pos h.θ₀_pos h.ν_pos _ _
  have hnp : η * θ k * ⟪gradient f (x k), h.direction k⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos h.η_pos hθ).le (h.inner_gradient_direction_nonpos k)
  linarith

/-- Objective sequence `k ↦ f (x k)` is antitone along any differentiable INTHOP trajectory. -/
theorem objective_antitone {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : Differentiable ℝ f) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le (h.objective_le_succ hf)

end IsInthopTrajectory

end Trajectory

end

end Papers.arxiv_2510_22342
