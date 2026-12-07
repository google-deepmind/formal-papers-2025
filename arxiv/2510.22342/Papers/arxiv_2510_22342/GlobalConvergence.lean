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

public import Papers.arxiv_2510_22342.LineSearch

import PaperLib.Optimization.FirstOrder.QuasiNewton
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Convergence of Interval-Hessian Optimization (INTHOP)

Formalization of the global convergence analysis for INTHOP trajectories on `C²` nonconvex
objectives under compact iterate containment: uniform gradient norm bounds, spectral norm bounds on
the inverse regularized interval Hessian, search direction norm bounds, compact tube containment
and uniform Hessian operator-norm bounds, positive Armijo backtracking step-length lower bounds,
quantitative per-iteration objective decrease, convergence `‖∇f(x_k)‖ → 0`, existence of a
stationary accumulation point, genuine counterexamples to unguarded source statements, and a
two-dimensional nonconvex convergence witness, verified under standard Lean axioms.

## Main declarations

* **Compact containment & search-direction bounds**:
  `Papers.arxiv_2510_22342.exists_grad_norm_bound_of_isCompact`,
  `l2_opNorm_inv_inthopRegHessian_le_inv_minEigenvalue_add`,
  `l2_opNorm_inv_inthopRegHessian_le`, `IsInthopTrajectory.norm_direction_le_grad_div`,
  `IsInthopTrajectory.norm_direction_le`.
* **Compact tube & Hessian operator-norm bound**:
  `Papers.arxiv_2510_22342.IsInthopTrajectory.mem_compact_tube`,
  `exists_hessian_opNorm_bound_on_tube`.
* **Second-order Taylor & Armijo step-length lower bound**:
  `Papers.arxiv_2510_22342.second_order_taylor_upper_bound`,
  `IsInthopTrajectory.armijo_margin_ge`, `IsInthopTrajectory.min_le_step_length`.
* **Per-iteration objective decrease**:
  `Papers.arxiv_2510_22342.IsInthopTrajectory.objective_decrease_ge_grad_sq`,
  `IsInthopTrajectory.objective_decrease_ge`,
  `IsInthopTrajectory.objective_decrease_ge_of_alpha_le`,
  `IsInthopTrajectory.objective_decrease_ge_of_two_alpha_le`.
* **Global convergence & stationary cluster point**:
  `Papers.arxiv_2510_22342.IsInthopTrajectory.tendsto_grad_norm_zero`,
  `IsInthopTrajectory.exists_stationary_clusterPt`.
* **Counterexamples & two-dimensional nonconvex witness**:
  `Papers.arxiv_2510_22342.counterexample_grad_ne_zero_not_uniform_lower_bound`,
  `counterexample_differencelemma_undefined_b`,
  `counterexample_unbounded_alpha_no_convergence`,
  `nonconvexDoubleWell`, `nonconvexDoubleWell_trajectory_converges`.

## Source correspondence

Anchored to `Version1.tex` (`arXiv:2510.22342v4`):
- `L685–695` (`Assumption 1`): compact
  containment and gradient norm upper bound (`exists_grad_norm_bound_of_isCompact`).
- `L702–727`: inverse regularized Hessian norm bound and search
  direction norm bounds (`l2_opNorm_inv_inthopRegHessian_le_inv_minEigenvalue_add`,
  `l2_opNorm_inv_inthopRegHessian_le`, `IsInthopTrajectory.norm_direction_le_grad_div`,
  `IsInthopTrajectory.norm_direction_le`).
- `L761–766`: compact tube `S + closedBall 0 D` containment and Hessian
  spectral-norm bound (`IsInthopTrajectory.mem_compact_tube`,
  `exists_hessian_opNorm_bound_on_tube`).
- `L770–815` (`Lemma 2`, `Eqs. (4.7)–(4.10)`):
  second-order Taylor upper bound, Armijo margin inequality, and positive step-length lower bound
  (`second_order_taylor_upper_bound`, `IsInthopTrajectory.armijo_margin_ge`,
  `IsInthopTrajectory.min_le_step_length`).
- `L820–847`: per-iteration objective decrease lower bounds
  (`IsInthopTrajectory.objective_decrease_ge_grad_sq`,
  `IsInthopTrajectory.objective_decrease_ge`,
  `IsInthopTrajectory.objective_decrease_ge_of_alpha_le`,
  `IsInthopTrajectory.objective_decrease_ge_of_two_alpha_le`).
- `L851–871`, `L128`, `L678`: global gradient-norm convergence to zero and
  existence of a stationary accumulation point (`IsInthopTrajectory.tendsto_grad_norm_zero`,
  `IsInthopTrajectory.exists_stationary_clusterPt`).

## Formalization Notes

1. **Invalid deduction `∀ k, ‖g_k‖ ≠ 0 ⟹ ∃ ε > 0, ∀ k, ‖g_k‖ ≥ ε` (`arXiv:2510.22342v4`,
   `L688–691`)**: On a non-terminating convergent trajectory with
   `‖g_k‖ → 0`, `‖g_k‖ ≠ 0` for all `k` cannot yield a uniform positive lower bound `ε`. Proved
   on a genuine `IsInthopTrajectory` in `counterexample_grad_ne_zero_not_uniform_lower_bound`; the
   per-step decrease bound only requires `ε ≤ ‖g_k‖` at the single index `k` (as actually used on
   `J_{k, ε}` in `L858–867`).
2. **Undefined constant `b` in `Lemma 3` (`L823`, `L866–867`) vs `A + 2α + c₁ g̃`
   in its proof (`L839–844`), and implicit upper bound on `α_k` in `L866–870`**: The proof of
   `Lemma 3` establishes denominator `A + 2 α_k + c₁ g̃`, whereas the statement
   prints `(1 + b) A + c₁ g̃` with `b` undefined (`counterexample_differencelemma_undefined_b`),
   and summing uniformly over `J_{k, ε}` in `L866–869` requires `α_k` to be bounded above
   (satisfied whenever interval widths are bounded on compact `S`, while unbounded `α_k = 2 ^ k`
   prevents convergence in `counterexample_unbounded_alpha_no_convergence`).
-/

public section

open Filter Matrix Optimization PaperLib.Optimization Set Topology
open scoped ContDiff Matrix.Norms.L2Operator Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_22342

noncomputable section

/-! ### 1. Compact Containment and Gradient Norm Upper Bound -/

section GradientBound

variable {n : ℕ}

/-- If a `C¹` objective `f` is evaluated along a sequence `x` contained in a compact set `S`, then
`‖gradient f (x k)‖` is uniformly bounded above by a positive constant `G`. -/
theorem exists_grad_norm_bound_of_isCompact {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hS : IsCompact S) (hx : ∀ k, x k ∈ S) :
    ∃ G > 0, ∀ k, ‖gradient f (x k)‖ ≤ G := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    (hf.continuous_gradient one_ne_zero).continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun k ↦ ?_⟩
  exact (hC (x k) (hx k)).trans (le_max_left C 1)

end GradientBound

/-! ### 2. Inverse Regularized Hessian and Search Direction Norm Bounds -/

section DirectionBounds

variable {n : ℕ}

/-- Shifted-eigenvalue bound `‖(inthopRegHessian f xt α c₁ gTilde)⁻¹‖ ≤
1 / (minEigenvalue (∇²f(xt) + 2α I) + c₁ * gTilde)` when `∇²f(xt) + 2α I` is positive semidefinite
and `c₁, gTilde > 0`. -/
theorem l2_opNorm_inv_inthopRegHessian_le_inv_minEigenvalue_add [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xt : EuclideanSpace ℝ (Fin n)} {α c₁ gTilde : ℝ}
    (hpsd : (hessianMatrix f xt + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hc₁ : 0 < c₁) (hgT : 0 < gTilde) :
    ‖(inthopRegHessian f xt α c₁ gTilde)⁻¹‖ ≤
      1 / (Matrix.minEigenvalue
        (hessianMatrix f xt + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) + c₁ * gTilde) := by
  have hpd := posDef_inthopRegHessian hpsd hc₁ hgT
  rw [hpd.l2_opNorm_inv_eq_inv_minEigenvalue,
    ← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hpd.isHermitian,
    inthopRegHessian_eq_add_smul_one, add_smul, ← add_assoc, Matrix.minEigenvalue_add_smul_one,
    one_div]

/-- Spectral operator-norm bound `‖(inthopRegHessian f xt α c₁ gTilde)⁻¹‖ ≤ 1 / (c₁ * gTilde)`
when `∇²f(xt) + 2α I` is positive semidefinite and `c₁, gTilde > 0`. -/
theorem l2_opNorm_inv_inthopRegHessian_le [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xt : EuclideanSpace ℝ (Fin n)} {α c₁ gTilde : ℝ}
    (hpsd : (hessianMatrix f xt + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hc₁ : 0 < c₁) (hgT : 0 < gTilde) :
    ‖(inthopRegHessian f xt α c₁ gTilde)⁻¹‖ ≤ 1 / (c₁ * gTilde) := by
  rw [inthopRegHessian_def]
  exact l2_opNorm_inv_alphaBBRegHessian_le hpsd (mul_pos hc₁ hgT)

/-- Pointwise search-direction norm bound
`‖h.direction k‖ ≤ ‖gradient f (x k)‖ / (c₁ * gTilde k)` along any INTHOP trajectory in positive
dimension. -/
theorem IsInthopTrajectory.norm_direction_le_grad_div [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ) (k : ℕ) :
    ‖h.direction k‖ ≤ ‖gradient f (x k)‖ / (c₁ * gTilde k) := by
  rw [h.direction_def]
  exact norm_inthopDirection_inthopRegHessian_le (x k) (h.hessian_posSemidef k) h.c₁_pos
    (h.gTilde_pos k)

/-- Uniform search-direction norm bound `‖h.direction k‖ ≤ G / (c₁ * gMin)` whenever
`∀ k, ‖gradient f (x k)‖ ≤ G` and `0 < gMin ≤ gTilde k`. -/
theorem IsInthopTrajectory.norm_direction_le [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν G gMin : ℝ}
    {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hG : ∀ k, ‖gradient f (x k)‖ ≤ G) (hgMin : 0 < gMin) (hgT : ∀ k, gMin ≤ gTilde k) (k : ℕ) :
    ‖h.direction k‖ ≤ G / (c₁ * gMin) := by
  have h1 : ‖h.direction k‖ ≤ G / (c₁ * gTilde k) :=
    (h.norm_direction_le_grad_div k).trans
      (div_le_div_of_nonneg_right (hG k) (mul_pos h.c₁_pos (h.gTilde_pos k)).le)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG k)
  have hcg : c₁ * gMin ≤ c₁ * gTilde k := mul_le_mul_of_nonneg_left (hgT k) h.c₁_pos.le
  exact h1.trans (div_le_div_of_nonneg_left hG0 (mul_pos h.c₁_pos hgMin) hcg)

end DirectionBounds

/-! ### 3. Compact Tube Containment and Hessian Spectral-Norm Bound -/

section CompactTube

variable {n : ℕ}

/-- Every line-search point `x k + θ' • h.direction k` with `θ' ∈ [0, θ₀]` and every active center
`center k` lies in the tube `S + Metric.closedBall 0 (θ₀ * (G / (c₁ * gMin)))`. -/
theorem IsInthopTrajectory.mem_compact_tube [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν G gMin : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x center : ℕ → EuclideanSpace ℝ (Fin n)}
    {gTilde α θ : ℕ → ℝ} (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hx : ∀ k, x k ∈ S) (hG : ∀ k, ‖gradient f (x k)‖ ≤ G)
    (hgMin : 0 < gMin) (hgT : ∀ k, gMin ≤ gTilde k) (k : ℕ) :
    (∀ θ' ∈ Set.Icc (0 : ℝ) θ₀,
      x k + θ' • h.direction k ∈
        S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ₀ * (G / (c₁ * gMin)))) ∧
      center k ∈
        S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ₀ * (G / (c₁ * gMin))) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hD0 : 0 ≤ θ₀ * (G / (c₁ * gMin)) :=
    mul_nonneg h.θ₀_pos.le (div_nonneg hG0 (mul_pos h.c₁_pos hgMin).le)
  refine ⟨fun θ' hθ' ↦ ?_, ?_⟩
  · rw [Set.mem_add]
    refine ⟨x k, hx k, θ' • h.direction k, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ'.1]
    exact mul_le_mul hθ'.2 (h.norm_direction_le hG hgMin hgT k) (norm_nonneg _) h.θ₀_pos.le
  · obtain ⟨j, _, hcj⟩ := h.center_mem_prefix k
    rw [Set.mem_add]
    refine ⟨x j, hx j, 0, ?_, by simp [hcj]⟩
    simpa using hD0

/-- For any `C²` objective `f`, compact set `S`, and radius `D`, the thickened tube
`S + Metric.closedBall 0 D` is compact and `‖hessianMatrix f z‖` admits a positive uniform upper
bound `A` across the tube. -/
theorem exists_hessian_opNorm_bound_on_tube {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hf : ContDiff ℝ 2 f) (hS : IsCompact S) (D : ℝ) :
    IsCompact (S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D) ∧
      ∃ A > 0, ∀ z ∈ S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D,
        ‖hessianMatrix f z‖ ≤ A := by
  have hK : IsCompact (S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) D) :=
    hS.add (isCompact_closedBall 0 D)
  have heq : (fun z ↦ ‖hessianMatrix f z‖) = fun z ↦ ‖fderiv ℝ (gradient f) z‖ := by
    funext z
    have hd1 : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
      Filter.Eventually.of_forall fun y ↦ (hf.differentiable (by decide)) y
    have hd2 : DifferentiableAt ℝ (gradient f) z :=
      ((hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero) z
    rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_hessianMatrix hd1 hd2,
      TauCeti.fderiv_gradient]
  have hcont : Continuous (fun z ↦ ‖hessianMatrix f z‖) := by
    rw [heq]
    exact continuous_norm.comp
      (continuous_iff_continuousAt.mpr fun z ↦ hf.contDiffAt.continuousAt_fderiv_gradient le_rfl)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨hK, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun z hz ↦ ?_⟩
  have hzC := hC z hz
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hzC
  exact hzC.trans (le_max_left C 1)

end CompactTube

/-! ### 4. Second-Order Taylor Bound and Positive Step-Length Lower Bound -/

section StepLengthBound

variable {n : ℕ}

private lemma euclidean_inner_eq_dotProduct' (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dotProduct_mulVec_le_opNorm_sq (M : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    p.ofLp ⬝ᵥ (M *ᵥ p.ofLp) ≤ ‖M‖ * ‖p‖ ^ 2 := by
  let q : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M p
  have hq : q.ofLp = M *ᵥ p.ofLp := by
    ext i
    simp [q]
  rw [← hq, ← euclidean_inner_eq_dotProduct']
  calc
    ⟪p, q⟫ ≤ ‖p‖ * ‖q‖ := real_inner_le_norm p q
    _ ≤ ‖p‖ * (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ * ‖p‖) :=
      mul_le_mul_of_nonneg_left
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M).le_opNorm p) (norm_nonneg p)
    _ = ‖M‖ * ‖p‖ ^ 2 := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      ring

private lemma nonpos_of_hasDerivAt_nonpos_on_Icc {g g' : ℝ → ℝ} {t : ℝ}
    (hg0 : g 0 = 0) (hd : ∀ s, HasDerivAt g (g' s) s)
    (hnonpos : ∀ s ∈ Set.Icc (0 : ℝ) t, g' s ≤ 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) t, g s ≤ 0 := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · exact hg0.le
  · have hcont : ContinuousOn g (Set.Icc 0 s) :=
      fun r _ ↦ (hd r).continuousAt.continuousWithinAt
    have hd_oo : ∀ r ∈ Set.Ioo (0 : ℝ) s, HasDerivAt g (g' r) r := fun r _ ↦ hd r
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hs_pos hcont hd_oo
    have hc_mem : c ∈ Set.Icc (0 : ℝ) t := ⟨hc.1.le, hc.2.le.trans hs.2⟩
    have hc_le : g' c ≤ 0 := hnonpos c hc_mem
    rw [hg0, sub_zero, sub_zero] at hc_eq
    have hmul : g s = g' c * s := ((eq_div_iff hs_pos.ne').mp hc_eq).symm
    exact hmul ▸ mul_nonpos_of_nonpos_of_nonneg hc_le hs_pos.le

/-- Second-order Taylor upper bound along a line segment: if `f` is `C²` and `‖hessianMatrix f y‖
≤ A` along `{z + s • p | s ∈ [0, t]}` (`0 ≤ t`), then
`f (z + t • p) - f z - t * ⟪gradient f z, p⟫ ≤ (1 / 2) * t ^ 2 * A * ‖p‖ ^ 2`. -/
theorem second_order_taylor_upper_bound {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {z p : EuclideanSpace ℝ (Fin n)} {t A : ℝ}
    (hf : ContDiff ℝ 2 f) (ht : 0 ≤ t) (hseg : ∀ s ∈ Set.Icc (0 : ℝ) t, z + s • p ∈ K)
    (hA : ∀ y ∈ K, ‖hessianMatrix f y‖ ≤ A) :
    f (z + t • p) - f z - t * ⟪gradient f z, p⟫ ≤ (1 / 2 : ℝ) * t ^ 2 * A * ‖p‖ ^ 2 := by
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ z + r • p) p s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const p).const_add z
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  have hdg : Differentiable ℝ (gradient f) :=
    (hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  let φ : ℝ → ℝ := fun s ↦ f (z + s • p) - f z - s * ⟪gradient f z, p⟫
  let φ' : ℝ → ℝ := fun s ↦ ⟪gradient f (z + s • p) - gradient f z, p⟫
  have hdφ : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have hf' := hasGradientAt_iff_hasFDerivAt.mp (hdf (z + s • p)).hasGradientAt
    have hcomp : HasDerivAt (fun r : ℝ ↦ f (z + r • p))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (z + s • p))) p) s :=
      hf'.comp_hasDerivAt s (hline s)
    have h1 : HasDerivAt (fun r : ℝ ↦ f (z + r • p)) ⟪gradient f (z + s • p), p⟫ s := by
      simpa only [InnerProductSpace.toDual_apply_apply] using hcomp
    have h2 : HasDerivAt (fun r : ℝ ↦ r * ⟪gradient f z, p⟫) ⟪gradient f z, p⟫ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪gradient f z, p⟫
    convert (h1.sub_const (f z)).sub h2 using 1
    dsimp only [φ']
    rw [inner_sub_left]
  have hdφ' : ∀ s : ℝ,
      HasDerivAt φ' (p.ofLp ⬝ᵥ (hessianMatrix f (z + s • p) *ᵥ p.ofLp)) s := fun s ↦ by
    have hgf : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) (z + s • p))
        ((fun r : ℝ ↦ z + r • p) s) :=
      (hdg (z + s • p)).hasFDerivAt
    have hg_comp := (hgf.comp_hasDerivAt s (hline s)).sub_const (gradient f z)
    have hinn := hg_comp.inner ℝ (hasDerivAt_const s p)
    rw [inner_zero_right, zero_add, TauCeti.fderiv_gradient,
      inner_hessianOperator_self_eq_dotProduct] at hinn
    exact hinn
  let g : ℝ → ℝ := fun s ↦ φ' s - A * ‖p‖ ^ 2 * s
  have hdg_s : ∀ s : ℝ, HasDerivAt g
      (p.ofLp ⬝ᵥ (hessianMatrix f (z + s • p) *ᵥ p.ofLp) - A * ‖p‖ ^ 2) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ A * ‖p‖ ^ 2 * r) (A * ‖p‖ ^ 2) s := by
      simpa using (hasDerivAt_id s).const_mul (A * ‖p‖ ^ 2)
    exact (hdφ' s).sub hlin
  have hg_le : ∀ s ∈ Set.Icc (0 : ℝ) t, g s ≤ 0 := by
    refine nonpos_of_hasDerivAt_nonpos_on_Icc ?_ hdg_s fun s hs ↦ ?_
    · simp [g, φ']
    · have hquad := dotProduct_mulVec_le_opNorm_sq (hessianMatrix f (z + s • p)) p
      have hnorm : ‖hessianMatrix f (z + s • p)‖ ≤ A := hA _ (hseg s hs)
      have hmul : ‖hessianMatrix f (z + s • p)‖ * ‖p‖ ^ 2 ≤ A * ‖p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
      linarith
  let ψ : ℝ → ℝ := fun s ↦ φ s - (1 / 2 : ℝ) * A * ‖p‖ ^ 2 * s ^ 2
  have hdψ : ∀ s : ℝ, HasDerivAt ψ (g s) s := fun s ↦ by
    have hq : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * A * ‖p‖ ^ 2 * r ^ 2) (A * ‖p‖ ^ 2 * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * A * ‖p‖ ^ 2) using 1
      ring
    exact (hdφ s).sub hq
  have hψt : ψ t ≤ 0 := by
    refine nonpos_of_hasDerivAt_nonpos_on_Icc ?_ hdψ hg_le t ⟨ht, le_rfl⟩
    simp [ψ, φ]
  dsimp only [ψ, φ] at hψt
  linarith [show (1 / 2 : ℝ) * A * ‖p‖ ^ 2 * t ^ 2 = (1 / 2 : ℝ) * t ^ 2 * A * ‖p‖ ^ 2 by ring]

/-- Quantitative Armijo margin lower bound along `[0, θ₀]` for an INTHOP trajectory:
`(1 - η) * t * (c₁ * gMin - t * A / (2 * (1 - η))) * ‖h.direction k‖ ^ 2 ≤
f (x k) - f (x k + t • h.direction k) + η * t * ⟪gradient f (x k), h.direction k⟫`. -/
theorem IsInthopTrajectory.armijo_margin_ge [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν G gMin A : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x center : ℕ → EuclideanSpace ℝ (Fin n)}
    {gTilde α θ : ℕ → ℝ} (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : ContDiff ℝ 2 f) (hx : ∀ k, x k ∈ S) (hG : ∀ k, ‖gradient f (x k)‖ ≤ G)
    (hgMin : 0 < gMin) (hgT : ∀ k, gMin ≤ gTilde k)
    (hA : ∀ y ∈ S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ₀ * (G / (c₁ * gMin))),
      ‖hessianMatrix f y‖ ≤ A)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) θ₀) :
    (1 - η) * t * (c₁ * gMin - t * A / (2 * (1 - η))) * ‖h.direction k‖ ^ 2 ≤
      f (x k) - f (x k + t • h.direction k) + η * t * ⟪gradient f (x k), h.direction k⟫ := by
  set p := h.direction k
  have htaylor := second_order_taylor_upper_bound hf ht.1
    (fun s hs ↦ (h.mem_compact_tube hx hG hgMin hgT k).1 s ⟨hs.1, hs.2.trans ht.2⟩) hA
  let H := inthopRegHessian f (center k) (α k) c₁ (gTilde k)
  have hpd : H.PosDef :=
    posDef_inthopRegHessian (h.hessian_posSemidef k) h.c₁_pos (h.gTilde_pos k)
  have hHp : H *ᵥ p.ofLp = -(gradient f (x k)).ofLp := by
    rw [show p = inthopDirection f (x k) H from h.direction_def k]
    exact mulVec_inthopDirection (isUnit_iff_ne_zero.mpr hpd.det_pos.ne')
  have hgp : -⟪gradient f (x k), p⟫ = p.ofLp ⬝ᵥ (H *ᵥ p.ofLp) := by
    rw [euclidean_inner_eq_dotProduct', dotProduct_comm,
      show (gradient f (x k)).ofLp = -(H *ᵥ p.ofLp) by simp [hHp], dotProduct_neg, neg_neg]
  have hH_split : H =
      (hessianMatrix f (center k) + (2 * α k) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (c₁ * gTilde k) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [H]
    rw [inthopRegHessian_eq_add_smul_one, add_smul, add_assoc]
  have hpsd_quad : 0 ≤ p.ofLp ⬝ᵥ
      ((hessianMatrix f (center k) + (2 * α k) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ p.ofLp) := by
    simpa [star_trivial] using (h.hessian_posSemidef k).dotProduct_mulVec_nonneg p.ofLp
  have hp_sq : p.ofLp ⬝ᵥ p.ofLp = ‖p‖ ^ 2 := by
    rw [← euclidean_inner_eq_dotProduct', real_inner_self_eq_norm_sq]
  have hcurv : c₁ * gMin * ‖p‖ ^ 2 ≤ -⟪gradient f (x k), p⟫ := by
    rw [hgp, hH_split, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hp_sq]
    have hgm : c₁ * gMin * ‖p‖ ^ 2 ≤ c₁ * gTilde k * ‖p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgT k) h.c₁_pos.le) (sq_nonneg _)
    linarith
  have hη_pos : 0 < 1 - η := sub_pos.mpr h.η_lt_one
  have hmul_curv : (1 - η) * t * (c₁ * gMin * ‖p‖ ^ 2) ≤
      -(1 - η) * t * ⟪gradient f (x k), p⟫ := by
    have h := mul_le_mul_of_nonneg_left hcurv (mul_nonneg hη_pos.le ht.1)
    linarith
  have halg : (1 - η) * t * (c₁ * gMin - t * A / (2 * (1 - η))) * ‖p‖ ^ 2 =
      (1 - η) * t * (c₁ * gMin * ‖p‖ ^ 2) - (1 / 2 : ℝ) * t ^ 2 * A * ‖p‖ ^ 2 := by
    have hne : 2 * (1 - η) ≠ 0 := mul_ne_zero two_ne_zero hη_pos.ne'
    field_simp [hne]
  linarith

/-- Uniform positive lower bound on the backtracking Armijo step length along an INTHOP trajectory:
`min θ₀ (2 * (1 - η) * c₁ * gMin / A * ν) ≤ θ k`. -/
theorem IsInthopTrajectory.min_le_step_length [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν G gMin A : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x center : ℕ → EuclideanSpace ℝ (Fin n)}
    {gTilde α θ : ℕ → ℝ} (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : ContDiff ℝ 2 f) (hx : ∀ k, x k ∈ S) (hG : ∀ k, ‖gradient f (x k)‖ ≤ G)
    (hgMin : 0 < gMin) (hgT : ∀ k, gMin ≤ gTilde k) (hA_pos : 0 < A)
    (hA : ∀ y ∈ S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ₀ * (G / (c₁ * gMin))),
      ‖hessianMatrix f y‖ ≤ A)
    (k : ℕ) :
    min θ₀ (2 * (1 - η) * c₁ * gMin / A * ν) ≤ θ k := by
  by_cases h0 : θ₀ ≤ θ k
  · exact (min_le_left _ _).trans h0
  · push Not at h0
    have hstep : backtrackingStep f θ₀ η ν (x k) (h.direction k) < θ₀ := by
      rw [h.direction_def k, ← h.step_eq k]
      exact h0
    obtain ⟨ht_le, hviol⟩ :=
      backtrackingStep_div_nu_gt h.θ₀_pos h.ν_pos h.ν_lt_one hstep
    set t := θ k / ν
    have ht_eq : backtrackingStep f θ₀ η ν (x k) (h.direction k) / ν = t := by
      rw [h.direction_def k, ← h.step_eq k]
    rw [ht_eq] at ht_le hviol
    have hθ_pos : 0 < θ k := by
      rw [h.step_eq k]
      exact backtrackingStep_pos h.θ₀_pos h.ν_pos _ _
    have ht_pos : 0 < t := div_pos hθ_pos h.ν_pos
    have hmargin := h.armijo_margin_ge hf hx hG hgMin hgT hA k ⟨ht_pos.le, ht_le⟩
    have hlt_zero :
        (1 - η) * t * (c₁ * gMin - t * A / (2 * (1 - η))) * ‖h.direction k‖ ^ 2 < 0 := by
      linarith
    have hη_pos : 0 < 1 - η := sub_pos.mpr h.η_lt_one
    have hfac_neg : c₁ * gMin - t * A / (2 * (1 - η)) < 0 := by
      by_contra hnonneg
      push Not at hnonneg
      have hge : 0 ≤
          (1 - η) * t * (c₁ * gMin - t * A / (2 * (1 - η))) * ‖h.direction k‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hη_pos.le ht_pos.le) hnonneg) (sq_nonneg _)
      linarith
    have h2η_pos : 0 < 2 * (1 - η) := mul_pos zero_lt_two hη_pos
    have hlt_tA : 2 * (1 - η) * (c₁ * gMin) < t * A := by
      have hsub : c₁ * gMin < t * A / (2 * (1 - η)) := sub_neg.mp hfac_neg
      have hmul := (lt_div_iff₀ h2η_pos).mp hsub
      linarith
    have hlt_t : 2 * (1 - η) * c₁ * gMin / A < t := by
      rw [div_lt_iff₀ hA_pos]
      linarith
    have hlt_θ : 2 * (1 - η) * c₁ * gMin / A * ν < θ k := by
      have hmul := (lt_div_iff₀ h.ν_pos).mp hlt_t
      linarith
    exact (min_le_right _ _).trans hlt_θ.le

end StepLengthBound

/-! ### 5. Per-Iteration Objective Decrease Lower Bounds -/

section ObjectiveDecrease

variable {n : ℕ}

/-- Quantitative per-iteration objective decrease in terms of `‖gradient f (x k)‖ ^ 2`:
`η * θMin * ‖gradient f (x k)‖ ^ 2 / (A + 2 * α k + c₁ * gTilde k) ≤ f (x k) - f (x (k + 1))`. -/
theorem IsInthopTrajectory.objective_decrease_ge_grad_sq [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν G gMin A : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x center : ℕ → EuclideanSpace ℝ (Fin n)}
    {gTilde α θ : ℕ → ℝ} (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : ContDiff ℝ 2 f) (hx : ∀ k, x k ∈ S) (hG : ∀ k, ‖gradient f (x k)‖ ≤ G)
    (hgMin : 0 < gMin) (hgT : ∀ k, gMin ≤ gTilde k) (hA_pos : 0 < A)
    (hA : ∀ y ∈ S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ₀ * (G / (c₁ * gMin))),
      ‖hessianMatrix f y‖ ≤ A)
    (k : ℕ) :
    let θMin := min θ₀ (2 * (1 - η) * c₁ * gMin / A * ν)
    η * θMin * ‖gradient f (x k)‖ ^ 2 / (A + 2 * α k + c₁ * gTilde k) ≤
      f (x k) - f (x (k + 1)) := by
  intro θMin
  have harm := h.armijo_le (hf.differentiable (by decide)) k
  have hstep_ge : θMin ≤ θ k := h.min_le_step_length hf hx hG hgMin hgT hA_pos hA k
  have hθMin_pos : 0 < θMin := by
    refine lt_min h.θ₀_pos ?_
    have hη_pos : 0 < 1 - η := sub_pos.mpr h.η_lt_one
    have hc₁ : 0 < c₁ := h.c₁_pos
    have hν : 0 < ν := h.ν_pos
    positivity
  have hdot := dotProduct_alphaBBRegHessian_neg_inv_mulVec_le
    (h.hessian_posSemidef k) (mul_pos h.c₁_pos (h.gTilde_pos k)) (gradient f (x k)).ofLp
  have hg_sq : (gradient f (x k)).ofLp ⬝ᵥ (gradient f (x k)).ofLp = ‖gradient f (x k)‖ ^ 2 := by
    rw [← euclidean_inner_eq_dotProduct', real_inner_self_eq_norm_sq]
  have hinn_eq : ⟪gradient f (x k), h.direction k⟫ =
      (gradient f (x k)).ofLp ⬝ᵥ
        (-((alphaBBRegHessian (hessianMatrix f (center k)) (α k) (c₁ * gTilde k))⁻¹ *ᵥ
          (gradient f (x k)).ofLp)) := by
    rw [euclidean_inner_eq_dotProduct', h.direction_def k, inthopDirection_ofLp,
      inthopRegHessian_def]
  rw [← hinn_eq, hg_sq] at hdot
  have hH_le : ‖hessianMatrix f (center k)‖ ≤ A :=
    hA (center k) (h.mem_compact_tube hx hG hgMin hgT k).2
  have hα0 : 0 ≤ α k := h.α_nonneg k
  have hcg_pos : 0 < c₁ * gTilde k := mul_pos h.c₁_pos (h.gTilde_pos k)
  have hden1_pos : 0 < ‖hessianMatrix f (center k)‖ + 2 * α k + c₁ * gTilde k := by
    linarith [norm_nonneg (hessianMatrix f (center k))]
  have hden_le : ‖hessianMatrix f (center k)‖ + 2 * α k + c₁ * gTilde k ≤
      A + 2 * α k + c₁ * gTilde k := by linarith
  have hdiv_le : ‖gradient f (x k)‖ ^ 2 / (A + 2 * α k + c₁ * gTilde k) ≤
      ‖gradient f (x k)‖ ^ 2 / (‖hessianMatrix f (center k)‖ + 2 * α k + c₁ * gTilde k) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden1_pos hden_le
  have hneg_inner : ‖gradient f (x k)‖ ^ 2 / (A + 2 * α k + c₁ * gTilde k) ≤
      -⟪gradient f (x k), h.direction k⟫ := by
    rw [neg_div] at hdot
    linarith
  have hθ_pos : 0 < θ k := hθMin_pos.trans_le hstep_ge
  have h1 : η * θMin * (‖gradient f (x k)‖ ^ 2 / (A + 2 * α k + c₁ * gTilde k)) ≤
      η * θ k * (‖gradient f (x k)‖ ^ 2 / (A + 2 * α k + c₁ * gTilde k)) := by
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (sq_nonneg _) (by linarith))
    exact mul_le_mul_of_nonneg_left hstep_ge h.η_pos.le
  have h2 : η * θ k * (‖gradient f (x k)‖ ^ 2 / (A + 2 * α k + c₁ * gTilde k)) ≤
      η * θ k * (-⟪gradient f (x k), h.direction k⟫) :=
    mul_le_mul_of_nonneg_left hneg_inner (mul_pos h.η_pos hθ_pos).le
  linarith [show η * θMin * ‖gradient f (x k)‖ ^ 2 / (A + 2 * α k + c₁ * gTilde k) =
      η * θMin * (‖gradient f (x k)‖ ^ 2 / (A + 2 * α k + c₁ * gTilde k)) by ring]

/-- Per-iteration sufficient decrease whenever `0 ≤ ε ≤ ‖gradient f (x k)‖`:
`η * ε ^ 2 * θMin / (A + 2 * α k + c₁ * gTilde k) ≤ f (x k) - f (x (k + 1))`. -/
theorem IsInthopTrajectory.objective_decrease_ge [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν G gMin A ε : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x center : ℕ → EuclideanSpace ℝ (Fin n)}
    {gTilde α θ : ℕ → ℝ} (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : ContDiff ℝ 2 f) (hx : ∀ k, x k ∈ S) (hG : ∀ k, ‖gradient f (x k)‖ ≤ G)
    (hgMin : 0 < gMin) (hgT : ∀ k, gMin ≤ gTilde k) (hA_pos : 0 < A)
    (hA : ∀ y ∈ S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ₀ * (G / (c₁ * gMin))),
      ‖hessianMatrix f y‖ ≤ A)
    {k : ℕ} (hε0 : 0 ≤ ε) (hε : ε ≤ ‖gradient f (x k)‖) :
    let θMin := min θ₀ (2 * (1 - η) * c₁ * gMin / A * ν)
    η * ε ^ 2 * θMin / (A + 2 * α k + c₁ * gTilde k) ≤ f (x k) - f (x (k + 1)) := by
  intro θMin
  have hbase := h.objective_decrease_ge_grad_sq hf hx hG hgMin hgT hA_pos hA k
  dsimp only at hbase
  have hθMin_nonneg : 0 ≤ θMin := by
    refine le_min h.θ₀_pos.le ?_
    have hη_pos : 0 < 1 - η := sub_pos.mpr h.η_lt_one
    have hc₁ : 0 < c₁ := h.c₁_pos
    have hν : 0 < ν := h.ν_pos
    positivity
  have hsq : ε ^ 2 ≤ ‖gradient f (x k)‖ ^ 2 := sq_le_sq' (by linarith) hε
  have hden_pos : 0 < A + 2 * α k + c₁ * gTilde k := by
    linarith [h.α_nonneg k, mul_pos h.c₁_pos (h.gTilde_pos k)]
  have hnum : η * ε ^ 2 * θMin ≤ η * θMin * ‖gradient f (x k)‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg h.η_pos.le hθMin_nonneg)
    linarith
  exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans hbase

private lemma mul_eps_sq_thetaMin_nonneg {c₁ θ₀ gMin η ν A ε : ℝ}
    (hc₁ : 0 < c₁) (hθ₀ : 0 < θ₀) (hgMin : 0 < gMin) (hη0 : 0 < η) (hη1 : η < 1)
    (hν : 0 < ν) (hA : 0 < A) :
    0 ≤ η * ε ^ 2 * min θ₀ (2 * (1 - η) * c₁ * gMin / A * ν) := by
  have hη_pos : 0 < 1 - η := sub_pos.mpr hη1
  have hθ : 0 ≤ min θ₀ (2 * (1 - η) * c₁ * gMin / A * ν) := le_min hθ₀.le (by positivity)
  exact mul_nonneg (mul_nonneg hη0.le (sq_nonneg ε)) hθ

/-- Uniform per-iteration decrease when `α k ≤ αMax`, `gTilde k ≤ gMax`, and
`0 ≤ ε ≤ ‖gradient f (x k)‖`. -/
theorem IsInthopTrajectory.objective_decrease_ge_of_alpha_le [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν G gMin gMax A αMax ε : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x center : ℕ → EuclideanSpace ℝ (Fin n)}
    {gTilde α θ : ℕ → ℝ} (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : ContDiff ℝ 2 f) (hx : ∀ k, x k ∈ S) (hG : ∀ k, ‖gradient f (x k)‖ ≤ G)
    (hgMin : 0 < gMin) (hgT : ∀ k, gMin ≤ gTilde k) (hA_pos : 0 < A)
    (hA : ∀ y ∈ S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ₀ * (G / (c₁ * gMin))),
      ‖hessianMatrix f y‖ ≤ A)
    {k : ℕ} (hα : α k ≤ αMax) (hgMax : gTilde k ≤ gMax)
    (hε0 : 0 ≤ ε) (hε : ε ≤ ‖gradient f (x k)‖) :
    let θMin := min θ₀ (2 * (1 - η) * c₁ * gMin / A * ν)
    η * ε ^ 2 * θMin / (A + 2 * αMax + c₁ * gMax) ≤ f (x k) - f (x (k + 1)) := by
  intro θMin
  have hbase := h.objective_decrease_ge hf hx hG hgMin hgT hA_pos hA hε0 hε
  dsimp only at hbase
  have hnum_nonneg := mul_eps_sq_thetaMin_nonneg (ε := ε) h.c₁_pos h.θ₀_pos hgMin h.η_pos
    h.η_lt_one h.ν_pos hA_pos
  have hden_pos : 0 < A + 2 * α k + c₁ * gTilde k := by
    linarith [h.α_nonneg k, mul_pos h.c₁_pos (h.gTilde_pos k)]
  have hc₁_g : c₁ * gTilde k ≤ c₁ * gMax := mul_le_mul_of_nonneg_left hgMax h.c₁_pos.le
  exact (div_le_div_of_nonneg_left hnum_nonneg hden_pos (by linarith)).trans hbase

/-- Per-iteration decrease in the `(1 + b) * A + c₁ * gMax` form whenever `2 * α k ≤ b * A` and
`gTilde k ≤ gMax`. -/
theorem IsInthopTrajectory.objective_decrease_ge_of_two_alpha_le [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν G gMin gMax A b ε : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x center : ℕ → EuclideanSpace ℝ (Fin n)}
    {gTilde α θ : ℕ → ℝ} (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : ContDiff ℝ 2 f) (hx : ∀ k, x k ∈ S) (hG : ∀ k, ‖gradient f (x k)‖ ≤ G)
    (hgMin : 0 < gMin) (hgT : ∀ k, gMin ≤ gTilde k) (hA_pos : 0 < A)
    (hA : ∀ y ∈ S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (θ₀ * (G / (c₁ * gMin))),
      ‖hessianMatrix f y‖ ≤ A)
    {k : ℕ} (hb : 2 * α k ≤ b * A) (hgMax : gTilde k ≤ gMax)
    (hε0 : 0 ≤ ε) (hε : ε ≤ ‖gradient f (x k)‖) :
    let θMin := min θ₀ (2 * (1 - η) * c₁ * gMin / A * ν)
    η * ε ^ 2 * θMin / ((1 + b) * A + c₁ * gMax) ≤ f (x k) - f (x (k + 1)) := by
  intro θMin
  have hbase := h.objective_decrease_ge hf hx hG hgMin hgT hA_pos hA hε0 hε
  dsimp only at hbase
  have hnum_nonneg := mul_eps_sq_thetaMin_nonneg (ε := ε) h.c₁_pos h.θ₀_pos hgMin h.η_pos
    h.η_lt_one h.ν_pos hA_pos
  have hden_pos : 0 < A + 2 * α k + c₁ * gTilde k := by
    linarith [h.α_nonneg k, mul_pos h.c₁_pos (h.gTilde_pos k)]
  have hc₁_g : c₁ * gTilde k ≤ c₁ * gMax := mul_le_mul_of_nonneg_left hgMax h.c₁_pos.le
  exact (div_le_div_of_nonneg_left hnum_nonneg hden_pos (by linarith)).trans hbase

end ObjectiveDecrease

/-! ### 6. Global Convergence and Stationary Accumulation Point -/

section GlobalConvergence

variable {n : ℕ}

/-- Global gradient-norm convergence `‖gradient f (x k)‖ → 0` as `k → ∞` for any INTHOP trajectory
on a `C²` objective whose iterates remain in a compact set `S` with bounded convexification shifts
`α k ≤ αMax` and uniformly bounded positive regularization scales `0 < gMin ≤ gTilde k ≤ gMax`. -/
theorem IsInthopTrajectory.tendsto_grad_norm_zero [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x center : ℕ → EuclideanSpace ℝ (Fin n)}
    {gTilde α θ : ℕ → ℝ} (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : ContDiff ℝ 2 f) (hS : IsCompact S) (hx : ∀ k, x k ∈ S)
    (hα_bdd : ∃ αMax, ∀ k, α k ≤ αMax)
    (hgT_bdd : ∃ gMin gMax, 0 < gMin ∧ ∀ k, gMin ≤ gTilde k ∧ gTilde k ≤ gMax) :
    Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  obtain ⟨gMin, gMax, hgMin, hgT_bounds⟩ := hgT_bdd
  have hgT_lo : ∀ k, gMin ≤ gTilde k := fun k ↦ (hgT_bounds k).1
  have hgT_hi : ∀ k, gTilde k ≤ gMax := fun k ↦ (hgT_bounds k).2
  obtain ⟨G, _, hG⟩ := exists_grad_norm_bound_of_isCompact (hf.of_le one_le_two) hS hx
  obtain ⟨_, A, hA_pos, hA⟩ :=
    exists_hessian_opNorm_bound_on_tube hf hS (θ₀ * (G / (c₁ * gMin)))
  obtain ⟨αMax, hα⟩ := hα_bdd
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  let J : ℕ → Finset ℕ := fun k ↦
    (Finset.range (k + 1)).filter fun j ↦ ε ≤ ‖gradient f (x j)‖
  let θMin := min θ₀ (2 * (1 - η) * c₁ * gMin / A * ν)
  have hθMin_pos : 0 < θMin := by
    refine lt_min h.θ₀_pos ?_
    have hη_pos : 0 < 1 - η := sub_pos.mpr h.η_lt_one
    have hc₁ : 0 < c₁ := h.c₁_pos
    have hν : 0 < ν := h.ν_pos
    positivity
  have hαMax0 : 0 ≤ αMax := (h.α_nonneg 0).trans (hα 0)
  have hgMax0 : 0 < gMax := lt_of_lt_of_le hgMin (hgT_lo 0 |>.trans (hgT_hi 0))
  have hden_pos : 0 < A + 2 * αMax + c₁ * gMax := by
    linarith [mul_pos h.c₁_pos hgMax0]
  let c := η * ε ^ 2 * θMin / (A + 2 * αMax + c₁ * gMax)
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos h.η_pos (sq_pos_of_pos hε)) hθMin_pos) hden_pos
  have hcard_unbdd : ∀ r : ℕ, ∃ k : ℕ, r ≤ (J k).card := by
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ r ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨j, hj_ge, hj_dist⟩ := hnot (k + 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hj_dist
      have hsub : J k ⊆ J j := by
        intro m hm
        simp only [J, Finset.mem_filter, Finset.mem_range] at hm ⊢
        exact ⟨by omega, hm.2⟩
      have hj_not : j ∉ J k := by
        simp only [J, Finset.mem_filter, Finset.mem_range]
        omega
      have hj_in : j ∈ J j := by
        simp only [J, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hj_dist⟩
      have hins : Insert.insert j (J k) ⊆ J j := Finset.insert_subset hj_in hsub
      have hcard_lt : (J k).card + 1 ≤ (J j).card := by
        simpa [Finset.card_insert_of_notMem hj_not] using Finset.card_le_card hins
      exact ⟨j, by omega⟩
  have htele_bound : ∀ k : ℕ, ((J k).card : ℝ) * c ≤ f (x 0) + M := by
    intro k
    have hstep_nonneg : ∀ j : ℕ, 0 ≤ f (x j) - f (x (j + 1)) := fun j ↦
      sub_nonneg.mpr (h.objective_le_succ (hf.differentiable (by decide)) j)
    have hsum_eq : ∑ j ∈ Finset.range (k + 1), (f (x j) - f (x (j + 1))) =
        f (x 0) - f (x (k + 1)) := by
      simpa using Finset.sum_range_sub' (fun j ↦ f (x j)) (k + 1)
    have hsub_sum : ∑ j ∈ J k, (f (x j) - f (x (j + 1))) ≤
        ∑ j ∈ Finset.range (k + 1), (f (x j) - f (x (j + 1))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hstep_nonneg j
    have hterm_ge : ∀ j ∈ J k, c ≤ f (x j) - f (x (j + 1)) := by
      intro j hj
      simp only [J, Finset.mem_filter] at hj
      exact h.objective_decrease_ge_of_alpha_le hf hx hG hgMin hgT_lo hA_pos hA
        (hα j) (hgT_hi j) hε.le hj.2
    have hcard_mul : ((J k).card : ℝ) * c ≤ ∑ j ∈ J k, (f (x j) - f (x (j + 1))) := by
      calc
        ((J k).card : ℝ) * c = ∑ _j ∈ J k, c := by simp
        _ ≤ ∑ j ∈ J k, (f (x j) - f (x (j + 1))) := Finset.sum_le_sum hterm_ge
    have hfk_bound : -M ≤ f (x (k + 1)) := by
      have hnorm := hM (x (k + 1)) (hx (k + 1))
      rw [Real.norm_eq_abs] at hnorm
      linarith [neg_abs_le (f (x (k + 1)))]
    linarith
  obtain ⟨r, hr⟩ := exists_nat_gt ((f (x 0) + M) / c)
  obtain ⟨k, hk⟩ := hcard_unbdd r
  have hr_le : (r : ℝ) * c ≤ ((J k).card : ℝ) * c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hc_pos.le
  have hgt : f (x 0) + M < (r : ℝ) * c := (div_lt_iff₀ hc_pos).mp hr
  linarith [htele_bound k]

/-- Existence of a stationary accumulation point `xStar ∈ S` (`gradient f xStar = 0`) for any
INTHOP trajectory on a `C²` objective contained in a compact set `S` with bounded `α k` and
uniformly bounded positive `gTilde k`. -/
theorem IsInthopTrajectory.exists_stationary_clusterPt [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ θ₀ η ν : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x center : ℕ → EuclideanSpace ℝ (Fin n)}
    {gTilde α θ : ℕ → ℝ} (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ)
    (hf : ContDiff ℝ 2 f) (hS : IsCompact S) (hx : ∀ k, x k ∈ S)
    (hα_bdd : ∃ αMax, ∀ k, α k ≤ αMax)
    (hgT_bdd : ∃ gMin gMax, 0 < gMin ∧ ∀ k, gMin ≤ gTilde k ∧ gTilde k ≤ gMax) :
    ∃ xStar ∈ S, MapClusterPt xStar atTop x ∧ gradient f xStar = 0 := by
  have htend := h.tendsto_grad_norm_zero hf hS hx hα_bdd hgT_bdd
  have hmap : Filter.map x (atTop : Filter ℕ) ≤ 𝓟 S :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hx)
  obtain ⟨xStar, hxStar_mem, hclus⟩ := hS.exists_clusterPt hmap
  refine ⟨xStar, hxStar_mem, hclus, ?_⟩
  have hcont : ContinuousAt (fun z ↦ ‖gradient f z‖) xStar :=
    (continuous_norm.comp ((hf.of_le one_le_two).continuous_gradient one_ne_zero)).continuousAt
  have hle1 : Filter.map (fun z ↦ ‖gradient f z‖) (𝓝 xStar ⊓ Filter.map x atTop) ≤
      𝓝 ‖gradient f xStar‖ :=
    (Filter.map_mono inf_le_left).trans hcont
  have hle2 : Filter.map (fun z ↦ ‖gradient f z‖) (𝓝 xStar ⊓ Filter.map x atTop) ≤ 𝓝 0 :=
    (Filter.map_mono inf_le_right).trans (by rwa [Filter.map_map])
  have hmap_ne :
      (Filter.map (fun z ↦ ‖gradient f z‖) (𝓝 xStar ⊓ Filter.map x atTop)).NeBot :=
    @Filter.map_neBot _ _ _ (fun z ↦ ‖gradient f z‖) hclus
  have hbot : (𝓝 ‖gradient f xStar‖ ⊓ 𝓝 0).NeBot := hmap_ne.mono (le_inf hle1 hle2)
  exact norm_eq_zero.mp (eq_of_nhds_neBot hbot)

end GlobalConvergence

/-! ### 7. Genuine Counterexamples and Two-Dimensional Nonconvex Convergence Witness -/

section CounterexamplesAndWitness

private lemma quadFinOne_contDiff :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) :=
  contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2)

private lemma quadFinOne_gradient (z : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) z = z := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    funext y
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfn, TauCeti.gradient_mul_norm_sq_add, one_smul]

private lemma quadFinOne_hessianMatrix (z : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) z =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
  have hd1 : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    Filter.Eventually.of_forall fun y ↦ (quadFinOne_contDiff.differentiable (by decide)) y
  have hd2 : DifferentiableAt ℝ (gradient f) z := by
    rw [funext quadFinOne_gradient]
    exact differentiableAt_id
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  change hessianMatrix f z 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  rw [hessianMatrix_eq_inner_hessianOperator hd1 hd2, ← TauCeti.fderiv_gradient,
    funext quadFinOne_gradient, fderiv_fun_id]
  simp

private lemma quadFinOne_inthopDirection (z center : EuclideanSpace ℝ (Fin 1))
    {α c₁ gTilde : ℝ} (hpos : 0 < 1 + 2 * α + c₁ * gTilde) :
    inthopDirection (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) z
        (inthopRegHessian (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
          center α c₁ gTilde) =
      (-(1 + 2 * α + c₁ * gTilde)⁻¹) • z := by
  let s := 1 + 2 * α + c₁ * gTilde
  have hH : inthopRegHessian (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
        center α c₁ gTilde = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [inthopRegHessian_eq_add_smul_one, quadFinOne_hessianMatrix]
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [s]
    ring
  have hinv : (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Fin.isValue, Algebra.mul_smul_comm, mul_one, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  ext i
  rw [Fin.eq_zero i]
  change (inthopDirection _ z _).ofLp 0 = ((-(1 + 2 * α + c₁ * gTilde)⁻¹) • z).ofLp 0
  rw [inthopDirection_ofLp, quadFinOne_gradient, hH, hinv]
  simp [Matrix.smul_mulVec, Matrix.one_mulVec, s]

private lemma quadFinOne_armijo_unit_step (z center : EuclideanSpace ℝ (Fin 1))
    {α c₁ gTilde ν : ℝ} (hα : 0 ≤ α) (hc₁ : 1 ≤ c₁) (hgT : 1 ≤ gTilde) :
    armijoBacktrackingStep (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
      (gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)) ν (1 / 2) z
      (inthopDirection (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) z
        (inthopRegHessian (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
          center α c₁ gTilde)) = 1 := by
  classical
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
  let s := 1 + 2 * α + c₁ * gTilde
  have hs2 : 2 ≤ s := by
    have : 1 ≤ c₁ * gTilde := one_le_mul_of_one_le_of_one_le hc₁ hgT
    linarith
  have hs_pos : 0 < s := by linarith
  let p := inthopDirection f z (inthopRegHessian f center α c₁ gTilde)
  have hp : p = (-s⁻¹) • z := quadFinOne_inthopDirection z center hs_pos
  have hj0 : f (z + ν ^ 0 • p) ≤ f z + (1 / 2 : ℝ) * ν ^ 0 * ⟪gradient f z, p⟫ := by
    rw [pow_zero, one_smul, mul_one, quadFinOne_gradient, hp, inner_smul_right,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    have hdiff : (1 / 2 : ℝ) * (z 0) ^ 2 + (1 / 2 : ℝ) * (-s⁻¹ * (z 0) ^ 2) -
        (1 / 2 : ℝ) * (z 0 + -s⁻¹ * z 0) ^ 2 =
        s⁻¹ * (1 - s⁻¹) / 2 * (z 0) ^ 2 := by ring
    have hinv_nonneg : 0 ≤ s⁻¹ := inv_nonneg.mpr hs_pos.le
    have hinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hnonneg : 0 ≤ s⁻¹ * (1 - s⁻¹) / 2 * (z 0) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hinv_nonneg (by linarith)) zero_le_two) (sq_nonneg _)
    linarith
  have hex : ∃ j : ℕ, f (z + ν ^ j • p) ≤ f z + (1 / 2 : ℝ) * ν ^ j * ⟪gradient f z, p⟫ :=
    ⟨0, hj0⟩
  have hfind0 : Nat.find hex = 0 := Nat.le_zero.mp (Nat.find_min' hex hj0)
  have hexp0 : armijoBacktrackingExp f (gradient f) ν (1 / 2) z p = 0 := by
    rw [armijoBacktrackingExp_def]
    split_ifs with h
    · exact hfind0
    · exact absurd hex h
  rw [armijoBacktrackingStep_def, hexp0, pow_zero]

private lemma isInthopTrajectory_quadFinOne {c₁ gTilde ν : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin 1)} {α : ℕ → ℝ}
    (hc₁ : 1 ≤ c₁) (hgT : 1 ≤ gTilde) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hα : ∀ k, 0 ≤ α k)
    (hstep : ∀ k, x (k + 1) = (1 - (1 + 2 * α k + c₁ * gTilde)⁻¹) • x k) :
    IsInthopTrajectory (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
      c₁ 1 (1 / 2) ν x (fun _ ↦ x 0) (fun _ ↦ gTilde) α (fun _ ↦ 1) where
  c₁_pos := lt_of_lt_of_le zero_lt_one hc₁
  gTilde_pos _ := lt_of_lt_of_le zero_lt_one hgT
  θ₀_pos := zero_lt_one
  η_pos := by norm_num
  η_lt_one := by norm_num
  ν_pos := hν0
  ν_lt_one := hν1
  α_nonneg := hα
  hessian_posSemidef k := by
    rw [quadFinOne_hessianMatrix]
    have heq : (1 : Matrix (Fin 1) (Fin 1) ℝ) + (2 * α k) • 1 =
        Matrix.diagonal (fun _ : Fin 1 ↦ 1 + 2 * α k) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    rw [heq, Matrix.posSemidef_diagonal_iff]
    intro _; linarith [hα k]
  center_mem_prefix k := ⟨0, Nat.zero_le k, rfl⟩
  step_eq k := by
    rw [backtrackingStep_one_eq_armijoBacktrackingStep]
    exact (quadFinOne_armijo_unit_step (x k) (x 0) (hα k) hc₁ hgT).symm
  iterate_succ k := by
    have hcg : 1 ≤ c₁ * gTilde := one_le_mul_of_one_le_of_one_le hc₁ hgT
    have hs_pos : 0 < 1 + 2 * α k + c₁ * gTilde := by linarith [hα k]
    rw [one_smul, quadFinOne_inthopDirection (x k) (x 0) hs_pos, hstep k]
    ext i
    rw [Fin.eq_zero i]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` refuting the deduction `∀ k, ‖g_k‖ ≠ 0 ⟹
∃ ε > 0, ∀ k, ε ≤ ‖g_k‖`: along the genuine INTHOP trajectory `x k = ![(1 / 2) ^ k]` on
`f(z) = (1 / 2) z₀²` inside `closedBox ![0] ![1]`, every gradient is nonzero yet no positive
uniform lower bound exists. -/
theorem counterexample_grad_ne_zero_not_uniform_lower_bound :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2
    let S : Set (EuclideanSpace ℝ (Fin 1)) := closedBox ![0] ![1]
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k]
    ContDiff ℝ 2 f ∧ IsCompact S ∧ (∀ k, x k ∈ S) ∧
      IsInthopTrajectory f 1 1 (1 / 2) (1 / 2) x (fun _ ↦ x 0) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun _ ↦ 1) ∧
      (∀ k, ‖gradient f (x k)‖ ≠ 0) ∧
      ¬ ∃ ε > 0, ∀ k, ε ≤ ‖gradient f (x k)‖ := by
  intro f S x
  have hxS : ∀ k, x k ∈ S := by
    intro k i
    rw [Fin.eq_zero i]
    simp only [x, Matrix.cons_val_zero]
    exact ⟨pow_nonneg (by norm_num) k, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have htraj :
      IsInthopTrajectory f 1 1 (1 / 2) (1 / 2) x (fun _ ↦ x 0) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun _ ↦ 1) :=
    isInthopTrajectory_quadFinOne le_rfl le_rfl (by norm_num) (by norm_num) (fun _ ↦ le_rfl)
      fun k ↦ by
        ext i; rw [Fin.eq_zero i]
        simp only [x, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, pow_succ]
        norm_num; ring
  refine ⟨quadFinOne_contDiff, isCompact_closedBox ![0] ![1], hxS, htraj, ?_, ?_⟩
  · intro k
    rw [quadFinOne_gradient]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    intro h0
    rw [norm_eq_zero] at h0
    have hk0 : (x k) 0 = 0 := by rw [h0]; simp
    simp only [x, Matrix.cons_val_zero] at hk0
    linarith
  · rintro ⟨ε, hε, hall⟩
    have htend := htraj.tendsto_grad_norm_zero quadFinOne_contDiff
      (isCompact_closedBox ![0] ![1]) hxS ⟨0, fun _ ↦ le_rfl⟩
      ⟨1, 1, zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    linarith [hall k]

/-- Counterexample showing that for every fixed constant `b ≥ 0`, there exists a constant-`α`
INTHOP trajectory on `f(z) = (1 / 2) z₀²` inside `closedBox ![0] ![1]` (with exact Hessian spectral
bound `A = 1` and `ε = 1 ≤ ‖gradient f (x 0)‖`) violating the printed `(1 + b) * A + c₁ * gTilde`
denominator at `k = 0`. -/
theorem counterexample_differencelemma_undefined_b (b : ℝ) (hb : 0 ≤ b) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2
    let S : Set (EuclideanSpace ℝ (Fin 1)) := closedBox ![0] ![1]
    let αVal : ℝ := b + 2
    let γ : ℝ := (1 + 2 * αVal + 2 * 1)⁻¹
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 ![(1 - γ) ^ k]
    let A : ℝ := 1
    let θMin : ℝ := min 1 (2 * (1 - (1 / 2 : ℝ)) * 2 * 1 / A * (3 / 4))
    ContDiff ℝ 2 f ∧ IsCompact S ∧ (∀ k, x k ∈ S) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1), ‖hessianMatrix f y‖ ≤ A) ∧
      IsInthopTrajectory f 2 1 (1 / 2) (3 / 4) x (fun _ ↦ x 0) (fun _ ↦ 1) (fun _ ↦ αVal)
        (fun _ ↦ 1) ∧
      (1 : ℝ) ≤ ‖gradient f (x 0)‖ ∧
      f (x 0) - f (x 1) < (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * θMin / ((1 + b) * A + 2 * 1) := by
  intro f S αVal γ x A θMin
  have hden_pos : 0 < 1 + 2 * αVal + 2 * 1 := by dsimp [αVal]; linarith
  have hγ_pos : 0 < γ := inv_pos.mpr hden_pos
  have hγ_lt : γ < 1 := inv_lt_one_of_one_lt₀ (by dsimp [αVal]; linarith)
  have hxS : ∀ k, x k ∈ S := by
    intro k i
    rw [Fin.eq_zero i]
    simp only [x, Matrix.cons_val_zero]
    exact ⟨pow_nonneg (by linarith) k, pow_le_one₀ (by linarith) (by linarith)⟩
  have hH_norm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖hessianMatrix f y‖ ≤ A := by
    intro y
    rw [quadFinOne_hessianMatrix, ← Matrix.l2_opNorm_toEuclideanCLM]
    have hid : Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext v i; simp
    rw [hid]
    exact ContinuousLinearMap.norm_id_le
  have htraj :
      IsInthopTrajectory f 2 1 (1 / 2) (3 / 4) x (fun _ ↦ x 0) (fun _ ↦ 1) (fun _ ↦ αVal)
        (fun _ ↦ 1) :=
    isInthopTrajectory_quadFinOne (by norm_num) le_rfl (by norm_num) (by norm_num)
      (fun _ ↦ by dsimp [αVal]; linarith) fun k ↦ by
        ext i; rw [Fin.eq_zero i]
        simp only [x, γ, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, pow_succ]
        ring
  refine ⟨quadFinOne_contDiff, isCompact_closedBox ![0] ![1], hxS, hH_norm, htraj, ?_, ?_⟩
  · rw [quadFinOne_gradient, EuclideanSpace.norm_eq]
    simp [x]
  · have hθMin_eq : θMin = 1 := by
      dsimp [θMin, A]
      exact min_eq_left (by norm_num)
    rw [hθMin_eq]
    simp only [f, x, pow_zero, pow_one, Matrix.cons_val_zero, A]
    have hfx : (1 / 2 : ℝ) * 1 ^ 2 - (1 / 2 : ℝ) * (1 - γ) ^ 2 = γ - γ ^ 2 / 2 := by ring
    rw [hfx]
    have hlt_γ : γ - γ ^ 2 / 2 < γ := by nlinarith [sq_pos_of_pos hγ_pos]
    have hγ_lt_rhs : γ < (1 / 2 : ℝ) * 1 ^ 2 * 1 / ((1 + b) * 1 + 2 * 1) := by
      dsimp [γ, αVal]
      rw [inv_eq_one_div, div_lt_div_iff₀ hden_pos (by linarith)]
      linarith
    exact hlt_γ.trans hγ_lt_rhs

/-- Counterexample showing that the boundedness hypothesis `∃ αMax, ∀ k, α k ≤ αMax` in global
convergence is indispensable: with `α k = 2 ^ k` on `f(z) = (1 / 2) z₀²` inside compact
`closedBox ![0] ![1]`, the sequence `x k = ![(2 ^ k + 1) / 2 ^ (k + 1)]` satisfies all
`IsInthopTrajectory` axioms, yet `‖gradient f (x k)‖ > 1 / 2` for all `k` and does not converge to
`0`. -/
theorem counterexample_unbounded_alpha_no_convergence :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0) ^ 2
    let S : Set (EuclideanSpace ℝ (Fin 1)) := closedBox ![0] ![1]
    let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ WithLp.toLp 2 ![((2 : ℝ) ^ k + 1) / (2 : ℝ) ^ (k + 1)]
    let α : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    ContDiff ℝ 2 f ∧ IsCompact S ∧ x 0 = WithLp.toLp 2 ![1] ∧ (∀ k, x k ∈ S) ∧
      IsInthopTrajectory f 1 1 (1 / 2) (1 / 2) x (fun _ ↦ x 0) (fun _ ↦ 1) α (fun _ ↦ 1) ∧
      ¬ Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  intro f S x α
  have hx0 : x 0 = WithLp.toLp 2 ![1] := by
    ext i; rw [Fin.eq_zero i]; simp [x]
  have hx_bounds : ∀ k, (1 / 2 : ℝ) < ((2 : ℝ) ^ k + 1) / (2 : ℝ) ^ (k + 1) ∧
      ((2 : ℝ) ^ k + 1) / (2 : ℝ) ^ (k + 1) ≤ 1 := by
    intro k
    have hp : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hp_succ : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos zero_lt_two (k + 1)
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hp_succ, pow_succ]
      linarith
    · rw [div_le_one hp_succ, pow_succ]
      linarith
  have hxS : ∀ k, x k ∈ S := by
    intro k i
    rw [Fin.eq_zero i]
    simp only [x, Matrix.cons_val_zero]
    exact ⟨by linarith [(hx_bounds k).1], (hx_bounds k).2⟩
  have htraj :
      IsInthopTrajectory f 1 1 (1 / 2) (1 / 2) x (fun _ ↦ x 0) (fun _ ↦ 1) α (fun _ ↦ 1) :=
    isInthopTrajectory_quadFinOne le_rfl le_rfl (by norm_num) (by norm_num)
      (fun k ↦ pow_nonneg zero_le_two k) fun k ↦ by
        ext i; rw [Fin.eq_zero i]
        simp only [x, α, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        have hp_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := (pow_pos zero_lt_two (k + 1)).ne'
        have hp2_ne : (2 : ℝ) ^ (k + 1 + 1) ≠ 0 := (pow_pos zero_lt_two (k + 2)).ne'
        have hden_ne : 1 + 2 * (2 : ℝ) ^ k + 1 * 1 ≠ 0 := by
          linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]
        field_simp [hp_ne, hp2_ne, hden_ne]
        simp only [pow_succ]
        ring
  refine ⟨quadFinOne_contDiff, isCompact_closedBox ![0] ![1], hx0, hxS, htraj, ?_⟩
  intro htend
  obtain ⟨k, hk⟩ :=
    (htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hnorm : ‖gradient f (x k)‖ = ((2 : ℝ) ^ k + 1) / (2 : ℝ) ^ (k + 1) := by
    rw [quadFinOne_gradient, EuclideanSpace.norm_eq]
    simp only [x, Fin.sum_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq (by linarith [(hx_bounds k).1])
  linarith [(hx_bounds k).1]

/-- Two-dimensional nonconvex double-well objective
`nonconvexDoubleWell z = (1 / 4) z₀⁴ - (1 / 2) z₀² + (1 / 2) z₁²` on `EuclideanSpace ℝ (Fin 2)`.
-/
@[nolint defsWithUnderscore]
def nonconvexDoubleWell (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * (z 0) ^ 4 - (1 / 2 : ℝ) * (z 0) ^ 2 + (1 / 2 : ℝ) * (z 1) ^ 2

/-- Definitional expansion of `nonconvexDoubleWell`. -/
theorem nonconvexDoubleWell_def :
    nonconvexDoubleWell = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 4 : ℝ) * (z 0) ^ 4 - (1 / 2 : ℝ) * (z 0) ^ 2 + (1 / 2 : ℝ) * (z 1) ^ 2 := by rfl

/-- Pointwise evaluation formula for `nonconvexDoubleWell`. -/
@[simp, grind =]
theorem nonconvexDoubleWell_apply (z : EuclideanSpace ℝ (Fin 2)) :
    nonconvexDoubleWell z =
      (1 / 4 : ℝ) * (z 0) ^ 4 - (1 / 2 : ℝ) * (z 0) ^ 2 + (1 / 2 : ℝ) * (z 1) ^ 2 := by rfl

/-- Twice continuous differentiability of `nonconvexDoubleWell`. -/
theorem contDiff_nonconvexDoubleWell : ContDiff ℝ 2 nonconvexDoubleWell := by
  rw [nonconvexDoubleWell_def]
  have hp0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((contDiff_const.mul (hp0.pow 4)).sub (contDiff_const.mul (hp0.pow 2))).add
    (contDiff_const.mul (hp1.pow 2))

/-- Explicit gradient formula `![z₀³ - z₀, z₁]` for `nonconvexDoubleWell`. -/
theorem hasGradientAt_nonconvexDoubleWell (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt nonconvexDoubleWell (WithLp.toLp 2 ![(z 0) ^ 3 - z 0, z 1]) z := by
  rw [hasGradientAt_iff_hasFDerivAt, nonconvexDoubleWell_def]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)
  have hraw := (((hp0.pow 4).const_mul (1 / 4 : ℝ)).sub
    ((hp0.pow 2).const_mul (1 / 2 : ℝ))).add ((hp1.pow 2).const_mul (1 / 2 : ℝ))
  refine hraw.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_dotProduct']
  simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul, Fin.sum_univ_two, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit coordinate Hessian `diagonal ![3 z₀² - 1, 1]` for `nonconvexDoubleWell`. -/
theorem hessianMatrix_nonconvexDoubleWell (z : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix nonconvexDoubleWell z = Matrix.diagonal ![3 * (z 0) ^ 2 - 1, 1] := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)
  have hd0 := ((hp0.pow 3).sub hp0).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hd1' := hp1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hg_fderiv : HasFDerivAt (gradient nonconvexDoubleWell) _ z :=
    (hd0.add hd1').congr_of_eventuallyEq <| Filter.Eventually.of_forall fun y ↦ by
      rw [(hasGradientAt_nonconvexDoubleWell y).gradient]
      ext i
      fin_cases i <;> simp [EuclideanSpace.proj]
  have hd_loc : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ nonconvexDoubleWell y :=
    Filter.Eventually.of_forall fun y ↦ (contDiff_nonconvexDoubleWell.differentiable (by decide)) y
  ext i j
  rw [hessianMatrix_eq_inner_hessianOperator hd_loc hg_fderiv.differentiableAt,
    ← TauCeti.fderiv_gradient, hg_fderiv.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.inner_single_right, EuclideanSpace.proj]

/-- Intended-domain witness on `EuclideanSpace ℝ (Fin 2)`: starting from the non-stationary point
`![1 / 2, 1 / 2]` of the globally nonconvex `C²` objective `nonconvexDoubleWell`, the INTHOP
trajectory with `α = 1 / 2` stays inside the compact box `closedBox ![-2, -2] ![2, 2]`, satisfies
`‖gradient nonconvexDoubleWell (x k)‖ → 0`, and admits a stationary cluster point. -/
theorem nonconvexDoubleWell_trajectory_converges :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let stepFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
      let p := inthopDirection nonconvexDoubleWell z
        (inthopRegHessian nonconvexDoubleWell z (1 / 2) 1 1)
      z + backtrackingStep nonconvexDoubleWell 1 (1 / 4) (1 / 2) z p • p
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ stepFn^[k] x₀
    let θ : ℕ → ℝ := fun k ↦
      backtrackingStep nonconvexDoubleWell 1 (1 / 4) (1 / 2)
        (x k) (inthopDirection nonconvexDoubleWell (x k)
          (inthopRegHessian nonconvexDoubleWell (x k) (1 / 2) 1 1))
    let S : Set (EuclideanSpace ℝ (Fin 2)) := closedBox ![-2, -2] ![2, 2]
    ContDiff ℝ 2 nonconvexDoubleWell ∧
      ¬ ConvexOn ℝ Set.univ nonconvexDoubleWell ∧
      gradient nonconvexDoubleWell (x 0) ≠ 0 ∧
      IsCompact S ∧ (∀ k, x k ∈ S) ∧
      IsInthopTrajectory nonconvexDoubleWell 1 1 (1 / 4) (1 / 2) x x (fun _ ↦ 1)
        (fun _ ↦ 1 / 2) θ ∧
      Tendsto (fun k ↦ ‖gradient nonconvexDoubleWell (x k)‖) atTop (𝓝 0) ∧
      (∃ xStar ∈ S, MapClusterPt xStar atTop x ∧ gradient nonconvexDoubleWell xStar = 0) := by
  intro x₀ stepFn x θ S
  have hnot_conv : ¬ ConvexOn ℝ Set.univ nonconvexDoubleWell := by
    intro hconv
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hmid := hconv.2 (Set.mem_univ a) (Set.mem_univ b)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hab : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = 0 := by
      ext i; fin_cases i <;> simp [a, b]
    rw [hab] at hmid
    simp only [nonconvexDoubleWell_apply, PiLp.zero_apply, smul_eq_mul, a, b,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hmid
    norm_num at hmid
  have hg0 : gradient nonconvexDoubleWell (x 0) ≠ 0 := by
    change gradient nonconvexDoubleWell x₀ ≠ 0
    rw [(hasGradientAt_nonconvexDoubleWell x₀).gradient]
    intro h0
    have h1 : (WithLp.toLp 2 ![(x₀ 0) ^ 3 - x₀ 0, x₀ 1] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
      rw [h0]; simp
    simp [x₀] at h1
  have htraj :
      IsInthopTrajectory nonconvexDoubleWell 1 1 (1 / 4) (1 / 2) x x (fun _ ↦ 1)
        (fun _ ↦ 1 / 2) θ :=
    { c₁_pos := zero_lt_one
      gTilde_pos := fun _ ↦ zero_lt_one
      θ₀_pos := zero_lt_one
      η_pos := by norm_num
      η_lt_one := by norm_num
      ν_pos := by norm_num
      ν_lt_one := by norm_num
      α_nonneg := fun _ ↦ by norm_num
      hessian_posSemidef := fun k ↦ by
        rw [hessianMatrix_nonconvexDoubleWell]
        have heq : Matrix.diagonal ![3 * (x k 0) ^ 2 - 1, 1] +
            (2 * (1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            Matrix.diagonal ![3 * (x k 0) ^ 2, 2] := by
          ext i j; fin_cases i <;> fin_cases j <;> norm_num
        rw [heq, Matrix.posSemidef_diagonal_iff]
        intro i; fin_cases i <;> simp [sq_nonneg]
      center_mem_prefix := fun k ↦ ⟨k, le_rfl, rfl⟩
      step_eq := fun _ ↦ rfl
      iterate_succ := fun k ↦ by
        simpa [x, stepFn, θ] using Function.iterate_succ_apply' stepFn k x₀ }
  have hxS : ∀ k, x k ∈ S := by
    intro k
    have hfk : nonconvexDoubleWell (x k) ≤ nonconvexDoubleWell (x 0) :=
      htraj.objective_antitone (contDiff_nonconvexDoubleWell.differentiable (by decide))
        (Nat.zero_le k)
    have hx0_val : nonconvexDoubleWell (x 0) = 1 / 64 := by
      change nonconvexDoubleWell x₀ = 1 / 64
      simp [x₀]; norm_num
    rw [hx0_val, nonconvexDoubleWell_apply] at hfk
    have hsq0 : ((x k 0) ^ 2 - 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x k 1)]
    have hx0_sq : (x k 0) ^ 2 ≤ 4 := by nlinarith [sq_nonneg ((x k 0) ^ 2 - 3)]
    have hx1_sq : (x k 1) ^ 2 ≤ 4 := by nlinarith [sq_nonneg ((x k 0) ^ 2 - 1)]
    intro i
    fin_cases i
    · change (-2 : ℝ) ≤ x k 0 ∧ x k 0 ≤ 2
      exact ⟨by nlinarith [sq_nonneg (x k 0 + 2)], by nlinarith [sq_nonneg (x k 0 - 2)]⟩
    · change (-2 : ℝ) ≤ x k 1 ∧ x k 1 ≤ 2
      exact ⟨by nlinarith [sq_nonneg (x k 1 + 2)], by nlinarith [sq_nonneg (x k 1 - 2)]⟩
  have hS_comp : IsCompact S := isCompact_closedBox ![-2, -2] ![2, 2]
  have hα_bdd : ∃ αMax, ∀ k, (fun _ : ℕ ↦ (1 / 2 : ℝ)) k ≤ αMax := ⟨1 / 2, fun _ ↦ le_rfl⟩
  have hgT_bdd : ∃ gMin gMax, 0 < gMin ∧
      ∀ k, gMin ≤ (fun _ : ℕ ↦ (1 : ℝ)) k ∧ (fun _ : ℕ ↦ (1 : ℝ)) k ≤ gMax :=
    ⟨1, 1, zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  exact ⟨contDiff_nonconvexDoubleWell, hnot_conv, hg0, hS_comp, hxS, htraj,
    htraj.tendsto_grad_norm_zero contDiff_nonconvexDoubleWell hS_comp hxS hα_bdd hgT_bdd,
    htraj.exists_stationary_clusterPt contDiff_nonconvexDoubleWell hS_comp hxS hα_bdd hgT_bdd⟩

end CounterexamplesAndWitness

end

end Papers.arxiv_2510_22342
